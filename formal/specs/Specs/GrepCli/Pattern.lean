import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Pattern

/-!
# Specifications for `grep_cli::pattern` (`Proofs.GrepCli.Pattern`)

Covers all public items of `crates/cli/src/pattern.rs`:
- `InvalidPatternError::valid_up_to`
- `<io::Error as From<InvalidPatternError>>::from`
- `pattern_from_bytes`
- `pattern_from_os` (+ panic path when `to_str = none` and lossy text lacks U+FFFD)
- `patterns_from_reader` (`opaque-passthrough`, scoped to terminating readers)
- `patterns_from_path`
- `patterns_from_stdin`
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.Utf8 Specs.GrepCli

namespace grep_cli

open pattern.InvalidPatternError core.io.error.Error.Insts
open core.str std.ffi.os_str std.path std.fs std.io.stdio

/-- **Spec theorem for `grep_cli::InvalidPatternError::valid_up_to`**

Returns the byte offset up to which valid UTF-8 was verified.
Claim: `exact`. -/
recall pattern.InvalidPatternError.valid_up_to_spec (self : pattern.InvalidPatternError) :
    impl.valid_up_to self ⦃ (n : Usize) => n = self.valid_up_to ⦄

/-- **Spec theorem for `<io::Error as From<InvalidPatternError>>::from`**

`opaque-passthrough`: forwards directly to `io_err_other`
(`opaque-016-grep_cli-io_err_other`), assuming `IoErrOtherModel`; preserves
`ErrorKind::Other` and the original `InvalidPatternError` payload.
Claim: `conditional` on `IoErrOtherModel`. -/
recall pattern.InvalidPatternError.from_io_error_spec (iv : IoErrView)
    (paterr : pattern.InvalidPatternError)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    CoreConvertFromInvalidPatternError.from paterr ⦃ (e : IoErr) =>
      iv.kind e = .other ∧ iv.fromInvalidPat e = some paterr ⦄

/-- **Spec theorem for `grep_cli::pattern_from_bytes`**

Validates `pat` against canonical RFC 3629 `utf8FirstError`, returning `Ok pat`
on valid UTF-8 or `Err err` with exact `valid_up_to = k` and
`stringUtf8Bytes err.original = escapeBytesSpec pat.val` (matching pinned
`bstr 1.14.0`) on invalid UTF-8.
Claim: `conditional` on `PatternCoreModel` (from `GrepCliCoreContract`) and
`EscapeContract`. -/
recall pattern.pattern_from_bytes_spec (pat : Slice U8)
    (h_utf8 : PatternCoreModel Str.as_bytes converts.from_utf8 error.Utf8Error.valid_up_to)
    (h_esc : EscapeContract) :
    pattern.pattern_from_bytes pat ⦃
      (res : core.result.Result Str pattern.InvalidPatternError) =>
      match res with
      | .Ok s => utf8FirstError pat.val = none ∧ s = pat
      | .Err err =>
        utf8FirstError pat.val = some err.valid_up_to.val ∧
        stringUtf8Bytes err.original = escapeBytesSpec pat.val ⦄

/-- **Spec theorem for `grep_cli::pattern_from_os`**

Converts `pat : OsStr` to `Ok s` when `OsStr::to_str` succeeds (valid UTF-8);
otherwise decodes lossily (supporting BOTH `.Borrowed` and `.Owned`, including
tested invalid Unix `abc \xFF xyz`), locates the first U+FFFD byte sequence via
`findUtf8FffdIdx`, and returns `Err err` with `valid_up_to = k` and
`stringUtf8Bytes err.original = escapeBytesSpec (stdv.osBytes pat)` using the
unified `GrepCliStdViews.osBytes` observation shared with `GrepCliStdModel` and
`escape_os`.
Note: if a valid literal U+FFFD precedes an invalid byte sequence in `pat`,
upstream `pattern_from_os` reports the index of that earlier U+FFFD (exact
upstream behavior).
Claim: `conditional` on `h_to_str`, `h_lossy`, `h_fffd`, `GrepCliAllocContract`,
`h_as_bytes`, and `EscapeModel`. -/
recall pattern.pattern_from_os_spec (stdv : GrepCliStdViews) (pat : OsStr)
    (h_to_str : OsStr.to_str pat ⦃ (r : Option Str) =>
      match r with
      | some s => utf8FirstError (stdv.osBytes pat) = none ∧ s.val = stdv.osBytes pat
      | none => utf8FirstError (stdv.osBytes pat) ≠ none ⦄)
    (h_lossy : utf8FirstError (stdv.osBytes pat) ≠ none →
      OsStr.to_string_lossy pat ⦃ (c : alloc.borrow.Cow Str String) =>
        match c with
        | .Borrowed s => s.val = lossyUtf8Bytes (stdv.osBytes pat)
        | .Owned st =>
          StringFitsUsize st ∧ stringUtf8Bytes st = lossyUtf8Bytes (stdv.osBytes pat) ⦄)
    (h_fffd : utf8FirstError (stdv.osBytes pat) ≠ none →
      ∃ k, findUtf8FffdIdx (lossyUtf8Bytes (stdv.osBytes pat)) = some k)
    (h_alloc : GrepCliAllocContract)
    (h_as_bytes : ∀ s : Str, Str.as_bytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄)
    (h_esc : EscapeModel stdv.osBytes escape.escape_os) :
    pattern.pattern_from_os pat ⦃
      (res : core.result.Result Str pattern.InvalidPatternError) =>
      match res with
      | .Ok s => utf8FirstError (stdv.osBytes pat) = none ∧ s.val = stdv.osBytes pat
      | .Err err =>
        utf8FirstError (stdv.osBytes pat) ≠ none ∧
        findUtf8FffdIdx (lossyUtf8Bytes (stdv.osBytes pat)) = some err.valid_up_to.val ∧
        stringUtf8Bytes err.original = escapeBytesSpec (stdv.osBytes pat) ⦄

/-- `pattern_from_os` panics (via `Option::expect`) if `to_str` returns `none`
and the dereferenced lossy decoding (whether `.Borrowed` or `.Owned`) contains
no UTF-8 U+FFFD sequence (abstract panic condition; unreachable for standard
UTF-8 lossy replacement on non-UTF-8 OS strings).
Claim: `conditional` on `h_none`, `h_lossy`, `h_no_fffd`, `GrepCliAllocContract`,
and `h_as_bytes`. -/
recall pattern.pattern_from_os_missing_fffd_panic (pat : OsStr) (lossyBytes : List U8)
    (h_none : OsStr.to_str pat = ok none)
    (h_lossy : OsStr.to_string_lossy pat ⦃ (c : alloc.borrow.Cow Str String) =>
      match c with
      | .Borrowed s => s.val = lossyBytes
      | .Owned st => StringFitsUsize st ∧ stringUtf8Bytes st = lossyBytes ⦄)
    (h_no_fffd : findUtf8FffdIdx lossyBytes = none)
    (h_alloc : GrepCliAllocContract)
    (h_as_bytes : ∀ s : Str, Str.as_bytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄) :
    pattern.pattern_from_os pat = fail .panic

/-- **Spec theorem for `grep_cli::patterns_from_reader`**

`opaque-passthrough`: forwards directly to `pattern.patterns_from_reader`
(`opaque-033-grep_cli-pattern-patterns_from_reader`), scoped to admissible
terminating readers (`sv.terminates rdr`) under `PatternsFromReaderModel sv iv`;
splits lines stripping `\r\n`/`\n`, validates UTF-8 in order, and stops on the
first I/O error or invalid UTF-8 line (preserving exact 1-indexed line number,
valid-up-to offset, and escaped line text via `iv.fromPatternLineErr`).
Claim: `conditional` on `h_term` and `PatternsFromReaderModel`. -/
recall pattern.patterns_from_reader_spec {R : Type} (inst : ReadT R)
    (sv : ByteStreamView R) (iv : IoErrView) (rdr : R)
    (h_term : sv.terminates rdr)
    (h_read : PatternsFromReaderModel sv iv (pattern.patterns_from_reader inst)) :
    pattern.patterns_from_reader inst rdr ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match sv.pendingErr rdr with
      | some ioe => res = .Err ioe
      | none =>
        match parsePatternsBytes (sv.remaining rdr) with
        | .okLines lines =>
          match res with
          | .Ok v => v.val.map stringUtf8Bytes = lines
          | .Err _ => False
        | .invalidLine lineNo validUpTo escaped =>
          match res with
          | .Ok _ => False
          | .Err e =>
            iv.kind e = .other ∧
            iv.fromPatternLineErr e = some (lineNo, validUpTo, escaped) ⦄

/-- **Spec theorem for `grep_cli::patterns_from_path`**

Opens `path` and reads newline-delimited UTF-8 patterns from an admissible
terminating file (`openRes = .Ok f → sv.terminates f`) via
`patterns_from_reader`, returning exact ordered lines on success or an
`ErrorKind::Other` error wrapped via `io_err_msg` on open/read/UTF-8 failure.
Note: Aeneas erases `core::fmt::Arguments` to `Unit` across `alloc::fmt::format`,
so the formatted `<path>: <err>` text content is not inspectable after wrapping,
whereas the underlying `patterns_from_reader` call preserves exact first-failure
location `(lineNo, validUpTo, escaped)` before formatting.
Claim: `conditional` on `h_as_ref`, `h_open`, `h_term`, `h_disp`,
`PatternsFromReaderModel`, `GrepCliAllocContract`, `IoErrMsgModel`, and
`HintDropCoreModel`. -/
recall pattern.patterns_from_path_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (sv : ByteStreamView File) (iv : IoErrView)
    (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_term : ∀ f, openRes = .Ok f → sv.terminates f)
    (h_disp : Path.display pVal ⦃ (_ : Display) => True ⦄)
    (h_read : PatternsFromReaderModel sv iv
      (pattern.patterns_from_reader fileReadInst))
    (h_alloc : GrepCliAllocContract)
    (h_io_msg : IoErrMsgModel iv io_err_msg)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop) :
    pattern.patterns_from_path asRefInst path ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match openRes with
      | .Err _ =>
        match res with
        | .Ok _ => False
        | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome
      | .Ok f =>
        match sv.pendingErr f with
        | some _ =>
          match res with
          | .Ok _ => False
          | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome
        | none =>
          match parsePatternsBytes (sv.remaining f) with
          | .okLines lines =>
            match res with
            | .Ok v => v.val.map stringUtf8Bytes = lines
            | .Err _ => False
          | .invalidLine _ _ _ =>
            match res with
            | .Ok _ => False
            | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome ⦄

/-- **Spec theorem for `grep_cli::patterns_from_stdin`**

Locks standard input and reads newline-delimited UTF-8 patterns from an
admissible terminating stdin stream (`sv.terminates lockedVal`) via
`patterns_from_reader`, returning exact ordered lines on success or an
`ErrorKind::Other` error wrapped via `io_err_msg` on read/UTF-8 failure.
Note: Aeneas erases `core::fmt::Arguments` to `Unit` across `alloc::fmt::format`,
so the formatted `<stdin>: <err>` text content is not inspectable after
wrapping, whereas `patterns_from_reader` preserves exact first-failure location
before formatting.
Claim: `conditional` on `h_stdin`, `h_term`, `PatternsFromReaderModel`,
`GrepCliAllocContract`, `IoErrMsgModel`, and `HintDropCoreModel`. -/
recall pattern.patterns_from_stdin_spec
    (sv : ByteStreamView StdinLock) (iv : IoErrView) (lockedVal : StdinLock)
    (h_stdin : stdin ⦃ (s : Stdin) => Stdin.lock s ⦃ (l : StdinLock) => l = lockedVal ⦄ ⦄)
    (h_term : sv.terminates lockedVal)
    (h_read : PatternsFromReaderModel sv iv
      (pattern.patterns_from_reader stdinLockReadInst))
    (h_alloc : GrepCliAllocContract)
    (h_io_msg : IoErrMsgModel iv io_err_msg)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop) :
    pattern.patterns_from_stdin ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match sv.pendingErr lockedVal with
      | some _ =>
        match res with
        | .Ok _ => False
        | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome
      | none =>
        match parsePatternsBytes (sv.remaining lockedVal) with
        | .okLines lines =>
          match res with
          | .Ok v => v.val.map stringUtf8Bytes = lines
          | .Err _ => False
        | .invalidLine _ _ _ =>
          match res with
          | .Ok _ => False
          | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_cli.pattern.InvalidPatternError.valid_up_to_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pattern.InvalidPatternError.valid_up_to_spec

/--
info: 'grep_cli.pattern.InvalidPatternError.from_io_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.num.error.ParseIntError,
 Str.is_empty,
 Str.trim,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 CoreFmtDebug.fmt,
 CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms pattern.InvalidPatternError.from_io_error_spec

/--
info: 'grep_cli.pattern.pattern_from_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 escape.escape,
 Str.as_bytes,
 converts.from_utf8,
 error.Utf8Error,
 error.Utf8Error.valid_up_to]
-/
#guard_msgs in
#print axioms pattern.pattern_from_bytes_spec

/--
info: 'grep_cli.pattern.pattern_from_os_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 escape.escape_os,
 alloc.fmt.format,
 Path,
 PathBuf,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.vec.Vec.as_slice,
 Str.as_bytes,
 OsStr,
 OsString,
 alloc.string.ToString.Blanket.to_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms pattern.pattern_from_os_spec

/--
info: 'grep_cli.pattern.pattern_from_os_missing_fffd_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 escape.escape_os,
 alloc.fmt.format,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.vec.Vec.as_slice,
 Str.as_bytes,
 OsStr,
 alloc.string.ToString.Blanket.to_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms pattern.pattern_from_os_missing_fffd_panic

/--
info: 'grep_cli.pattern.patterns_from_reader_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 pattern.patterns_from_reader,
 core.io.error.Error,
 core.num.error.ParseIntError]
-/
#guard_msgs in
#print axioms pattern.patterns_from_reader_spec

/--
info: 'grep_cli.pattern.patterns_from_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_msg,
 pattern.patterns_from_reader,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 File,
 Display,
 Path,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.error.ParseIntError,
 File.open,
 Path.display,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 File.Insts.AllocIoReadRead.read,
 Display.Insts.CoreFmtDisplay.fmt,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms pattern.patterns_from_path_spec

/--
info: 'grep_cli.pattern.patterns_from_stdin_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_msg,
 pattern.patterns_from_reader,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.error.ParseIntError,
 Stdin,
 StdinLock,
 stdin,
 alloc.string.ToString.Blanket.to_string,
 Stdin.lock,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 CoreFmtDisplay.fmt,
 StdinLock.Insts.AllocIoReadRead.read]
-/
#guard_msgs in
#print axioms pattern.patterns_from_stdin_spec

-- === End axiom guards ===

end grep_cli
