import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Escape

/-!
# Specifications for `grep_cli::pattern` (`Proofs.GrepCli.Pattern`)

Covers all public items of `crates/cli/src/pattern.rs`:
- `InvalidPatternError::valid_up_to`
- `<io::Error as From<InvalidPatternError>>::from`
- `pattern_from_bytes`
- `pattern_from_os` (+ panic path when `to_str = none` and lossy text lacks U+FFFD)
- `patterns_from_reader` (`opaque-passthrough`)
- `patterns_from_path`
- `patterns_from_stdin`
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.GrepCli

namespace grep_cli

open pattern.InvalidPatternError core.io.error.Error.Insts
open std.ffi.os_str std.path std.fs std.io.stdio

/-- **Spec theorem for `grep_cli::InvalidPatternError::valid_up_to`**

Returns the byte offset up to which valid UTF-8 was verified.
Claim: `exact`. -/
@[step]
theorem pattern.InvalidPatternError.valid_up_to_spec (self : pattern.InvalidPatternError) :
    impl.valid_up_to self ⦃ (n : Usize) => n = self.valid_up_to ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as From<InvalidPatternError>>::from`**

`opaque-passthrough`: forwards directly to `io_err_other`
(`opaque-016-grep_cli-io_err_other`), assuming `IoErrOtherContract`.
Claim: `conditional` on `IoErrOtherContract`. -/
@[step]
theorem pattern.InvalidPatternError.from_io_error_spec
    (paterr : pattern.InvalidPatternError)
    (h_io : IoErrOtherContract) :
    CoreConvertFromInvalidPatternError.from paterr ⦃
      (_ : IoErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::pattern_from_bytes`**

Validates `pat` as UTF-8, returning `Ok pat` on valid UTF-8 or
`Err { original := escFn pat.val, valid_up_to := k }` at the first invalid byte
offset `k`.
Claim: `conditional` on `GrepCliPatternCoreContract` and `EscapeBytesModel`. -/
@[step]
theorem pattern.pattern_from_bytes_spec (utf8Check : List U8 → Option Nat)
    (escFn : List U8 → String) (pat : Slice U8)
    (h_utf8 : GrepCliPatternCoreContract utf8Check)
    (h_esc : EscapeBytesModel escFn escape.escape) :
    pattern.pattern_from_bytes pat ⦃
      (res : core.result.Result Str pattern.InvalidPatternError) =>
      match res with
      | .Ok s => utf8Check pat.val = none ∧ s = pat
      | .Err err =>
        utf8Check pat.val = some err.valid_up_to.val ∧
        err.original = escFn pat.val ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::pattern_from_os`**

Converts `pat : OsStr` to `Ok s` when `to_str` succeeds; otherwise scans the
lossy UTF-8 decoding for the first U+FFFD replacement sequence and returns
`Err { original := escOsFn pat, valid_up_to := k }`.
Claim: `conditional` on `h_to_str`, `h_lossy`, `h_fffd`, `GrepCliAllocContract`,
`GrepCliPatternCoreContract`, and `EscapeOsModel`. -/
@[step]
theorem pattern.pattern_from_os_spec (utf8Check : List U8 → Option Nat)
    (escOsFn : OsStr → String) (pat : OsStr)
    (toStrRes : Option Str) (lossyStr : Str)
    (h_to_str : OsStr.to_str pat ⦃ r => r = toStrRes ⦄)
    (h_lossy : OsStr.to_string_lossy pat ⦃ c => c = .Borrowed lossyStr ⦄)
    (h_fffd : toStrRes = none → ∃ k, findUtf8FffdIdx lossyStr.val = some k)
    (h_alloc : GrepCliAllocContract)
    (h_core : GrepCliPatternCoreContract utf8Check)
    (h_esc : EscapeOsModel escOsFn escape.escape_os) :
    pattern.pattern_from_os pat ⦃
      (res : core.result.Result Str pattern.InvalidPatternError) =>
      match res with
      | .Ok s => toStrRes = some s
      | .Err err =>
        toStrRes = none ∧
        findUtf8FffdIdx lossyStr.val = some err.valid_up_to.val ∧
        err.original = escOsFn pat ⦄ := by
  sorry

/-- `pattern_from_os` panics (via `Option::expect`) if `to_str` returns `none`
but `to_string_lossy` contains no UTF-8 U+FFFD sequence.
Claim: `conditional` on `h_none`, `h_lossy`, `h_no_fffd`, `GrepCliAllocContract`,
and `GrepCliPatternCoreContract`. -/
theorem pattern.pattern_from_os_missing_fffd_panic (utf8Check : List U8 → Option Nat)
    (pat : OsStr) (lossyStr : Str)
    (h_none : OsStr.to_str pat = ok none)
    (h_lossy : OsStr.to_string_lossy pat = ok (.Borrowed lossyStr))
    (h_no_fffd : findUtf8FffdIdx lossyStr.val = none)
    (h_alloc : GrepCliAllocContract)
    (h_core : GrepCliPatternCoreContract utf8Check) :
    pattern.pattern_from_os pat = fail .panic := by
  sorry

/-- **Spec theorem for `grep_cli::patterns_from_reader`**

`opaque-passthrough`: forwards directly to the opaque extraction declaration
`pattern.patterns_from_reader` (`opaque-033-grep_cli-pattern-patterns_from_reader`),
assuming `PatternsFromReaderModel`; no additional translated glue exists.
Claim: `conditional` on `PatternsFromReaderModel`. -/
@[step]
theorem pattern.patterns_from_reader_spec {R : Type} (inst : ReadT R)
    (readPats : R → core.result.Result (List String) IoErr)
    (rdr : R)
    (h_read : PatternsFromReaderModel readPats (pattern.patterns_from_reader inst)) :
    pattern.patterns_from_reader inst rdr ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match res with
      | .Ok v => readPats rdr = .Ok v.val
      | .Err e => readPats rdr = .Err e ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::patterns_from_path`**

Opens `path` and reads patterns line-by-line via `patterns_from_reader`,
returning `Ok patterns` on success or wrapping file-open / reader errors with
the path display prefix.
Claim: `conditional` on `h_as_ref`, `h_open`, `PatternsFromReaderModel`,
`GrepCliAllocContract`, `IoErrMsgContract`, and `h_disp`. -/
@[step]
theorem pattern.patterns_from_path_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (readPats : File → core.result.Result (List String) IoErr)
    (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ p => p = pVal ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      r => r = openRes ⦄)
    (h_disp : Path.display pVal ⦃ _ => True ⦄)
    (h_read : PatternsFromReaderModel readPats
      (pattern.patterns_from_reader fileReadInst))
    (h_alloc : GrepCliAllocContract)
    (h_io_msg : IoErrMsgContract)
    (h_must : ∀ s : String, core.hint.must_use s ⦃ r => r = s ⦄) :
    pattern.patterns_from_path asRefInst path ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match res with
      | .Ok v => ∃ f, openRes = .Ok f ∧ readPats f = .Ok v.val
      | .Err _ =>
        (∃ e, openRes = .Err e) ∨ (∃ f e, openRes = .Ok f ∧ readPats f = .Err e) ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::patterns_from_stdin`**

Locks standard input and reads patterns line-by-line via `patterns_from_reader`,
wrapping reader errors with `<stdin>:`.
Claim: `conditional` on `h_stdin`, `PatternsFromReaderModel`,
`GrepCliAllocContract`, `IoErrMsgContract`, and `h_must`. -/
@[step]
theorem pattern.patterns_from_stdin_spec
    (readPats : StdinLock → core.result.Result (List String) IoErr)
    (lockedVal : StdinLock)
    (h_stdin : stdin ⦃ s => Stdin.lock s ⦃ l => l = lockedVal ⦄ ⦄)
    (h_read : PatternsFromReaderModel readPats
      (pattern.patterns_from_reader stdinLockReadInst))
    (h_alloc : GrepCliAllocContract)
    (h_io_msg : IoErrMsgContract)
    (h_must : ∀ s : String, core.hint.must_use s ⦃ r => r = s ⦄) :
    pattern.patterns_from_stdin ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match res with
      | .Ok v => readPats lockedVal = .Ok v.val
      | .Err _ => ∃ e, readPats lockedVal = .Err e ⦄ := by
  sorry

end grep_cli
