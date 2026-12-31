import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Human

/-!
# Specifications for `grep_cli::human` (`Proofs.GrepCli.Human`)

Covers the public API of `crates/cli/src/human.rs`:
- `parse_human_readable_size`
- `<io::Error as From<ParseSizeError>>::from`
-/

open Aeneas Aeneas.Std Result
open Specs.Utf8 Specs.GrepCli

namespace grep_cli

open core.io.error.Error.Insts core.num core.str core.option U64.Insts

/-- **Spec theorem for `grep_cli::parse_human_readable_size`**

For any valid UTF-8 `size : Str`, splits leading ASCII digits (at a proved
UTF-8 character boundary via `isUtf8CharBoundary_after_ascii_prefix`) from the
optional suffix `K` (`2^10`), `M` (`2^20`), or `G` (`2^30`), matching
`parseHumanSizeSpec size.val` and preserving the original input bytes in
`err.original` on every error variant (`InvalidFormat`, `InvalidInt`,
`Overflow`).
Claim: `conditional` on `h_utf8`, `HumanCoreModel` (projected from
`GrepCliCoreContract`), `GrepCliStrContract`, and `GrepCliAllocContract`. -/
recall human.parse_human_readable_size_spec (size : Str)
    (h_utf8 : ValidUtf8Bytes size.val)
    (h_core : HumanCoreModel U8.is_ascii_digit Str.as_bytes Str.split_at
      Str.is_empty (Str.parse CoreStrTraitsFromStrParseIntError) Option.ok_or_else)
    (h_str : GrepCliStrContract)
    (h_alloc : GrepCliAllocContract) :
    human.parse_human_readable_size size ⦃
      (res : core.result.Result U64 human.ParseSizeError) =>
      match res with
      | .Ok v => parseHumanSizeSpec size.val = .okVal v.val
      | .Err err =>
        stringUtf8Bytes err.original = size.val ∧
        match parseHumanSizeSpec size.val with
        | .okVal _ => False
        | .invalidFormat => err.kind = .InvalidFormat
        | .invalidInt => ∃ pie, err.kind = .InvalidInt pie
        | .overflow => err.kind = .Overflow ⦄

/-- **Spec theorem for `<io::Error as From<ParseSizeError>>::from`**

`opaque-passthrough`: forwards directly to `io_err_other`
(`opaque-016-grep_cli-io_err_other`), assuming `IoErrOtherModel`; preserves
`ErrorKind::Other` and the original `ParseSizeError` payload.
Claim: `conditional` on `IoErrOtherModel`. -/
recall human.ParseSizeError.from_io_error_spec (iv : IoErrView)
    (size_err : human.ParseSizeError)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    CoreConvertFromParseSizeError.from size_err ⦃ (e : IoErr) =>
      iv.kind e = .other ∧ iv.fromParseSize e = some size_err ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_cli.human.parse_human_readable_size_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.fmt.format,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreCmpPartialEqStr.eq,
 Str.Insts.CoreFmtDisplay.fmt,
 CoreStrTraitsFromStrParseIntError.from_str,
 alloc.vec.Vec.as_slice,
 U8.is_ascii_digit,
 error.ParseIntError,
 Option.ok_or_else,
 Str.as_bytes,
 Str.is_empty,
 Str.parse,
 Str.split_at,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms human.parse_human_readable_size_spec

/--
info: 'grep_cli.human.ParseSizeError.from_io_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 error.ParseIntError,
 Str.is_empty,
 Str.trim,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 CoreFmtDebug.fmt,
 CoreFmtDisplay.fmt,
 error.ParseIntError.Insts.CoreFmtDebug.fmt,
 error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms human.ParseSizeError.from_io_error_spec

-- === End axiom guards ===

end grep_cli
