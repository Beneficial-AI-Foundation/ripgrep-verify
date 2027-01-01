import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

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
@[step]
theorem human.parse_human_readable_size_spec (size : Str)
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
        | .overflow => err.kind = .Overflow ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as From<ParseSizeError>>::from`**

`opaque-passthrough`: forwards directly to `io_err_other`
(`opaque-016-grep_cli-io_err_other`), assuming `IoErrOtherModel`; preserves
`ErrorKind::Other` and the original `ParseSizeError` payload.
Claim: `conditional` on `IoErrOtherModel`. -/
@[step]
theorem human.ParseSizeError.from_io_error_spec (iv : IoErrView)
    (size_err : human.ParseSizeError)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    CoreConvertFromParseSizeError.from size_err ⦃ (e : IoErr) =>
      iv.kind e = .other ∧ iv.fromParseSize e = some size_err ⦄ := by
  sorry

end grep_cli
