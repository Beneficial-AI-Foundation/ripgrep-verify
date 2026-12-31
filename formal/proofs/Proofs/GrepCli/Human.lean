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
open Specs.GrepCli

namespace grep_cli

open core.io.error.Error.Insts

/-- **Spec theorem for `grep_cli::parse_human_readable_size`**

Parses a non-empty ASCII decimal digit prefix with optional `K` (`2^10`),
`M` (`2^20`), or `G` (`2^30`) suffix into `u64`, returning `InvalidFormat` for
missing digits or unknown suffixes, `InvalidInt` when digits exceed `u64`, and
`Overflow` when scaling overflows `u64`, matching `parseHumanSizeSpec`.
Claim: `conditional` on `GrepCliHumanCoreContract`, `GrepCliStrContract`, and
`GrepCliAllocContract`. -/
@[step]
theorem human.parse_human_readable_size_spec (size : Str)
    (h_core : GrepCliHumanCoreContract)
    (h_str : GrepCliStrContract)
    (h_alloc : GrepCliAllocContract) :
    human.parse_human_readable_size size ⦃
      (res : core.result.Result U64 human.ParseSizeError) =>
      match parseHumanSizeSpec size.val, res with
      | .okVal n, .Ok v => v.val = n
      | .invalidFormat, .Err err => err.kind = .InvalidFormat
      | .invalidInt, .Err err => ∃ pie, err.kind = .InvalidInt pie
      | .overflow, .Err err => err.kind = .Overflow
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as From<ParseSizeError>>::from`**

`opaque-passthrough`: forwards directly to `io_err_other`
(`opaque-016-grep_cli-io_err_other`), assuming `IoErrOtherContract`; no
additional translated logic exists.
Claim: `conditional` on `IoErrOtherContract`. -/
@[step]
theorem human.ParseSizeError.from_io_error_spec (size_err : human.ParseSizeError)
    (h_io : IoErrOtherContract) :
    CoreConvertFromParseSizeError.from size_err ⦃ (_ : IoErr) => True ⦄ := by
  sorry

end grep_cli
