import Proofs.GrepCli.Human

/-!
# Public API Specification Restatements for `grep_cli::human` (`Specs.GrepCli.Human`)

Restates every theorem declared in `Proofs.GrepCli.Human` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open core.io.error.Error.Insts

recall human.parse_human_readable_size_spec (size : Str)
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
    | _, _ => False ⦄

recall human.ParseSizeError.from_io_error_spec (size_err : human.ParseSizeError)
  (h_io : IoErrOtherContract) :
  CoreConvertFromParseSizeError.from size_err ⦃ (_ : IoErr) => True ⦄

end grep_cli
