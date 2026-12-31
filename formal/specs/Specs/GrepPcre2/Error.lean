import Proofs.GrepPcre2.Error

/-!
# Public API Specification Restatements for `grep_pcre2::error` (`Specs.GrepPcre2.Error`)

Restates every theorem declared in `Proofs.GrepPcre2.Error` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Specs.GrepPcre2

namespace grep_pcre2

open error.Error error.Error.Insts

recall error.Error.kind_spec (self : error.Error) :
  impl.kind self ⦃ (k : error.ErrorKind) => k = self.kind ⦄

recall error.Error.description_spec (self : error.Error) :
  CoreErrorError.description self ⦃ (s : Str) => s = toStr "regex error" ⦄

end grep_pcre2
