import Aeneas
import Ripgrep.Extraction.GrepRegex.GrepRegex
import Specs.Defs.GrepRegex

open Aeneas Aeneas.Std Result

namespace grep_regex.error

/-- **Spec theorem for `grep_regex::Error::kind`**

Returns the structured `ErrorKind` describing why regex compilation failed.
Claim: `exact`. -/
@[step]
theorem Error.kind_spec (self : error.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) => result = self.kind ⦄ := by
  unfold Error.impl.kind
  simp

end grep_regex.error
