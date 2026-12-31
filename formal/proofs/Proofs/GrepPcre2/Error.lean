import Aeneas
import Ripgrep.Extraction.GrepPcre2.GrepPcre2
import Specs.Defs.GrepPcre2

/-!
# Specifications for `grep_pcre2::error` (`Proofs.GrepPcre2.Error`)

Covers the public API of `crates/pcre2/src/error.rs`:
- `Error::kind`
- `<Error as std::error::Error>::description`
-/

open Aeneas Aeneas.Std Result
open Specs.GrepPcre2

namespace grep_pcre2

open error.Error error.Error.Insts

/-- **Spec theorem for `grep_pcre2::Error::kind`**

Returns the underlying `ErrorKind` of this error.
Claim: `exact`. -/
@[step]
theorem error.Error.kind_spec (self : error.Error) :
    impl.kind self ⦃ (k : error.ErrorKind) => k = self.kind ⦄ := by
  sorry

/-- **Spec theorem for `<grep_pcre2::Error as Error>::description`**

Always returns the static description `"regex error"`.
Claim: `exact`. -/
@[step]
theorem error.Error.description_spec (self : error.Error) :
    CoreErrorError.description self ⦃ (s : Str) => s = toStr "regex error" ⦄ := by
  sorry

end grep_pcre2
