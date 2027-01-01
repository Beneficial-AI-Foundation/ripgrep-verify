import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher

open Aeneas Aeneas.Std Result

namespace grep_searcher.searcher.mmap
open MmapChoice.Insts

/-- **Spec theorem for `grep_searcher::MmapChoice::never`**

Returns the safe `.Never` memory-map strategy (memory maps disabled).
Claim: `exact`. -/
@[step]
theorem MmapChoice.never_spec :
    MmapChoice.never ⦃ (result : MmapChoice) => result = .Never ⦄ := by
  unfold MmapChoice.never
  simp

/-- **Spec theorem for `<grep_searcher::MmapChoice as Default>::default`**

Defaults to `.Never` (memory maps disabled).
Claim: `exact`. -/
@[step]
theorem MmapChoice.default_spec :
    CoreDefaultDefault.default ⦃ (result : MmapChoice) => result = .Never ⦄ := by
  unfold CoreDefaultDefault.default
  simp

/-- **Spec theorem for `grep_searcher::MmapChoice::auto`**

Returns `.Auto`, enabling automatic memory mapping (caller upholds Rust's
`unsafe` precondition that mapped files are not concurrently truncated/modified).
Claim: `exact`. -/
@[step]
theorem MmapChoice.auto_spec :
    MmapChoice.auto ⦃ (result : MmapChoice) => result = .Auto ⦄ := by
  unfold MmapChoice.auto
  simp

end grep_searcher.searcher.mmap
