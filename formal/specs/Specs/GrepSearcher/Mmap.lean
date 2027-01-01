import Proofs.GrepSearcher.Mmap

open Aeneas Aeneas.Std Result

namespace grep_searcher.searcher.mmap
open MmapChoice.Insts

recall MmapChoice.never_spec :
    MmapChoice.never ⦃ (result : MmapChoice) => result = .Never ⦄

recall MmapChoice.default_spec :
    CoreDefaultDefault.default ⦃ (result : MmapChoice) => result = .Never ⦄

recall MmapChoice.auto_spec :
    MmapChoice.auto ⦃ (result : MmapChoice) => result = .Auto ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_searcher.searcher.mmap.MmapChoice.never_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MmapChoice.never_spec

/--
info: 'grep_searcher.searcher.mmap.MmapChoice.default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MmapChoice.default_spec

/--
info: 'grep_searcher.searcher.mmap.MmapChoice.auto_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MmapChoice.auto_spec

-- === End axiom guards ===

end grep_searcher.searcher.mmap
