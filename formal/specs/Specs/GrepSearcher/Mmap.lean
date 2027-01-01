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

end grep_searcher.searcher.mmap
