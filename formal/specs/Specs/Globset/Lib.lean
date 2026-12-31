import Proofs.Globset.Lib

open Aeneas Aeneas.Std Result
open globset alloc.vec core.convert core.iter.traits.collect std.path
open core.iter.adapters.peekable core.iter.traits.iterator
open Specs.Defs.Globset

namespace Specs.Globset.Lib
open globset.GlobSet.Insts
open Peekable.Insts

recall Error.glob_spec (self : globset.Error)
    (h_fit : ∀ g : String, self.glob = some g → StringFitsUsize g)
    (h_alloc : AllocOpsContract) :
    Error.impl.glob self ⦃ (result : Option Str) =>
      match self.glob, result with
      | none, none => True
      | some g, some s => s.val = stringBytes g
      | _, _ => False ⦄

recall Error.kind_spec (self : globset.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) =>
      match self.kind with
      | .Regex s => result = .Regex s
      | .UnclosedClass => result = .UnclosedClass
      | .InvalidRange s e => result = .InvalidRange s e
      | .UnopenedAlternates => result = .UnopenedAlternates
      | .UnclosedAlternates => result = .UnclosedAlternates
      | .TooManyNestedAlternates => result = .TooManyNestedAlternates
      | .DanglingEscape => result = .DanglingEscape
      | .InvalidRecursive => result = .InvalidRecursive
      | .NestedAlternates => result = .NestedAlternates ⦄

recall Candidate.from_bytes_spec {P : Type _}
    (inst : AsRef P (Slice U8)) (path : P) (bs : Slice U8)
    (h_as_ref : asRefReturns inst path bs)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.from_bytes inst path ⦃ (result : Candidate) =>
      preparedCandidate (.Borrowed bs) result ⦄

recall Candidate.new_spec {P : Type _}
    (inst : AsRef P Path) (path : P) (p : Path) (pathBytes : Path → List U8)
    (h_as_ref : asRefReturns inst path p)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      preparedCandidateBytes (pathBytes p) result ⦄

recall escape_spec (s : Str) (cs : List Char)
    (h_utf8 : ValidUtf8 s cs)
    (h_cap : StringFitsIsize (String.ofList (escapeChars cs)))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_u32 : U32FromCharContract) :
    escape s ⦃ (result : String) =>
      result = String.ofList (escapeChars cs) ∧
      (escapeChars cs).length ≥ cs.length ⦄

recall GlobSet.empty_spec :
    GlobSet.empty ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄

recall GlobSet.default_spec :
    CoreDefaultDefault.default ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄

recall GlobSet.builder_spec :
    GlobSet.builder ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄

recall GlobSet.is_empty_spec (self : GlobSet) :
    GlobSet.is_empty self ⦃ (result : Bool) =>
      result = true ↔ self.len.val = 0 ⦄

recall GlobSet.len_spec (self : GlobSet) :
    GlobSet.impl.len self ⦃ (result : Usize) => result = self.len ⦄

recall GlobSet.is_match_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.len = 0#usize) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = false ⦄

recall GlobSet.is_match_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        ∃ (i : Nat) (h : i < specs.length), globStrategyMatchPure (specs[i]'h) path = true ⦄

recall GlobSet.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.is_match inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        (result = true ↔
          ∃ (i : Nat) (h : i < specs.length),
            globStrategyMatchPure (specs[i]'h) cand = true) ⦄

recall GlobSet.matches_all_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.strats.val = [])
    (h_core : CoreOpsContract) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ⦄

recall GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = globSetMatchesAllPure specs path ⦄

recall GlobSet.matches_all_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_all inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        result = globSetMatchesAllPure specs cand ⦄

recall GlobSet.matches_candidate_into_empty_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_empty : self.len = 0#usize) (h_alloc : AllocOpsContract) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) => result.val = [] ⦄

recall GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        globSetIndicesPost specs path result.val ⦄

recall GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      globSetIndicesPost specs path result.val ⦄

recall GlobSet.matches_into_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (into : Vec Usize)
    (p : Path) (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_into inst self path into
      ⦃ (result : Vec Usize) =>
        ∃ cand : Candidate,
          preparedCandidateBytes (pathBytes p) cand ∧
          globSetIndicesPost specs cand result.val ⦄

recall GlobSet.matches_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches inst self path ⦃ (result : Vec Usize) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        globSetIndicesPost specs cand result.val ⦄

recall GlobSet.new_spec {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items specs)
    (h_peek_adm : ∀ (init : Iter) (raw : List G),
      iterInst.into_iter globs = ok init →
      iterYields iterInst.iteratorInst init raw →
      iterPeekableAdmissible iterInst.iteratorInst init raw)
    (h_drop : ∀ p : Peekable Iter G,
      iterYields { next := CoreIterTraitsIteratorIterator.next iterInst.iteratorInst } p [] →
      dropAdmissible p)
    (h_valid : ∀ p ∈ specs, tokensByteRegexValid p.1 p.2 = true)
    (h_ac_ok : acBuildsSucceedFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSet.new iterInst asRefInst globs
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if items.isEmpty then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          globSetRegexOutcome eng items specs result ⦄

recall GlobSet.new_aho_corasick_panic {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items specs)
    (h_nonempty : items ≠ [])
    (h_peek_adm : ∀ (init : Iter) (raw : List G),
      iterInst.into_iter globs = ok init →
      iterYields iterInst.iteratorInst init raw →
      iterPeekableAdmissible iterInst.iteratorInst init raw)
    (h_drop : ∀ p : Peekable Iter G,
      iterYields { next := CoreIterTraitsIteratorIterator.next iterInst.iteratorInst } p [] →
      dropAdmissible p)
    (h_ac_fail : acBuildsFailFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSet.new iterInst asRefInst globs = fail .panic

recall GlobSetBuilder.new_spec :
    GlobSetBuilder.new ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄

recall GlobSetBuilder.add_spec (self : GlobSetBuilder) (pat : glob.Glob)
    (h_cap : self.pats.length < Usize.max) :
    GlobSetBuilder.add self pat ⦃ (res : GlobSetBuilder)
      (back : GlobSetBuilder → GlobSetBuilder) =>
      res.pats.val = self.pats.val ++ [pat] ∧ back = id ⦄

recall GlobSetBuilder.add_overflow (self : GlobSetBuilder) (pat : glob.Glob)
    (h_full : self.pats.length = Usize.max) :
    GlobSetBuilder.add self pat = fail .maximumSizeExceeded

recall GlobSetBuilder.build_spec (self : GlobSetBuilder)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_len : 2 * vecLen self.pats ≤ isizeMaxNat)
    (h_wf : List.Forall₂ globWellFormed self.pats.val specs)
    (h_valid : ∀ p ∈ specs, tokensByteRegexValid p.1 p.2 = true)
    (h_peek_adm : ∀ it : SliceIter glob.Glob,
      iterYields (IteratorSliceIter glob.Glob) it self.pats.val →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) it self.pats.val)
    (h_drop : ∀ p : Peekable (SliceIter glob.Glob) glob.Glob,
      iterYields
        { next := CoreIterTraitsIteratorIterator.next (IteratorSliceIter glob.Glob) } p [] →
      dropAdmissible p)
    (h_ac_ok : acBuildsSucceedFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSetBuilder.build self
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if vecIsEmpty self.pats then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          globSetRegexOutcome eng self.pats.val specs result ⦄

recall GlobSetBuilder.build_aho_corasick_panic (self : GlobSetBuilder)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_nonempty : self.pats.val ≠ [])
    (h_len : 2 * vecLen self.pats ≤ isizeMaxNat)
    (h_wf : List.Forall₂ globWellFormed self.pats.val specs)
    (h_peek_adm : ∀ it : SliceIter glob.Glob,
      iterYields (IteratorSliceIter glob.Glob) it self.pats.val →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) it self.pats.val)
    (h_drop : ∀ p : Peekable (SliceIter glob.Glob) glob.Glob,
      iterYields
        { next := CoreIterTraitsIteratorIterator.next (IteratorSliceIter glob.Glob) } p [] →
      dropAdmissible p)
    (h_ac_fail : acBuildsFailFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSetBuilder.build self = fail .panic

end Specs.Globset.Lib
