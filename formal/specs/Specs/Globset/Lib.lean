import Proofs.Globset.Lib

open Aeneas Aeneas.Std Result
open globset alloc.vec core.convert core.iter.traits.collect std.path
open Specs.Defs.Globset

namespace globset
open GlobSet.Insts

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
    (inst : AsRef P Path) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      preparedCandidate raw result ⦄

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
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom matchPred self items) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        ∃ (i : Nat) (h : i < items.length), matchPred (items[i]'h) path = true ⦄

recall GlobSet.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path) (raw : ByteCow)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom matchPred self items) :
    GlobSet.is_match inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidate raw cand ∧
        (result = true ↔
          ∃ (i : Nat) (h : i < items.length), matchPred (items[i]'h) cand = true) ⦄

recall GlobSet.matches_all_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.strats.val = [])
    (h_core : CoreOpsContract) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ⦄

recall GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (h_core : CoreOpsContract)
    (h_wf : strategiesBoolWellFormed self path) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        (∀ s ∈ self.strats.val, strategyMatchesAll s path) ⦄

recall GlobSet.matches_all_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_wf : ∀ cand : Candidate,
      preparedCandidate raw cand → strategiesBoolWellFormed self cand) :
    GlobSet.matches_all inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidate raw cand ∧
        (result = true ↔
          (∀ s ∈ self.strats.val, strategyMatchesAll s cand)) ⦄

recall GlobSet.matches_candidate_into_empty_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_empty : self.len = 0#usize) (h_alloc : AllocOpsContract) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) => result.val = [] ⦄

recall GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom matchPred self items)
    (h_room : vecLen self.strats * self.len.val ≤ isizeMaxNat) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        globSetIndicesPost matchPred items path result.val ⦄

recall GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom matchPred self items)
    (h_room : vecLen self.strats * self.len.val ≤ isizeMaxNat) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      globSetIndicesPost matchPred items path result.val ⦄

recall GlobSet.matches_into_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (into : Vec Usize)
    (p : Path) (raw : ByteCow)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom matchPred self items)
    (h_room : vecLen self.strats * self.len.val ≤ isizeMaxNat) :
    GlobSet.matches_into inst self path into
      ⦃ (result : Vec Usize) =>
        ∃ cand : Candidate,
          preparedCandidate raw cand ∧
          globSetIndicesPost matchPred items cand result.val ⦄

recall GlobSet.matches_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path) (raw : ByteCow)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom matchPred self items)
    (h_room : vecLen self.strats * self.len.val ≤ isizeMaxNat) :
    GlobSet.matches inst self path ⦃ (result : Vec Usize) =>
      ∃ cand : Candidate,
        preparedCandidate raw cand ∧
        globSetIndicesPost matchPred items cand result.val ⦄

recall GlobSet.new_spec {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items)
    (h_fit : ∀ g ∈ items, StringFitsUsize g.pat ∧ StringFitsUsize g.re)
    (h_peek : PeekExtContract)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_std : StdOpsContract)
    (h_re : RegexAutomataContract)
    (h_ac : AhoCorasickContract)
    (h_ac_ok : ∀ pats : Vec String, pats.val ≠ [] →
      acNew pats ⦃ (r : core.result.Result AcMatcher AcBuildError) =>
        match r with | .Ok _ => True | .Err _ => False ⦄)
    (h_log1 : DebugGlobRegexContract)
    (h_log2 : DebugGlobSetBuiltContract) :
    GlobSet.new iterInst asRefInst globs
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if items.isEmpty then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          match result with
          | .Ok gs => ∃ matchPred, globSetCompiledFrom matchPred gs items
          | .Err e => ∃ msg : String, e.kind = .Regex msg ⦄

recall GlobSet.new_aho_corasick_panic {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (suffixLits prefixLits : List String)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items)
    (h_nonempty : items ≠ [])
    (h_fit : ∀ g ∈ items, StringFitsUsize g.pat ∧ StringFitsUsize g.re)
    (h_peek : PeekExtContract)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_std : StdOpsContract)
    (h_log1 : DebugGlobRegexContract)
    (h_log2 : DebugGlobSetBuiltContract)
    (h_ac_fail : acBuildFailsInOrder suffixLits prefixLits) :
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
    (h_len : vecLen self.pats ≤ isizeMaxNat)
    (h_fit : ∀ g ∈ self.pats.val, StringFitsUsize g.pat ∧ StringFitsUsize g.re)
    (h_peek : PeekExtContract)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_std : StdOpsContract)
    (h_re : RegexAutomataContract)
    (h_ac : AhoCorasickContract)
    (h_ac_ok : ∀ pats : Vec String, pats.val ≠ [] →
      acNew pats ⦃ (r : core.result.Result AcMatcher AcBuildError) =>
        match r with | .Ok _ => True | .Err _ => False ⦄)
    (h_log1 : DebugGlobRegexContract)
    (h_log2 : DebugGlobSetBuiltContract) :
    GlobSetBuilder.build self
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if vecIsEmpty self.pats then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          match result with
          | .Ok gs => ∃ matchPred, globSetCompiledFrom matchPred gs self.pats.val
          | .Err e => ∃ msg : String, e.kind = .Regex msg ⦄

recall GlobSetBuilder.build_aho_corasick_panic (self : GlobSetBuilder)
    (suffixLits prefixLits : List String)
    (h_nonempty : self.pats.val ≠ [])
    (h_len : vecLen self.pats ≤ isizeMaxNat)
    (h_fit : ∀ g ∈ self.pats.val, StringFitsUsize g.pat ∧ StringFitsUsize g.re)
    (h_peek : PeekExtContract)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_std : StdOpsContract)
    (h_log1 : DebugGlobRegexContract)
    (h_log2 : DebugGlobSetBuiltContract)
    (h_ac_fail : acBuildFailsInOrder suffixLits prefixLits) :
    GlobSetBuilder.build self = fail .panic

end globset
