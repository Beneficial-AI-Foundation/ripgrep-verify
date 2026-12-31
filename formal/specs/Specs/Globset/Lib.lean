import Proofs.Globset.Lib

open Aeneas Aeneas.Std Result
open globset alloc.vec core.convert core.iter.traits.collect std.path
open Specs.Defs.Globset

namespace globset
open GlobSet.Insts

recall Error.glob_spec (self : globset.Error) (h_alloc : AllocOpsContract) :
    Error.impl.glob self ⦃ (result : Option Str) =>
      match self.glob, result with
      | none, none => True
      | some g, some s => s.val = stringBytes g
      | _, _ => False ⦄

recall Error.kind_spec (self : globset.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) => result = self.kind ⦄

recall Candidate.from_bytes_spec {P : Type _}
    (inst : AsRef P (Slice U8)) (path : P) (bs : Slice U8)
    (h_as_ref : asRefBytesReturns inst path bs)
    (h_bstr : BstrEmptyContract) :
    Candidate.from_bytes inst path ⦃ (result : Candidate) =>
      cowBytes result.path = bs.val ∧ candidateWellFormed result ⦄

recall Candidate.new_spec {P : Type _}
    (inst : AsRef P Path) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      cowBytes result.path = cowBytes raw ∧ candidateWellFormed result ⦄

recall escape_spec (s : Str) (cs : List Char)
    (h_utf8 : stringBytes (String.ofList cs) = s.val)
    (h_cap : 3 * s.val.length ≤ Usize.max)
    (h_chars : CoreStrCharsContract)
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
    (h_wf : strategiesWellFormed self path) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        (self.len.val ≠ 0 ∧ ∃ s ∈ self.strats.val, strategyMatches s path) ⦄

recall GlobSet.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract)
    (h_wf : ∀ cand : Candidate,
      cowBytes cand.path = cowBytes raw → candidateWellFormed cand →
      strategiesWellFormed self cand) :
    GlobSet.is_match inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        cowBytes cand.path = cowBytes raw ∧
        candidateWellFormed cand ∧
        (result = true ↔
          (self.len.val ≠ 0 ∧ ∃ s ∈ self.strats.val, strategyMatches s cand)) ⦄

recall GlobSet.matches_all_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.strats.val = []) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ⦄

recall GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (h_wf : strategiesWellFormed self path) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        (∀ s ∈ self.strats.val, strategyMatchesAll s path) ⦄

recall GlobSet.matches_all_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract)
    (h_wf : ∀ cand : Candidate,
      cowBytes cand.path = cowBytes raw → candidateWellFormed cand →
      strategiesWellFormed self cand) :
    GlobSet.matches_all inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        cowBytes cand.path = cowBytes raw ∧
        candidateWellFormed cand ∧
        (result = true ↔
          (∀ s ∈ self.strats.val, strategyMatchesAll s cand)) ⦄

recall GlobSet.matches_candidate_into_empty_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_empty : self.len = 0#usize) (h_alloc : AllocOpsContract) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) => result.val = [] ⦄

recall GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_alloc : AllocOpsContract) (h_wf : strategiesWellFormed self path) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        strictlyAscending result.val ∧
        allIndicesBounded result.val self.len.val ∧
        (∀ idx : Usize, idx ∈ result.val ↔
          (self.len.val ≠ 0 ∧
            ∃ s ∈ self.strats.val, strategyReportsIndex s path idx)) ⦄

recall GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (h_alloc : AllocOpsContract) (h_wf : strategiesWellFormed self path) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      strictlyAscending result.val ∧
      allIndicesBounded result.val self.len.val ∧
      (∀ idx : Usize, idx ∈ result.val ↔
        (self.len.val ≠ 0 ∧
          ∃ s ∈ self.strats.val, strategyReportsIndex s path idx)) ⦄

recall GlobSet.matches_into_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (into : Vec Usize)
    (p : Path) (raw : ByteCow)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract)
    (h_alloc : AllocOpsContract)
    (h_wf : ∀ cand : Candidate,
      cowBytes cand.path = cowBytes raw → candidateWellFormed cand →
      strategiesWellFormed self cand) :
    GlobSet.matches_into inst self path into
      ⦃ (result : Vec Usize) =>
        strictlyAscending result.val ∧
        allIndicesBounded result.val self.len.val ∧
        ∃ cand : Candidate,
          cowBytes cand.path = cowBytes raw ∧
          candidateWellFormed cand ∧
          (∀ idx : Usize, idx ∈ result.val ↔
            (self.len.val ≠ 0 ∧
              ∃ s ∈ self.strats.val, strategyReportsIndex s cand idx)) ⦄

recall GlobSet.matches_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract)
    (h_alloc : AllocOpsContract)
    (h_wf : ∀ cand : Candidate,
      cowBytes cand.path = cowBytes raw → candidateWellFormed cand →
      strategiesWellFormed self cand) :
    GlobSet.matches inst self path ⦃ (result : Vec Usize) =>
      strictlyAscending result.val ∧
      allIndicesBounded result.val self.len.val ∧
      ∃ cand : Candidate,
        cowBytes cand.path = cowBytes raw ∧
        candidateWellFormed cand ∧
        (∀ idx : Usize, idx ∈ result.val ↔
          (self.len.val ≠ 0 ∧
            ∃ s ∈ self.strats.val, strategyReportsIndex s cand idx)) ⦄

recall GlobSet.new_spec {I G Iter : Type _}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items)
    (h_peek : PeekExtContract)
    (h_alloc : AllocOpsContract)
    (h_re : RegexAutomataContract)
    (h_ac : AhoCorasickContract)
    (h_log1 : DebugGlobRegexContract)
    (h_log2 : DebugGlobSetBuiltContract) :
    GlobSet.new iterInst asRefInst globs
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        match result with
        | .Ok gs =>
          gs.len.val = items.length ∧
          gs.pats.val = items ∧
          (items = [] → gs.strats.val = [])
        | .Err e =>
          ∃ msg : String, e.kind = .Regex msg ⦄

recall GlobSet.new_aho_corasick_panic {I G Iter : Type _}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items)
    (h_ps : ∃ g ∈ items, isPrefixOrSuffixGlob g)
    (h_peek : PeekExtContract)
    (h_log1 : DebugGlobRegexContract)
    (h_log2 : DebugGlobSetBuiltContract)
    (h_ac_fail : ∀ pats : Vec String,
      pats.val ≠ [] →
      acNew pats ⦃ (r : core.result.Result AcMatcher AcBuildError) =>
        match r with | .Ok _ => False | .Err _ => True ⦄) :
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
    (h_peek : PeekExtContract)
    (h_alloc : AllocOpsContract)
    (h_re : RegexAutomataContract)
    (h_ac : AhoCorasickContract)
    (h_log1 : DebugGlobRegexContract)
    (h_log2 : DebugGlobSetBuiltContract) :
    GlobSetBuilder.build self
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        match result with
        | .Ok gs =>
          gs.len.val = self.pats.length ∧
          gs.pats.val = self.pats.val ∧
          (self.pats.val = [] → gs.strats.val = [])
        | .Err e =>
          ∃ msg : String, e.kind = .Regex msg ⦄

end globset
