import Aeneas
import Ripgrep.Extraction.Globset.Globset
import Specs.Defs.Globset
import Proofs.Globset.Glob

open Aeneas Aeneas.Std Result
open globset alloc.vec core.convert core.iter.traits.collect std.path
open Specs.Defs.Globset

namespace globset
open GlobSet.Insts

/-- **Spec theorem for `globset::Error::glob`**

Returns `some s` with the exact UTF-8 bytes of the stored glob pattern when
present, or `none` otherwise.
Claim: `conditional` on `h_alloc` (`AllocOpsContract` / `ext-globset-alloc`). -/
@[step]
theorem Error.glob_spec (self : globset.Error) (h_alloc : AllocOpsContract) :
    Error.impl.glob self ⦃ (result : Option Str) =>
      match self.glob, result with
      | none, none => True
      | some g, some s => s.val = stringBytes g
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `globset::Error::kind`**

Returns the structured `ErrorKind` of this `Error`.
Claim: `exact`. -/
@[step]
theorem Error.kind_spec (self : globset.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) => result = self.kind ⦄ := by
  sorry

/-- **Spec theorem for `globset::Candidate::from_bytes`**

Constructs a well-formed `Candidate` from arbitrary bytes (including empty,
non-UTF-8, trailing `'/'`, `".."`, and dotfiles like `".rs"`), setting `path`,
`basename`, and `ext` to `expectedBasename` and `expectedExt`.
Claim: `conditional` on `h_as_ref` and `h_bstr` (`BstrEmptyContract` / `ext-globset-bstr`). -/
@[step]
theorem Candidate.from_bytes_spec {P : Type _}
    (inst : AsRef P (Slice U8)) (path : P) (bs : Slice U8)
    (h_as_ref : asRefBytesReturns inst path bs)
    (h_bstr : BstrEmptyContract) :
    Candidate.from_bytes inst path ⦃ (result : Candidate) =>
      cowBytes result.path = bs.val ∧ candidateWellFormed result ⦄ := by
  sorry

/-- **Spec theorem for `globset::Candidate::new`**

Converts `path` via `AsRef<Path>` and `path_to_bytes_lossy`, returning a
well-formed `Candidate` whose `path`, `basename`, and `ext` match the normalized
byte sequence.
Claim: `conditional` on `h_as_ref`, `h_lossy` (`opaque-009-globset-path_to_bytes_lossy`),
and `h_bstr` (`ext-globset-bstr`). -/
@[step]
theorem Candidate.new_spec {P : Type _}
    (inst : AsRef P Path) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      cowBytes result.path = cowBytes raw ∧ candidateWellFormed result ⦄ := by
  sorry

/-- **Spec theorem for `globset::escape`**

Wraps every `?`, `*`, `[`, `]`, `{`, `}` in `[...]` and preserves all other
Unicode scalar values (including `!`) verbatim.
Claim: `conditional` on `h_chars`, `h_u32`, `h_utf8` (valid UTF-8 character
sequence `cs`), and `h_cap` (`3 * s.val.length ≤ Usize.max`). -/
@[step]
theorem escape_spec (s : Str) (cs : List Char)
    (h_utf8 : stringBytes (String.ofList cs) = s.val)
    (h_cap : 3 * s.val.length ≤ Usize.max)
    (h_chars : CoreStrCharsContract)
    (h_u32 : U32FromCharContract) :
    escape s ⦃ (result : String) =>
      result = String.ofList (escapeChars cs) ∧
      (escapeChars cs).length ≥ cs.length ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::empty`**

Returns an empty `GlobSet` with `len = 0`, empty strategies, and empty patterns.
Claim: `exact`. -/
@[step]
theorem GlobSet.empty_spec :
    GlobSet.empty ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `<globset::GlobSet as core::default::Default>::default`**

Returns an empty `GlobSet` with `len = 0`, empty strategies, and empty patterns.
Claim: `exact`. -/
@[step]
theorem GlobSet.default_spec :
    CoreDefaultDefault.default ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::builder`**

Returns a fresh empty `GlobSetBuilder`.
Claim: `exact`. -/
@[step]
theorem GlobSet.builder_spec :
    GlobSet.builder ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::is_empty`**

Returns `true` if and only if `self.len` is zero.
Claim: `exact`. -/
@[step]
theorem GlobSet.is_empty_spec (self : GlobSet) :
    GlobSet.is_empty self ⦃ (result : Bool) =>
      result = true ↔ self.len.val = 0 ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::len`**

Returns the number of globs compiled into this `GlobSet`.
Claim: `exact`. -/
@[step]
theorem GlobSet.len_spec (self : GlobSet) :
    GlobSet.impl.len self ⦃ (result : Usize) => result = self.len ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::is_match_candidate` (empty set)**

An empty `GlobSet` never matches any candidate.
Claim: `exact` (holds unconditionally for every `self` with `self.len = 0`). -/
theorem GlobSet.is_match_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.len = 0#usize) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = false ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::is_match_candidate`**

Returns `false` when `self` is empty, and otherwise returns `true` iff at least
one compiled strategy in `self.strats` matches `path`.
Claim: `conditional` on `h_wf` (`strategiesWellFormed self path`). -/
@[step]
theorem GlobSet.is_match_candidate_spec (self : GlobSet) (path : Candidate)
    (h_wf : strategiesWellFormed self path) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        (self.len.val ≠ 0 ∧ ∃ s ∈ self.strats.val, strategyMatches s path) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::is_match`**

Converts `path` to a well-formed `Candidate` and returns `true` iff `self` is
non-empty and at least one compiled strategy matches that candidate.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_bstr`, and `h_wf`. -/
@[step]
theorem GlobSet.is_match_spec {P : Type _}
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
          (self.len.val ≠ 0 ∧ ∃ s ∈ self.strats.val, strategyMatches s cand)) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_all_candidate` (empty set)**

Vacuous truth: when `self.strats` is empty (as in `GlobSet::empty()`),
`matches_all_candidate` returns `true`.
Claim: `exact` (holds unconditionally whenever `self.strats.val = []`). -/
theorem GlobSet.matches_all_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.strats.val = []) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_all_candidate`**

Returns `true` iff every strategy in `self.strats` reports `matches_all` on
`path` (vacuously `true` when `self.strats` is empty).
Claim: `conditional` on `h_wf` (`strategiesWellFormed self path`). -/
@[step]
theorem GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (h_wf : strategiesWellFormed self path) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        (∀ s ∈ self.strats.val, strategyMatchesAll s path) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_all`**

Converts `path` to a well-formed `Candidate` and returns `true` iff every
strategy in `self.strats` reports `matches_all` on that candidate.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_bstr`, and `h_wf`. -/
@[step]
theorem GlobSet.matches_all_spec {P : Type _}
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
          (∀ s ∈ self.strats.val, strategyMatchesAll s cand)) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_candidate_into` (empty set)**

Always clears `into` and returns an empty vector when `self` is empty.
Claim: `conditional` on `h_alloc` (`AllocOpsContract` / `ext-globset-alloc`). -/
theorem GlobSet.matches_candidate_into_empty_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_empty : self.len = 0#usize) (h_alloc : AllocOpsContract) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) => result.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_candidate_into`**

Clears `into` first, collects all 0-based matching indices across `self.strats`,
and sorts + deduplicates them so the output is strictly ascending, bounded by
`self.len.val`, and contains exactly the strategy-reported indices (empty when
`self` is empty).
Claim: `conditional` on `h_alloc` (`ext-globset-alloc`) and `h_wf`. -/
@[step]
theorem GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_alloc : AllocOpsContract) (h_wf : strategiesWellFormed self path) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        strictlyAscending result.val ∧
        allIndicesBounded result.val self.len.val ∧
        (∀ idx : Usize, idx ∈ result.val ↔
          (self.len.val ≠ 0 ∧
            ∃ s ∈ self.strats.val, strategyReportsIndex s path idx)) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_candidate`**

Returns a strictly ascending, deduplicated `Vec<usize>` of all 0-based matching
indices strictly below `self.len.val` (empty when `self` is empty).
Claim: `conditional` on `h_alloc` and `h_wf`. -/
@[step]
theorem GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (h_alloc : AllocOpsContract) (h_wf : strategiesWellFormed self path) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      strictlyAscending result.val ∧
      allIndicesBounded result.val self.len.val ∧
      (∀ idx : Usize, idx ∈ result.val ↔
        (self.len.val ≠ 0 ∧
          ∃ s ∈ self.strats.val, strategyReportsIndex s path idx)) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_into`**

Clears `into`, converts `path` to a well-formed `Candidate`, and populates
`into` with strictly ascending, deduplicated matching indices `< self.len.val`.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_bstr`, `h_alloc`, and `h_wf`. -/
@[step]
theorem GlobSet.matches_into_spec {P : Type _}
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
              ∃ s ∈ self.strats.val, strategyReportsIndex s cand idx)) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches`**

Converts `path` to a well-formed `Candidate` and returns a strictly ascending,
deduplicated `Vec<usize>` of all matching 0-based indices `< self.len.val`.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_bstr`, `h_alloc`, and `h_wf`. -/
@[step]
theorem GlobSet.matches_spec {P : Type _}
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
            ∃ s ∈ self.strats.val, strategyReportsIndex s cand idx)) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::new`**

Builds a `GlobSet` from any iterator of `AsRef<Glob>` items: an empty iterator
returns `GlobSet::empty()`; a non-empty iterator returns `Ok gs` with
`gs.len.val = items.length` and `gs.pats.val = items`, or `Err e` with
`ErrorKind::Regex _` when regex compilation hits the NFA size limit.
Claim: `conditional` on `h_iter`, `h_peek`, `h_alloc`, `h_re`, `h_ac`,
`h_log1`, `h_log2` (assumes Aho-Corasick build succeeds without panicking). -/
@[step]
theorem GlobSet.new_spec {I G Iter : Type _}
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
          ∃ msg : String, e.kind = .Regex msg ⦄ := by
  sorry

/-- **Panic path for `globset::GlobSet::new`**

When `items` contains at least one prefix or suffix glob so `PrefixStrategy` or
`SuffixStrategy` calls `AhoCorasick::new(...).unwrap()`, and Aho-Corasick fails
to build, `GlobSet::new` panics.
Claim: `conditional` on `h_iter`, `h_ps`, `h_peek`, `h_log1`, `h_log2`, `h_ac_fail`. -/
theorem GlobSet.new_aho_corasick_panic {I G Iter : Type _}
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
    GlobSet.new iterInst asRefInst globs = fail .panic := by
  sorry

/-- **Spec theorem for `globset::GlobSetBuilder::new`**

Creates an empty `GlobSetBuilder`.
Claim: `exact`. -/
@[step]
theorem GlobSetBuilder.new_spec :
    GlobSetBuilder.new ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSetBuilder::add`**

Appends `pat` to the builder's pattern list when capacity permits, returning the
identity backward continuation.
Claim: `conditional` on `h_cap` (`self.pats.length < Usize.max`). -/
@[step]
theorem GlobSetBuilder.add_spec (self : GlobSetBuilder) (pat : glob.Glob)
    (h_cap : self.pats.length < Usize.max) :
    GlobSetBuilder.add self pat ⦃ (res : GlobSetBuilder)
      (back : GlobSetBuilder → GlobSetBuilder) =>
      res.pats.val = self.pats.val ++ [pat] ∧ back = id ⦄ := by
  sorry

/-- **Overflow path for `globset::GlobSetBuilder::add`**

When the builder already holds `Usize.max` patterns, `Vec::push` fails with
`maximumSizeExceeded`.
Claim: `conditional` on `h_full` (`self.pats.length = Usize.max`). -/
theorem GlobSetBuilder.add_overflow (self : GlobSetBuilder) (pat : glob.Glob)
    (h_full : self.pats.length = Usize.max) :
    GlobSetBuilder.add self pat = fail .maximumSizeExceeded := by
  sorry

/-- **Spec theorem for `globset::GlobSetBuilder::build`**

Compiles all patterns added to `self` into a `GlobSet` with `gs.len.val =
self.pats.length` and `gs.pats.val = self.pats.val`, or returns
`ErrorKind::Regex _` on NFA size-limit overflow.
Claim: `conditional` on `h_peek`, `h_alloc`, `h_re`, `h_ac`, `h_log1`, `h_log2`. -/
@[step]
theorem GlobSetBuilder.build_spec (self : GlobSetBuilder)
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
          ∃ msg : String, e.kind = .Regex msg ⦄ := by
  sorry

end globset
