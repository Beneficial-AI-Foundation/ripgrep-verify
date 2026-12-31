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
present (and representable), or `none` otherwise.
Claim: `conditional` on `h_fit` and `h_alloc` (`AllocOpsContract` / `ext-globset-alloc`). -/
@[step]
theorem Error.glob_spec (self : globset.Error)
    (h_fit : ∀ g : String, self.glob = some g → StringFitsUsize g)
    (h_alloc : AllocOpsContract) :
    Error.impl.glob self ⦃ (result : Option Str) =>
      match self.glob, result with
      | none, none => True
      | some g, some s => s.val = stringBytes g
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `globset::Error::kind`**

Returns the structured `ErrorKind` of this `Error` (matching every variant).
Claim: `exact`. -/
@[step]
theorem Error.kind_spec (self : globset.Error) :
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
      | .NestedAlternates => result = .NestedAlternates ⦄ := by
  sorry

/-- **Spec theorem for `globset::Candidate::from_bytes`**

Constructs a well-formed `Candidate` from arbitrary bytes (including empty,
non-UTF-8, trailing `'/'`, `".."`, and dotfiles like `".rs"`), setting `path`,
`basename`, and `ext` to `expectedBasename` and `expectedExt`.
Claim: `conditional` on `h_as_ref`, `h_alloc` (`Cow::deref`), and `h_bstr`. -/
@[step]
theorem Candidate.from_bytes_spec {P : Type _}
    (inst : AsRef P (Slice U8)) (path : P) (bs : Slice U8)
    (h_as_ref : asRefReturns inst path bs)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.from_bytes inst path ⦃ (result : Candidate) =>
      preparedCandidate (.Borrowed bs) result ⦄ := by
  sorry

/-- **Spec theorem for `globset::Candidate::new`**

Converts `path` via `AsRef<Path>` and `path_to_bytes_lossy`, returning a
well-formed `Candidate` whose `path`, `basename`, and `ext` match `raw`.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_alloc` (`Cow::deref`), and
`h_bstr`. -/
@[step]
theorem Candidate.new_spec {P : Type _}
    (inst : AsRef P Path) (path : P) (p : Path) (raw : ByteCow)
    (h_as_ref : asRefReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      preparedCandidate raw result ⦄ := by
  sorry

/-- **Spec theorem for `globset::escape`**

Wraps every `?`, `*`, `[`, `]`, `{`, `}` in `[...]` and preserves all other
Unicode scalar values (including `!`) verbatim. Requires only that the actual
escaped output fits `isize::MAX`.
Claim: `conditional` on `h_utf8` (valid UTF-8 character sequence `cs`),
`h_cap` (`StringFitsIsize (String.ofList (escapeChars cs))`), `h_alloc`
(`String::{with_capacity, push}`), `h_core` (`Str::{len, chars}` + `IteratorChars`),
and `h_u32`. -/
@[step]
theorem escape_spec (s : Str) (cs : List Char)
    (h_utf8 : ValidUtf8 s cs)
    (h_cap : StringFitsIsize (String.ofList (escapeChars cs)))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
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

An empty `GlobSet` (`self.len = 0`) exits immediately before strategy traversal
and returns `false`.
Claim: `conditional` on `h_empty` (`self.len = 0#usize`). -/
theorem GlobSet.is_match_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.len = 0#usize) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = false ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::is_match_candidate`**

For a compiled `GlobSet` (`globSetCompiledFrom matchPred self items`) and a
well-formed `Candidate`, returns `true` iff at least one constituent glob in
`items` matches `path` under upstream strategy dispatch `matchPred`.
Note: upstream `ExtensionStrategy` matches against `cand.ext`, which is empty on
`".."` / `"a/.."` even for `"*."`.
Claim: `conditional` on `h_core` (`Slice::split_first`), `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.is_match_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom matchPred self items) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        ∃ (i : Nat) (h : i < items.length), matchPred (items[i]'h) path = true ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::is_match`**

Converts `path` to a well-formed `Candidate` and returns `true` iff at least one
constituent glob in `items` matches that candidate under `matchPred`.
Note on generic destructors: Aeneas extraction omits implicit Rust `Drop` on
generic `P`, so source correspondence assumes non-panicking / effect-free `Drop`.
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.is_match_spec {P : Type _}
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
          ∃ (i : Nat) (h : i < items.length), matchPred (items[i]'h) cand = true) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_all_candidate` (empty strategies)**

Vacuous truth: when `self.strats` is empty (as in `GlobSet::empty()`),
`matches_all_candidate` calls `Slice::split_first` on `[]` and returns `true`.
Claim: `conditional` on `h_empty` (`self.strats.val = []`) and `h_core`
(`Slice::split_first`). -/
theorem GlobSet.matches_all_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.strats.val = [])
    (h_core : CoreOpsContract) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_all_candidate`**

Returns `true` iff every compiled strategy in `self.strats` reports `matches_all`
on `path` (vacuously `true` when `self.strats` is empty).
Upstream implementation note: when a component suffix such as `**/foo/bar` is
split into both `LiteralStrategy` (`foo/bar`) and `SuffixStrategy` (`/foo/bar`),
upstream `matches_all_candidate` requires BOTH strategies to match, returning
`false` on `foo/bar` and `baz/foo/bar` even though the single glob matches both.
Similarly, `ExtensionStrategy` evaluates against `cand.ext` (empty on `..`).
Claim: `conditional` on `h_core` (`Slice::split_first`) and `h_wf`
(`strategiesBoolWellFormed self path`). -/
@[step]
theorem GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (h_core : CoreOpsContract)
    (h_wf : strategiesBoolWellFormed self path) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        (∀ s ∈ self.strats.val, strategyMatchesAll s path) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_all`**

Converts `path` to a well-formed `Candidate` and returns `true` iff every
compiled strategy in `self.strats` reports `matches_all` on that candidate
(preserving upstream multi-strategy component-suffix and extension-strategy
semantics; assumes non-panicking / effect-free `Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_wf`. -/
@[step]
theorem GlobSet.matches_all_spec {P : Type _}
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
          (∀ s ∈ self.strats.val, strategyMatchesAll s cand)) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_candidate_into` (empty set)**

Always clears `into` and returns an empty vector when `self.len = 0`.
Claim: `conditional` on `h_empty` (`self.len = 0#usize`) and `h_alloc`
(`Vec::clear`). -/
theorem GlobSet.matches_candidate_into_empty_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_empty : self.len = 0#usize) (h_alloc : AllocOpsContract) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) => result.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_candidate_into`**

Clears `into`, collects all 0-based matching indices across `self.strats`, and
sorts + deduplicates them so the output satisfies `globSetIndicesPost` (strictly
ascending, bounded `< items.length`, containing index `i` iff `items[i]` matches
`path` under upstream strategy dispatch `matchPred`).
Claim: `conditional` on `h_alloc`, `h_core`, `h_cand`, `h_gs`, and `h_room`
(accumulated raw reports fit `isizeMaxNat`). -/
@[step]
theorem GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom matchPred self items)
    (h_room : vecLen self.strats * self.len.val ≤ isizeMaxNat) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        globSetIndicesPost matchPred items path result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_candidate`**

Returns a strictly ascending, deduplicated `Vec<usize>` of all 0-based matching
indices satisfying `globSetIndicesPost matchPred items path result.val`.
Claim: `conditional` on `h_alloc`, `h_core`, `h_cand`, `h_gs`, and `h_room`. -/
@[step]
theorem GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (matchPred : glob.Glob → Candidate → Bool)
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom matchPred self items)
    (h_room : vecLen self.strats * self.len.val ≤ isizeMaxNat) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      globSetIndicesPost matchPred items path result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_into`**

Clears `into`, converts `path` to a well-formed `Candidate`, and populates `into`
with strictly ascending, deduplicated matching indices satisfying
`globSetIndicesPost` (assumes non-panicking / effect-free `Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, `h_gs`, and `h_room`. -/
@[step]
theorem GlobSet.matches_into_spec {P : Type _}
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
          globSetIndicesPost matchPred items cand result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches`**

Converts `path` to a well-formed `Candidate` and returns a strictly ascending,
deduplicated `Vec<usize>` of all matching 0-based indices satisfying
`globSetIndicesPost` (assumes non-panicking / effect-free `Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, `h_gs`, and `h_room`. -/
@[step]
theorem GlobSet.matches_spec {P : Type _}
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
        globSetIndicesPost matchPred items cand result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::new`**

Builds a `GlobSet` from any finite ordered `IntoIterator` of `AsRef<Glob>` items:
- When `items = []`, ALWAYS returns `Ok gs` equal to `GlobSet::empty()` (never `Err`).
- When `items ≠ []` and Aho-Corasick builds succeed (`h_ac_ok`), either returns
  `Ok gs` establishing the full query invariant `globSetCompiledFrom matchPred gs items`,
  or returns `Err e` with `ErrorKind::Regex _` and exact error provenance
  (`e.glob.isSome` for single-pattern `RequiredExtensionStrategy`, `e.glob = none`
  for multi-pattern `RegexSetStrategy`).
Note on generic destructors: Aeneas preserves explicit `core.mem.drop` of the
iterator on the non-empty path but omits implicit `Drop` on yielded `G` items
and the early-returned empty iterator; source correspondence assumes
non-panicking / effect-free `Drop`.
Claim: `conditional` on `h_iter`, `h_fit`, `h_peek`, `h_alloc`, `h_core`,
`h_std`, `h_re`, `h_ac`, `h_ac_ok`, `h_log1`, `h_log2`. -/
@[step]
theorem GlobSet.new_spec {I G Iter : Type}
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
          | .Err e => ∃ msg : String, e.kind = .Regex msg ⦄ := by
  sorry

/-- **Panic path for `globset::GlobSet::new`**

When `items` is non-empty and the first populated Aho-Corasick build in
execution order (`suffixes` before `prefixes`) returns `Err`, `GlobSet::new`
panics via `.unwrap()`.
Claim: `conditional` on `h_iter`, `h_fit`, `h_peek`, `h_alloc`, `h_core`,
`h_std`, `h_log1`, `h_log2`, and `h_ac_fail` (`acBuildFailsInOrder`). -/
theorem GlobSet.new_aho_corasick_panic {I G Iter : Type}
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

Appends `pat` in insertion order to the builder's pattern list when capacity
permits (`self.pats.length < Usize.max`), returning the identity backward
continuation.
Claim: `conditional` on `h_cap` (`self.pats.length < Usize.max`). -/
@[step]
theorem GlobSetBuilder.add_spec (self : GlobSetBuilder) (pat : glob.Glob)
    (h_cap : self.pats.length < Usize.max) :
    GlobSetBuilder.add self pat ⦃ (res : GlobSetBuilder)
      (back : GlobSetBuilder → GlobSetBuilder) =>
      res.pats.val = self.pats.val ++ [pat] ∧ back = id ⦄ := by
  sorry

/-- **Overflow path for `globset::GlobSetBuilder::add`**

In Aeneas's bounded `Vec` model, pushing onto a full vector
(`self.pats.length = Usize.max`) fails with `.maximumSizeExceeded` (corresponding
to Rust's capacity-overflow abort / panic).
Claim: `conditional` on `h_full` (`self.pats.length = Usize.max`). -/
theorem GlobSetBuilder.add_overflow (self : GlobSetBuilder) (pat : glob.Glob)
    (h_full : self.pats.length = Usize.max) :
    GlobSetBuilder.add self pat = fail .maximumSizeExceeded := by
  sorry

/-- **Spec theorem for `globset::GlobSetBuilder::build`**

Compiles all patterns added to `self` in exact insertion order:
- When `self.pats.val = []`, ALWAYS returns `Ok` empty `GlobSet` (never `Err`).
- When non-empty and AC builds succeed, either returns `Ok gs` establishing
  `globSetCompiledFrom matchPred gs self.pats.val` or `Err e` with
  `ErrorKind::Regex _`.
Claim: `conditional` on `h_len`, `h_fit`, `h_peek`, `h_alloc`, `h_core`,
`h_std`, `h_re`, `h_ac`, `h_ac_ok`, `h_log1`, `h_log2`. -/
@[step]
theorem GlobSetBuilder.build_spec (self : GlobSetBuilder)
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
          | .Err e => ∃ msg : String, e.kind = .Regex msg ⦄ := by
  sorry

/-- **Panic path for `globset::GlobSetBuilder::build`**

When `self.pats` is non-empty and the first populated Aho-Corasick build in
execution order (`suffixes` before `prefixes`) fails, `GlobSetBuilder::build`
panics via `.unwrap()`.
Claim: `conditional` on `h_nonempty`, `h_len`, `h_fit`, `h_peek`, `h_alloc`,
`h_core`, `h_std`, `h_log1`, `h_log2`, and `h_ac_fail`. -/
theorem GlobSetBuilder.build_aho_corasick_panic (self : GlobSetBuilder)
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
    GlobSetBuilder.build self = fail .panic := by
  sorry

end globset
