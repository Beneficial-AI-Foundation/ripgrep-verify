import Aeneas
import Ripgrep.Extraction.Globset.Globset
import Specs.Defs.Globset
import Proofs.Globset.Glob

open Aeneas Aeneas.Std Result
open globset alloc.vec core.convert core.iter.traits.collect std.path
open core.iter.adapters.peekable core.iter.traits.iterator
open Specs.Defs.Globset

namespace globset
open GlobSet.Insts
open Peekable.Insts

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

Converts `path` via `AsRef<Path>` and `path_to_bytes_lossy` (grounded by the
Unix path byte view `pathBytes`), returning a well-formed `Candidate` whose
`path`, `basename`, and `ext` match `pathBytes p`.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_alloc` (`Cow::deref`), and
`h_bstr`. -/
@[step]
theorem Candidate.new_spec {P : Type _}
    (inst : AsRef P Path) (path : P) (p : Path) (pathBytes : Path → List U8)
    (h_as_ref : asRefReturns inst path p)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      preparedCandidateBytes (pathBytes p) result ⦄ := by
  sorry

/-- **Spec theorem for `globset::escape`**

Wraps every `?`, `*`, `[`, `]`, `{`, `}` in `[...]` and preserves all other
Unicode scalar values (including `!` and `\`) verbatim. Requires only that the
actual escaped output fits `isize::MAX`.
See `escape_roundtrip_exact` in `Specs.Defs.Globset` for the proved general
escape-to-parser-to-matcher consequence (matching `bs` iff `bs = stringBytes cs`
when `backslash_escape = false`, `isSep '\\' = false`, `case_insensitive = false`;
upstream `escape` intentionally does not escape `\`).
Claim: `conditional` on `h_utf8`, `h_cap`, `h_alloc`, `h_core`, and `h_u32`. -/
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

For a compiled `GlobSet` (`globSetCompiledFrom self items specs`) and a
well-formed `Candidate`, returns `true` iff at least one constituent glob in
`specs` matches `path` under the independent upstream strategy-dispatched
relation `globStrategyMatchPure` (capturing `ExtensionStrategy` rejecting
`".."` / `"a/.."` for `"*."` because `expectedExt (expectedBasename "..") = []`).
Claim: `conditional` on `h_core` (`Slice::split_first`), `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.is_match_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        ∃ (i : Nat) (h : i < specs.length), globStrategyMatchPure (specs[i]'h) path = true ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::is_match`**

Converts `path` to a well-formed Unix `Candidate` (using `pathBytes`) and
returns `true` iff at least one constituent glob in `specs` matches that
candidate under `globStrategyMatchPure`.
Note on generic destructors: Aeneas extraction omits implicit Rust `Drop` on
generic `P`, so source correspondence assumes non-panicking / effect-free `Drop`.
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.is_match_spec {P : Type _}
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
            globStrategyMatchPure (specs[i]'h) cand = true) ⦄ := by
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

Returns `true` iff every populated strategy bucket in `self` reports
`matches_all` on `path`, agreeing with the independent pure relation
`globSetMatchesAllPure specs path` (vacuously `true` when `specs = []`).
Upstream implementation note: when a component suffix such as `**/foo/bar` is
split into both `LiteralStrategy` (`foo/bar`) and `SuffixStrategy` (`/foo/bar`),
upstream `matches_all_candidate` requires BOTH strategies to match, returning
`false` on `foo/bar` and `baz/foo/bar` even though the single glob matches both.
Similarly, `ExtensionStrategy` evaluates against `cand.ext` (empty on `..`).
Claim: `conditional` on `h_core` (`Slice::split_first`), `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = globSetMatchesAllPure specs path ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_all`**

Converts `path` to a well-formed Unix `Candidate` (using `pathBytes`) and
returns `globSetMatchesAllPure specs cand` (preserving upstream multi-strategy
component-suffix and extension-strategy semantics; assumes non-panicking /
effect-free `Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_all_spec {P : Type _}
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
        result = globSetMatchesAllPure specs cand ⦄ := by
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

Clears `into`, collects all 0-based matching indices across `self.strats` (using
the exact `bucketsRawReportBound ≤ isizeMaxNat` capacity invariant already
established by `globSetCompiledFrom` at construction time), and sorts +
deduplicates them so the output satisfies `globSetIndicesPost`.
Claim: `conditional` on `h_alloc`, `h_core`, `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        globSetIndicesPost specs path result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_candidate`**

Returns a strictly ascending, deduplicated `Vec<usize>` of all 0-based matching
indices satisfying `globSetIndicesPost specs path result.val` (query capacity
is supplied directly by `globSetCompiledFrom`).
Claim: `conditional` on `h_alloc`, `h_core`, `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      globSetIndicesPost specs path result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches_into`**

Clears `into`, converts `path` to a well-formed Unix `Candidate` (using
`pathBytes`), and populates `into` with strictly ascending, deduplicated
matching indices satisfying `globSetIndicesPost` (assumes non-panicking /
effect-free `Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_into_spec {P : Type _}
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
          globSetIndicesPost specs cand result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::matches`**

Converts `path` to a well-formed Unix `Candidate` (using `pathBytes`) and
returns a strictly ascending, deduplicated `Vec<usize>` of all matching 0-based
indices satisfying `globSetIndicesPost` (assumes non-panicking / effect-free
`Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_spec {P : Type _}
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
        globSetIndicesPost specs cand result.val ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobSet::new`**

Builds a `GlobSet` from any finite ordered `IntoIterator` of `AsRef<Glob>`
items aligned with `specs`:
- When `items = []`, ALWAYS returns `Ok gs` equal to `GlobSet::empty()` (never
  `Err`, with no AC or regex obligations).
- When `items ≠ []` and the reached Aho-Corasick builds succeed
  (`acBuildsSucceedFor (buildGlobSetBuckets specs)` — trivially `True` for
  literal/extension-only sets), satisfies `globSetRegexOutcome eng items specs`:
  returns `Ok gs` establishing `globSetCompiledFrom gs items specs` (including
  the exact query capacity invariant) iff all reached regex builds succeed
  (guaranteed `Ok` for literal-only sets via `globSetRegexOutcome_noRegex_ok`),
  and otherwise returns `Err e` with exact provenance (`e.glob = some re` for
  `RequiredExtension`, `e.glob = none` for `BasenameRegex` / `Regex`).
Note on generic destructors: `h_drop` scopes explicit `core.mem.drop` to the
exhausted `Peekable` iterator; Aeneas omits implicit Rust `Drop` on yielded `G`
items and early-returned empty iterators, so source correspondence assumes
non-panicking / effect-free `Drop`.
Claim: `conditional` on `h_iter`, `h_peek_adm`, `h_drop`, `h_valid`, `h_ac_ok`,
and `h_deps` (`GlobSetBuildContracts eng`). -/
@[step]
theorem GlobSet.new_spec {I G Iter : Type}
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
          globSetRegexOutcome eng items specs result ⦄ := by
  sorry

/-- **Panic path for `globset::GlobSet::new`**

When `items` is non-empty and the first populated Aho-Corasick build derived
from `buildGlobSetBuckets specs` in exact upstream order (`suffixes` before
`prefixes`) returns `Err` (`acBuildsFailFor`, proven disjoint from
`acBuildsSucceedFor` by `acBuilds_disjoint`), `GlobSet::new` panics via `.unwrap()`.
Claim: `conditional` on `h_iter`, `h_nonempty`, `h_peek_adm`, `h_drop`,
`h_ac_fail`, and `h_deps`. -/
theorem GlobSet.new_aho_corasick_panic {I G Iter : Type}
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
permits (`self.pats.length < Usize.max` in Aeneas's element-count model; note
that Rust additionally aborts if `new_cap * size_of::<Glob>() > isize::MAX`),
returning the identity backward continuation.
Claim: `conditional` on `h_cap` (`self.pats.length < Usize.max`). -/
@[step]
theorem GlobSetBuilder.add_spec (self : GlobSetBuilder) (pat : glob.Glob)
    (h_cap : self.pats.length < Usize.max) :
    GlobSetBuilder.add self pat ⦃ (res : GlobSetBuilder)
      (back : GlobSetBuilder → GlobSetBuilder) =>
      res.pats.val = self.pats.val ++ [pat] ∧ back = id ⦄ := by
  sorry

/-- **Overflow path for `globset::GlobSetBuilder::add`**

In Aeneas's bounded `Vec` element-count model, pushing onto a full vector
(`self.pats.length = Usize.max`) fails with `.maximumSizeExceeded` (modeling
Rust's capacity-overflow abort; in Rust with non-ZST `Glob`, byte-size overflow
at `isize::MAX / size_of::<Glob>()` occurs earlier).
Claim: `conditional` on `h_full` (`self.pats.length = Usize.max`). -/
theorem GlobSetBuilder.add_overflow (self : GlobSetBuilder) (pat : glob.Glob)
    (h_full : self.pats.length = Usize.max) :
    GlobSetBuilder.add self pat = fail .maximumSizeExceeded := by
  sorry

/-- **Spec theorem for `globset::GlobSetBuilder::build`**

Compiles all patterns added to `self` in exact insertion order (delegating via
`Slice::iter` and `Shared0T.Insts.CoreConvertAsRef`, covered by
`SharedAsRefContract` inside `GlobSetBuildContracts`):
- When `self.pats.val = []`, ALWAYS returns `Ok` empty `GlobSet` (never `Err`).
- When non-empty and reached AC builds succeed (`acBuildsSucceedFor`), satisfies
  `globSetRegexOutcome eng self.pats.val specs result`.
Claim: `conditional` on `h_len`, `h_wf`, `h_valid`, `h_peek_adm`, `h_drop`,
`h_ac_ok`, and `h_deps`. -/
@[step]
theorem GlobSetBuilder.build_spec (self : GlobSetBuilder)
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
          globSetRegexOutcome eng self.pats.val specs result ⦄ := by
  sorry

/-- **Panic path for `globset::GlobSetBuilder::build`**

When `self.pats` is non-empty and the first populated Aho-Corasick build derived
from `buildGlobSetBuckets specs` (`suffixes` before `prefixes`) fails
(`acBuildsFailFor`, disjoint from `acBuildsSucceedFor` via `acBuilds_disjoint`),
`GlobSetBuilder::build` panics via `.unwrap()`.
Claim: `conditional` on `h_nonempty`, `h_len`, `h_wf`, `h_peek_adm`, `h_drop`,
`h_ac_fail`, and `h_deps` (including `SharedAsRefContract`). -/
theorem GlobSetBuilder.build_aho_corasick_panic (self : GlobSetBuilder)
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
    GlobSetBuilder.build self = fail .panic := by
  sorry

end globset
