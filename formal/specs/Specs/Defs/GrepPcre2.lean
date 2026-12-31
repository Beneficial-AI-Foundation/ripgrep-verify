import Aeneas
import Ripgrep.Extraction.GrepPcre2.GrepPcre2

/-!
# Domain Models and Boundary Contracts for `grep_pcre2` (`Specs.Defs.GrepPcre2`)

Pure mathematical models for `RegexMatcherBuilder` pattern rewriting,
smart-case detection, `RegexMatcher` / `RegexCaptures` matching behavior, and
external/opaque boundary contracts for `grep_pcre2` together with concrete
joint returning witnesses.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open grep_pcre2

namespace Specs.GrepPcre2

/-! ## Pure PCRE2 configuration and pattern-rewriting models -/

/-- Pure configuration view of a `pcre2::bytes::RegexBuilder`. -/
structure Pcre2BuilderConfig where
  caseless : Bool := false
  dotall : Bool := false
  extended : Bool := false
  multi_line : Bool := false
  crlf : Bool := false
  ucp : Bool := false
  utf : Bool := false
  jit : Bool := false
  jit_if_available : Bool := false
  max_jit_stack_size : Option Usize := none
  deriving DecidableEq

/-- Pure model of `grep_pcre2::matcher::has_uppercase_literal`:
scans characters left-to-right, skipping any character immediately following
`'\\'`, and returns `true` iff any unescaped character satisfies `isUpper`. -/
def hasUppercaseLiteralChars (isUpper : Char → Bool) : List Char → Bool
  | [] => false
  | '\\' :: [] => false
  | '\\' :: _ :: rest => hasUppercaseLiteralChars isUpper rest
  | c :: rest => if isUpper c then true else hasUppercaseLiteralChars isUpper rest

/-- Pure pattern-rewriting specification of `RegexMatcherBuilder::build_many`:
wraps each pattern in `(?:...)` (escaping when `fixedStrings` is `true`),
joins with `"|"` (or uses `"[^\\S\\s]"` when `patterns` is empty), and applies
`wholeLine` (`(?m:^)(?:...)(?m:$)`) with precedence over `word`
(`(?<!\w)(?:...)(?!\w)`). -/
def buildManyPatternSpec (escapeFn : String → String)
    (fixedStrings wholeLine word : Bool) (patterns : List String) : String :=
  let wrapped := patterns.map fun p =>
    let body := if fixedStrings then escapeFn p else p
    "(?:" ++ body ++ ")"
  let basePat :=
    if patterns.isEmpty then
      "[^\\S\\s]"
    else
      String.intercalate "|" wrapped
  if wholeLine then
    "(?m:^)(?:" ++ basePat ++ ")(?m:$)"
  else if word then
    "(?<!\\w)(?:" ++ basePat ++ ")(?!\\w)"
  else
    basePat

/-- Pure effective builder config after applying smart-case in `build_many`:
enables `caseless := true` iff `caseSmart` is `true` and the joined base
pattern contains no unescaped uppercase literal. -/
def buildManyConfigSpec (baseCfg : Pcre2BuilderConfig) (escapeFn : String → String)
    (isUpper : Char → Bool) (fixedStrings caseSmart : Bool)
    (patterns : List String) : Pcre2BuilderConfig :=
  let basePat := buildManyPatternSpec escapeFn fixedStrings false false patterns
  if caseSmart && !hasUppercaseLiteralChars isUpper basePat.toList then
    { baseCfg with caseless := true }
  else
    baseCfg

/-- Pure capture-name map built from `regex.capture_names()` by inserting
`(name, i)` for each `some name` at index `i` (last occurrence wins). -/
def buildCaptureNamesSpec (names : List (Option String)) : String → Option Usize :=
  let rec go (idx : Nat) :
      List (Option String) → (String → Option Usize) → (String → Option Usize)
    | [], acc => acc
    | none :: rest, acc => go (idx + 1) rest acc
    | some n :: rest, acc =>
      let acc' := fun k =>
        if k = n then
          if h : idx < 2 ^ UScalarTy.Usize.numBits then
            some (UScalar.ofNatCore idx h)
          else
            none
        else
          acc k
      go (idx + 1) rest acc'
  go 0 names (fun _ => none)

/-- Pure specification of `RegexMatcher::try_find_iter` over a finite list of
PCRE2 match results `(Result (start, end) errMsg)`: stops early with
`Ok (Ok ())` when exhausted or callback returns `Ok false`, returns
`Ok (Err e)` on callback error, and wraps PCRE2 errors as
`Err (Error { kind := .Regex msg })`. -/
def pcre2TryFindIterSpec {M F E : Type} (mkMatch : Usize → Usize → M)
    (cbFn : F → M → core.result.Result Bool E × F) :
    List (core.result.Result (Usize × Usize) String) → F →
      core.result.Result (core.result.Result Unit E) error.Error
  | [], _ => .Ok (.Ok ())
  | .Err msg :: _, _ => .Err { kind := .Regex msg }
  | .Ok (s, e) :: rest, f =>
    let (r, f') := cbFn f (mkMatch s e)
    match r with
    | .Ok true => pcre2TryFindIterSpec mkMatch cbFn rest f'
    | .Ok false => .Ok (.Ok ())
    | .Err err => .Ok (.Err err)

/-! ## Opaque and External Boundary Contracts -/

/-- Model-parameterized contract for `trace_final_regex`. -/
def TraceFinalRegexModel (f : Str → Result Unit) : Prop :=
  ∀ (s : Str), f s ⦃ (u : Unit) => u = () ⦄

/-- Concrete returning witness for `TraceFinalRegexModel`. -/
theorem traceFinalRegexModel_witness : ∃ f, TraceFinalRegexModel f :=
  ⟨fun _ => ok (), fun _ => by simp⟩

/-- Opaque contract for `grep_pcre2::matcher::trace_final_regex`
(`opaque-035-grep_pcre2-matcher-trace_final_regex`): logs the final regex
pattern and returns `()` without panicking. -/
def TraceFinalRegexContract : Prop :=
  TraceFinalRegexModel matcher.trace_final_regex

/-- Model-parameterized contract for `Char::from<u8>`. -/
def CharFromU8Model (f : U8 → Result Char) : Prop :=
  ∀ (b : U8), f b ⦃ (c : Char) => c = Char.ofNat b.val ⦄

/-- Concrete returning witness for `CharFromU8Model`. -/
theorem charFromU8Model_witness : ∃ f, CharFromU8Model f :=
  ⟨fun b => ok (Char.ofNat b.val), fun _ => by simp⟩

open grep_pcre2.Char.Insts in
/-- External contract for `Char::from<u8>` (`ext-grep_pcre2-Char`):
converts byte `b` to its Unicode scalar value `Char.ofNat b.val`. -/
def GrepPcre2CharFromU8Contract : Prop :=
  CharFromU8Model CoreConvertFromU8.from

/-- Model-parameterized contract for `<str as AsRef<str>>::as_ref`. -/
def StrAsRefModel (f : Str → Result Str) : Prop :=
  ∀ (s : Str), f s ⦃ (r : Str) => r = s ⦄

/-- Concrete returning witness for `StrAsRefModel`. -/
theorem strAsRefModel_witness : ∃ f, StrAsRefModel f :=
  ⟨fun s => ok s, fun _ => by simp⟩

open grep_pcre2.Str.Insts in
/-- External contract for `<str as AsRef<str>>::as_ref` (`ext-grep_pcre2-Str`):
returns its input string slice unchanged. -/
def GrepPcre2StrAsRefContract : Prop :=
  StrAsRefModel CoreConvertAsRefStr.as_ref

/-- Model-parameterized contract for `<&T as AsRef<U>>::as_ref`. -/
def SharedAsRefModel
    (f : ∀ {T U : Type}, core.convert.AsRef T U → T → Result U) : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ r => P r ⦄ →
    f inst x ⦃ r => P r ⦄

/-- Concrete returning witness for `SharedAsRefModel`. -/
theorem sharedAsRefModel_witness : ∃ f, SharedAsRefModel f :=
  ⟨fun inst x => inst.as_ref x, fun _ _ _ h => h⟩

open grep_pcre2.Shared0T.Insts in
/-- External contract for `<&T as AsRef<U>>::as_ref` (`ext-grep_pcre2-Shared0T`):
delegates directly to the underlying `AsRef` instance. -/
def GrepPcre2SharedAsRefContract : Prop :=
  SharedAsRefModel (fun inst => CoreConvertAsRef.as_ref inst)

/-- Model-parameterized contract for `core` helpers used by `grep_pcre2`
(`Char::is_uppercase`, `hint::must_use`, `Option::copied`). -/
def GrepPcre2CoreModel (isUpperFn : Char → Bool)
    (fUpper : Char → Result Bool)
    (fMustUse : ∀ {T : Type}, T → Result T)
    (fCopied : ∀ {T : Type}, core.marker.Copy T → Option T → Result (Option T)) : Prop :=
  (∀ c, fUpper c ⦃ (b : Bool) => b = isUpperFn c ⦄) ∧
  (∀ {T : Type} (x : T), fMustUse x ⦃ (r : T) => r = x ⦄) ∧
  (∀ {T : Type} (inst : core.marker.Copy T) (o : Option T), fCopied inst o ⦃ r => r = o ⦄)

/-- Concrete returning witness for `GrepPcre2CoreModel`. -/
theorem grepPcre2CoreModel_witness :
    ∃ isUpperFn fUpper fMustUse fCopied,
      GrepPcre2CoreModel isUpperFn fUpper fMustUse fCopied := by
  refine ⟨Char.isUpper, fun c => ok (Char.isUpper c), fun x => ok x, fun _ o => ok o, ?_, ?_, ?_⟩
  · intro c; simp
  · intro _ x; simp
  · intro _ _ o; simp

open grep_pcre2.core.char.methods grep_pcre2.core.hint grep_pcre2.core.option in
/-- External contract for `core` helpers in `grep_pcre2` (`ext-grep_pcre2-core`):
`Char::is_uppercase` matches `Char.isUpper`, `hint::must_use` is identity, and
`Option<&T>::copied` preserves `Option` values. -/
def GrepPcre2CoreContract : Prop :=
  GrepPcre2CoreModel Char.isUpper Char.is_uppercase must_use OptionShared0T.copied

/-- Model-parameterized contract for `[String]::join(&str)` with a `Str → String` view. -/
def SliceJoinStringModel (strView : Str → String)
    (f : Slice String → Str → Result String) : Prop :=
  ∀ (xs : Slice String) (sep : Str),
    f xs sep ⦃ (res : String) => res = String.intercalate (strView sep) xs.val ⦄

/-- Concrete returning witness for `SliceJoinStringModel`. -/
theorem sliceJoinStringModel_witness :
    ∃ strView f, SliceJoinStringModel strView f :=
  ⟨fun _ => "|", fun xs _ => ok (String.intercalate "|" xs.val), fun _ _ => by simp⟩

open grep_pcre2.Slice.Insts grep_pcre2.alloc.string.String.Insts in
/-- External contract for `<[String] as Join<&str>>::join` (`ext-grep_pcre2-Slice`):
joins a string slice with `sep` under a UTF-8 `Str → String` view. -/
def GrepPcre2SliceJoinContract : Prop :=
  ∃ strView : Str → String,
    strView (toStr "|") = "|" ∧
    SliceJoinStringModel strView (AllocSliceJoinShared0StrString.join CoreBorrowBorrowStr)

/-- Clean model-parameterized contract for `alloc` string/slice operations using
an abstract string type `S` so concrete witnesses require zero axioms. -/
def GrepPcre2AllocOpsModel {S : Type} (strView : Str → S) (joinSep : S → List S → S)
    (fDeref : S → Result Str)
    (fClone : S → Result S)
    (fJoin : Slice S → Str → Result S)
    (fToStrStr : Str → Result S)
    (fToStrS : S → Result S)
    (fFormat : core.fmt.Arguments → Result S) : Prop :=
  (∀ s, fDeref s ⦃ (r : Str) => strView r = s ⦄) ∧
  (∀ s, fClone s ⦃ (r : S) => r = s ⦄) ∧
  (∀ xs sep, fJoin xs sep ⦃ (r : S) => r = joinSep (strView sep) xs.val ⦄) ∧
  (∀ s, fToStrStr s ⦃ (r : S) => r = strView s ⦄) ∧
  (∀ s, fToStrS s ⦃ (r : S) => r = s ⦄) ∧
  (∀ args, fFormat args ⦃ (_ : S) => True ⦄)

/-- Concrete returning witness for `GrepPcre2AllocOpsModel` (at `S := Str`). -/
theorem grepPcre2AllocOpsModel_witness :
    ∃ (fDeref : Str → Result Str) (fClone : Str → Result Str)
      (fJoin : Slice Str → Str → Result Str)
      (fToStrStr : Str → Result Str) (fToStrS : Str → Result Str)
      (fFormat : core.fmt.Arguments → Result Str),
      GrepPcre2AllocOpsModel id (fun _ _ => toStr "")
        fDeref fClone fJoin fToStrStr fToStrS fFormat := by
  refine ⟨fun s => ok s, fun s => ok s, fun _ _ => ok (toStr ""),
    fun s => ok s, fun s => ok s, fun _ => ok (toStr ""),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; simp
  · intro s; simp
  · intro _ _; simp
  · intro s; simp
  · intro s; simp
  · intro _; simp

open grep_pcre2.alloc.string.String.Insts grep_pcre2.alloc.string grep_pcre2.alloc.slice in
open grep_pcre2.Slice.Insts grep_pcre2.Str.Insts grep_pcre2.alloc.fmt in
/-- External contract for `alloc` string and slice helpers in `grep_pcre2`
(`ext-grep_pcre2-alloc`): models `String::deref`, `String::clone`,
`Slice::join`, `ToString::to_string`, and `alloc::fmt::format`. -/
def GrepPcre2AllocContract : Prop :=
  ∃ strView : Str → String,
    strView (toStr "|") = "|" ∧
    strView (toStr "[^\\S\\s]") = "[^\\S\\s]" ∧
    GrepPcre2AllocOpsModel strView String.intercalate
      CoreOpsDerefDerefStr.deref
      CoreCloneClone.clone
      (Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr))
      (ToString.Blanket.to_string Str.Insts.CoreFmtDisplay)
      (ToString.Blanket.to_string String.Insts.CoreFmtDisplay)
      format

/-- Model-parameterized contract for `HashMap<String, usize>` operations used
by `RegexMatcher::names`. -/
def HashMapModel {HM : Type} (strView : Str → String)
    (mapView : HM → String → Option Usize)
    (fNew : Result HM)
    (fInsert : HM → String → Usize → Result (Option Usize × HM))
    (fGet : HM → Str → Result (Option Usize))
    (fClone : HM → Result HM) : Prop :=
  (fNew ⦃ (hm : HM) => ∀ k, mapView hm k = none ⦄) ∧
  (∀ hm k v, fInsert hm k v ⦃ (res : Option Usize × HM) =>
    res.1 = mapView hm k ∧
    ∀ k', mapView res.2 k' = if k' = k then some v else mapView hm k' ⦄) ∧
  (∀ hm q, fGet hm q ⦃ (res : Option Usize) => res = mapView hm (strView q) ⦄) ∧
  (∀ hm, fClone hm ⦃ (hm' : HM) => ∀ k, mapView hm' k = mapView hm k ⦄)

/-- Concrete returning witness for `HashMapModel` (using `HM := String → Option Usize`). -/
theorem hashMapModel_witness :
    ∃ (strView : Str → String) (mapView : (String → Option Usize) → String → Option Usize),
      ∃ fNew fInsert fGet fClone,
        HashMapModel strView mapView fNew fInsert fGet fClone := by
  refine ⟨fun _ => "", id, ok (fun _ => none),
    fun hm k v => ok (hm k, fun k' => if k' = k then some v else hm k'),
    fun hm _ => ok (hm ""),
    fun hm => ok hm, ?_, ?_, ?_, ?_⟩
  · simp
  · intro hm k v; simp
  · intro hm q; simp
  · intro hm; simp

open grep_pcre2.std.collections.hash.map.HashMap.Insts in
open grep_pcre2.alloc.string grep_pcre2.std.hash.random in
/-- Extracted `HashMap::clone` helper used by `GrepPcre2HashMapContract`. -/
noncomputable def grepPcre2HashMapClone :=
  CoreCloneClone.clone
    String.Insts.CoreCloneClone core.clone.CloneUsize
    RandomState.Insts.CoreCloneClone core.clone.CloneGlobal

open grep_pcre2.std.collections.hash.map grep_pcre2.std.hash.random in
open grep_pcre2.alloc.string.String.Insts grep_pcre2.Str.Insts in
/-- External contract for `std::collections::HashMap<String, usize>` in
`grep_pcre2` (`ext-grep_pcre2-std`): models empty creation, insertion
(overwriting existing key), lookup via `&str`, and cloning. -/
def GrepPcre2HashMapContract : Prop :=
  ∃ (strView : Str → String)
    (mapView : HashMap String Usize RandomState alloc.alloc.Global → String → Option Usize),
    HashMapModel strView mapView
      (HashMapKVRandomStateGlobal.new String Usize)
      (HashMap.insert CoreCmpEq CoreHashHash
        RandomState.Insts.CoreHashBuildHasherDefaultHasher)
      (HashMap.get CoreCmpEq CoreHashHash
        RandomState.Insts.CoreHashBuildHasherDefaultHasher
        CoreBorrowBorrowStr CoreHashHash CoreCmpEq)
      grepPcre2HashMapClone

/-- Model-parameterized contract for `grep_matcher::Match::new` as imported into
`grep_pcre2`. -/
def GrepPcre2MatchModel {M : Type} (matchRange : M → Usize × Usize)
    (fNew : Usize → Usize → Result M) : Prop :=
  ∀ (s e : Usize), s.val ≤ e.val →
    fNew s e ⦃ (m : M) => matchRange m = (s, e) ⦄

/-- Concrete returning witness for `GrepPcre2MatchModel` (inhabited domain + returns). -/
theorem grepPcre2MatchModel_witness :
    ∃ (matchRange : (Usize × Usize) → Usize × Usize), ∃ fNew,
      GrepPcre2MatchModel matchRange fNew ∧
      ∃ (s e : Usize), s.val ≤ e.val := by
  refine ⟨id, fun s e => if s.val ≤ e.val then ok (s, e) else fail .panic, ?_,
    ⟨0#usize, 0#usize, Nat.le_refl 0⟩⟩
  intro s e h
  simp [h]

open grep_pcre2.grep_matcher in
/-- External contract for `grep_matcher::Match::new` in `grep_pcre2`
(`ext-grep_pcre2-grep_matcher`): constructs a `Match` with range `(s, e)` when
`s ≤ e`. -/
def GrepPcre2MatcherMatchContract : Prop :=
  ∃ matchRange : Match → Usize × Usize,
    GrepPcre2MatchModel matchRange Match.new

/-- Model-parameterized contract for the external `pcre2` crate API used by
`grep_pcre2`: `RegexBuilder` configuration setters and `build`, `Regex`
matching/captures/metadata, `CaptureLocations`, `Matches` iterator, `Match`
accessors, and `pcre2::ffi::escape`. -/
structure Pcre2ApiViews (RB R PM CL Iter Err : Type) where
  builderCfg : RB → Pcre2BuilderConfig
  regexBuild : Pcre2BuilderConfig → String → core.result.Result R Err
  errStr : Err → String
  escapeFn : String → String
  matchSpan : PM → Usize × Usize
  regexFindAt : R → Slice U8 → Usize → core.result.Result (Option PM) Err
  regexFindIter : R → Slice U8 → List (core.result.Result (Usize × Usize) String)
  regexCapturesReadAt : R → CL → Slice U8 → Usize →
    core.result.Result (Option PM) Err × CL
  regexCaptureNames : R → List (Option String)
  regexCapturesLen : R → Usize
  regexNewLocs : R → CL
  locsLen : CL → Usize
  locsGet : CL → Usize → Option (Usize × Usize)
  iterRemaining : Iter → List (core.result.Result (Usize × Usize) String)

/-- Behavioral model predicate for the `pcre2` external crate boundary. -/
def Pcre2ExternalModel {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (strView : Str → String)
    (fNew : Result RB)
    (fCloneRB : RB → Result RB)
    (fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf fJit fJitAvail :
      RB → Bool → Result (RB × (RB → RB)))
    (fMaxJit : RB → Option Usize → Result (RB × (RB → RB)))
    (fBuild : RB → Str → Result (core.result.Result R Err))
    (fEscape : Str → Result String)
    (fMatchStart fMatchEnd : PM → Result Usize)
    (fFindAt : R → Slice U8 → Usize → Result (core.result.Result (Option PM) Err))
    (fFindIter : R → Slice U8 → Result Iter)
    (fIterNext : Iter → Result (Option (core.result.Result PM Err) × Iter))
    (fCapReadAt : R → CL → Slice U8 → Usize →
      Result (core.result.Result (Option PM) Err × CL))
    (fCapNames : R → Result (Slice (Option String)))
    (fCapLen : R → Result Usize)
    (fCapLocs : R → Result CL)
    (fLocsLen : CL → Result Usize)
    (fLocsGet : CL → Usize → Result (Option (Usize × Usize))) : Prop :=
  (fNew ⦃ rb => v.builderCfg rb = {} ⦄) ∧
  (∀ rb, fCloneRB rb ⦃ rb' => v.builderCfg rb' = v.builderCfg rb ⦄) ∧
  (∀ rb y, fCaseless rb y ⦃ p =>
    v.builderCfg (p.2 p.1) = { v.builderCfg rb with caseless := y } ⦄) ∧
  (∀ rb y, fDotall rb y ⦃ p =>
    v.builderCfg (p.2 p.1) = { v.builderCfg rb with dotall := y } ⦄) ∧
  (∀ rb y, fExtended rb y ⦃ p =>
    v.builderCfg (p.2 p.1) = { v.builderCfg rb with extended := y } ⦄) ∧
  (∀ rb y, fMultiLine rb y ⦃ p =>
    v.builderCfg (p.2 p.1) = { v.builderCfg rb with multi_line := y } ⦄) ∧
  (∀ rb y, fCrlf rb y ⦃ p => v.builderCfg (p.2 p.1) = { v.builderCfg rb with crlf := y } ⦄) ∧
  (∀ rb y, fUcp rb y ⦃ p => v.builderCfg (p.2 p.1) = { v.builderCfg rb with ucp := y } ⦄) ∧
  (∀ rb y, fUtf rb y ⦃ p => v.builderCfg (p.2 p.1) = { v.builderCfg rb with utf := y } ⦄) ∧
  (∀ rb y, fJit rb y ⦃ p => v.builderCfg (p.2 p.1) = { v.builderCfg rb with jit := y } ⦄) ∧
  (∀ rb y, fJitAvail rb y ⦃ p =>
    v.builderCfg (p.2 p.1) = { v.builderCfg rb with jit_if_available := y } ⦄) ∧
  (∀ rb b, fMaxJit rb b ⦃ p =>
    v.builderCfg (p.2 p.1) = { v.builderCfg rb with max_jit_stack_size := b } ⦄) ∧
  (∀ rb pat, fBuild rb pat ⦃ r => r = v.regexBuild (v.builderCfg rb) (strView pat) ⦄) ∧
  (∀ s, fEscape s ⦃ r => r = v.escapeFn (strView s) ⦄) ∧
  (∀ m, fMatchStart m ⦃ s => s = (v.matchSpan m).1 ⦄) ∧
  (∀ m, fMatchEnd m ⦃ e => e = (v.matchSpan m).2 ⦄) ∧
  (∀ m, (v.matchSpan m).1.val ≤ (v.matchSpan m).2.val) ∧
  (∀ r h pos, fFindAt r h pos ⦃ res => res = v.regexFindAt r h pos ⦄) ∧
  (∀ r h, fFindIter r h ⦃ it => v.iterRemaining it = v.regexFindIter r h ⦄) ∧
  (∀ it, fIterNext it ⦃ res =>
    match v.iterRemaining it with
    | [] => res.1 = none ∧ v.iterRemaining res.2 = []
    | .Ok sp :: rest =>
      ∃ pm, res.1 = some (.Ok pm) ∧ v.matchSpan pm = sp ∧ v.iterRemaining res.2 = rest
    | .Err msg :: rest =>
      ∃ err, res.1 = some (.Err err) ∧ v.errStr err = msg ∧ v.iterRemaining res.2 = rest ⦄) ∧
  (∀ r cl h pos, fCapReadAt r cl h pos ⦃ res => res = v.regexCapturesReadAt r cl h pos ⦄) ∧
  (∀ r, fCapNames r ⦃ s => s.val = v.regexCaptureNames r ⦄) ∧
  (∀ r, fCapLen r ⦃ n => n = v.regexCapturesLen r ⦄) ∧
  (∀ r, fCapLocs r ⦃ cl => cl = v.regexNewLocs r ⦄) ∧
  (∀ cl, fLocsLen cl ⦃ n => n = v.locsLen cl ⦄) ∧
  (∀ cl i, fLocsGet cl i ⦃ res =>
    res = v.locsGet cl i ∧
    match res with
    | none => True
    | some (s, e) => s.val ≤ e.val ⦄)

/-- Concrete returning witness proving `Pcre2ExternalModel` is inhabited and
every operation returns cleanly on concrete types. -/
theorem pcre2ExternalModel_witness :
    ∃ (v : Pcre2ApiViews Pcre2BuilderConfig Unit Unit Unit Unit Unit)
      (strView : Str → String),
      ∃ fNew fCloneRB fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf fJit fJitAvail
        fMaxJit fBuild fEscape fMatchStart fMatchEnd fFindAt fFindIter fIterNext
        fCapReadAt fCapNames fCapLen fCapLocs fLocsLen fLocsGet,
        Pcre2ExternalModel v strView fNew fCloneRB fCaseless fDotall fExtended fMultiLine
          fCrlf fUcp fUtf fJit fJitAvail fMaxJit fBuild fEscape fMatchStart fMatchEnd
          fFindAt fFindIter fIterNext fCapReadAt fCapNames fCapLen fCapLocs fLocsLen fLocsGet := by
  let v : Pcre2ApiViews Pcre2BuilderConfig Unit Unit Unit Unit Unit := {
    builderCfg := id
    regexBuild := fun _ _ => .Ok ()
    errStr := fun _ => ""
    escapeFn := id
    matchSpan := fun _ => (0#usize, 0#usize)
    regexFindAt := fun _ _ _ => .Ok none
    regexFindIter := fun _ _ => []
    regexCapturesReadAt := fun _ cl _ _ => (.Ok none, cl)
    regexCaptureNames := fun _ => []
    regexCapturesLen := fun _ => 0#usize
    regexNewLocs := fun _ => ()
    locsLen := fun _ => 0#usize
    locsGet := fun _ _ => none
    iterRemaining := fun _ => []
  }
  refine ⟨v, fun _ => "",
    ok {}, fun rb => ok rb,
    fun rb y => ok ({ rb with caseless := y }, id),
    fun rb y => ok ({ rb with dotall := y }, id),
    fun rb y => ok ({ rb with extended := y }, id),
    fun rb y => ok ({ rb with multi_line := y }, id),
    fun rb y => ok ({ rb with crlf := y }, id),
    fun rb y => ok ({ rb with ucp := y }, id),
    fun rb y => ok ({ rb with utf := y }, id),
    fun rb y => ok ({ rb with jit := y }, id),
    fun rb y => ok ({ rb with jit_if_available := y }, id),
    fun rb b => ok ({ rb with max_jit_stack_size := b }, id),
    fun _ _ => ok (.Ok ()),
    fun _ => ok "",
    fun _ => ok 0#usize, fun _ => ok 0#usize,
    fun _ _ _ => ok (.Ok none),
    fun _ _ => ok (),
    fun _ => ok (none, ()),
    fun _ cl _ _ => ok (.Ok none, cl),
    fun _ => ok (Slice.from [] (Nat.zero_le _)),
    fun _ => ok 0#usize,
    fun _ => ok (),
    fun _ => ok 0#usize,
    fun _ _ => ok none,
    ?_⟩
  refine ⟨by simp [v], fun _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
    fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
    fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
    fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
    fun _ => by simp [v], fun _ => by simp [v], fun _ => by simp [v],
    fun _ => Nat.le_refl 0, fun _ _ _ => by simp [v], fun _ _ => by simp [v],
    fun _ => by simp [v], fun _ _ _ _ => by simp [v], fun _ => by simp [v],
    fun _ => by simp [v], fun _ => by simp [v], fun _ => by simp [v],
    fun _ _ => by simp [v]⟩

open grep_pcre2.pcre2.error.Error.Insts in
/-- Extracted `Display` instance for `pcre2::error::Error`. -/
noncomputable def pcre2ErrDisplay : core.fmt.Display pcre2.error.Error :=
  CoreFmtDisplay

open grep_pcre2.pcre2.bytes grep_pcre2.pcre2.ffi in
open grep_pcre2.pcre2.bytes.RegexBuilder.Insts grep_pcre2.pcre2.bytes.Matches.Insts in
/-- External contract for the `pcre2` crate in `grep_pcre2`
(`ext-grep_pcre2-pcre2`): provides mathematical views and triple contracts for
`RegexBuilder`, `Regex`, `CaptureLocations`, `Matches`, `Match`, and `escape`. -/
def GrepPcre2ExternalContract : Prop :=
  ∃ (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
    (strView : Str → String),
    Pcre2ExternalModel v strView
      RegexBuilder.new CoreCloneClone.clone
      RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
      RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
      RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
      RegexBuilder.max_jit_stack_size RegexBuilder.build
      escape Match.start Match.end Regex.find_at Regex.find_iter
      CoreIterTraitsIteratorIteratorResultMatchError.next
      Regex.captures_read_at Regex.capture_names Regex.captures_len
      Regex.capture_locations CaptureLocations.len CaptureLocations.get

end Specs.GrepPcre2
