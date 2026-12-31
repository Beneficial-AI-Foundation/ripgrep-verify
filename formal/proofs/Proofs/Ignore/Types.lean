import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.MemchrModel
import Specs.Defs.Ignore

/-!
# Functional Specifications for `ignore::types` (`Proofs.Ignore.Types`)

18 public API specifications covering `Glob`, `FileTypeDef`, `Types`, and
`TypesBuilder`:
- `Types::matched` includes `GlobSetIsEmptyClause`, dispatches on compiled
  `GlobSet` emptiness, reproduces Unix `pathutil::file_name`, and returns
  `Match::Ignore UnmatchedIgnore` on absent filenames when `has_selected = true`;
- `TypesBuilder::definitions` guarantees sorted inner `globs` (multiset-
  preserving `List.Perm` + `ListSortedBy (· < ·)`) and sorted outer `defs`
  by `name`;
- `TypesBuilder::build` resolves ordered selections via `resolveTypesSelections`,
  preserving selection polarity/name/globs, `(isel, iglob)` provenance, sorted
  definitions, and first-failing-input errors;
- `TypesBuilder::{select, negate}` use `List.Perm` for `"all"` (not imposing
  HashMap iteration order);
- `TypesBuilder::{add, add_def}` match exact Rust split arities, Unicode
  `env.isAlnum`, empty-name distinction, sequential self-inclusion, and
  capacity guards;
- `TypesBuilder::add_defaults` folds `env.defaultTypesView` (tied to
  `DEFAULT_TYPES`) preserving preexisting globs and selections.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.types

private theorem findByteLastIdx_lt (needle : U8) :
    ∀ (xs : List U8) (k : Nat), findByteLastIdx needle xs = some k → k < xs.length
  | [], _, h => by cases h
  | b :: rest, k, h => by
    unfold findByteLastIdx at h
    cases hr : findByteLastIdx needle rest with
    | some m =>
      rw [hr] at h; cases h
      exact Nat.succ_lt_succ (findByteLastIdx_lt needle rest m hr)
    | none =>
      rw [hr] at h
      by_cases hb : b = needle
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h; exact Nat.zero_lt_succ _
      · simp only [hb, ↓reduceIte, reduceCtorEq] at h

private theorem pathutil_file_name_imp_spec (env : IgnoreEnv) (p : FsPath)
    (hMemchr : IgnoreMemchrExtContract)
    (hStd : IgnoreStdExtContract env) :
    pathutil.file_name.imp p ⦃ (res : Option OsStrTy) =>
      res.map env.osStrBytes = pathutilFileNameBytes (env.pathBytes p) ⦄ := by
  unfold pathutil.file_name.imp
  have hAsOs := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p
  apply WP.spec_bind hAsOs
  intro os hos
  have hAsBytes := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 os
  apply WP.spec_bind hAsBytes
  intro path1 hpath1
  have hp1_eq : path1.val = env.pathBytes p := by rw [hpath1, hos]
  have his_emp : core.slice.Slice.is_empty path1 ⦃ (b : Bool) => b = path1.val.isEmpty ⦄ := by
    unfold core.slice.Slice.is_empty
    cases hv : path1.val with
    | nil => simp [Slice.length, hv]
    | cons _ _ => simp [Slice.length, hv]
  apply WP.spec_bind his_emp
  intro b hb; rw [hb, hp1_eq]
  cases hemp : (env.pathBytes p).isEmpty with
  | true =>
    simp only [↓reduceIte]
    exact (WP.spec_ok _).mpr (by unfold pathutilFileNameBytes; simp [hemp])
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (hMemchr.2 47#u8 path1)
    intro o ho
    rw [hp1_eq] at ho
    have hmap : core.option.Option.map
        pathutil.file_name.imp.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize o () ⦃
        (o1 : Option Usize) =>
        match findByteLastIdx 47#u8 (env.pathBytes p), o1 with
        | none, none => True
        | some k, some u => u.val = k + 1 ∧ u.val ≤ path1.length
        | _, _ => False ⦄ := by
      unfold core.option.Option.map
        pathutil.file_name.imp.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
        pathutil.file_name.imp.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
      cases hf : findByteLastIdx 47#u8 (env.pathBytes p) with
      | none =>
        rw [hf] at ho
        cases o with
        | some _ => exact False.elim ho
        | none => exact (WP.spec_ok _).mpr trivial
      | some k =>
        rw [hf] at ho
        cases o with
        | none => exact False.elim ho
        | some idx =>
          have hk_lt : k < (env.pathBytes p).length := findByteLastIdx_lt 47#u8 _ k hf
          have hlt_len : idx.val < path1.length := by rw [Slice.length, hp1_eq, ho]; exact hk_lt
          have hle_max : idx.val + 1 ≤ Usize.max := by
            have := path1.property; simp only [Slice.length] at hlt_len; scalar_tac
          have hadd : idx + 1#usize ⦃ (u : Usize) => u.val = k + 1 ∧ u.val ≤ path1.length ⦄ := by
            step*
          apply WP.spec_bind hadd
          intro u hu
          exact (WP.spec_ok _).mpr hu
    apply WP.spec_bind hmap
    intro o1 ho1
    have hls : lift (core.option.Option.unwrap_or o1 0#usize) ⦃
        (ls : Usize) =>
        ls.val = (match findByteLastIdx 47#u8 (env.pathBytes p) with
          | some k => k + 1 | none => 0) ∧
        ls.val ≤ path1.length ⦄ := by
      cases hf : findByteLastIdx 47#u8 (env.pathBytes p) with
      | none =>
        rw [hf] at ho1
        cases o1 with
        | some _ => exact False.elim ho1
        | none => exact (WP.spec_ok _).mpr ⟨rfl, Nat.zero_le _⟩
      | some k =>
        rw [hf] at ho1
        cases o1 with
        | none => exact False.elim ho1
        | some u => exact (WP.spec_ok _).mpr ho1
    apply WP.spec_bind hls
    intro last_slash ⟨hls_eq, hls_le⟩
    have hidx : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) path1 { start := last_slash } ⦃
        (nm : Slice U8) => nm.val = (env.pathBytes p).drop last_slash.val ⦄ := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
      dsimp only
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
      have hlen_le : last_slash.val ≤ path1.val.length := hls_le
      step*
      simp [Slice.drop, hp1_eq]
    apply WP.spec_bind hidx
    intro nm hnm
    have hnm_eq : nm.val = (env.pathBytes p).drop last_slash.val := hnm
    have hpath_fn : pathutilFileNameBytes (env.pathBytes p) =
        if nm.val = [46#u8] || nm.val = [46#u8, 46#u8] then none else some nm.val := by
      unfold pathutilFileNameBytes
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hf : findByteLastIdx 47#u8 (env.pathBytes p) with
      | none =>
        rw [hf] at hls_eq
        simp only [← hls_eq, ← hnm_eq]
      | some k =>
        rw [hf] at hls_eq
        simp only [← hls_eq, ← hnm_eq]
    have hfrom := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 nm
    cases hnmv : nm.val with
    | nil =>
      have hlen0 : nm.len.val = 0 := by simp [hnmv]
      have hne1 : ¬ (nm.len = 1#usize) := by intro h; rw [h] at hlen0; cases hlen0
      have hne2 : ¬ (nm.len = 2#usize) := by intro h; rw [h] at hlen0; cases hlen0
      simp only [hne1, hne2, ↓reduceIte]
      apply WP.spec_bind hfrom
      intro os1 hos1
      apply (WP.spec_ok _).mpr
      rw [hpath_fn, hnmv]
      simp [hos1, hnmv]
    | cons b0 r0 =>
      cases r0 with
      | nil =>
        have hlen1 : nm.len = 1#usize := by
          apply UScalar.eq_of_val_eq; simp [hnmv]
        simp only [hlen1, ↓reduceIte]
        have hi0 : Slice.index_usize nm 0#usize ⦃ (x : U8) => x = b0 ⦄ := by
          have h0 : (0#usize).val < nm.length := by simp [Slice.length, hnmv]
          step*
        apply WP.spec_bind hi0
        intro i1 hi1; rw [hi1]
        by_cases hb0 : b0 = 46#u8
        · simp only [hb0, ↓reduceIte]
          apply (WP.spec_ok _).mpr
          rw [hpath_fn, hnmv, hb0]; simp
        · simp only [hb0, ↓reduceIte]
          apply WP.spec_bind hfrom
          intro os1 hos1
          apply (WP.spec_ok _).mpr
          rw [hpath_fn, hnmv]
          simp [hb0, hos1, hnmv]
      | cons b1 r1 =>
        cases r1 with
        | nil =>
          have hlen2 : nm.len = 2#usize := by
            apply UScalar.eq_of_val_eq; simp [hnmv]
          simp only [hlen2, ↓reduceIte]
          have hi0 : Slice.index_usize nm 0#usize ⦃ (x : U8) => x = b0 ⦄ := by
            have h0 : (0#usize).val < nm.length := by simp [Slice.length, hnmv]
            step*
          apply WP.spec_bind hi0
          intro i2 hi2; rw [hi2]
          by_cases hb0 : b0 = 46#u8
          · simp only [hb0, ↓reduceIte]
            have hi1 : Slice.index_usize nm 1#usize ⦃ (x : U8) => x = b1 ⦄ := by
              have h1 : (1#usize).val < nm.length := by simp [Slice.length, hnmv]
              step*
              rw [x_post]; simp [hnmv]
            apply WP.spec_bind hi1
            intro i3 hi3; rw [hi3]
            by_cases hb1 : b1 = 46#u8
            · simp only [hb1, ↓reduceIte]
              apply (WP.spec_ok _).mpr
              rw [hpath_fn, hnmv, hb0, hb1]; simp
            · simp only [hb1, ↓reduceIte]
              apply WP.spec_bind hfrom
              intro os1 hos1
              apply (WP.spec_ok _).mpr
              rw [hpath_fn, hnmv, hb0]
              simp [hb1, hos1, hnmv, hb0]
          · simp only [hb0, ↓reduceIte]
            apply WP.spec_bind hfrom
            intro os1 hos1
            apply (WP.spec_ok _).mpr
            rw [hpath_fn, hnmv]
            simp [hb0, hos1, hnmv]
        | cons b2 r2 =>
          have hne1 : ¬ (nm.len = 1#usize) := by
            intro h; have := congrArg UScalar.val h; simp [hnmv] at this
          have hne2 : ¬ (nm.len = 2#usize) := by
            intro h; have := congrArg UScalar.val h; simp [hnmv] at this
          simp only [hne1, hne2, ↓reduceIte]
          apply WP.spec_bind hfrom
          intro os1 hos1
          apply (WP.spec_ok _).mpr
          rw [hpath_fn, hnmv]
          simp [hos1, hnmv]

-- ============================================================================
-- `Glob` & `FileTypeDef`
-- ============================================================================

/-- `types::Glob::file_type_def`: returns `some ftd` when matched against a
definition, or `none` for `UnmatchedIgnore` (opaque passthrough via
`GlobFileTypeDefContract`). -/
@[step]
theorem Glob.file_type_def_spec (self : TyGlob)
    (hFtd : GlobFileTypeDefContract) :
    Glob.file_type_def self ⦃ (res : Option FileTypeDef) =>
      match self with
      | .UnmatchedIgnore => res = none
      | .Matched ftd => res = some ftd ⦄ := by
  unfold Glob.file_type_def
  exact hFtd self

/-- `types::FileTypeDef::name`: returns the type's name (guarded by
representability `StringFitsUsize self.«name»`). -/
@[step]
theorem FileTypeDef.name_spec (env : IgnoreEnv) (self : FileTypeDef)
    (hFit : StringFitsUsize self.«name»)
    (hStr : StringDerefClause env) :
    FileTypeDef.impl.name self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.«name» ∧
      ValidUtf8 res self.«name» ⦄ := by
  unfold FileTypeDef.impl.name
  exact hStr self.«name» hFit

/-- `types::FileTypeDef::globs`: returns the exact slice of glob strings for
this file type definition. -/
@[step]
theorem FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (res : Slice String) =>
      res.val = self.globs.val ⦄ := by
  unfold FileTypeDef.impl.globs
  exact (WP.spec_ok _).mpr (by simp [alloc.vec.Vec.deref])

-- ============================================================================
-- `Types`
-- ============================================================================

/-- `types::Types::empty`: builds an empty `Types` matcher with zero
definitions, zero selections, `has_selected = false`, and empty compiled
`GlobSet` satisfying `typesMatcherInvariant`. -/
@[step]
theorem Types.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreTypesOpaqueBundle env) :
    Types.empty ⦃ (ty : Types) =>
      typesMatcherInvariant env ty ∧
      ty.defs.val = [] ∧
      tySelections ty = [] ∧
      ty.has_selected = false ∧
      ty.glob_to_selection.val = [] ∧
      env.globSetSpecs ty.set = [] ⦄ := by
  unfold Types.empty
  have hGsExt := hExt.2.2.2.2.2.2.2.2.1
  apply WP.spec_bind hGsExt.2.2.2.2.1
  intro gsb hgsb
  apply WP.spec_bind (hGsExt.2.2.2.2.2.2.2.1 gsb)
  intro r hr
  cases r with
  | Err _ =>
    rw [hgsb] at hr; exact False.elim (hr rfl)
  | Ok gs =>
    rw [hgsb] at hr
    have hunw : core.result.Result.unwrap globset.Error.Insts.CoreFmtDebug
        (core.result.Result.Ok gs : core.result.Result GlobSetTy GlobsetError) ⦃
        (g : GlobSetTy) => g = gs ⦄ := by
      unfold core.result.Result.unwrap
      exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hunw
    intro gs1 hgs1; rw [hgs1]
    apply WP.spec_bind hOpq.2.2.1.1
    intro mp _
    apply (WP.spec_ok _).mpr
    refine ⟨?_, rfl, rfl, rfl, rfl, hr⟩
    unfold typesMatcherInvariant
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [hr]; rfl
    · intro i hi; simp [alloc.vec.Vec.length, alloc.vec.Vec.new] at hi
    · intro nm; exact hOpq.2.2.2.1 mp gs nm

/-- `types::Types::is_empty`: returns `true` iff `self.selections` is empty. -/
@[step]
theorem Types.is_empty_spec (self : Types) :
    Types.is_empty self ⦃ (res : Bool) =>
      res = (tySelections self).isEmpty ⦄ := by
  unfold Types.is_empty tySelections alloc.vec.Vec.is_empty
  cases hv : self.selections.val with
  | nil => simp [alloc.vec.Vec.length, hv]
  | cons _ _ => simp [alloc.vec.Vec.length, hv]

/-- `types::Types::len`: returns the number of selections (`self.selections.len()`). -/
@[step]
theorem Types.len_spec (self : Types) :
    Types.len self ⦃ (res : Usize) =>
      res.val = (tySelections self).length ⦄ := by
  unfold Types.len tySelections
  exact (WP.spec_ok _).mpr rfl

/-- `types::Types::definitions`: returns the exact slice of sorted
`FileTypeDef`s captured at build time. -/
@[step]
theorem Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (res : Slice FileTypeDef) =>
      res.val = self.defs.val ⦄ := by
  unfold Types.definitions
  exact (WP.spec_ok _).mpr (by simp [alloc.vec.Vec.deref])

/-- `types::Types::matched` on directories: directories ALWAYS return
`Match::None` immediately without invoking path conversion or `GlobSet`. -/
@[step]
theorem Types.matched_dir_spec {P : Type}
    (asRefInst : AsRef P FsPath) (self : Types) (path : P) :
    Types.matched asRefInst self path true ⦃ (res : Match TyGlob) =>
      res = .None ⦄ := by
  unfold Types.matched
  exact (WP.spec_ok _).mpr rfl

/-- `types::Types::matched`: exact file-type matching decision via
`typesMatchDecision`:
- Directories return `Match::None`.
- Short-circuits via `GlobSet::is_empty` (`GlobSetIsEmptyClause`).
- Computes Unix filename via `pathutilFileNameBytes`; if `none` (e.g. `""`,
  `"."`, `".."`), returns `Ignore UnmatchedIgnore` when `has_selected = true`,
  else `Match::None`.
- Otherwise matches last compiled pattern via `matches_last`, returning
  `Whitelist` for positive selection, `Ignore` for negated selection, or the
  unmatched fallback. -/
@[step]
theorem Types.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Types) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : typesMatcherInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hGs : GlobSetIsEmptyClause env)
    (hMemchr : IgnoreMemchrExtContract)
    (hCore : IgnoreCoreExtContract env)
    (hStd : IgnoreStdExtContract env) :
    Types.matched asRefInst self path is_dir ⦃ (res : Match TyGlob) =>
      res = typesMatchDecision env self (env.pathBytes target) is_dir ⦄ := by
  have _ := hCore
  unfold Types.matched typesMatchDecision
  cases is_dir with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    apply WP.spec_bind (hGs self.set)
    intro b hb; rw [hb]
    cases hemp : (env.globSetSpecs self.set).isEmpty with
    | true =>
      simp only [↓reduceIte]
      exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind hAsRef
      intro p hp; rw [hp]
      have hfn : pathutil.file_name std.path.Path.Insts.CoreConvertAsRefPath target ⦃
          (o : Option OsStrTy) => o.map env.osStrBytes = pathutilFileNameBytes (env.pathBytes target) ⦄ := by
        unfold pathutil.file_name
        apply WP.spec_bind (hStd.2.2.2.2.2.2.2.1 target)
        intro p1 hp1; rw [hp1]
        exact pathutil_file_name_imp_spec env target hMemchr hStd
      apply WP.spec_bind hfn
      intro o ho
      cases hfn_b : pathutilFileNameBytes (env.pathBytes target) with
      | none =>
        rw [hfn_b] at ho
        cases o with
        | some _ => cases ho
        | none =>
          cases hhs : self.has_selected with
          | true =>
            unfold Glob.unmatched
            apply WP.spec_bind ((WP.spec_ok (p := fun g => g = types.GlobInner.UnmatchedIgnore) _).mpr rfl)
            intro g hg; rw [hg]
            exact (WP.spec_ok _).mpr (by simp)
          | false =>
            exact (WP.spec_ok _).mpr (by simp)
      | some nmBytes =>
        rw [hfn_b] at ho
        cases o with
        | none => cases ho
        | some nm =>
          simp only [Option.map_some, Option.some.injEq] at ho
          apply WP.spec_bind (hInv.2.2.2 nm)
          intro last hlast
          unfold typesMatchesLastPost at hlast
          dsimp only at hlast
          rw [ho] at hlast
          cases hfl : findLastMatchIdx (fun sp => env.globMatchesBytes sp nmBytes) (env.globSetSpecs self.set) with
          | none =>
            rw [hfl] at hlast
            cases last with
            | some _ => exact False.elim hlast
            | none =>
              cases hhs : self.has_selected with
              | true =>
                unfold Glob.unmatched
                apply WP.spec_bind ((WP.spec_ok (p := fun g => g = types.GlobInner.UnmatchedIgnore) _).mpr rfl)
                intro g hg; rw [hg]
                exact (WP.spec_ok _).mpr (by simp [hfl])
              | false =>
                exact (WP.spec_ok _).mpr (by simp [hfl])
          | some k =>
            rw [hfl] at hlast
            cases last with
            | none => exact False.elim hlast
            | some i =>
              rcases hlast with ⟨hi_eq, hi_lt⟩
              have hi_lt_g : i.val < self.glob_to_selection.length := by
                rw [← hInv.2.1]; exact hi_lt
              have hidx1 : alloc.vec.Vec.index
                  (core.slice.index.SliceIndexUsizeSlice (Usize × Usize))
                  self.glob_to_selection i ⦃
                  (p : Usize × Usize) => p = self.glob_to_selection.val[i.val]'hi_lt_g ⦄ := by
                step*
              apply WP.spec_bind hidx1
              rintro ⟨isel, iglob⟩ hp_eq
              have hisel_lt : isel.val < self.selections.length := by
                have h := hInv.2.2.1 i.val hi_lt_g
                rw [← hp_eq] at h
                exact h
              have hidx2 : alloc.vec.Vec.index
                  (core.slice.index.SliceIndexUsizeSlice (Selection FileTypeDef))
                  self.selections isel ⦃
                  (sel : Selection FileTypeDef) => sel = self.selections.val[isel.val]'hisel_lt ⦄ := by
                step*
              apply WP.spec_bind hidx2
              intro sel hsel
              have hg_get : self.glob_to_selection.val[k]? = some (isel, iglob) := by
                rw [← hi_eq, List.getElem?_eq_getElem hi_lt_g, ← hp_eq]
              have hs_get : self.selections.val[isel.val]? = some sel := by
                rw [List.getElem?_eq_getElem hisel_lt, ← hsel]
              unfold Selection.inner Selection.is_negated
              cases hsel_c : sel with
              | Select nm0 ftd =>
                apply WP.spec_bind ((WP.spec_ok (p := fun x => x = ftd) ftd).mpr rfl)
                intro f1 hf1; rw [hf1]
                apply WP.spec_bind ((WP.spec_ok (p := fun b1 => b1 = false) false).mpr rfl)
                intro b1 hb1; rw [hb1]
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply (WP.spec_ok _).mpr
                simp only [hfl, hg_get, hs_get, hsel_c]
              | Negate nm0 ftd =>
                apply WP.spec_bind ((WP.spec_ok (p := fun x => x = ftd) ftd).mpr rfl)
                intro f1 hf1; rw [hf1]
                apply WP.spec_bind ((WP.spec_ok (p := fun b1 => b1 = true) true).mpr rfl)
                intro b1 hb1; rw [hb1]
                apply (WP.spec_ok _).mpr
                simp only [hfl, hg_get, hs_get, hsel_c]

-- ============================================================================
-- `TypesBuilder`
-- ============================================================================

/-- `types::TypesBuilder::new`: creates an empty builder with empty `defs_map`
and empty `selections`. -/
@[step]
theorem TypesBuilder.new_spec (env : IgnoreEnv)
    (hMap : TypesMapReadContract env) :
    TypesBuilder.new ⦃ (tb : TypesBuilder) =>
      env.typesMapView tb.defs_map = [] ∧ tb.selections.val = [] ⦄ := by
  unfold TypesBuilder.new
  apply WP.spec_bind hMap.1
  intro tm htm
  exact (WP.spec_ok _).mpr ⟨htm, rfl⟩

/-- `types::TypesBuilder::definitions`: clones all map entries, sorts every
definition's inner `globs` vector (multiset-preserving `List.Perm` +
`ListSortedBy (· < ·)`), and sorts the outer vector by `name`
(`ListSortedBy (fun a b => a.«name» < b.«name»)`). -/
@[step]
theorem TypesBuilder.definitions_spec (env : IgnoreEnv) (self : TypesBuilder)
    (hMap : TypesMapReadContract env)
    (hAlloc : IgnoreAllocExtContract env) :
    TypesBuilder.definitions self ⦃ (defs : alloc.vec.Vec FileTypeDef) =>
      defs.length = (env.typesMapView self.defs_map).length ∧
      ListSortedBy (fun a b => a.«name» < b.«name») defs.val ∧
      (∀ d, d ∈ defs.val → ListSortedBy (· < ·) d.globs.val) ∧
      (∃ raw : List (String × List String),
        List.Perm raw (env.typesMapView self.defs_map) ∧
        raw.length = defs.length ∧
        ∀ (i : Nat) (h1 : i < raw.length) (h2 : i < defs.length),
          (defs.val[i]'h2).«name» = (raw[i]'h1).1 ∧
          List.Perm (defs.val[i]'h2).globs.val (raw[i]'h1).2) ⦄ := by
  sorry

/-- `types::TypesBuilder::build`: resolves ordered `self.selections` against
`self.defs_map` via `resolveTypesSelections`, preserving exact selection
polarity, names, definition payloads, compiled `CompiledGlobSpec`s,
`(isel, iglob)` provenance, and sorted `defs`; characterizes `Err` by the exact
first unrecognized name, first invalid glob, or non-empty `GlobSet` build
failure. -/
@[step]
theorem TypesBuilder.build_spec (env : IgnoreEnv) (self : TypesBuilder)
    (hCap : match resolveTypesSelections (env.typesMapView self.defs_map)
                    env.globCompiles self.selections.val with
      | .built _ gMap _ => gMap.length ≤ Usize.max
      | _ => True)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreTypesOpaqueBundle env) :
    TypesBuilder.build self
      ⦃ (res : core.result.Result Types IgnoreError) =>
        match resolveTypesSelections (env.typesMapView self.defs_map)
                env.globCompiles self.selections.val with
        | .unrecognized nm => res = .Err (.UnrecognizedFileType nm)
        | .invalidGlob bad => ∃ msg, res = .Err (.Glob (some bad) msg)
        | .built resolvedSels globToSel specs =>
          match res with
          | .Ok ty =>
            typesMatcherInvariant env ty ∧
            ty.has_selected = (self.selections.val).any selectionIsPositive ∧
            (tySelections ty).map selFtdTuple = resolvedSels ∧
            (ty.glob_to_selection.val).map (fun p => (p.1.val, p.2.val)) = globToSel ∧
            env.globSetSpecs ty.set = specs ∧
            ListSortedBy (fun a b => a.«name» < b.«name») ty.defs.val ∧
            (∀ d, d ∈ ty.defs.val → ListSortedBy (· < ·) d.globs.val)
          | .Err e =>
            (∃ msg, e = .Glob none msg) ∧ ¬ specs.isEmpty ⦄ := by
  sorry

/-- `types::TypesBuilder::select`: if `name == "all"`, appends a permutation of
all currently defined keys as positive selections (reflecting unordered
`HashMap` iteration); otherwise appends one `Selection.Select name ()`. -/
@[step]
theorem TypesBuilder.select_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hCap : if env.strText «name» = "all" then
              self.selections.length + (env.typesMapView self.defs_map).length ≤ Usize.max
            else self.selections.length < Usize.max)
    (hStr : IgnoreStrExtContract env)
    (hMap : TypesMapMutContract env) :
    TypesBuilder.select self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.defs_map = self.defs_map ∧
          if env.strText «name» = "all" then
            ∃ added, b.selections.val = self.selections.val ++ added ∧
              List.Perm added
                ((env.typesMapView self.defs_map).map (fun p => .Select p.1 ()))
          else
            b.selections.val =
              self.selections.val ++ [.Select (env.strText «name») ()])
          res back ⦄ := by
  sorry

/-- `types::TypesBuilder::negate`: if `name == "all"`, appends a permutation of
all currently defined keys as negated selections; otherwise appends one
`Selection.Negate name ()`. -/
@[step]
theorem TypesBuilder.negate_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hCap : if env.strText «name» = "all" then
              self.selections.length + (env.typesMapView self.defs_map).length ≤ Usize.max
            else self.selections.length < Usize.max)
    (hStr : IgnoreStrExtContract env)
    (hMap : TypesMapMutContract env) :
    TypesBuilder.negate self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.defs_map = self.defs_map ∧
          if env.strText «name» = "all" then
            ∃ added, b.selections.val = self.selections.val ++ added ∧
              List.Perm added
                ((env.typesMapView self.defs_map).map (fun p => .Negate p.1 ()))
          else
            b.selections.val =
              self.selections.val ++ [.Negate (env.strText «name») ()])
          res back ⦄ := by
  sorry

/-- `types::TypesBuilder::clear`: removes the exact single key `name` from
`defs_map` (narrow `TypesMapRemoveClause` prerequisite; `"all"` has no special
bulk-clear meaning). -/
@[step]
theorem TypesBuilder.clear_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hRem : TypesMapRemoveClause env) :
    TypesBuilder.clear self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            tmRemove (env.typesMapView self.defs_map) (env.strText «name»))
          res back ⦄ := by
  unfold TypesBuilder.clear tbSetterPost
  apply WP.spec_bind (hRem self.defs_map «name» hUtf8)
  intro tm htm
  exact (WP.spec_ok _).mpr ⟨⟨rfl, htm⟩, rfl⟩

/-- `types::TypesBuilder::add`: validates `name` via `directAddNameValid
env.isAlnum` (rejecting `"all"` and non-alphanumeric Unicode chars, while
permitting `""` as Rust's `.all` does), and appends `glob` under `name` in
`defs_map` (guarded by `tmCanInsert`). -/
@[step]
theorem TypesBuilder.add_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» glob : Str)
    (hUtf8N : env.strIsValidUtf8 «name»)
    (hUtf8G : env.strIsValidUtf8 glob)
    (hCap : directAddNameValid env.isAlnum (env.strText «name») = true →
      tmCanInsert (env.typesMapView self.defs_map) (env.strText «name»))
    (hExt : IgnoreExtBundle env)
    (hMap : TypesMapMutContract env) :
    TypesBuilder.add self «name» glob
      ⦃ (res : core.result.Result Unit IgnoreError) (b : TypesBuilder) =>
        b.selections = self.selections ∧
        tbAddResultValid (fun okFlag b' =>
          okFlag = directAddNameValid env.isAlnum (env.strText «name») ∧
          env.typesMapView b'.defs_map =
            if okFlag then
              tmInsertGlob (env.typesMapView self.defs_map)
                (env.strText «name») (env.strText glob)
            else env.typesMapView self.defs_map) res b ⦄ := by
  sorry

/-- `types::TypesBuilder::add_def`: parses `def` via `parseTypeDefPure
env.isAlnum` (accepting ONLY 2-field `name:glob` and 3-field
`name:include:t1,t2` with non-empty `name`) and applies it sequentially via
`tmApplyDef` (failing atomically if any include target is missing, and
processing repeated self-inclusion against the updated map). -/
@[step]
theorem TypesBuilder.add_def_spec (env : IgnoreEnv)
    (self : TypesBuilder) (def_ : Str)
    (hUtf8 : env.strIsValidUtf8 def_)
    (hCap : tmApplyDefFits (env.typesMapView self.defs_map)
      (parseTypeDefPure env.isAlnum (env.strText def_)))
    (hExt : IgnoreExtBundle env)
    (hMapR : TypesMapReadContract env)
    (hMapM : TypesMapMutContract env) :
    TypesBuilder.add_def self def_
      ⦃ (res : core.result.Result Unit IgnoreError) (b : TypesBuilder) =>
        b.selections = self.selections ∧
        match tmApplyDef (env.typesMapView self.defs_map)
                (parseTypeDefPure env.isAlnum (env.strText def_)) with
        | none =>
          res = .Err .InvalidDefinition ∧
          env.typesMapView b.defs_map = env.typesMapView self.defs_map
        | some m' =>
          res = .Ok () ∧ env.typesMapView b.defs_map = m' ⦄ := by
  sorry

/-- `types::TypesBuilder::add_defaults`: folds `env.defaultTypesView` (tied to
`DEFAULT_TYPES`) into `self.defs_map` in order, preserving preexisting globs
and `self.selections` (guarded by capacity). -/
@[step]
theorem TypesBuilder.add_defaults_spec (env : IgnoreEnv) (self : TypesBuilder)
    (hCap : tmBounded
      (env.defaultTypesView.foldl (fun acc p =>
        p.2.foldl (fun acc' g => tmInsertGlob acc' p.1 g) acc)
        (env.typesMapView self.defs_map)))
    (hDef : AddDefaultTypesContract env) :
    TypesBuilder.add_defaults self
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            env.defaultTypesView.foldl (fun acc p =>
              p.2.foldl (fun acc' g => tmInsertGlob acc' p.1 g) acc)
              (env.typesMapView self.defs_map)) res back ⦄ := by
  unfold TypesBuilder.add_defaults tbSetterPost
  apply WP.spec_bind (hDef self hCap)
  intro self1 h1
  exact (WP.spec_ok _).mpr ⟨h1, rfl⟩

end ignore.types
