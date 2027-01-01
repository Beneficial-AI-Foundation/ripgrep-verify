import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.MemchrModel
import Specs.Defs.Ignore
import Proofs.Ignore.Gitignore

/-!
# Functional Specifications for `ignore::overrides` (`Proofs.Ignore.Overrides`)

11 public API specifications covering `Override` and `OverrideBuilder`:
- Exact polarity inversion over `Gitignore` (`num_ignores` / `num_whitelists`
  swapped, `Override::matched` inverting `giDirectMatch`);
- Mandatory `Match::Ignore UnmatchedIgnore` for unmatched non-directories
  whenever at least one whitelist override exists, and `Match::None` for
  unmatched directories;
- Exact ordered rule + `CompiledGlobSpec` construction and branch-specific
  write-back laws in `OverrideBuilder::add`;
- `OverrideBuilder::new` initializes `allow_unclosed_class = false`.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.overrides

private theorem try_branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T E) ⦃
      (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T) =>
      cf = .Continue x ⦄ :=
  (WP.spec_ok _).mpr rfl

private theorem try_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) ⦃
      (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T) =>
      cf = .Break (.Err e) ⦄ :=
  (WP.spec_ok _).mpr rfl

-- ============================================================================
-- `Override`
-- ============================================================================

/-- `overrides::Override::empty`: returns a valid empty override matcher with
empty root, empty `GlobSet`, and zero globs. -/
@[step]
theorem Override.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    Override.empty ⦃ (ov : Override) =>
      gitignoreInvariant env ov ∧
      env.pathBufBytes ov.root = [] ∧
      env.globSetSpecs ov.set = [] ∧
      giGlobs ov = [] ∧
      giNumIgnores ov = 0#u64 ∧
      giNumWhitelists ov = 0#u64 ⦄ := by
  unfold Override.empty
  apply WP.spec_bind (Gitignore.empty_spec env hExt hPool)
  intro g hg
  exact (WP.spec_ok _).mpr hg

/-- `overrides::Override::path`: returns the override matcher's root path. -/
@[step]
theorem Override.path_spec (env : IgnoreEnv) (self : Override)
    (hDeref : PathBufDerefClause env) :
    Override.path self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄ := by
  unfold Override.path
  exact Gitignore.path_spec env self hDeref

/-- `overrides::Override::is_empty`: returns `true` iff the underlying compiled
`GlobSet` has zero patterns (narrow `GlobSetIsEmptyClause` prerequisite). -/
@[step]
theorem Override.is_empty_spec (env : IgnoreEnv) (self : Override)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetIsEmptyClause env) :
    Override.is_empty self ⦃ (res : Bool) =>
      res = (giGlobs self).isEmpty ⦄ := by
  unfold Override.is_empty
  exact Gitignore.is_empty_spec env self hInv hGs

/-- `overrides::Override::num_ignores`: returns the count of ignore overrides
(the underlying `Gitignore::num_whitelists`, inverted). -/
@[step]
theorem Override.num_ignores_spec (self : Override) :
    Override.num_ignores self ⦃ (res : U64) =>
      res = giNumWhitelists self ⦄ := by
  unfold Override.num_ignores
  exact Gitignore.num_whitelists_spec self

/-- `overrides::Override::num_whitelists`: returns the count of whitelist
overrides (the underlying `Gitignore::num_ignores`, inverted). -/
@[step]
theorem Override.num_whitelists_spec (self : Override) :
    Override.num_whitelists self ⦃ (res : U64) =>
      res = giNumIgnores self ⦄ := by
  unfold Override.num_whitelists
  exact Gitignore.num_ignores_spec self

/-- `overrides::Override::matched`: exact decision via `overrideMatchDecision`:
- Empty override set always returns `Match::None`.
- Otherwise inverts `giDirectMatch` (ignoring `!`-prefixed rules, whitelisting
  positive rules).
- Unmatched non-directories return `Match::Ignore UnmatchedIgnore` iff at least
  one whitelist override (`(giNumIgnores self).val > 0`) exists; unmatched
  directories always return `Match::None`. -/
@[step]
theorem Override.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Override) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Override.matched asRefInst self path is_dir
      ⦃ (res : Match OvGlob) =>
        res = overrideMatchDecision env self (env.pathBytes target) is_dir ⦄ := by
  unfold Override.matched overrideMatchDecision
  have hGs : GlobSetIsEmptyClause env := hExt.2.2.2.2.2.2.2.2.1.1
  apply WP.spec_bind (Override.is_empty_spec env self hInv hGs)
  intro b hb; rw [hb]
  cases hemp : (giGlobs self).isEmpty with
  | true =>
    simp only [↓reduceIte]
    have hgi_none : giDirectMatch env self (env.pathBytes target) is_dir = .None := by
      unfold giDirectMatch
      have he : self.globs.val.isEmpty = true := hemp
      simp [he]
    have hnum0 : (giNumIgnores self).val = 0 := by
      have hnil : self.globs.val = [] := List.isEmpty_iff.mp hemp
      have hni := hInv.2.1
      simp only [hnil, List.filter_nil, List.length_nil] at hni
      exact hni
    rw [hgi_none]
    apply (WP.spec_ok _).mpr
    simp [hnum0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (Gitignore.matched_spec asRefInst env self path is_dir target hInv hAsRef hExt hPool)
    intro m ⟨hm, _⟩
    have hinv : Match.invert m ⦃ (mat : Match GiGlob) => mat = matchInvert m ⦄ := by
      unfold Match.invert matchInvert
      cases m <;> exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hinv
    intro mat hmat
    have hisn : Match.is_none mat ⦃ (b1 : Bool) => b1 = matchIsNone mat ⦄ := by
      unfold Match.is_none matchIsNone
      cases mat <;> exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hisn
    intro b1 hb1
    rw [hb1, hmat, hm]
    cases hdm : giDirectMatch env self (env.pathBytes target) is_dir with
    | Ignore g =>
      exact (WP.spec_ok _).mpr rfl
    | Whitelist g =>
      exact (WP.spec_ok _).mpr rfl
    | None =>
      apply WP.spec_bind (Override.num_whitelists_spec self)
      intro i hi; rw [hi]
      by_cases hgt : giNumIgnores self > 0#u64
      · simp only [hgt, ↓reduceIte]
        have hgt_nat : (giNumIgnores self).val > 0 := by scalar_tac
        cases is_dir with
        | true =>
          exact (WP.spec_ok _).mpr (by simp)
        | false =>
          unfold Glob.unmatched
          apply WP.spec_bind ((WP.spec_ok (p := fun g => g = overrides.GlobInner.UnmatchedIgnore) _).mpr rfl)
          intro g hg; rw [hg]
          exact (WP.spec_ok _).mpr (by simp [hgt_nat])
      · simp only [hgt, ↓reduceIte]
        have hle_nat : ¬ ((giNumIgnores self).val > 0) := by scalar_tac
        exact (WP.spec_ok _).mpr (by simp [hle_nat])

-- ============================================================================
-- `OverrideBuilder`
-- ============================================================================

/-- `overrides::OverrideBuilder::new`: creates a valid empty override builder
rooted at `path` with `case_insensitive = false` and
`allow_unclosed_class = false` (stricter than `GitignoreBuilder::new`). -/
@[step]
theorem OverrideBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env) :
    OverrideBuilder.new asRefInst path ⦃ (ob : OverrideBuilder) =>
      gitignoreBuilderInvariant env ob.builder ∧
      env.pathBufBytes ob.builder.root = env.pathBytes target ∧
      obGlobs ob = [] ∧
      ob.builder.case_insensitive = false ∧
      ob.builder.allow_unclosed_class = false ⦄ := by
  unfold OverrideBuilder.new
  apply WP.spec_bind (GitignoreBuilder.new_spec asRefInst env path target hAsRef hExt)
  intro builder ⟨hinv, hroot, hglobs, hci, _⟩
  apply WP.spec_bind (GitignoreBuilder.allow_unclosed_class_spec builder false)
  rintro ⟨gb, back⟩ ⟨hgb, hback⟩
  rw [hback, hgb]
  exact (WP.spec_ok _).mpr ⟨hinv, hroot, hglobs, hci, rfl⟩

/-- `overrides::OverrideBuilder::build`: compiles accumulated overrides into a
valid `Override` preserving exact `CompiledGlobSpec`s, ordered globs, and root
path; an empty builder always succeeds. -/
@[step]
theorem OverrideBuilder.build_spec (env : IgnoreEnv) (self : OverrideBuilder)
    (hInv : gitignoreBuilderInvariant env self.builder)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    OverrideBuilder.build self
      ⦃ (res : core.result.Result Override IgnoreError) =>
        match res with
        | .Ok ov =>
          gitignoreInvariant env ov ∧
          env.globSetSpecs ov.set = env.globSetBuilderSpecs self.builder.builder ∧
          env.pathBufBytes ov.root = env.pathBufBytes self.builder.root ∧
          giGlobs ov = obGlobs self
        | .Err _ => ¬ (obGlobs self).isEmpty ⦄ := by
  unfold OverrideBuilder.build
  apply WP.spec_bind (GitignoreBuilder.build_spec env self.builder hInv hExt hPool)
  intro r hr
  cases r with
  | Ok ov =>
    apply WP.spec_bind (try_branch_ok ov)
    intro cf hcf; rw [hcf]
    exact (WP.spec_ok _).mpr hr
  | Err e =>
    apply WP.spec_bind (try_branch_err e)
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = e) e).mpr rfl)
    intro e1 he1; rw [he1]
    exact (WP.spec_ok _).mpr hr

/-- `overrides::OverrideBuilder::add`: adds one override glob via
`GitignoreBuilder::add_line(None, glob)`:
- Comments and blank lines succeed with `self` unchanged;
- Valid rules append exact `(original, actual, is_whitelist, is_only_dir)` with
  `from = none` and exact `CompiledGlobSpec`;
- Invalid globs return `Err (Error.Glob (some orig) msg)`;
- Write-back is branch-specific: on `Ok b`, `back (.Ok ob) = ob` and
  `back (.Err _) = b`; on `Err _`, `∀ r, back r = self`. -/
@[step]
theorem OverrideBuilder.add_spec (env : IgnoreEnv)
    (self : OverrideBuilder) (glob : Str)
    (hInv : gitignoreBuilderInvariant env self.builder)
    (hUtf8 : env.strIsValidUtf8 glob)
    (hCap : (obGlobs self).length < Usize.max)
    (hExt : IgnoreExtBundle env) :
    OverrideBuilder.add self glob
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        match compileGiLinePure env.globCompiles self.builder.case_insensitive
                self.builder.allow_unclosed_class (env.strText glob) with
        | .skip =>
          res = .Ok self ∧
          (∀ ob, back (.Ok ob) = ob) ∧
          (∀ e, back (.Err e) = self)
        | .added r spec =>
          ∃ b, res = .Ok b ∧
            gitignoreBuilderInvariant env b.builder ∧
            b.builder.root = self.builder.root ∧
            b.builder.case_insensitive = self.builder.case_insensitive ∧
            b.builder.allow_unclosed_class = self.builder.allow_unclosed_class ∧
            env.globSetBuilderSpecs b.builder.builder =
              env.globSetBuilderSpecs self.builder.builder ++ [spec] ∧
            (∃ g, obGlobs b = obGlobs self ++ [g] ∧
              g.original = r.original ∧
              g.actual = r.actual ∧
              g.«from» = none ∧
              g.is_whitelist = r.isWhitelist ∧
              g.is_only_dir = r.isOnlyDir) ∧
            (∀ ob, back (.Ok ob) = ob) ∧
            (∀ e, back (.Err e) = b)
        | .globErr orig =>
          (∃ msg, res = .Err (.Glob (some orig) msg)) ∧
          (∀ r, back r = self) ⦄ := by
  unfold OverrideBuilder.add
  apply WP.spec_bind (GitignoreBuilder.add_line_spec env self.builder none glob hInv hUtf8 hCap hExt)
  rintro ⟨r, add_back⟩ hadd
  cases hcomp : compileGiLinePure env.globCompiles self.builder.case_insensitive
      self.builder.allow_unclosed_class (env.strText glob) with
  | skip =>
    rw [hcomp] at hadd
    rcases hadd with ⟨hr, hbk_ok, _⟩
    rw [hr]
    have hgb : add_back (.Ok self.builder) = self.builder := hbk_ok self.builder
    apply (WP.spec_ok _).mpr
    refine ⟨by rw [hgb], fun ob => rfl, fun e => by rw [hgb]⟩
  | added rule spec =>
    rw [hcomp] at hadd
    rcases hadd with ⟨gb, hr, hinv', hroot', hci', hauc', hspecs', hglobs', hbk_ok, _⟩
    rw [hr]
    have hgb : add_back (.Ok gb) = gb := hbk_ok gb
    apply (WP.spec_ok _).mpr
    refine ⟨{ builder := gb }, by rw [hgb], hinv', hroot', hci', hauc', hspecs', hglobs',
      fun ob => rfl, fun e => by rw [hgb]⟩
  | globErr orig =>
    rw [hcomp] at hadd
    rcases hadd with ⟨⟨msg, hr⟩, hbk⟩
    rw [hr]
    apply (WP.spec_ok _).mpr
    refine ⟨⟨msg, rfl⟩, fun r1 => by rw [hbk]⟩

/-- `overrides::OverrideBuilder::case_insensitive`: updates `case_insensitive`
for subsequent overrides; always returns `Ok` with branch-specific write-back. -/
@[step]
theorem OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        let expected : OverrideBuilder :=
          { builder := { self.builder with case_insensitive := yes } }
        res = .Ok expected ∧
        (∀ ob, back (.Ok ob) = ob) ∧
        (∀ e, back (.Err e) = expected) ⦄ := by
  unfold OverrideBuilder.case_insensitive
  apply WP.spec_bind (GitignoreBuilder.case_insensitive_spec self.builder yes)
  rintro ⟨r, ci_back⟩ ⟨hr, hbk_ok, _⟩
  rw [hr]
  have hgb : ci_back (.Ok { self.builder with case_insensitive := yes }) =
      { self.builder with case_insensitive := yes } :=
    hbk_ok { self.builder with case_insensitive := yes }
  apply (WP.spec_ok _).mpr
  refine ⟨by rw [hgb], fun ob => rfl, fun e => by rw [hgb]⟩

/-- `overrides::OverrideBuilder::allow_unclosed_class`: pure `&mut self`
setter updating `allow_unclosed_class` with identity write-back. -/
@[step]
theorem OverrideBuilder.allow_unclosed_class_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.allow_unclosed_class self yes
      ⦃ (res : OverrideBuilder) (back : OverrideBuilder → OverrideBuilder) =>
        res = { builder := { self.builder with allow_unclosed_class := yes } } ∧
        back = id ⦄ := by
  unfold OverrideBuilder.allow_unclosed_class
  apply WP.spec_bind (GitignoreBuilder.allow_unclosed_class_spec self.builder yes)
  rintro ⟨gb, back⟩ ⟨hgb, hback⟩
  rw [hback, hgb]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

end ignore.overrides
