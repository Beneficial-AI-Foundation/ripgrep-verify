import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Haystack Selection & Path Specifications (`rg::haystack`)

Pure return-value specifications for `HaystackBuilder` and `Haystack`, using
the coherent walker and `FileType` model (`CoherentDirEntry`, `RgDirEntryModel`)
and component-wise POSIX/Rust path model (`RgPathModel`).

## Stderr Emission & Logging Domain
Pure return-value assumptions for `emit_haystack_err` (`err_message!`),
`emit_haystack_ignore` (`ignore_message!`), and `log_haystack_ignored`
(`log::debug!`) are scoped strictly to **disabled emission OR successful stderr
writes** (excluding BOTH `BrokenPipe` `std::process::exit(0)` and other write
error `std::process::exit(2)` exits of `eprintln_locked!`). Side-effect
distinctions (outside the pure Lean return model):
- `emit_haystack_err` (`err_message!`): unconditionally calls `set_errored()`
  (setting global `ERRORED`), then writes to stderr iff `messages()` is true.
- `emit_haystack_ignore` (`ignore_message!`): gated on
  `messages() && ignore_messages()`; does NOT set `ERRORED`.
- `log_haystack_ignored` (`log::debug!`): diagnostic log only; does NOT set
  `ERRORED`.
-/

open Aeneas Aeneas.Std Result
open rg rg.haystack
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace rg.haystack

/-- **Spec theorem for `HaystackBuilder::new`**

Creates a default `HaystackBuilder` with `strip_dot_prefix = false`.
Claim: `exact`. -/
@[step]
theorem HaystackBuilder.new_spec :
    HaystackBuilder.new ⦃ (result : HaystackBuilder) =>
      result = { strip_dot_prefix := false } ⦄ := by
  unfold HaystackBuilder.new
  simp

/-- **Spec theorem for `HaystackBuilder::strip_dot_prefix`**

Sets `strip_dot_prefix := yes` with identity backward closure.
Claim: `exact`. -/
@[step]
theorem HaystackBuilder.strip_dot_prefix_spec (self : HaystackBuilder) (yes : Bool) :
    HaystackBuilder.impl.strip_dot_prefix self yes
      ⦃ (res : HaystackBuilder) (back : HaystackBuilder → HaystackBuilder) =>
        res = { strip_dot_prefix := yes } ∧ back = id ⦄ := by
  unfold HaystackBuilder.impl.strip_dot_prefix
  rw [WP.spec_ok]
  exact ⟨rfl, rfl⟩

/-- **Spec theorem for `HaystackBuilder::build`**

Returns `some { dent, strip_dot_prefix := self.strip_dot_prefix }` iff
`entryShouldSearch (env.dirView dent)` holds on the coherent walker entry
(mutually exclusive regular-file vs directory classification and fixed `<stdin>`
invariants), and `none` otherwise. Scoped to disabled emission or successful
stderr writes for `emit_haystack_ignore` (`ignore_message!`, no `ERRORED` side
effect) and `log_haystack_ignored`.
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`), `h_map`
(`OptMapOrModel`), `h_emit_ign` (`RgEmitHaystackIgnoreContract`), and `h_log`
(`RgLogHaystackIgnoredContract`). -/
private theorem haystack_is_stdin_aux (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_stdin self ⦃ (result : Bool) =>
      result = (env.dirView self.dent).isStdin ⦄ := by
  unfold Haystack.is_stdin
  exact h_dir.2.1 self.dent

private theorem haystack_is_dir_aux (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_dir self ⦃ (result : Bool) =>
      result = entryIsDir (env.dirView self.dent) ⦄ := by
  unfold Haystack.is_dir
  apply WP.spec_bind (h_dir.2.2.2.1 self.dent)
  intro o ho
  cases hfk : (env.dirView self.dent).fileKind with
  | none =>
    cases o with
    | none => simp [entryIsDir, hfk]
    | some _ => rw [hfk] at ho; exact False.elim ho
  | some k =>
    cases o with
    | none => rw [hfk] at ho; exact False.elim ho
    | some ft =>
      rw [hfk] at ho
      apply WP.spec_bind (h_dir.2.2.2.2.2.2.1 ft)
      intro b hb
      rw [hb, ho]
      cases k with
      | directory => simp [entryIsDir, hfk]
      | regularFile =>
        simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
        apply WP.spec_bind (h_dir.2.2.2.2.1 self.dent)
        intro b1 hb1
        rw [hb1, hfk]
        simp [entryIsDir, hfk]
      | other =>
        simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
        apply WP.spec_bind (h_dir.2.2.2.2.1 self.dent)
        intro b1 hb1
        rw [hb1, hfk]
        simp [entryIsDir, hfk]
      | symlink td =>
        simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
        apply WP.spec_bind (h_dir.2.2.2.2.1 self.dent)
        intro b1 hb1
        rw [hb1, hfk]
        simp only [↓reduceIte]
        apply WP.spec_bind (h_dir.1 self.dent)
        intro p ⟨_, htd⟩
        apply WP.spec_mono (h_dir.2.2.2.2.2.2.2.2 p)
        intro b2 hb2
        rw [hb2, htd td hfk]
        simp [entryIsDir, hfk]

private theorem haystack_is_file_aux (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_map : OptMapOrModel (@rgOptMapOr)) :
    Haystack.is_file self ⦃ (result : Bool) =>
      result = entryIsFile (env.dirView self.dent) ⦄ := by
  unfold Haystack.is_file
  apply WP.spec_bind (h_dir.2.2.2.1 self.dent)
  intro o ho
  have hcb : ∀ ft, o = some ft →
      ∃ y, (Haystack.is_file.closure.Insts.CoreOpsFunctionFnOnceTupleFileTypeBool).call_once () ft
        ⦃ (r : Bool) => r = y ⦄ := by
    intro ft _
    exact ⟨(env.ftKind ft == .regularFile), h_dir.2.2.2.2.2.2.2.1 ft⟩
  apply WP.spec_mono (h_map _ o false () hcb)
  intro res hres
  cases hfk : (env.dirView self.dent).fileKind with
  | none =>
    cases o with
    | none => simp [hres, entryIsFile, hfk]
    | some _ => rw [hfk] at ho; exact False.elim ho
  | some k =>
    cases o with
    | none => rw [hfk] at ho; exact False.elim ho
    | some ft =>
      rw [hfk] at ho
      have hspec1 := h_dir.2.2.2.2.2.2.2.1 ft
      have hboth := WP.spec_and hspec1 hres
      obtain ⟨r, hr1, hr2⟩ := WP.spec_exists hboth
      rw [← hr2, hr1, ho]
      cases k <;> simp [entryIsFile, hfk]

private theorem haystack_is_explicit_aux (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_explicit self ⦃ (result : Bool) =>
      result = entryIsExplicit (env.dirView self.dent) ⦄ := by
  unfold Haystack.is_explicit
  apply WP.spec_bind (haystack_is_stdin_aux env self h_dir)
  intro b hb
  rw [hb]
  cases hst : (env.dirView self.dent).isStdin with
  | true => simp [entryIsExplicit, hst]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (h_dir.2.2.1 self.dent)
    intro i hi
    rw [hi]
    by_cases hd : (env.dirView self.dent).depth = 0#usize
    · simp only [hd, ↓reduceIte]
      apply WP.spec_bind (haystack_is_dir_aux env self h_dir)
      intro b1 hb1
      simp [hb1, entryIsExplicit, hst, hd]
    · have hbeq : ((env.dirView self.dent).depth == 0#usize) = false :=
        beq_false_of_ne hd
      simp [hd, entryIsExplicit, hst, hbeq]

@[step]
theorem HaystackBuilder.build_spec (env : RgEnv) (self : HaystackBuilder)
    (dent : IgnoreDirEntry)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      haystackBuildPost self dent (env.dirView dent) result ⦄ := by
  unfold HaystackBuilder.build
  apply WP.spec_bind (h_dir.2.2.2.2.2.1 dent)
  intro o _
  have herr_step :
      (match o with | none => ok () | some err => emit_haystack_ignore err) ⦃ (_ : Unit) => True ⦄ := by
    cases o with
    | none => simp
    | some err => exact h_emit_ign err
  apply WP.spec_bind herr_step
  intro _ _
  let hs : Haystack := { dent := dent, strip_dot_prefix := self.strip_dot_prefix }
  apply WP.spec_bind (haystack_is_explicit_aux env hs h_dir)
  intro b hb
  rw [hb]
  cases hexp : entryIsExplicit (env.dirView dent) with
  | true =>
    simp [haystackBuildPost, entryShouldSearch, hexp]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (haystack_is_file_aux env hs h_dir h_map)
    intro b1 hb1
    rw [hb1]
    cases hfile : entryIsFile (env.dirView dent) with
    | true =>
      simp [haystackBuildPost, entryShouldSearch, hexp, hfile]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (haystack_is_dir_aux env hs h_dir)
      intro b2 _
      cases b2 with
      | true => simp [haystackBuildPost, entryShouldSearch, hexp, hfile]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (h_log hs)
        intro _ _
        simp [haystackBuildPost, entryShouldSearch, hexp, hfile]

/-- **Spec theorem for `HaystackBuilder::build_from_result`**

Delegates `Ok dent` to `HaystackBuilder::build` (`haystackBuildPost`); emits
`Err err` via `emit_haystack_err` (`err_message!`, which unconditionally sets
global `ERRORED` outside the pure return model) and returns `none`. Scoped to
disabled emission or successful stderr writes (excluding both `exit(0)` and
`exit(2)`).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`), `h_map`
(`OptMapOrModel`), `h_emit_err` (`RgEmitHaystackErrContract`), `h_emit_ign`
(`RgEmitHaystackIgnoreContract`), and `h_log` (`RgLogHaystackIgnoredContract`). -/
@[step]
theorem HaystackBuilder.build_from_result_spec (env : RgEnv)
    (self : HaystackBuilder) (result : CoreResult IgnoreDirEntry IgnoreErr)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_err : RgEmitHaystackErrContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent => haystackBuildPost self dent (env.dirView dent) out ⦄ := by
  unfold HaystackBuilder.build_from_result
  cases result with
  | Ok dent =>
    exact HaystackBuilder.build_spec env self dent h_dir h_map h_emit_ign h_log
  | Err err =>
    apply WP.spec_bind (h_emit_err err)
    intro _ _
    simp

/-- **Spec theorem for `Haystack::path`**

Returns the entry's path with exact component-wise `./` prefix stripping when
`self.strip_dot_prefix = true` and `pathStripDotSlashComps` yields `some rem`
(discharging `Result::unwrap` safety via `RgPathModel`'s component-wise
`starts_with("./")` / `strip_prefix("./")` law, while preserving `<stdin>` and
paths without leading `./` unchanged).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`) and `h_path`
(`RgPathModel env`). -/
@[step]
theorem Haystack.path_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_path : RgPathModel env) :
    Haystack.path self ⦃ (result : FsPath) =>
      if self.strip_dot_prefix then
        match pathStripDotSlashComps (env.dirView self.dent).pathBytes with
        | some remComps => pathComponents (env.pathBytes result) = remComps
        | none => env.pathBytes result = (env.dirView self.dent).pathBytes
      else
        env.pathBytes result = (env.dirView self.dent).pathBytes ⦄ := by
  unfold Haystack.path
  cases hsd : self.strip_dot_prefix with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_mono (h_dir.1 self.dent)
    intro p ⟨hp, _⟩
    exact hp
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (h_dir.1 self.dent)
    intro p ⟨hp, _⟩
    apply WP.spec_bind (h_path.2.2.2.2.2.2.1 p)
    intro b hb
    rw [hb, hp]
    cases hpc : pathComponents (env.dirView self.dent).pathBytes with
    | nil =>
      simp [pathHasDotSlashPrefix, pathStripDotSlashComps, hpc, hp]
    | cons hd tl =>
      cases hd with
      | curDir =>
        have htrue : pathHasDotSlashPrefix (env.dirView self.dent).pathBytes = true := by
          simp [pathHasDotSlashPrefix, hpc]
        have hst : pathStripDotSlashComps (env.dirView self.dent).pathBytes = some tl := by
          simp [pathStripDotSlashComps, hpc]
        simp only [htrue, hst, ↓reduceIte]
        apply WP.spec_bind (h_path.2.2.2.2.2.2.2 p)
        intro r hr
        rw [hp, hst] at hr
        cases r with
        | Ok p' => simp [core.result.Result.unwrap, hr]
        | Err _ => exact False.elim hr
      | rootDir | parentDir | normal _ =>
        simp [pathHasDotSlashPrefix, pathStripDotSlashComps, hpc, hp]

/-- **Spec theorem for `Haystack::is_stdin`**

Delegates directly to `ignore::walk::DirEntry::is_stdin self.dent`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`ignore::walk::DirEntry::is_stdin`; assumed contract: `h_dir` from
`RgDirEntryModel env` / `ext-rg-ignore`). -/
@[step]
theorem Haystack.is_stdin_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_stdin self ⦃ (result : Bool) =>
      result = (env.dirView self.dent).isStdin ⦄ := by
  unfold Haystack.is_stdin
  exact h_dir.2.1 self.dent

/-- **Spec theorem for `Haystack::is_explicit`**

Returns `entryIsExplicit (env.dirView self.dent)` (true iff `self` is stdin or
has `depth = 0` and is not a directory under the coherent `FileKind` model).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`). -/
@[step]
theorem Haystack.is_explicit_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_explicit self ⦃ (result : Bool) =>
      result = entryIsExplicit (env.dirView self.dent) ⦄ :=
  haystack_is_explicit_aux env self h_dir

/-- **Spec theorem for `Haystack::is_dir`**

Returns `entryIsDir (env.dirView self.dent)` (true iff `self.dent` has
`FileKind.directory`, or `FileKind.symlink true` whose target satisfies
`Path::is_dir`).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`). -/
@[step]
theorem Haystack.is_dir_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_dir self ⦃ (result : Bool) =>
      result = entryIsDir (env.dirView self.dent) ⦄ := by
  unfold Haystack.is_dir
  apply WP.spec_bind (h_dir.2.2.2.1 self.dent)
  intro o ho
  cases hfk : (env.dirView self.dent).fileKind with
  | none =>
    cases o with
    | none => simp [entryIsDir, hfk]
    | some _ => rw [hfk] at ho; exact False.elim ho
  | some k =>
    cases o with
    | none => rw [hfk] at ho; exact False.elim ho
    | some ft =>
      rw [hfk] at ho
      apply WP.spec_bind (h_dir.2.2.2.2.2.2.1 ft)
      intro b hb
      rw [hb, ho]
      cases k with
      | directory => simp [entryIsDir, hfk]
      | regularFile =>
        simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
        apply WP.spec_bind (h_dir.2.2.2.2.1 self.dent)
        intro b1 hb1
        rw [hb1, hfk]
        simp [entryIsDir, hfk]
      | other =>
        simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
        apply WP.spec_bind (h_dir.2.2.2.2.1 self.dent)
        intro b1 hb1
        rw [hb1, hfk]
        simp [entryIsDir, hfk]
      | symlink td =>
        simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
        apply WP.spec_bind (h_dir.2.2.2.2.1 self.dent)
        intro b1 hb1
        rw [hb1, hfk]
        simp only [↓reduceIte]
        apply WP.spec_bind (h_dir.1 self.dent)
        intro p ⟨_, htd⟩
        apply WP.spec_mono (h_dir.2.2.2.2.2.2.2.2 p)
        intro b2 hb2
        rw [hb2, htd td hfk]
        simp [entryIsDir, hfk]

/-- **Spec theorem for `Haystack::is_file`**

Returns `entryIsFile (env.dirView self.dent)` (true iff `self.dent` has
`FileKind.regularFile`, mutually exclusive with `FileKind.directory`).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`) and `h_map`
(`OptMapOrModel`). -/
@[step]
theorem Haystack.is_file_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_map : OptMapOrModel (@rgOptMapOr)) :
    Haystack.is_file self ⦃ (result : Bool) =>
      result = entryIsFile (env.dirView self.dent) ⦄ := by
  unfold Haystack.is_file
  apply WP.spec_bind (h_dir.2.2.2.1 self.dent)
  intro o ho
  have hcb : ∀ ft, o = some ft →
      ∃ y, (Haystack.is_file.closure.Insts.CoreOpsFunctionFnOnceTupleFileTypeBool).call_once () ft
        ⦃ (r : Bool) => r = y ⦄ := by
    intro ft _
    exact ⟨(env.ftKind ft == .regularFile), h_dir.2.2.2.2.2.2.2.1 ft⟩
  apply WP.spec_mono (h_map _ o false () hcb)
  intro res hres
  cases hfk : (env.dirView self.dent).fileKind with
  | none =>
    cases o with
    | none => simp [hres, entryIsFile, hfk]
    | some _ => rw [hfk] at ho; exact False.elim ho
  | some k =>
    cases o with
    | none => rw [hfk] at ho; exact False.elim ho
    | some ft =>
      rw [hfk] at ho
      have hspec1 := h_dir.2.2.2.2.2.2.2.1 ft
      have hboth := WP.spec_and hspec1 hres
      obtain ⟨r, hr1, hr2⟩ := WP.spec_exists hboth
      rw [← hr2, hr1, ho]
      cases k <;> simp [entryIsFile, hfk]

end rg.haystack
