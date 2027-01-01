import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::process` (`Proofs.GrepCli.Process`)

Covers all public items of `crates/cli/src/process.rs`:
- `CommandError`: `From<io::Error>`, `Into<io::Error>`
- `CommandReaderBuilder`: `new`, `default`, `async_stderr`, `build`
- `CommandReader`: `new`, `close`, `<CommandReader as io::Read>::read`,
  `<CommandReader as Drop>::drop`
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.GrepCli

namespace grep_cli

open process.CommandError.Insts process.CommandReaderBuilder process.CommandReaderBuilder.Insts
open process.CommandReader.Insts core.io.error.Error.Insts
open std.process

/-! ## `CommandError` conversions -/

private theorem commandError_is_empty_spec (ce : process.CommandError) :
    process.CommandError.is_empty ce ⦃ (b : Bool) => b = commandErrorIsEmpty ce ⦄ := by
  unfold process.CommandError.is_empty commandErrorIsEmpty
  cases ce.kind with
  | Io _ => simp
  | Stderr bytes =>
    simp only [alloc.vec.Vec.is_empty, WP.spec_ok]
    cases hval : bytes.val with
    | nil => simp [hval]
    | cons x xs => simp [hval]
private theorem try_branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := E) x) ⦃
      (cf : _) => cf = .Continue x ⦄ :=
  (WP.spec_ok _).mpr rfl
private theorem try_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err (T := T) e) ⦃
      (cf : _) => cf = .Break (.Err e) ⦄ :=
  (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `<CommandError as From<io::Error>>::from`**

Wraps an `io::Error` directly as `CommandErrorKind.Io`.
Claim: `exact`. -/
@[step]
theorem process.CommandError.from_io_error_spec (ioerr : IoErr) :
    CoreConvertFromError.from ioerr ⦃ (ce : process.CommandError) =>
      ce = { kind := .Io ioerr } ⦄ := by
  unfold CoreConvertFromError.from; simp

/-- **Spec theorem for `<io::Error as From<CommandError>>::from`**

Returns the inner `io::Error` verbatim for `CommandErrorKind.Io`, and wraps
`CommandErrorKind.Stderr` via `io_err_other` (`opaque-016-grep_cli-io_err_other`),
preserving `ErrorKind::Other` and the `CommandError` payload.
Claim: `conditional` on `IoErrOtherModel`. -/
@[step]
theorem process.CommandError.into_io_error_spec (iv : IoErrView)
    (cmderr : process.CommandError)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    CoreConvertFromCommandError.from cmderr ⦃ (e : IoErr) =>
      match cmderr.kind with
      | .Io ioerr => e = ioerr
      | .Stderr _ => iv.kind e = .other ∧ iv.fromCmdErr e = some cmderr ⦄ := by
  unfold CoreConvertFromCommandError.from
  cases hk : cmderr.kind with
  | Io ioerr => simp
  | Stderr bs => exact h_io.2.2.2 cmderr

/-! ## `CommandReaderBuilder` -/

/-- **Spec theorem for `<CommandReaderBuilder as Default>::default`**

Derived `Default` sets `async_stderr` to `false` (note: matches Rust code;
differs from the doc comment on `async_stderr`).
Claim: `exact`. -/
@[step]
theorem process.CommandReaderBuilder.default_spec :
    CoreDefaultDefault.default ⦃ (b : process.CommandReaderBuilder) =>
      b.async_stderr = false ⦄ := by
  unfold CoreDefaultDefault.default core.default.DefaultBool.default; simp

/-- **Spec theorem for `CommandReaderBuilder::new`**

Creates a default builder (`async_stderr = false`).
Claim: `exact`. -/
@[step]
theorem process.CommandReaderBuilder.new_spec :
    process.CommandReaderBuilder.new ⦃ (b : process.CommandReaderBuilder) =>
      b.async_stderr = false ⦄ := by
  unfold process.CommandReaderBuilder.new
  exact process.CommandReaderBuilder.default_spec

/-- **Spec theorem for `CommandReaderBuilder::async_stderr`**

Sets `async_stderr` to `yes` with identity write-back.
Claim: `exact`. -/
@[step]
theorem process.CommandReaderBuilder.async_stderr_spec
    (self : process.CommandReaderBuilder) (yes : Bool) :
    impl.async_stderr self yes ⦃
      ((b', back) : process.CommandReaderBuilder ×
        (process.CommandReaderBuilder → process.CommandReaderBuilder)) =>
      b' = { async_stderr := yes } ∧ ∀ b, back b = b ⦄ := by
  unfold impl.async_stderr; simp

/-- **Spec theorem for `CommandReaderBuilder::build`**

Configures piped stdout/stderr on `command` (constraining BOTH forward pipe
updates and backward write-back via `CommandConfigModel cv chv` without
assuming any blocking `wait`/`read`/`drain`/`join` operations), spawns the
configured command according to `cv.spawnRes cmd'`, and either wraps the exact
spawn `io::Error` into `CommandErrorKind.Io` or returns a valid `CommandReader`
whose `rdr.stderr` holds (sync) or spawns a reader thread on (async) the
originating child's exact `chv.stderrHandle child`, transporting initial
`stdoutBytes`, `stdoutErr`, `canReadStdout`, `waitTerminates`, and `waitRes`.
Requires `threadSpawn` only when `self.async_stderr = true`.
Claim: `conditional` on `CommandConfigModel` and `h_thread` (async only). -/
@[step]
theorem process.CommandReaderBuilder.build_spec
    (cv : CommandView) (chv : ChildView)
    (self : process.CommandReaderBuilder) (command : Command)
    (h_cfg : CommandConfigModel cv chv)
    (h_thread : self.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
          chv.asyncStderr h = chv.syncStderr se ∧
          (chv.stderrTerminates se → chv.joinTerminates h) ⦄) :
    process.CommandReaderBuilder.build self command ⦃
      ((res, cmd') : core.result.Result process.CommandReader process.CommandError × Command) =>
      cv.prog cmd' = cv.prog command ∧
      cv.args cmd' = cv.args command ∧
      cv.stdoutPiped cmd' = true ∧
      cv.stderrPiped cmd' = true ∧
      match res, cv.spawnRes cmd' with
      | .Ok rdr, .Ok child =>
        rdr.eof = false ∧
        chv.hasStdout rdr.child = true ∧
        chv.stderrHandle rdr.child = none ∧
        chv.stdoutBytes rdr.child = chv.stdoutBytes child ∧
        chv.stdoutErr rdr.child = chv.stdoutErr child ∧
        chv.canReadStdout rdr.child = chv.canReadStdout child ∧
        chv.waitTerminates rdr.child = chv.waitTerminates child ∧
        chv.waitRes rdr.child = chv.waitRes child ∧
        CommandReaderValid chv rdr ∧
        ∃ se : ChildStderr,
          chv.stderrHandle child = some se ∧
          match rdr.stderr with
          | .Sync se' => self.async_stderr = false ∧ se' = se
          | .Async (some h) =>
            self.async_stderr = true ∧
            chv.asyncStderr h = chv.syncStderr se ∧
            (chv.stderrTerminates se → chv.joinTerminates h)
          | .Async none => False
      | .Err err, .Err ioe => err = { kind := .Io ioe }
      | _, _ => False ⦄ := by
  rcases h_cfg with ⟨_, _, _, h_piped, h_stdout, h_stderr, h_spawn, h_take_err, _⟩
  unfold process.CommandReaderBuilder.build
  apply WP.spec_bind h_piped
  intro s hs
  apply WP.spec_bind (h_stdout _ command s)
  rintro ⟨c, stdout_back⟩ ⟨hc_prog, hc_args, hc_out, hc_err, hc_back⟩
  apply WP.spec_bind (h_stderr _ c s)
  rintro ⟨c1, stderr_back⟩ ⟨hc1_prog, hc1_args, hc1_out, hc1_err, hc1_back⟩
  apply WP.spec_bind (h_spawn c1)
  rintro ⟨r, c2⟩ ⟨hc2_eq, hr_eq, hspawn_post⟩
  have hcmd_eq : CommandConfigEq cv (stdout_back (stderr_back c2)) c1 := by
    have h1 := hc_back (stderr_back c2)
    have h2 := hc1_back c2
    rcases h1 with ⟨hp1, ha1, ho1, he1, hs1⟩
    rcases h2 with ⟨hp2, ha2, ho2, he2, hs2⟩
    refine ⟨by rw [hp1, hp2, hc2_eq], by rw [ha1, ha2, hc2_eq],
            by rw [ho1, ho2, hc2_eq], by rw [he1, he2, hc2_eq],
            by rw [hs1, hs2, hc2_eq]⟩
  rcases hcmd_eq with ⟨hfp, hfa, hfo, hfe, hfs⟩
  have hprog_fin : cv.prog (stdout_back (stderr_back c2)) = cv.prog command := by
    rw [hfp, hc1_prog, hc_prog]
  have hargs_fin : cv.args (stdout_back (stderr_back c2)) = cv.args command := by
    rw [hfa, hc1_args, hc_args]
  have hout_fin : cv.stdoutPiped (stdout_back (stderr_back c2)) = true := by
    rw [hfo, hc1_out, hc_out, hs]
  have herr_fin : cv.stderrPiped (stdout_back (stderr_back c2)) = true := by
    rw [hfe, hc1_err, hs]
  cases r with
  | Err ioe =>
    apply WP.spec_bind (try_branch_err ioe)
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      CoreConvertFromError.from]
    have hfrom : (do
        let mapped ← ok ({ kind := .Io ioe } : process.CommandError)
        ok (core.result.Result.Err mapped : core.result.Result process.CommandReader process.CommandError)) ⦃
        (r1 : core.result.Result process.CommandReader process.CommandError) =>
        r1 = .Err { kind := .Io ioe } ⦄ := by
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = { kind := .Io ioe })
        ({ kind := .Io ioe } : process.CommandError)).mpr rfl)
      intro mapped hmapped
      rw [hmapped]
      exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hfrom
    intro r1 hr1
    rw [hr1]
    apply (WP.spec_ok _).mpr
    refine ⟨hprog_fin, hargs_fin, hout_fin, herr_fin, ?_⟩
    rw [hfs, ← hr_eq]
  | Ok child =>
    rcases hspawn_post with ⟨hchild_out, hchild_err⟩
    have hchild_out_true : chv.hasStdout child = true := by rw [hchild_out, hc1_out, hc_out, hs]
    have hchild_err_true : (chv.stderrHandle child).isSome = true := by
      simpa [ChildView.hasStderr, hc1_err, hs] using hchild_err
    cases hse : chv.stderrHandle child with
    | none => rw [hse] at hchild_err_true; cases hchild_err_true
    | some se =>
      apply WP.spec_bind (try_branch_ok child)
      intro cf hcf; rw [hcf]
      cases hasync : self.async_stderr with
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (h_take_err child)
        rintro ⟨o, val1⟩ ⟨ho_eq, hv_out, hv_err, hv_bytes, hv_oerr, hv_can, hv_wt, hv_wr⟩
        rw [ho_eq, hse]
        have hunwrap : core.option.Option.unwrap (some se) ⦃ (x : ChildStderr) => x = se ⦄ :=
          (WP.spec_ok _).mpr rfl
        apply WP.spec_bind hunwrap
        intro cs hcs; rw [hcs]
        have hasync_spec : process.StderrReader.async se ⦃ (sr : process.StderrReader) =>
            ∃ h, sr = .Async (some h) ∧ chv.asyncStderr h = chv.syncStderr se ∧
              (chv.stderrTerminates se → chv.joinTerminates h) ⦄ := by
          unfold process.StderrReader.async
          apply WP.spec_bind (h_thread hasync se)
          intro h ⟨hh_eq, hh_term⟩
          apply (WP.spec_ok _).mpr
          exact ⟨h, rfl, hh_eq, hh_term⟩
        apply WP.spec_bind hasync_spec
        rintro stderr ⟨h, rfl, hh_eq, hh_term⟩
        apply (WP.spec_ok _).mpr
        refine ⟨hprog_fin, hargs_fin, hout_fin, herr_fin, ?_⟩
        rw [hfs, ← hr_eq]
        refine ⟨rfl, by rw [hv_out, hchild_out_true], hv_err, hv_bytes, hv_oerr,
          hv_can, hv_wt, hv_wr, ?_, se, hse, trivial, hh_eq, hh_term⟩
        intro _; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (h_take_err child)
        rintro ⟨o, val1⟩ ⟨ho_eq, hv_out, hv_err, hv_bytes, hv_oerr, hv_can, hv_wt, hv_wr⟩
        rw [ho_eq, hse]
        have hunwrap : core.option.Option.unwrap (some se) ⦃ (x : ChildStderr) => x = se ⦄ :=
          (WP.spec_ok _).mpr rfl
        apply WP.spec_bind hunwrap
        intro cs hcs; rw [hcs]
        have hsync_spec : process.StderrReader.sync se ⦃ (sr : process.StderrReader) =>
            sr = .Sync se ⦄ := (WP.spec_ok _).mpr rfl
        apply WP.spec_bind hsync_spec
        intro stderr hsr; rw [hsr]
        apply (WP.spec_ok _).mpr
        refine ⟨hprog_fin, hargs_fin, hout_fin, herr_fin, ?_⟩
        rw [hfs, ← hr_eq]
        refine ⟨rfl, by rw [hv_out, hchild_out_true], hv_err, hv_bytes, hv_oerr,
          hv_can, hv_wt, hv_wr, trivial, se, hse, trivial, rfl⟩

/-! ## `CommandReader` -/

/-- **Spec theorem for `CommandReader::new`**

Builds a synchronous `CommandReader` (`async_stderr = false`) using only
non-blocking `CommandConfigModel cv chv` (no thread spawn and no blocking
operations), preserving configured `prog`/`args`, exact spawn errors, and the
originating child's exact `chv.stderrHandle child` in `rdr.stderr = .Sync se`.
Claim: `conditional` on `CommandConfigModel`. -/
@[step]
theorem process.CommandReader.new_spec
    (cv : CommandView) (chv : ChildView) (command : Command)
    (h_cfg : CommandConfigModel cv chv) :
    process.CommandReader.new command ⦃
      ((res, cmd') : core.result.Result process.CommandReader process.CommandError × Command) =>
      cv.prog cmd' = cv.prog command ∧
      cv.args cmd' = cv.args command ∧
      cv.stdoutPiped cmd' = true ∧
      cv.stderrPiped cmd' = true ∧
      match res, cv.spawnRes cmd' with
      | .Ok rdr, .Ok child =>
        rdr.eof = false ∧
        chv.hasStdout rdr.child = true ∧
        chv.stderrHandle rdr.child = none ∧
        chv.stdoutBytes rdr.child = chv.stdoutBytes child ∧
        chv.stdoutErr rdr.child = chv.stdoutErr child ∧
        chv.canReadStdout rdr.child = chv.canReadStdout child ∧
        chv.waitTerminates rdr.child = chv.waitTerminates child ∧
        chv.waitRes rdr.child = chv.waitRes child ∧
        CommandReaderValid chv rdr ∧
        ∃ se : ChildStderr,
          chv.stderrHandle child = some se ∧ rdr.stderr = .Sync se
      | .Err err, .Err ioe => err = { kind := .Io ioe }
      | _, _ => False ⦄ := by
  unfold process.CommandReader.new
  apply WP.spec_bind process.CommandReaderBuilder.new_spec
  intro crb hcrb
  have hbuild := process.CommandReaderBuilder.build_spec cv chv crb command h_cfg
    (fun h => by rw [hcrb] at h; cases h)
  apply WP.spec_mono hbuild
  rintro ⟨res, cmd'⟩ ⟨hp, ha, ho, he, hmatch⟩
  refine ⟨hp, ha, ho, he, ?_⟩
  cases res with
  | Err err =>
    cases hsp : cv.spawnRes cmd' with
    | Ok _ => rw [hsp] at hmatch; exact False.elim hmatch
    | Err ioe => rw [hsp] at hmatch; exact hmatch
  | Ok rdr =>
    cases hsp : cv.spawnRes cmd' with
    | Err _ => rw [hsp] at hmatch; exact False.elim hmatch
    | Ok child =>
      rw [hsp] at hmatch
      rcases hmatch with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, se, hse, hsr⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, se, hse, ?_⟩
      cases hsr_eq : rdr.stderr with
      | Sync se' =>
        rw [hsr_eq] at hsr
        rw [hsr.2]
      | Async h =>
        rw [hsr_eq] at hsr
        cases h with
        | none => exact False.elim hsr
        | some jh => rw [hcrb] at hsr; cases hsr.1

/-- **Spec theorem for `CommandReader::close` (idempotent when already closed)**

When `chv.hasStdout self.child = false`, `close` is an exact non-blocking no-op
returning `Ok ()` and leaving `self` completely unchanged (`self' = self`),
requiring only `ChildCloseModel chv` (without any blocking termination
assumptions or `Command` config).
Claim: `conditional` on `h_closed` and `ChildCloseModel`. -/
@[step]
theorem process.CommandReader.close_idempotent_spec
    (chv : ChildView) (self : process.CommandReader)
    (h_closed : chv.hasStdout self.child = false)
    (h_close : ChildCloseModel chv) :
    process.CommandReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × process.CommandReader) =>
      self' = self ∧
      chv.hasStdout self'.child = false ∧
      match res with
      | .Ok () => True
      | .Err _ => False ⦄ := by
  unfold process.CommandReader.close
  apply WP.spec_bind (h_close.1 self.child)
  rintro ⟨o, c⟩ ⟨hc_out, _, _, _, ho⟩
  cases o with
  | some _ => rw [h_closed] at ho; cases ho
  | none =>
    rcases ho with ⟨_, hc_eq⟩
    apply (WP.spec_ok _).mpr
    refine ⟨?_, ?_, trivial⟩
    · cases self; dsimp only at hc_eq ⊢; rw [hc_eq]
    · exact hc_out

/-- **Spec theorem for `CommandReader::close` (active stdout)**

For a valid, close-admissible reader (`CommandReaderValid chv self`,
`CommandCloseAdmissible chv self`) with active stdout, drops stdout, reaps the
child via `wait`, transitions to `chv.hasStdout self'.child = false` (so later
calls satisfy `close_idempotent_spec`), and satisfies the single shared
`CommandClosePost chv iv self res self'`.
Claim: `conditional` on `h_active`, `h_valid`, `h_adm`, `ChildCloseModel`,
`HintDropCoreModel`, and `IoErrOtherModel`. -/
@[step]
theorem process.CommandReader.close_active_spec
    (chv : ChildView) (iv : IoErrView)
    (self : process.CommandReader)
    (h_active : chv.hasStdout self.child = true)
    (h_valid : CommandReaderValid chv self)
    (h_adm : CommandCloseAdmissible chv self)
    (h_close : ChildCloseModel chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    process.CommandReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × process.CommandReader) =>
      CommandClosePost chv iv self res self' ⦄ := by
  have _ := h_valid
  rcases h_close with ⟨h_take, h_wait, h_sync, h_join⟩
  rcases h_adm h_active with ⟨h_wterm, h_sterm⟩
  unfold process.CommandReader.close
  apply WP.spec_bind (h_take self.child)
  rintro ⟨o, c⟩ ⟨hc_out, hc_err, hc_wt, hc_wr, ho⟩
  cases o with
  | none => rw [h_active] at ho; cases ho.1
  | some stdout =>
    apply WP.spec_bind (h_hint.2 stdout)
    intro _ _
    have hc_wt' : chv.waitTerminates c := by rw [hc_wt]; exact h_wterm
    apply WP.spec_bind (h_wait c hc_wt')
    rintro ⟨r, c1⟩ ⟨hc1_out, hc1_err, hr_match⟩
    have hc1_out_f : chv.hasStdout c1 = false := by rw [hc1_out, hc_out]
    cases hw : chv.waitRes self.child with
    | Err ioe =>
      rw [hc_wr, hw] at hr_match
      cases r with
      | Ok _ => exact False.elim hr_match
      | Err e1 =>
        apply WP.spec_bind (try_branch_err e1)
        intro cf hcf; rw [hcf]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        have hfr : (do
            let mapped ← ok e1
            ok (core.result.Result.Err mapped : core.result.Result Unit IoErr)) ⦃
            (r1 : core.result.Result Unit IoErr) => r1 = .Err e1 ⦄ := by
          apply WP.spec_bind ((WP.spec_ok (p := fun x => x = e1) e1).mpr rfl)
          intro mapped hmapped; rw [hmapped]; exact (WP.spec_ok _).mpr rfl
        apply WP.spec_bind hfr
        intro r1 hr1
        rw [hr1, hr_match]
        apply (WP.spec_ok _).mpr
        unfold CommandClosePost
        refine ⟨hc1_out_f, rfl, ?_, ?_⟩
        · unfold CommandReaderValid
          cases self.stderr with
          | Sync _ => trivial
          | Async _ => intro h; rw [hc1_out_f] at h; cases h
        · simp [h_active, hw]
    | Ok succ =>
      rw [hc_wr, hw] at hr_match
      cases r with
      | Err _ => exact False.elim hr_match
      | Ok st =>
        apply WP.spec_bind (try_branch_ok st)
        intro cf hcf; rw [hcf]
        apply WP.spec_bind hr_match
        intro b hb
        rw [hb]
        cases succ with
        | true =>
          simp only [↓reduceIte]
          apply (WP.spec_ok _).mpr
          unfold CommandClosePost
          refine ⟨hc1_out_f, rfl, ?_, ?_⟩
          · unfold CommandReaderValid
            cases self.stderr with
            | Sync _ => trivial
            | Async _ => intro h; rw [hc1_out_f] at h; cases h
          · simp [h_active, hw]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsterm' := h_sterm hw
          have hread_end : process.StderrReader.read_to_end self.stderr ⦃
              ((ce, sr) : process.CommandError × process.StderrReader) =>
              match self.stderr with
              | .Sync se => ce = chv.syncStderr se
              | .Async (some h) => ce = chv.asyncStderr h
              | .Async none => False ⦄ := by
            unfold process.StderrReader.read_to_end
            cases hsre : self.stderr with
            | Sync se =>
              rw [hsre] at hsterm'
              apply WP.spec_bind (h_sync se hsterm')
              rintro ⟨ce, se1⟩ hce
              apply (WP.spec_ok _).mpr
              exact hce
            | Async h? =>
              rw [hsre] at hsterm'
              cases h? with
              | none => exact False.elim hsterm'
              | some h =>
                simp only [core.option.Option.take, core.option.Option.expect, ofOption]
                have hexp : ok h ⦃ (x : JoinHandleT process.CommandError) => x = h ⦄ :=
                  (WP.spec_ok _).mpr rfl
                apply WP.spec_bind hexp
                intro h2 hh2; rw [hh2]
                apply WP.spec_bind (h_join h hsterm')
                intro ce hce
                apply (WP.spec_ok _).mpr
                exact hce
          apply WP.spec_bind hread_end
          rintro ⟨err, sr⟩ herr_eq
          have hce_post : ∀ (res : core.result.Result Unit IoErr),
              (if self.eof = false ∧ commandErrorIsEmpty err = true then
                res = .Ok ()
               else
                match res with
                | .Ok () => False
                | .Err e =>
                  match err.kind with
                  | .Io ioe => e = ioe
                  | .Stderr _ => iv.kind e = .other ∧ iv.fromCmdErr e = some err) →
              CommandClosePost chv iv self res { child := c1, stderr := sr, eof := self.eof } := by
            intro res hres
            unfold CommandClosePost
            refine ⟨hc1_out_f, rfl, ?_, ?_⟩
            · unfold CommandReaderValid
              cases sr with
              | Sync _ => trivial
              | Async _ => intro h; rw [hc1_out_f] at h; cases h
            · simp only [h_active, Bool.true_eq_false, ↓reduceIte, hw]
              cases hsre : self.stderr with
              | Sync se =>
                rw [hsre] at herr_eq; dsimp only; rw [← herr_eq]; exact hres
              | Async h? =>
                rw [hsre] at herr_eq
                cases h? with
                | none => exact False.elim herr_eq
                | some h => dsimp only; rw [← herr_eq]; exact hres
          cases heof : self.eof with
          | true =>
            simp only [↓reduceIte]
            apply WP.spec_bind (process.CommandError.into_io_error_spec iv err h_io)
            intro e he
            apply (WP.spec_ok _).mpr
            change CommandClosePost chv iv self (.Err e) { child := c1, stderr := sr, eof := true }
            rw [← heof]
            apply hce_post (.Err e)
            simp only [heof, Bool.true_eq_false, false_and, ↓reduceIte]
            exact he
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (commandError_is_empty_spec err)
            intro b1 hb1
            rw [hb1]
            cases hemp : commandErrorIsEmpty err with
            | true =>
              simp only [↓reduceIte]
              apply (WP.spec_ok _).mpr
              change CommandClosePost chv iv self (.Ok ()) { child := c1, stderr := sr, eof := false }
              rw [← heof]
              apply hce_post (.Ok ())
              simp [heof, hemp]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              apply WP.spec_bind (process.CommandError.into_io_error_spec iv err h_io)
              intro e he
              apply (WP.spec_ok _).mpr
              change CommandClosePost chv iv self (.Err e) { child := c1, stderr := sr, eof := false }
              rw [← heof]
              apply hce_post (.Err e)
              simp only [heof, hemp, Bool.false_eq_true, and_false, ↓reduceIte]
              exact he

/-- **Spec theorem for `<CommandReader as io::Read>::read`**

For any valid `CommandReader` (`CommandReaderValid chv self`) satisfying
read/close admissibility for its state:
- when stdout is already closed (`hasStdout = false`), returns `Ok 0` with
  unchanged reader and buffer;
- when stdout read returns an error `ioe`, surfaces `Err ioe` preserving
  `buf.length`, `self'.eof = self.eof`, and `CommandReaderValid`;
- when stdout yields a legal bounded short read `n > 0` (`ShortReadStep`),
  copies `n` bytes into `buf[0..n]`, preserves untouched tail `buf.drop n`,
  retains unread suffix `(chv.stdoutBytes self.child).drop n`, and preserves
  `hasStdout`, `stderrHandle`, `waitRes`, `stderr`, and `eof`;
- when stdout yields `0` bytes (EOF or zero-length buffer), sets `eof := true`
  and delegates to `CommandClosePost chv iv { self with eof := true }`
  (returning `Ok 0` on `Ok ()` close or surfacing the exact `Err e` close
  error without suppressing or inventing errors).
Claim: `conditional` on `h_valid`, `h_read_adm`, `h_close_adm`,
`ChildReadModel`, `ChildCloseModel`, `HintDropCoreModel`, and
`IoErrOtherModel`. -/
@[step]
theorem process.CommandReader.read_spec
    (chv : ChildView) (iv : IoErrView)
    (self : process.CommandReader) (buf : Slice U8)
    (h_valid : CommandReaderValid chv self)
    (h_read_adm : chv.hasStdout self.child = true → chv.canReadStdout self.child)
    (h_close_adm : ∀ c, chv.hasStdout c = true →
      chv.waitRes c = chv.waitRes self.child →
      chv.waitTerminates c = chv.waitTerminates self.child →
      CommandCloseAdmissible chv { self with child := c, eof := true })
    (h_read : ChildReadModel chv)
    (h_close : ChildCloseModel chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × process.CommandReader × Slice U8) =>
      buf'.val.length = buf.val.length ∧
      CommandReaderValid chv self' ∧
      if chv.hasStdout self.child = false then
        res = .Ok 0#usize ∧ self' = self ∧ buf' = buf
      else
        match chv.stdoutErr self.child with
        | some ioe =>
          res = .Err ioe ∧ self'.eof = self.eof ∧ buf' = buf
        | none =>
          ∃ (rRaw : core.result.Result Usize IoErr) (cMid : Child),
            ShortReadStep (chv.stdoutBytes self.child) none buf rRaw
              (chv.stdoutBytes cMid) buf' ∧
            chv.hasStdout cMid = true ∧
            chv.stderrHandle cMid = chv.stderrHandle self.child ∧
            chv.waitTerminates cMid = chv.waitTerminates self.child ∧
            chv.waitRes cMid = chv.waitRes self.child ∧
            match rRaw with
            | .Err _ => False
            | .Ok n =>
              if n.val = 0 then
                ∃ resClose : core.result.Result Unit IoErr,
                  CommandClosePost chv iv { self with child := cMid, eof := true }
                    resClose self' ∧
                  match resClose with
                  | .Ok () => res = .Ok 0#usize
                  | .Err e => res = .Err e
              else
                res = .Ok n ∧
                self' = { self with child := cMid } ⦄ := by
  unfold AllocIoReadRead.read
  apply WP.spec_bind (h_read self.child buf h_read_adm)
  rintro ⟨o, c, buf1⟩ ⟨hblen, hc_out, hc_err, hc_wt, hc_wr, ho⟩
  cases o with
  | none =>
    rcases ho with ⟨hs_false, hc_eq, hbuf_eq⟩
    apply (WP.spec_ok _).mpr
    have hself_eq : ({ child := c, stderr := self.stderr, eof := self.eof } : process.CommandReader) = self := by
      cases self; dsimp only at hc_eq ⊢; rw [hc_eq]
    refine ⟨hblen, by rw [hself_eq]; exact h_valid, ?_⟩
    simp [hs_false, hself_eq, hbuf_eq]
  | some rRaw =>
    rcases ho with ⟨hs_true, hstep⟩
    have hc_out_true : chv.hasStdout c = true := by rw [hc_out, hs_true]
    have hvalid_c : CommandReaderValid chv { self with child := c } := by
      unfold CommandReaderValid at h_valid ⊢
      cases hsre : self.stderr with
      | Sync _ => trivial
      | Async h? =>
        rw [hsre] at h_valid; dsimp only
        intro _; exact h_valid hs_true
    cases herr : chv.stdoutErr self.child with
    | some ioe =>
      rw [herr] at hstep
      rcases hstep with ⟨_, hr_eq, _, hbuf_eq⟩
      rw [hr_eq]
      apply WP.spec_bind (try_branch_err ioe)
      intro cf hcf; rw [hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      have hfr : (do
          let mapped ← ok ioe
          ok (core.result.Result.Err mapped : core.result.Result Usize IoErr)) ⦃
          (r1 : core.result.Result Usize IoErr) => r1 = .Err ioe ⦄ := by
        apply WP.spec_bind ((WP.spec_ok (p := fun x => x = ioe) ioe).mpr rfl)
        intro mapped hmapped; rw [hmapped]; exact (WP.spec_ok _).mpr rfl
      apply WP.spec_bind hfr
      intro r1 hr1
      rw [hr1]
      apply (WP.spec_ok _).mpr
      refine ⟨hblen, hvalid_c, ?_⟩
      simp [hs_true, hbuf_eq]
    | none =>
      rw [herr] at hstep
      cases rRaw with
      | Err _ => exact False.elim hstep.2
      | Ok n =>
        apply WP.spec_bind (try_branch_ok n)
        intro cf hcf; rw [hcf]
        by_cases hzero : n = 0#usize
        · simp only [hzero, ↓reduceIte]
          have hvalid_eof : CommandReaderValid chv { self with child := c, eof := true } := by
            unfold CommandReaderValid at h_valid ⊢
            cases hsre : self.stderr with
            | Sync _ => trivial
            | Async h? => rw [hsre] at h_valid; dsimp only; intro _; exact h_valid hs_true
          have hadm_eof := h_close_adm c hc_out_true hc_wr hc_wt
          apply WP.spec_bind (process.CommandReader.close_active_spec chv iv
            { child := c, stderr := self.stderr, eof := true } hc_out_true hvalid_eof hadm_eof
            h_close h_hint h_io)
          rintro ⟨resClose, self1⟩ hcp
          have hmap : ∀ rc : core.result.Result Unit IoErr,
              core.result.Result.map
                process.ReadCommandReader.read.closure.Insts.CoreOpsFunctionFnOnceTupleTupleUsize
                rc () ⦃ (r1 : core.result.Result Usize IoErr) =>
                  match rc with
                  | .Ok () => r1 = .Ok 0#usize
                  | .Err e => r1 = .Err e ⦄ := by
            intro rc
            cases rc with
            | Ok u =>
              cases u
              simp only [core.result.Result.map,
                process.ReadCommandReader.read.closure.Insts.CoreOpsFunctionFnOnceTupleTupleUsize.call_once]
              apply WP.spec_bind ((WP.spec_ok (p := fun x => x = 0#usize) 0#usize).mpr rfl)
              intro mapped hm; rw [hm]; exact (WP.spec_ok _).mpr rfl
            | Err e =>
              simp only [core.result.Result.map, WP.spec_ok]
          apply WP.spec_bind (hmap resClose)
          intro r1 hr1
          apply (WP.spec_ok _).mpr
          refine ⟨hblen, hcp.2.2.1, ?_⟩
          simp only [hs_true, Bool.true_eq_false, ↓reduceIte]
          refine ⟨.Ok n, c, hstep, hc_out_true, hc_err, hc_wt, hc_wr, ?_⟩
          have hnv : n.val = 0 := by rw [hzero]; rfl
          simp only [hnv, ↓reduceIte]
          exact ⟨resClose, hcp, hr1⟩
        · simp only [hzero, ↓reduceIte]
          apply (WP.spec_ok _).mpr
          refine ⟨hblen, hvalid_c, ?_⟩
          simp only [hs_true, Bool.true_eq_false, ↓reduceIte]
          refine ⟨.Ok n, c, hstep, hc_out_true, hc_err, hc_wt, hc_wr, ?_⟩
          have hnv : n.val ≠ 0 := by
            intro hv
            apply hzero
            exact UScalar.eq_of_val_eq hv
          simp only [hnv, ↓reduceIte]
          exact ⟨trivial, trivial⟩

/-- **Spec theorem for `<CommandReader as Drop>::drop`**

Calls `CommandReader::close` on any valid, close-admissible reader
(`CommandReaderValid chv self`, `CommandCloseAdmissible chv self`), preserving
the exact `CommandClosePost chv iv self res self'` state transition (including
`self' = self` when already closed and `chv.hasStdout self'.child = false` on
all exits) and invoking `process::log_warn_err`
(`opaque-021-grep_cli-process-log_warn_err`) without panicking when `res = .Err`.
Note: warning log emission itself is a side effect outside the pure Lean return
model and is explicitly recorded as out of scope.
Claim: `conditional` on `h_valid`, `h_adm`, `ChildCloseModel`,
`HintDropCoreModel`, `IoErrOtherModel`, and `ProcessLogWarnErrContract`. -/
@[step]
theorem process.CommandReader.drop_spec
    (chv : ChildView) (iv : IoErrView)
    (self : process.CommandReader)
    (h_valid : CommandReaderValid chv self)
    (h_adm : CommandCloseAdmissible chv self)
    (h_close : ChildCloseModel chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_warn : ProcessLogWarnErrContract) :
    CoreOpsDropDrop.drop self ⦃ (self' : process.CommandReader) =>
      ∃ res : core.result.Result Unit IoErr,
        CommandClosePost chv iv self res self' ⦄ := by
  unfold CoreOpsDropDrop.drop
  have hclose_all : process.CommandReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × process.CommandReader) =>
      CommandClosePost chv iv self res self' ⦄ := by
    cases hhas : chv.hasStdout self.child with
    | false =>
      apply WP.spec_mono (process.CommandReader.close_idempotent_spec chv self hhas h_close)
      rintro ⟨res, self'⟩ ⟨hself', hout', hok⟩
      unfold CommandClosePost
      refine ⟨hout', by rw [hself'], by rw [hself']; exact h_valid, ?_⟩
      simp only [hhas, ↓reduceIte]
      cases res with
      | Ok u => cases u; exact ⟨rfl, hself'⟩
      | Err _ => exact False.elim hok
    | true =>
      exact process.CommandReader.close_active_spec chv iv self hhas h_valid h_adm h_close h_hint h_io
  apply WP.spec_bind hclose_all
  rintro ⟨r, self1⟩ hcp
  cases r with
  | Ok u =>
    apply (WP.spec_ok _).mpr
    exact ⟨.Ok u, hcp⟩
  | Err e =>
    apply WP.spec_bind (h_warn 249#u32 e)
    intro _ _
    apply (WP.spec_ok _).mpr
    exact ⟨.Err e, hcp⟩

end grep_cli
