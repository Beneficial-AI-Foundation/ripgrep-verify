import Proofs.GrepCli.Process

/-!
# Public API Specification Restatements for `grep_cli::process` (`Specs.GrepCli.Process`)

Restates every theorem declared in `Proofs.GrepCli.Process` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.GrepCli

namespace grep_cli

open process.CommandError.Insts process.CommandReaderBuilder process.CommandReaderBuilder.Insts
open process.CommandReader.Insts core.io.error.Error.Insts
open std.process

recall process.CommandError.from_io_error_spec (ioerr : IoErr) :
  CoreConvertFromError.from ioerr ⦃ (ce : process.CommandError) =>
    ce = { kind := .Io ioerr } ⦄

recall process.CommandError.into_io_error_spec (cmderr : process.CommandError)
  (h_io : IoErrOtherContract) :
  CoreConvertFromCommandError.from cmderr ⦃ (e : IoErr) =>
    match cmderr.kind with
    | .Io ioerr => e = ioerr
    | .Stderr _ => True ⦄

recall process.CommandReaderBuilder.default_spec :
  CoreDefaultDefault.default ⦃ (b : process.CommandReaderBuilder) =>
    b.async_stderr = false ⦄

recall process.CommandReaderBuilder.new_spec :
  process.CommandReaderBuilder.new ⦃ (b : process.CommandReaderBuilder) =>
    b.async_stderr = false ⦄

recall process.CommandReaderBuilder.async_stderr_spec
  (self : process.CommandReaderBuilder) (yes : Bool) :
  impl.async_stderr self yes ⦃
    (res : process.CommandReaderBuilder ×
      (process.CommandReaderBuilder → process.CommandReaderBuilder)) =>
    res.1 = { async_stderr := yes } ∧ ∀ b, res.2 b = b ⦄

recall process.CommandReaderBuilder.build_spec
  (self : process.CommandReaderBuilder) (command : Command)
  (spawnOk : Bool)
  (h_piped : Stdio.piped ⦃ _ => True ⦄)
  (h_stdout : ∀ (inst : core.convert.Into Stdio Stdio) c s,
    Command.stdout inst c s ⦃ _ => True ⦄)
  (h_stderr : ∀ (inst : core.convert.Into Stdio Stdio) c s,
    Command.stderr inst c s ⦃ _ => True ⦄)
  (h_spawn : ∀ c, Command.spawn c ⦃ p =>
    match p.1 with
    | .Ok child =>
      spawnOk = true ∧
      process.child_take_stderr child ⦃ q => ∃ se, q.1 = some se ⦄
    | .Err _ => spawnOk = false ⦄)
  (h_thread : ∀ {F T : Type} (inst : FnOnce F Unit T) (f : F),
    threadSpawn inst f ⦃ _ => True ⦄) :
  process.CommandReaderBuilder.build self command ⦃
    (res : core.result.Result process.CommandReader process.CommandError × Command) =>
    match res.1 with
    | .Ok rdr =>
      spawnOk = true ∧
      rdr.eof = false ∧
      (match rdr.stderr with
       | .Async (some _) => self.async_stderr = true
       | .Async none => False
       | .Sync _ => self.async_stderr = false)
    | .Err err =>
      spawnOk = false ∧ ∃ ioe, err = { kind := .Io ioe } ⦄

recall process.CommandReader.new_spec (command : Command) (spawnOk : Bool)
  (h_piped : Stdio.piped ⦃ _ => True ⦄)
  (h_stdout : ∀ (inst : core.convert.Into Stdio Stdio) c s,
    Command.stdout inst c s ⦃ _ => True ⦄)
  (h_stderr : ∀ (inst : core.convert.Into Stdio Stdio) c s,
    Command.stderr inst c s ⦃ _ => True ⦄)
  (h_spawn : ∀ c, Command.spawn c ⦃ p =>
    match p.1 with
    | .Ok child =>
      spawnOk = true ∧
      process.child_take_stderr child ⦃ q => ∃ se, q.1 = some se ⦄
    | .Err _ => spawnOk = false ⦄)
  (h_thread : ∀ {F T : Type} (inst : FnOnce F Unit T) (f : F),
    threadSpawn inst f ⦃ _ => True ⦄) :
  process.CommandReader.new command ⦃
    (res : core.result.Result process.CommandReader process.CommandError × Command) =>
    match res.1 with
    | .Ok rdr =>
      spawnOk = true ∧ rdr.eof = false ∧
      (match rdr.stderr with | .Sync _ => True | .Async _ => False)
    | .Err err =>
      spawnOk = false ∧ ∃ ioe, err = { kind := .Io ioe } ⦄

recall process.CommandReader.close_idempotent_spec (self : process.CommandReader)
  (h_none : process.child_take_stdout self.child ⦃ p => p.1 = none ⦄) :
  process.CommandReader.close self ⦃
    (res : core.result.Result Unit IoErr × process.CommandReader) =>
    match res.1 with
    | .Ok () => True
    | .Err _ => False ⦄

recall process.CommandReader.close_active_spec (self : process.CommandReader)
  (waitOk exitSucc stderrEmpty : Bool)
  (h_drop : ∀ s : ChildStdout, core.mem.drop s ⦃ _ => True ⦄)
  (h_some : process.child_take_stdout self.child ⦃ p =>
    ∃ so, p.1 = some so ∧
    Child.wait p.2 ⦃ w =>
      match w.1 with
      | .Ok st => waitOk = true ∧ ExitStatus.success st ⦃ b => b = exitSucc ⦄
      | .Err _ => waitOk = false ⦄ ⦄)
  (h_stderr_sync : ∀ se, process.stderr_to_command_error se ⦃ q =>
    (match q.1.kind with | .Stderr v => v.val.isEmpty | .Io _ => false) = stderrEmpty ⦄)
  (h_stderr_async : ∀ h, process.join_stderr_handle h ⦃ ce =>
    (match ce.kind with | .Stderr v => v.val.isEmpty | .Io _ => false) = stderrEmpty ⦄)
  (h_handle_present : match self.stderr with | .Async h => h.isSome | .Sync _ => True)
  (h_io : IoErrOtherContract) :
  process.CommandReader.close self ⦃
    (res : core.result.Result Unit IoErr × process.CommandReader) =>
    match res.1 with
    | .Ok () => waitOk = true ∧ (exitSucc = true ∨ (self.eof = false ∧ stderrEmpty = true))
    | .Err _ => waitOk = false ∨ (exitSucc = false ∧ (self.eof = true ∨ stderrEmpty = false)) ⦄

recall process.CommandReader.read_spec (self : process.CommandReader) (buf : Slice U8)
  (h_read : ChildReadStdoutContract)
  (h_close_ok : ∀ rdr : process.CommandReader, rdr.eof = true →
    process.CommandReader.close rdr ⦃ _ => True ⦄) :
  AllocIoReadRead.read self buf ⦃
    (res : core.result.Result Usize IoErr ×
      process.CommandReader × Slice U8) =>
    res.2.2.val.length = buf.val.length ∧
    match res.1 with
    | .Ok n => n.val ≤ buf.val.length
    | .Err _ => True ⦄

end grep_cli
