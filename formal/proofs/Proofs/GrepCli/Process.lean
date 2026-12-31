import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::process` (`Proofs.GrepCli.Process`)

Covers all public items of `crates/cli/src/process.rs`:
- `CommandError`: `From<io::Error>`, `Into<io::Error>`
- `CommandReaderBuilder`: `new`, `default`, `async_stderr`, `build`
- `CommandReader`: `new`, `close`, `<CommandReader as io::Read>::read`
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.GrepCli

namespace grep_cli

open process.CommandError.Insts process.CommandReaderBuilder process.CommandReaderBuilder.Insts
open process.CommandReader.Insts core.io.error.Error.Insts
open std.process

/-! ## `CommandError` conversions -/

/-- **Spec theorem for `<CommandError as From<io::Error>>::from`**

Wraps an `io::Error` directly as `CommandErrorKind.Io`.
Claim: `exact`. -/
@[step]
theorem process.CommandError.from_io_error_spec (ioerr : IoErr) :
    CoreConvertFromError.from ioerr ⦃ (ce : process.CommandError) =>
      ce = { kind := .Io ioerr } ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as From<CommandError>>::from`**

Returns the inner `io::Error` verbatim for `CommandErrorKind.Io`, and wraps
`CommandErrorKind.Stderr` via `io_err_other` (`opaque-016-grep_cli-io_err_other`).
Claim: `conditional` on `IoErrOtherContract`. -/
@[step]
theorem process.CommandError.into_io_error_spec (cmderr : process.CommandError)
    (h_io : IoErrOtherContract) :
    CoreConvertFromCommandError.from cmderr ⦃ (e : IoErr) =>
      match cmderr.kind with
      | .Io ioerr => e = ioerr
      | .Stderr _ => True ⦄ := by
  sorry

/-! ## `CommandReaderBuilder` -/

/-- **Spec theorem for `<CommandReaderBuilder as Default>::default`**

Derived `Default` sets `async_stderr` to `false` (note: differs from the Rust
doc comment on `async_stderr`, which states it is enabled by default).
Claim: `exact`. -/
@[step]
theorem process.CommandReaderBuilder.default_spec :
    CoreDefaultDefault.default ⦃ (b : process.CommandReaderBuilder) =>
      b.async_stderr = false ⦄ := by
  sorry

/-- **Spec theorem for `CommandReaderBuilder::new`**

Creates a default builder (`async_stderr = false`).
Claim: `exact`. -/
@[step]
theorem process.CommandReaderBuilder.new_spec :
    process.CommandReaderBuilder.new ⦃ (b : process.CommandReaderBuilder) =>
      b.async_stderr = false ⦄ := by
  sorry

/-- **Spec theorem for `CommandReaderBuilder::async_stderr`**

Sets `async_stderr` to `yes` with identity write-back.
Claim: `exact`. -/
@[step]
theorem process.CommandReaderBuilder.async_stderr_spec
    (self : process.CommandReaderBuilder) (yes : Bool) :
    impl.async_stderr self yes ⦃
      (res : process.CommandReaderBuilder ×
        (process.CommandReaderBuilder → process.CommandReaderBuilder)) =>
      res.1 = { async_stderr := yes } ∧ ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `CommandReaderBuilder::build`**

Configures piped stdout/stderr on `command`, spawns the child process, and
either wraps a spawn `io::Error` into `CommandErrorKind.Io` or returns a
`CommandReader` with `eof = false` and `Async`/`Sync` stderr reader matching
`self.async_stderr`.
Claim: `conditional` on the child spawn, `child_take_stderr` (`opaque-029`),
and thread-spawn contracts. -/
@[step]
theorem process.CommandReaderBuilder.build_spec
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
        spawnOk = false ∧ ∃ ioe, err = { kind := .Io ioe } ⦄ := by
  sorry

/-! ## `CommandReader` -/

/-- **Spec theorem for `CommandReader::new`**

Builds a `CommandReader` using the default `CommandReaderBuilder`
(`async_stderr = false`).
Claim: `conditional` on the child spawn and `child_take_stderr` contracts. -/
@[step]
theorem process.CommandReader.new_spec (command : Command) (spawnOk : Bool)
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
        spawnOk = false ∧ ∃ ioe, err = { kind := .Io ioe } ⦄ := by
  sorry

/-- **Spec theorem for `CommandReader::close` (idempotent when already closed)**

When `child.stdout` has already been taken (`none`), `close` is a no-op
returning `Ok ()` without waiting on the child process again.
Claim: `conditional` on `h_none`. -/
@[step]
theorem process.CommandReader.close_idempotent_spec (self : process.CommandReader)
    (h_none : process.child_take_stdout self.child ⦃ p => p.1 = none ⦄) :
    process.CommandReader.close self ⦃
      (res : core.result.Result Unit IoErr × process.CommandReader) =>
      match res.1 with
      | .Ok () => True
      | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `CommandReader::close` (active stdout)**

Drops stdout and reaps the child: returns `Ok ()` when exit status succeeds or
when `!self.eof` and captured stderr is empty (broken-pipe suppression);
returns `Err` when `wait` fails or when the process exits nonzero with either
EOF reached or non-empty stderr.
Claim: `conditional` on `h_some`, `h_wait`, `StderrToCommandErrorContract`,
`JoinStderrHandleContract`, `IoErrOtherContract`, and `h_drop`. -/
@[step]
theorem process.CommandReader.close_active_spec (self : process.CommandReader)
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
      | .Err _ =>
        waitOk = false ∨
        (exitSucc = false ∧ (self.eof = true ∨ stderrEmpty = false)) ⦄ := by
  sorry

/-- **Spec theorem for `<CommandReader as io::Read>::read`**

Returns `Ok 0` when stdout is already closed; reads up to `buf.length` bytes
preserving buffer length; on `0` bytes sets `eof := true` and closes the child
process, surfacing any `close` error.
Claim: `conditional` on `ChildReadStdoutContract` (`opaque-031`) and the
`close` boundary contracts. -/
@[step]
theorem process.CommandReader.read_spec (self : process.CommandReader) (buf : Slice U8)
    (h_read : ChildReadStdoutContract)
    (h_close_ok : ∀ rdr : process.CommandReader, rdr.eof = true →
      process.CommandReader.close rdr ⦃ _ => True ⦄) :
    AllocIoReadRead.read self buf ⦃
      (res : core.result.Result Usize IoErr ×
        process.CommandReader × Slice U8) =>
      res.2.2.val.length = buf.val.length ∧
      match res.1 with
      | .Ok n => n.val ≤ buf.val.length
      | .Err _ => True ⦄ := by
  sorry

end grep_cli
