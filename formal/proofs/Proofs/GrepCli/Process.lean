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
  sorry

/-! ## `CommandReaderBuilder` -/

/-- **Spec theorem for `<CommandReaderBuilder as Default>::default`**

Derived `Default` sets `async_stderr` to `false` (note: matches Rust code;
differs from the doc comment on `async_stderr`).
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
      ((b', back) : process.CommandReaderBuilder ×
        (process.CommandReaderBuilder → process.CommandReaderBuilder)) =>
      b' = { async_stderr := yes } ∧ ∀ b, back b = b ⦄ := by
  sorry

/-- **Spec theorem for `CommandReaderBuilder::build`**

Configures piped stdout/stderr on `command` (preserving `prog` and `args`),
spawns the configured command according to its per-command `cv.spawnRes`,
and either wraps the exact spawn `io::Error` into `CommandErrorKind.Io` or
returns a valid `CommandReader` (`CommandReaderValid chv rdr`, `eof = false`,
active stdout, and `Async (some h)` iff `self.async_stderr = true`).
Requires `threadSpawn` only when `self.async_stderr = true`.
Claim: `conditional` on `ProcessBoundaryModel` and `h_thread` (async only). -/
@[step]
theorem process.CommandReaderBuilder.build_spec
    (cv : CommandView) (chv : ChildView)
    (self : process.CommandReaderBuilder) (command : Command)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_thread : self.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
            chv.asyncStderr h = chv.syncStderr se ⦄) :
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
        chv.hasStderr rdr.child = false ∧
        chv.stdoutBytes rdr.child = chv.stdoutBytes child ∧
        chv.waitRes rdr.child = chv.waitRes child ∧
        CommandReaderValid chv rdr ∧
        (match rdr.stderr with
         | .Async (some _) => self.async_stderr = true
         | .Async none => False
         | .Sync _ => self.async_stderr = false)
      | .Err err, .Err ioe => err = { kind := .Io ioe }
      | _, _ => False ⦄ := by
  sorry

/-! ## `CommandReader` -/

/-- **Spec theorem for `CommandReader::new`**

Builds a synchronous `CommandReader` (`async_stderr = false`) without requiring
thread spawning, preserving configured command `prog`/`args`, exact spawn
errors, and `CommandReaderValid chv rdr`.
Claim: `conditional` on `ProcessBoundaryModel`. -/
@[step]
theorem process.CommandReader.new_spec
    (cv : CommandView) (chv : ChildView) (command : Command)
    (h_proc : ProcessBoundaryModel cv chv) :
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
        chv.hasStderr rdr.child = false ∧
        chv.stdoutBytes rdr.child = chv.stdoutBytes child ∧
        chv.waitRes rdr.child = chv.waitRes child ∧
        CommandReaderValid chv rdr ∧
        (match rdr.stderr with | .Sync _ => True | .Async _ => False)
      | .Err err, .Err ioe => err = { kind := .Io ioe }
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `CommandReader::close` (idempotent when already closed)**

When `chv.hasStdout self.child = false`, `close` is an exact no-op returning
`Ok ()` and leaving `self` completely unchanged (`self' = self`, preserving
`chv.hasStdout self'.child = false`).
Claim: `conditional` on `h_closed` and `ProcessBoundaryModel`. -/
@[step]
theorem process.CommandReader.close_idempotent_spec
    (cv : CommandView) (chv : ChildView) (self : process.CommandReader)
    (h_closed : chv.hasStdout self.child = false)
    (h_proc : ProcessBoundaryModel cv chv) :
    process.CommandReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × process.CommandReader) =>
      self' = self ∧
      chv.hasStdout self'.child = false ∧
      match res with
      | .Ok () => True
      | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `CommandReader::close` (active stdout)**

For a valid reader (`CommandReaderValid chv self`) with active stdout
(`chv.hasStdout self.child = true`), drops stdout, reaps the child via `wait`,
marks stdout closed in the post-state (`chv.hasStdout self'.child = false`, so
subsequent `close` calls satisfy `close_idempotent_spec`), and classifies the
exact result from `chv.waitRes self.child`, `self.eof`, and the active stderr
variant's `CommandError` (suppressing nonzero exit only when `!self.eof` and
stderr is empty).
Claim: `conditional` on `h_active`, `h_valid`, `ProcessBoundaryModel`,
`HintDropCoreModel`, and `IoErrOtherModel`. -/
@[step]
theorem process.CommandReader.close_active_spec
    (cv : CommandView) (chv : ChildView) (iv : IoErrView)
    (self : process.CommandReader)
    (h_active : chv.hasStdout self.child = true)
    (h_valid : CommandReaderValid chv self)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    process.CommandReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × process.CommandReader) =>
      chv.hasStdout self'.child = false ∧
      self'.eof = self.eof ∧
      CommandReaderValid chv self' ∧
      match chv.waitRes self.child with
      | .Err ioe => res = .Err ioe
      | .Ok true => res = .Ok ()
      | .Ok false =>
        let ce? : Option process.CommandError :=
          match self.stderr with
          | .Sync se => some (chv.syncStderr se)
          | .Async (some h) => some (chv.asyncStderr h)
          | .Async none => none
        match ce? with
        | none => False
        | some ce =>
          if self.eof = false ∧ commandErrorIsEmpty ce = true then
            res = .Ok ()
          else
            match res with
            | .Ok () => False
            | .Err e =>
              match ce.kind with
              | .Io ioe => e = ioe
              | .Stderr _ => iv.kind e = .other ∧ iv.fromCmdErr e = some ce ⦄ := by
  sorry

/-- **Spec theorem for `<CommandReader as io::Read>::read`**

For any valid `CommandReader` (`CommandReaderValid chv self`):
- when stdout is already closed (`hasStdout = false`), returns `Ok 0` with
  unchanged reader and buffer;
- when stdout read returns an error `e`, surfaces `Err e` preserving `buf.length`
  and `CommandReaderValid`;
- when stdout yields `k > 0` bytes (`k = min |stdoutBytes| |buf|`), copies those
  exact `k` bytes into `buf[0..k]`, leaves `buf[k..]` untouched, advances
  `stdoutBytes`, preserves `eof` and `CommandReaderValid`, and returns `Ok k`;
- when stdout yields `0` bytes (EOF or zero-length buffer), sets `eof := true`,
  closes the valid updated reader, preserves `chv.hasStdout self'.child = false`,
  and returns `Ok 0` or the exact `close` error.
Claim: `conditional` on `h_valid`, `ProcessBoundaryModel`, `HintDropCoreModel`,
and `IoErrOtherModel`. -/
@[step]
theorem process.CommandReader.read_spec
    (cv : CommandView) (chv : ChildView) (iv : IoErrView)
    (self : process.CommandReader) (buf : Slice U8)
    (h_valid : CommandReaderValid chv self)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × process.CommandReader × Slice U8) =>
      ReadResultPost buf res buf' ∧
      CommandReaderValid chv self' ∧
      if chv.hasStdout self.child = false then
        res = .Ok 0#usize ∧ self' = self ∧ buf' = buf
      else
        match chv.stdoutErr self.child with
        | some ioe => res = .Err ioe ∧ self'.eof = self.eof
        | none =>
          let k := Nat.min (chv.stdoutBytes self.child).length buf.val.length
          if k = 0 then
            chv.hasStdout self'.child = false ∧
            self'.eof = true ∧
            buf' = buf ∧
            match res with
            | .Ok n => n.val = 0
            | .Err _ => True
          else
            chv.hasStdout self'.child = true ∧
            self'.eof = self.eof ∧
            buf'.val.take k = (chv.stdoutBytes self.child).take k ∧
            buf'.val.drop k = buf.val.drop k ∧
            chv.stdoutBytes self'.child = (chv.stdoutBytes self.child).drop k ∧
            match res with
            | .Ok n => n.val = k
            | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<CommandReader as Drop>::drop`**

Calls `CommandReader::close` on any valid reader (`CommandReaderValid chv self`),
reaping any active child (or acting as a no-op if already closed), calling
`process::log_warn_err` (`opaque-021-grep_cli-process-log_warn_err`) on a
close error without panicking, and returning the closed reader
(`chv.hasStdout self'.child = false`).
Claim: `conditional` on `h_valid`, `ProcessBoundaryModel`, `HintDropCoreModel`,
`IoErrOtherModel`, and `ProcessLogWarnErrContract`. -/
@[step]
theorem process.CommandReader.drop_spec
    (cv : CommandView) (chv : ChildView) (iv : IoErrView)
    (self : process.CommandReader)
    (h_valid : CommandReaderValid chv self)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_warn : ProcessLogWarnErrContract) :
    CoreOpsDropDrop.drop self ⦃ (self' : process.CommandReader) =>
      chv.hasStdout self'.child = false ∧ CommandReaderValid chv self' ⦄ := by
  sorry

end grep_cli
