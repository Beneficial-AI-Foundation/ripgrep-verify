import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Process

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
recall process.CommandError.from_io_error_spec (ioerr : IoErr) :
    CoreConvertFromError.from ioerr ⦃ (ce : process.CommandError) =>
      ce = { kind := .Io ioerr } ⦄

/-- **Spec theorem for `<io::Error as From<CommandError>>::from`**

Returns the inner `io::Error` verbatim for `CommandErrorKind.Io`, and wraps
`CommandErrorKind.Stderr` via `io_err_other` (`opaque-016-grep_cli-io_err_other`),
preserving `ErrorKind::Other` and the `CommandError` payload.
Claim: `conditional` on `IoErrOtherModel`. -/
recall process.CommandError.into_io_error_spec (iv : IoErrView)
    (cmderr : process.CommandError)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    CoreConvertFromCommandError.from cmderr ⦃ (e : IoErr) =>
      match cmderr.kind with
      | .Io ioerr => e = ioerr
      | .Stderr _ => iv.kind e = .other ∧ iv.fromCmdErr e = some cmderr ⦄

/-! ## `CommandReaderBuilder` -/

/-- **Spec theorem for `<CommandReaderBuilder as Default>::default`**

Derived `Default` sets `async_stderr` to `false` (note: matches Rust code;
differs from the doc comment on `async_stderr`).
Claim: `exact`. -/
recall process.CommandReaderBuilder.default_spec :
    CoreDefaultDefault.default ⦃ (b : process.CommandReaderBuilder) =>
      b.async_stderr = false ⦄

/-- **Spec theorem for `CommandReaderBuilder::new`**

Creates a default builder (`async_stderr = false`).
Claim: `exact`. -/
recall process.CommandReaderBuilder.new_spec :
    process.CommandReaderBuilder.new ⦃ (b : process.CommandReaderBuilder) =>
      b.async_stderr = false ⦄

/-- **Spec theorem for `CommandReaderBuilder::async_stderr`**

Sets `async_stderr` to `yes` with identity write-back.
Claim: `exact`. -/
recall process.CommandReaderBuilder.async_stderr_spec
    (self : process.CommandReaderBuilder) (yes : Bool) :
    impl.async_stderr self yes ⦃
      ((b', back) : process.CommandReaderBuilder ×
        (process.CommandReaderBuilder → process.CommandReaderBuilder)) =>
      b' = { async_stderr := yes } ∧ ∀ b, back b = b ⦄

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
recall process.CommandReaderBuilder.build_spec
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
      | _, _ => False ⦄

/-! ## `CommandReader` -/

/-- **Spec theorem for `CommandReader::new`**

Builds a synchronous `CommandReader` (`async_stderr = false`) using only
non-blocking `CommandConfigModel cv chv` (no thread spawn and no blocking
operations), preserving configured `prog`/`args`, exact spawn errors, and the
originating child's exact `chv.stderrHandle child` in `rdr.stderr = .Sync se`.
Claim: `conditional` on `CommandConfigModel`. -/
recall process.CommandReader.new_spec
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
      | _, _ => False ⦄

/-- **Spec theorem for `CommandReader::close` (idempotent when already closed)**

When `chv.hasStdout self.child = false`, `close` is an exact non-blocking no-op
returning `Ok ()` and leaving `self` completely unchanged (`self' = self`),
requiring only `ChildCloseModel chv` (without any blocking termination
assumptions or `Command` config).
Claim: `conditional` on `h_closed` and `ChildCloseModel`. -/
recall process.CommandReader.close_idempotent_spec
    (chv : ChildView) (self : process.CommandReader)
    (h_closed : chv.hasStdout self.child = false)
    (h_close : ChildCloseModel chv) :
    process.CommandReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × process.CommandReader) =>
      self' = self ∧
      chv.hasStdout self'.child = false ∧
      match res with
      | .Ok () => True
      | .Err _ => False ⦄

/-- **Spec theorem for `CommandReader::close` (active stdout)**

For a valid, close-admissible reader (`CommandReaderValid chv self`,
`CommandCloseAdmissible chv self`) with active stdout, drops stdout, reaps the
child via `wait`, transitions to `chv.hasStdout self'.child = false` (so later
calls satisfy `close_idempotent_spec`), and satisfies the single shared
`CommandClosePost chv iv self res self'`.
Claim: `conditional` on `h_active`, `h_valid`, `h_adm`, `ChildCloseModel`,
`HintDropCoreModel`, and `IoErrOtherModel`. -/
recall process.CommandReader.close_active_spec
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
      CommandClosePost chv iv self res self' ⦄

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
recall process.CommandReader.read_spec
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
                self' = { self with child := cMid } ⦄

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
recall process.CommandReader.drop_spec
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
        CommandClosePost chv iv self res self' ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_cli.process.CommandError.from_io_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms process.CommandError.from_io_error_spec

/--
info: 'grep_cli.process.CommandError.into_io_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.str.Str.is_empty,
 core.str.Str.trim,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms process.CommandError.into_io_error_spec

/--
info: 'grep_cli.process.CommandReaderBuilder.default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms process.CommandReaderBuilder.default_spec

/--
info: 'grep_cli.process.CommandReaderBuilder.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms process.CommandReaderBuilder.new_spec

/--
info: 'grep_cli.process.CommandReaderBuilder.async_stderr_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms process.CommandReaderBuilder.async_stderr_spec

/--
info: 'grep_cli.process.CommandReaderBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 process.child_take_stderr,
 process.child_take_stdout,
 process.stderr_to_command_error,
 std.path.Path,
 std.path.PathBuf,
 Child,
 ChildStderr,
 ChildStdout,
 Command,
 Stdio,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 Command.arg,
 Command.args,
 Command.new,
 Command.spawn,
 Command.stderr,
 Command.stdout,
 Stdio.piped,
 std.thread.functions.spawn,
 std.thread.join_handle.JoinHandle,
 std.path.Path.Insts.CoreConvertAsRefOsStr.as_ref,
 std.path.PathBuf.Insts.CoreConvertAsRefOsStr.as_ref,
 std.ffi.os_str.OsString.Insts.CoreConvertAsRefOsStr.as_ref]
-/
#guard_msgs in
#print axioms process.CommandReaderBuilder.build_spec

/--
info: 'grep_cli.process.CommandReader.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 process.child_take_stderr,
 process.child_take_stdout,
 process.stderr_to_command_error,
 std.path.Path,
 std.path.PathBuf,
 Child,
 ChildStderr,
 ChildStdout,
 Command,
 Stdio,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 Command.arg,
 Command.args,
 Command.new,
 Command.spawn,
 Command.stderr,
 Command.stdout,
 Stdio.piped,
 std.thread.functions.spawn,
 std.thread.join_handle.JoinHandle,
 std.path.Path.Insts.CoreConvertAsRefOsStr.as_ref,
 std.path.PathBuf.Insts.CoreConvertAsRefOsStr.as_ref,
 std.ffi.os_str.OsString.Insts.CoreConvertAsRefOsStr.as_ref]
-/
#guard_msgs in
#print axioms process.CommandReader.new_spec

/--
info: 'grep_cli.process.CommandReader.close_idempotent_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.stderr_to_command_error,
 core.mem.drop,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms process.CommandReader.close_idempotent_spec

/--
info: 'grep_cli.process.CommandReader.close_active_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.stderr_to_command_error,
 core.hint.must_use,
 core.mem.drop,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms process.CommandReader.close_active_spec

/--
info: 'grep_cli.process.CommandReader.read_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_read_stdout,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.stderr_to_command_error,
 core.hint.must_use,
 core.mem.drop,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms process.CommandReader.read_spec

/--
info: 'grep_cli.process.CommandReader.drop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.log_warn_err,
 process.stderr_to_command_error,
 core.hint.must_use,
 core.mem.drop,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms process.CommandReader.drop_spec

-- === End axiom guards ===

end grep_cli
