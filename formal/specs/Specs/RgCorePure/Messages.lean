import Proofs.RgCorePure.Messages

/-!
# Public Spec Recalls for `rg::messages`

The six global `AtomicBool` switch functions (`messages`, `set_messages`,
`ignore_messages`, `set_ignore_messages`, `errored`, `set_errored`) are
deferred due to Aeneas global-mutable-state erasure.
-/

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Messages

recall rg.messages.escape_path_spec (env : RgEnv) (path : FsPath)
    (h_rep : (platformLossyBytes env.platform (env.pathBytes path)).length ≤ Usize.max)
    (h_fit : pathBytesEscapeFits env.platform (env.pathBytes path))
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      escapedPathPost env path result ⦄

recall rg.messages.stderr_path_spec (env : RgEnv) (path : FsPath)
    (h_rep : env.stderrIsTerm = true →
      (platformLossyBytes env.platform (env.pathBytes path)).length ≤ Usize.max)
    (h_fit : env.stderrIsTerm = true →
      pathBytesEscapeFits env.platform (env.pathBytes path))
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (h_fs : RgFsEnvSortModel env) :
    stderr_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      if env.stderrIsTerm then
        escapedPathPost env path result
      else
        result = .Borrowed path ⦄

recall rg.messages.escape_error_spec (env : RgEnv) (err : IgnoreErr)
    (h_depth : NativeGrowFitsIsize (errTreeMaxStack err) 64)
    (h_rep : ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_paths : errTreePathsFit env err)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_error err ⦃ (result : IgnoreErr) =>
      escapeErrorTreeRel env err result ⦄

recall rg.messages.escape_error_stack_overflow_spec :
    escape_error (mkDeepDepthErr (Usize.max + 1)) = fail .maximumSizeExceeded

recall rg.messages.stderr_error_spec (env : RgEnv) (err : IgnoreErr)
    (h_depth : env.stderrIsTerm = true →
      NativeGrowFitsIsize (errTreeMaxStack err) 64)
    (h_rep : env.stderrIsTerm = true → ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_paths : env.stderrIsTerm = true → errTreePathsFit env err)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (h_fs : RgFsEnvSortModel env) :
    stderr_error err ⦃ (result : IgnoreErr) =>
      if env.stderrIsTerm then
        escapeErrorTreeRel env err result
      else
        result = err ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'rg.messages.escape_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bytes_to_path_lossy,
 path_to_bytes_lossy,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 grep_printer.util.replace_controls,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 alloc.borrow.Cow.into_owned,
 core.io.error.Error,
 core.num.error.ParseIntError,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,
 std.path.PathBuf.Insts.CoreBorrowBorrowPath.borrow]
-/
#guard_msgs in
#print axioms rg.messages.escape_path_spec

/--
info: 'rg.messages.stderr_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bytes_to_path_lossy,
 path_to_bytes_lossy,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 grep_printer.util.replace_controls,
 ignore.walk.DirEntry,
 std.env.current_exe,
 std.env.var_os,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 alloc.borrow.Cow.into_owned,
 core.io.error.Error,
 core.num.error.ParseIntError,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.File.open,
 std.fs.Metadata.accessed,
 std.fs.Metadata.created,
 std.fs.Metadata.modified,
 std.io.stdio.Stderr,
 std.io.stdio.stderr,
 std.path.Path.metadata,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreBorrowBorrowPath.borrow,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms rg.messages.stderr_path_spec

/--
info: 'rg.messages.escape_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bytes_to_path_lossy,
 path_to_bytes_lossy,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 grep_printer.util.replace_controls,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.path.StripPrefixError,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 alloc.borrow.Cow.into_owned,
 alloc.vec.Vec.pop,
 core.io.error.Error,
 core.num.error.ParseIntError,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.path.Path.new,
 std.path.Path.starts_with,
 std.path.Path.strip_prefix,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,
 std.path.PathBuf.Insts.CoreBorrowBorrowPath.borrow,
 std.path.PathBuf.Insts.CoreCmpPartialEqPath.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref]
-/
#guard_msgs in
#print axioms rg.messages.escape_error_spec

/--
info: 'rg.messages.escape_error_stack_overflow_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bytes_to_path_lossy,
 path_to_bytes_lossy,
 grep_printer.util.replace_controls,
 std.path.Path,
 std.path.PathBuf,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 alloc.borrow.Cow.into_owned,
 alloc.vec.Vec.pop,
 core.io.error.Error,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,
 std.path.PathBuf.Insts.CoreBorrowBorrowPath.borrow,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref]
-/
#guard_msgs in
#print axioms rg.messages.escape_error_stack_overflow_spec

/--
info: 'rg.messages.stderr_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bytes_to_path_lossy,
 path_to_bytes_lossy,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 grep_printer.util.replace_controls,
 ignore.walk.DirEntry,
 std.env.current_exe,
 std.env.var_os,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.path.StripPrefixError,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 alloc.borrow.Cow.into_owned,
 alloc.vec.Vec.pop,
 core.io.error.Error,
 core.num.error.ParseIntError,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.File.open,
 std.fs.Metadata.accessed,
 std.fs.Metadata.created,
 std.fs.Metadata.modified,
 std.io.stdio.Stderr,
 std.io.stdio.stderr,
 std.path.Path.metadata,
 std.path.Path.new,
 std.path.Path.starts_with,
 std.path.Path.strip_prefix,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreBorrowBorrowPath.borrow,
 std.path.PathBuf.Insts.CoreCmpPartialEqPath.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms rg.messages.stderr_error_spec

-- === End axiom guards ===

end Specs.RgCorePure.Messages
