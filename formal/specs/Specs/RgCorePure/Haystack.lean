import Proofs.RgCorePure.Haystack

open Aeneas Aeneas.Std Result
open rg rg.haystack
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Haystack

recall HaystackBuilder.new_spec :
    HaystackBuilder.new ⦃ (result : HaystackBuilder) =>
      result = { strip_dot_prefix := false } ⦄

recall HaystackBuilder.strip_dot_prefix_spec
    (self : HaystackBuilder) (yes : Bool) :
    HaystackBuilder.impl.strip_dot_prefix self yes
      ⦃ (res : HaystackBuilder) (back : HaystackBuilder → HaystackBuilder) =>
        res = { strip_dot_prefix := yes } ∧ back = id ⦄

recall HaystackBuilder.build_spec (env : RgEnv) (self : HaystackBuilder)
    (dent : IgnoreDirEntry)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      haystackBuildPost self dent (env.dirView dent) result ⦄

recall HaystackBuilder.build_from_result_spec (env : RgEnv)
    (self : HaystackBuilder) (result : CoreResult IgnoreDirEntry IgnoreErr)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_err : RgEmitHaystackErrContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent => haystackBuildPost self dent (env.dirView dent) out ⦄

recall Haystack.path_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_path : RgPathModel env) :
    Haystack.path self ⦃ (result : FsPath) =>
      if self.strip_dot_prefix then
        match pathStripDotSlashComps (env.dirView self.dent).pathBytes with
        | some remComps => pathComponents (env.pathBytes result) = remComps
        | none => env.pathBytes result = (env.dirView self.dent).pathBytes
      else
        env.pathBytes result = (env.dirView self.dent).pathBytes ⦄

recall Haystack.is_stdin_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_stdin self ⦃ (result : Bool) =>
      result = (env.dirView self.dent).isStdin ⦄

recall Haystack.is_explicit_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_explicit self ⦃ (result : Bool) =>
      result = entryIsExplicit (env.dirView self.dent) ⦄

recall Haystack.is_dir_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_dir self ⦃ (result : Bool) =>
      result = entryIsDir (env.dirView self.dent) ⦄

recall Haystack.is_file_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_map : OptMapOrModel (@rgOptMapOr)) :
    Haystack.is_file self ⦃ (result : Bool) =>
      result = entryIsFile (env.dirView self.dent) ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'rg.haystack.HaystackBuilder.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HaystackBuilder.new_spec

/--
info: 'rg.haystack.HaystackBuilder.strip_dot_prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HaystackBuilder.strip_dot_prefix_spec

/--
info: 'rg.haystack.HaystackBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 emit_haystack_ignore,
 log_haystack_ignored,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 ignore.walk.DirEntry.depth,
 ignore.walk.DirEntry.error,
 ignore.walk.DirEntry.file_type,
 ignore.walk.DirEntry.is_stdin,
 ignore.walk.DirEntry.path,
 ignore.walk.DirEntry.path_is_symlink,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.path.Path.is_dir]
-/
#guard_msgs in
#print axioms HaystackBuilder.build_spec

/--
info: 'rg.haystack.HaystackBuilder.build_from_result_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 emit_haystack_err,
 emit_haystack_ignore,
 log_haystack_ignored,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 ignore.walk.DirEntry.depth,
 ignore.walk.DirEntry.error,
 ignore.walk.DirEntry.file_type,
 ignore.walk.DirEntry.is_stdin,
 ignore.walk.DirEntry.path,
 ignore.walk.DirEntry.path_is_symlink,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.path.Path.is_dir]
-/
#guard_msgs in
#print axioms HaystackBuilder.build_from_result_spec

/--
info: 'rg.haystack.Haystack.path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.path.StripPrefixError,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 core.io.error.Error,
 core.num.error.ParseIntError,
 ignore.walk.DirEntry.depth,
 ignore.walk.DirEntry.error,
 ignore.walk.DirEntry.file_type,
 ignore.walk.DirEntry.is_stdin,
 ignore.walk.DirEntry.path,
 ignore.walk.DirEntry.path_is_symlink,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.path.Path.is_dir,
 std.path.Path.new,
 std.path.Path.starts_with,
 std.path.Path.strip_prefix,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,
 std.path.PathBuf.Insts.CoreCmpPartialEqPath.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 std.path.StripPrefixError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms Haystack.path_spec

/--
info: 'rg.haystack.Haystack.is_stdin_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 core.io.error.Error,
 core.num.error.ParseIntError,
 ignore.walk.DirEntry.depth,
 ignore.walk.DirEntry.error,
 ignore.walk.DirEntry.file_type,
 ignore.walk.DirEntry.is_stdin,
 ignore.walk.DirEntry.path,
 ignore.walk.DirEntry.path_is_symlink,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.path.Path.is_dir]
-/
#guard_msgs in
#print axioms Haystack.is_stdin_spec

/--
info: 'rg.haystack.Haystack.is_explicit_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 core.io.error.Error,
 core.num.error.ParseIntError,
 ignore.walk.DirEntry.depth,
 ignore.walk.DirEntry.error,
 ignore.walk.DirEntry.file_type,
 ignore.walk.DirEntry.is_stdin,
 ignore.walk.DirEntry.path,
 ignore.walk.DirEntry.path_is_symlink,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.path.Path.is_dir]
-/
#guard_msgs in
#print axioms Haystack.is_explicit_spec

/--
info: 'rg.haystack.Haystack.is_dir_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 core.io.error.Error,
 core.num.error.ParseIntError,
 ignore.walk.DirEntry.depth,
 ignore.walk.DirEntry.error,
 ignore.walk.DirEntry.file_type,
 ignore.walk.DirEntry.is_stdin,
 ignore.walk.DirEntry.path,
 ignore.walk.DirEntry.path_is_symlink,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.path.Path.is_dir]
-/
#guard_msgs in
#print axioms Haystack.is_dir_spec

/--
info: 'rg.haystack.Haystack.is_file_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 bstr.bstring.BString,
 bstr.utf8.Utf8Error,
 grep_cli.human.ParseSizeError,
 grep_printer.stats.Stats,
 ignore.walk.DirEntry,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 ignore.walk.DirEntry.depth,
 ignore.walk.DirEntry.error,
 ignore.walk.DirEntry.file_type,
 ignore.walk.DirEntry.is_stdin,
 ignore.walk.DirEntry.path,
 ignore.walk.DirEntry.path_is_symlink,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.path.Path.is_dir]
-/
#guard_msgs in
#print axioms Haystack.is_file_spec

-- === End axiom guards ===

end Specs.RgCorePure.Haystack
