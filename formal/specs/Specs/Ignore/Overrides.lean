import Proofs.Ignore.Overrides

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.overrides

recall Override.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    Override.empty ⦃ (ov : Override) =>
      gitignoreInvariant env ov ∧
      env.pathBufBytes ov.root = [] ∧
      env.globSetSpecs ov.set = [] ∧
      giGlobs ov = [] ∧
      giNumIgnores ov = 0#u64 ∧
      giNumWhitelists ov = 0#u64 ⦄

recall Override.path_spec (env : IgnoreEnv) (self : Override)
    (hDeref : PathBufDerefClause env) :
    Override.path self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄

recall Override.is_empty_spec (env : IgnoreEnv) (self : Override)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetIsEmptyClause env) :
    Override.is_empty self ⦃ (res : Bool) =>
      res = (giGlobs self).isEmpty ⦄

recall Override.num_ignores_spec (self : Override) :
    Override.num_ignores self ⦃ (res : U64) =>
      res = giNumWhitelists self ⦄

recall Override.num_whitelists_spec (self : Override) :
    Override.num_whitelists self ⦃ (res : U64) =>
      res = giNumIgnores self ⦄

recall Override.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Override) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Override.matched asRefInst self path is_dir
      ⦃ (res : Match OvGlob) =>
        res = overrideMatchDecision env self (env.pathBytes target) is_dir ⦄

recall OverrideBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env) :
    OverrideBuilder.new asRefInst path ⦃ (ob : OverrideBuilder) =>
      gitignoreBuilderInvariant env ob.builder ∧
      env.pathBufBytes ob.builder.root = env.pathBytes target ∧
      obGlobs ob = [] ∧
      ob.builder.case_insensitive = false ∧
      ob.builder.allow_unclosed_class = false ⦄

recall OverrideBuilder.build_spec (env : IgnoreEnv) (self : OverrideBuilder)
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
        | .Err _ => ¬ (obGlobs self).isEmpty ⦄

recall OverrideBuilder.add_spec (env : IgnoreEnv)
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
          (∀ r, back r = self) ⦄

recall OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        let expected : OverrideBuilder :=
          { builder := { self.builder with case_insensitive := yes } }
        res = .Ok expected ∧
        (∀ ob, back (.Ok ob) = ob) ∧
        (∀ e, back (.Err e) = expected) ⦄

recall OverrideBuilder.allow_unclosed_class_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.allow_unclosed_class self yes
      ⦃ (res : OverrideBuilder) (back : OverrideBuilder → OverrideBuilder) =>
        res = { builder := { self.builder with allow_unclosed_class := yes } } ∧
        back = id ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'ignore.overrides.Override.empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.Error,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 core.hint.must_use,
 dir.compiled_cache.CompiledCache,
 dir.compiled_cache.ParentLink,
 file_io.Lines,
 matches_pool.MatchesPool,
 matches_pool.none,
 matches_pool.some,
 globset.Error.kind,
 globset.GlobSet.empty,
 globset.GlobSet.is_empty,
 globset.GlobSet.len,
 globset.GlobSetBuilder.add,
 globset.GlobSetBuilder.build,
 globset.GlobSetBuilder.new,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 memchr_1.memchr.memchr,
 memchr_1.memchr.memrchr,
 same_file.Handle.as_file,
 same_file.Handle.from_path,
 same_file.Handle.ino,
 same_file.Handle.stdout,
 std.env.current_dir,
 std.env.home_dir,
 std.env.var_os,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.fs.metadata,
 std.fs.symlink_metadata,
 std.path.Path,
 std.path.PathBuf,
 std.path.StripPrefixError,
 std.path.absolute,
 types.matches_pool.MatchesPool,
 types.types_map.TypesMap,
 walk.dyn_cbs.Filter,
 walk.dyn_cbs.Sorter,
 walk.parallel_walk.WalkParallel,
 walkdir.IntoIter.skip_current_dir,
 walkdir.WalkDir.follow_links,
 walkdir.WalkDir.max_depth,
 walkdir.WalkDir.min_depth,
 walkdir.WalkDir.new,
 walkdir.WalkDir.same_file_system,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreSliceSlicePattern.as_slice,
 SliceU8.Insts.CoreOpsIndexIndexSpanSliceU8.index,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreCmpOrd.cmp,
 Str.Insts.CoreCmpPartialEqStr.eq,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.borrow.Cow.into_owned,
 alloc.slice.Slice.sort,
 alloc.slice.Slice.sort_by,
 alloc.string.String.as_bytes,
 alloc.string.String.new,
 alloc.sync.Arc.new,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 core.array.iter.IntoIter,
 core.io.error.Error,
 core.option.Option.and_then,
 core.option.Option.as_deref,
 core.option.Option.as_ref,
 core.option.Option.filter,
 core.option.Option.is_none_or,
 core.option.Option.or_else,
 core.option.Option.unwrap_or_else,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.ends_with,
 core.slice.Slice.first,
 core.slice.Slice.last,
 core.slice.Slice.starts_with,
 core.slice.Slice.strip_prefix,
 core.str.Str.as_bytes,
 core.str.Str.is_empty,
 core.str.Str.len,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 globset.glob.GlobBuilder.allow_unclosed_class,
 globset.glob.GlobBuilder.backslash_escape,
 globset.glob.GlobBuilder.build,
 globset.glob.GlobBuilder.case_insensitive,
 globset.glob.GlobBuilder.literal_separator,
 globset.glob.GlobBuilder.new,
 regex_automata.meta.error.BuildError,
 regex_automata.meta.regex.Builder,
 regex_automata.meta.regex.Config,
 regex_automata.meta.regex.Regex,
 regex_automata.util.captures.Captures,
 regex_automata.util.search.Input,
 regex_automata.util.syntax.Config,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.File.metadata,
 std.fs.File.open,
 std.fs.FileType.is_dir,
 std.fs.FileType.is_file,
 std.fs.FileType.is_symlink,
 std.fs.Metadata.file_type,
 std.fs.Metadata.is_file,
 std.fs.Metadata.len,
 std.path.Path.as_os_str,
 std.path.Path.exists,
 std.path.Path.file_name,
 std.path.Path.has_root,
 std.path.Path.is_absolute,
 std.path.Path.is_dir,
 std.path.Path.is_file,
 std.path.Path.new,
 std.path.Path.parent,
 std.path.Path.strip_prefix,
 std.path.Path.to_path_buf,
 std.path.PathBuf.as_path,
 std.path.PathBuf.new,
 std.sync.once_lock.OnceLock,
 walkdir.dent.DirEntry.depth,
 walkdir.dent.DirEntry.file_name,
 walkdir.dent.DirEntry.file_type,
 walkdir.dent.DirEntry.into_path,
 walkdir.dent.DirEntry.metadata,
 walkdir.dent.DirEntry.path,
 walkdir.dent.DirEntry.path_is_symlink,
 walkdir.error.Error.depth,
 walkdir.error.Error.loop_ancestor,
 walkdir.error.Error.path,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.is_alphanumeric,
 core.io.error.Error.kind,
 globset.GlobSet.Insts.CoreCloneClone.clone,
 globset.GlobSetBuilder.Insts.CoreCloneClone.clone,
 regex_automata.meta.regex.Builder.build,
 regex_automata.meta.regex.Builder.configure,
 regex_automata.meta.regex.Builder.syntax,
 regex_automata.meta.regex.Config.utf8_empty,
 regex_automata.meta.regex.Regex.builder,
 regex_automata.meta.regex.Regex.captures,
 regex_automata.meta.regex.Regex.config,
 regex_automata.meta.regex.Regex.create_captures,
 regex_automata.util.captures.Captures.get_group,
 regex_automata.util.syntax.Config.new,
 regex_automata.util.syntax.Config.utf8,
 same_file.Handle.Insts.CoreCmpPartialEqHandle.eq,
 std.ffi.os_str.OsStr.as_encoded_bytes,
 std.ffi.os_str.OsStr.is_empty,
 std.ffi.os_str.OsStr.new,
 std.ffi.os_str.OsStr.to_os_string,
 std.ffi.os_str.OsString.as_os_str,
 std.sync.once_lock.OnceLock.get_or_init,
 std.sync.once_lock.OnceLock.new,
 std.sync.once_lock.OnceLock.set,
 walkdir.IntoIter.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 walkdir.WalkDir.Insts.CoreIterTraitsCollectIntoIteratorResultDirEntryErrorIntoIter.into_iter,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpEq.assert_fields_are_eq,
 alloc.string.String.Insts.CoreCmpOrd.cmp,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 walkdir.dent.DirEntry.Insts.CoreCloneClone.clone,
 walkdir.dent.DirEntry.Insts.WalkdirDentDirEntryExt.ino,
 core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
 core.io.error.Error.Insts.CoreConvertFromError.from,
 core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms Override.empty_spec

/--
info: 'ignore.overrides.Override.path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 dir.compiled_cache.CompiledCache,
 dir.compiled_cache.ParentLink,
 file_io.Lines,
 matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types.types_map.TypesMap,
 walk.dyn_cbs.Filter,
 walk.dyn_cbs.Sorter,
 walk.parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref]
-/
#guard_msgs in
#print axioms Override.path_spec

/--
info: 'ignore.overrides.Override.is_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 dir.compiled_cache.CompiledCache,
 dir.compiled_cache.ParentLink,
 file_io.Lines,
 matches_pool.MatchesPool,
 globset.GlobSet.is_empty,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types.types_map.TypesMap,
 walk.dyn_cbs.Filter,
 walk.dyn_cbs.Sorter,
 walk.parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms Override.is_empty_spec

/--
info: 'ignore.overrides.Override.num_ignores_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 matches_pool.MatchesPool,
 std.path.PathBuf]
-/
#guard_msgs in
#print axioms Override.num_ignores_spec

/--
info: 'ignore.overrides.Override.num_whitelists_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 matches_pool.MatchesPool,
 std.path.PathBuf]
-/
#guard_msgs in
#print axioms Override.num_whitelists_spec

/--
info: 'ignore.overrides.OverrideBuilder.case_insensitive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSetBuilder,
 std.path.PathBuf,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms OverrideBuilder.case_insensitive_spec

/--
info: 'ignore.overrides.OverrideBuilder.allow_unclosed_class_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSetBuilder,
 std.path.PathBuf]
-/
#guard_msgs in
#print axioms OverrideBuilder.allow_unclosed_class_spec

-- === End axiom guards ===

end ignore.overrides
