import Proofs.Ignore.Types

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.types

recall Glob.file_type_def_spec (self : TyGlob)
    (hFtd : GlobFileTypeDefContract) :
    Glob.file_type_def self ⦃ (res : Option FileTypeDef) =>
      match self with
      | .UnmatchedIgnore => res = none
      | .Matched ftd => res = some ftd ⦄

recall FileTypeDef.name_spec (env : IgnoreEnv) (self : FileTypeDef)
    (hFit : StringFitsUsize self.«name»)
    (hStr : StringDerefClause env) :
    FileTypeDef.impl.name self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.«name» ∧
      ValidUtf8 res self.«name» ⦄

recall FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (res : Slice String) =>
      res.val = self.globs.val ⦄

recall Types.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreTypesOpaqueBundle env) :
    Types.empty ⦃ (ty : Types) =>
      typesMatcherInvariant env ty ∧
      ty.defs.val = [] ∧
      tySelections ty = [] ∧
      ty.has_selected = false ∧
      ty.glob_to_selection.val = [] ∧
      env.globSetSpecs ty.set = [] ⦄

recall Types.is_empty_spec (self : Types) :
    Types.is_empty self ⦃ (res : Bool) =>
      res = (tySelections self).isEmpty ⦄

recall Types.len_spec (self : Types) :
    Types.len self ⦃ (res : Usize) =>
      res.val = (tySelections self).length ⦄

recall Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (res : Slice FileTypeDef) =>
      res.val = self.defs.val ⦄

recall Types.matched_dir_spec {P : Type}
    (asRefInst : AsRef P FsPath) (self : Types) (path : P) :
    Types.matched asRefInst self path true ⦃ (res : Match TyGlob) =>
      res = .None ⦄

recall Types.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Types) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : typesMatcherInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hGs : GlobSetIsEmptyClause env)
    (hMemchr : IgnoreMemchrExtContract)
    (hCore : IgnoreCoreExtContract env)
    (hStd : IgnoreStdExtContract env) :
    Types.matched asRefInst self path is_dir ⦃ (res : Match TyGlob) =>
      res = typesMatchDecision env self (env.pathBytes target) is_dir ⦄

recall TypesBuilder.new_spec (env : IgnoreEnv)
    (hMap : TypesMapReadContract env) :
    TypesBuilder.new ⦃ (tb : TypesBuilder) =>
      env.typesMapView tb.defs_map = [] ∧ tb.selections.val = [] ⦄

recall TypesBuilder.definitions_spec (env : IgnoreEnv) (self : TypesBuilder)
    (hMap : TypesMapReadContract env)
    (hAlloc : IgnoreAllocExtContract env) :
    TypesBuilder.definitions self ⦃ (defs : alloc.vec.Vec FileTypeDef) =>
      defs.length = (env.typesMapView self.defs_map).length ∧
      ListSortedBy (fun a b => a.«name» < b.«name») defs.val ∧
      (∀ d, d ∈ defs.val → ListSortedBy (· < ·) d.globs.val) ∧
      (∃ raw : List (String × List String),
        List.Perm raw (env.typesMapView self.defs_map) ∧
        raw.length = defs.length ∧
        ∀ (i : Nat) (h1 : i < raw.length) (h2 : i < defs.length),
          (defs.val[i]'h2).«name» = (raw[i]'h1).1 ∧
          List.Perm (defs.val[i]'h2).globs.val (raw[i]'h1).2) ⦄

recall TypesBuilder.build_spec (env : IgnoreEnv) (self : TypesBuilder)
    (hCap : match resolveTypesSelections (env.typesMapView self.defs_map)
                    env.globCompiles self.selections.val with
      | .built _ gMap _ => gMap.length ≤ Usize.max
      | _ => True)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreTypesOpaqueBundle env) :
    TypesBuilder.build self
      ⦃ (res : core.result.Result Types IgnoreError) =>
        match resolveTypesSelections (env.typesMapView self.defs_map)
                env.globCompiles self.selections.val with
        | .unrecognized nm => res = .Err (.UnrecognizedFileType nm)
        | .invalidGlob bad => ∃ msg, res = .Err (.Glob (some bad) msg)
        | .built resolvedSels globToSel specs =>
          match res with
          | .Ok ty =>
            typesMatcherInvariant env ty ∧
            ty.has_selected = (self.selections.val).any selectionIsPositive ∧
            (tySelections ty).map selFtdTuple = resolvedSels ∧
            (ty.glob_to_selection.val).map (fun p => (p.1.val, p.2.val)) = globToSel ∧
            env.globSetSpecs ty.set = specs ∧
            ListSortedBy (fun a b => a.«name» < b.«name») ty.defs.val ∧
            (∀ d, d ∈ ty.defs.val → ListSortedBy (· < ·) d.globs.val)
          | .Err e =>
            (∃ msg, e = .Glob none msg) ∧ ¬ specs.isEmpty ⦄

recall TypesBuilder.select_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hCap : if env.strText «name» = "all" then
              self.selections.length + (env.typesMapView self.defs_map).length ≤ Usize.max
            else self.selections.length < Usize.max)
    (hStr : IgnoreStrExtContract env)
    (hMap : TypesMapMutContract env) :
    TypesBuilder.select self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.defs_map = self.defs_map ∧
          if env.strText «name» = "all" then
            ∃ added, b.selections.val = self.selections.val ++ added ∧
              List.Perm added
                ((env.typesMapView self.defs_map).map (fun p => .Select p.1 ()))
          else
            b.selections.val =
              self.selections.val ++ [.Select (env.strText «name») ()])
          res back ⦄

recall TypesBuilder.negate_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hCap : if env.strText «name» = "all" then
              self.selections.length + (env.typesMapView self.defs_map).length ≤ Usize.max
            else self.selections.length < Usize.max)
    (hStr : IgnoreStrExtContract env)
    (hMap : TypesMapMutContract env) :
    TypesBuilder.negate self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.defs_map = self.defs_map ∧
          if env.strText «name» = "all" then
            ∃ added, b.selections.val = self.selections.val ++ added ∧
              List.Perm added
                ((env.typesMapView self.defs_map).map (fun p => .Negate p.1 ()))
          else
            b.selections.val =
              self.selections.val ++ [.Negate (env.strText «name») ()])
          res back ⦄

recall TypesBuilder.clear_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hRem : TypesMapRemoveClause env) :
    TypesBuilder.clear self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            tmRemove (env.typesMapView self.defs_map) (env.strText «name»))
          res back ⦄

recall TypesBuilder.add_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» glob : Str)
    (hUtf8N : env.strIsValidUtf8 «name»)
    (hUtf8G : env.strIsValidUtf8 glob)
    (hCap : directAddNameValid env.isAlnum (env.strText «name») = true →
      tmCanInsert (env.typesMapView self.defs_map) (env.strText «name»))
    (hExt : IgnoreExtBundle env)
    (hMap : TypesMapMutContract env) :
    TypesBuilder.add self «name» glob
      ⦃ (res : core.result.Result Unit IgnoreError) (b : TypesBuilder) =>
        b.selections = self.selections ∧
        tbAddResultValid (fun okFlag b' =>
          okFlag = directAddNameValid env.isAlnum (env.strText «name») ∧
          env.typesMapView b'.defs_map =
            if okFlag then
              tmInsertGlob (env.typesMapView self.defs_map)
                (env.strText «name») (env.strText glob)
            else env.typesMapView self.defs_map) res b ⦄

recall TypesBuilder.add_def_spec (env : IgnoreEnv)
    (self : TypesBuilder) (def_ : Str)
    (hUtf8 : env.strIsValidUtf8 def_)
    (hCap : tmApplyDefFits (env.typesMapView self.defs_map)
      (parseTypeDefPure env.isAlnum (env.strText def_)))
    (hExt : IgnoreExtBundle env)
    (hMapR : TypesMapReadContract env)
    (hMapM : TypesMapMutContract env) :
    TypesBuilder.add_def self def_
      ⦃ (res : core.result.Result Unit IgnoreError) (b : TypesBuilder) =>
        b.selections = self.selections ∧
        match tmApplyDef (env.typesMapView self.defs_map)
                (parseTypeDefPure env.isAlnum (env.strText def_)) with
        | none =>
          res = .Err .InvalidDefinition ∧
          env.typesMapView b.defs_map = env.typesMapView self.defs_map
        | some m' =>
          res = .Ok () ∧ env.typesMapView b.defs_map = m' ⦄

recall TypesBuilder.add_defaults_spec (env : IgnoreEnv) (self : TypesBuilder)
    (hCap : tmBounded
      (env.defaultTypesView.foldl (fun acc p =>
        p.2.foldl (fun acc' g => tmInsertGlob acc' p.1 g) acc)
        (env.typesMapView self.defs_map)))
    (hDef : AddDefaultTypesContract env) :
    TypesBuilder.add_defaults self
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            env.defaultTypesView.foldl (fun acc p =>
              p.2.foldl (fun acc' g => tmInsertGlob acc' p.1 g) acc)
              (env.typesMapView self.defs_map)) res back ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'ignore.types.Glob.file_type_def_spec' depends on axioms: [propext, Classical.choice, Quot.sound, glob_file_type_def]
-/
#guard_msgs in
#print axioms Glob.file_type_def_spec

/--
info: 'ignore.types.FileTypeDef.name_spec' depends on axioms: [propext,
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
 gitignore.file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 matches_pool.MatchesPool,
 types_map.TypesMap,
 walk.dyn_cbs.Filter,
 walk.dyn_cbs.Sorter,
 walk.parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms FileTypeDef.name_spec

/--
info: 'ignore.types.FileTypeDef.globs_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FileTypeDef.globs_spec

/--
info: 'ignore.types.Types.empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 default_types.DEFAULT_TYPES,
 globset.Error,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 add_default_types,
 clone_type_glob_inner,
 glob_file_type_def,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 core.hint.must_use,
 dir.compiled_cache.CompiledCache,
 dir.compiled_cache.ParentLink,
 gitignore.file_io.Lines,
 gitignore.matches_pool.MatchesPool,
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
 matches_pool.MatchesPool,
 matches_pool.matches_last,
 matches_pool.new,
 types_map.TypesMap,
 types_map.contains_key,
 types_map.get_cloned,
 types_map.get_globs_cloned,
 types_map.insert_glob,
 types_map.new,
 types_map.push_negate_all,
 types_map.push_select_all,
 types_map.remove,
 types_map.values_cloned,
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
 globset.Error.Insts.CoreFmtDebug.fmt,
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
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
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
#print axioms Types.empty_spec

/--
info: 'ignore.types.Types.is_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 matches_pool.MatchesPool]
-/
#guard_msgs in
#print axioms Types.is_empty_spec

/--
info: 'ignore.types.Types.len_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 matches_pool.MatchesPool]
-/
#guard_msgs in
#print axioms Types.len_spec

/--
info: 'ignore.types.Types.definitions_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 matches_pool.MatchesPool]
-/
#guard_msgs in
#print axioms Types.definitions_spec

/--
info: 'ignore.types.Types.matched_dir_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSet.is_empty,
 memchr_1.memchr.memrchr,
 std.path.Path,
 matches_pool.MatchesPool,
 matches_pool.matches_last,
 std.ffi.os_str.OsStr,
 std.path.Path.as_os_str,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes]
-/
#guard_msgs in
#print axioms Types.matched_dir_spec

/--
info: 'ignore.types.Types.matched_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 core.hint.must_use,
 dir.compiled_cache.CompiledCache,
 dir.compiled_cache.ParentLink,
 gitignore.file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.GlobSet.is_empty,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 memchr_1.memchr.memchr,
 memchr_1.memchr.memrchr,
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
 matches_pool.MatchesPool,
 matches_pool.matches_last,
 types_map.TypesMap,
 walk.dyn_cbs.Filter,
 walk.dyn_cbs.Sorter,
 walk.parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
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
 core.char.methods.Char.is_alphanumeric,
 core.io.error.Error.kind,
 std.ffi.os_str.OsStr.as_encoded_bytes,
 std.ffi.os_str.OsStr.is_empty,
 std.ffi.os_str.OsStr.new,
 std.ffi.os_str.OsStr.to_os_string,
 std.ffi.os_str.OsString.as_os_str,
 std.sync.once_lock.OnceLock.get_or_init,
 std.sync.once_lock.OnceLock.new,
 std.sync.once_lock.OnceLock.set,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms Types.matched_spec

/--
info: 'ignore.types.TypesBuilder.new_spec' depends on axioms: [propext,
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
 gitignore.file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 matches_pool.MatchesPool,
 types_map.TypesMap,
 types_map.contains_key,
 types_map.get_cloned,
 types_map.get_globs_cloned,
 types_map.new,
 types_map.values_cloned,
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
#print axioms TypesBuilder.new_spec

/--
info: 'ignore.types.TypesBuilder.clear_spec' depends on axioms: [propext,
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
 gitignore.file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 matches_pool.MatchesPool,
 types_map.TypesMap,
 types_map.remove,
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
#print axioms TypesBuilder.clear_spec

/--
info: 'ignore.types.TypesBuilder.add_defaults_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 add_default_types,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 dir.compiled_cache.CompiledCache,
 dir.compiled_cache.ParentLink,
 gitignore.file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 incremental.dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 matches_pool.MatchesPool,
 types_map.TypesMap,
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
#print axioms TypesBuilder.add_defaults_spec

-- === End axiom guards ===

end ignore.types
