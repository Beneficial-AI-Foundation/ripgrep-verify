import Proofs.Ignore.Walk

/-!
# Public Recalls for `ignore::walk` (`Specs.Ignore.Walk`)

Note: `WalkBuilder::current_dir` is explicitly deferred due to Aeneas
interior-mutability erasure on `std::sync::OnceLock::set`.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.walk ignore.overrides ignore.types ignore.incremental
open core.convert
open Specs.Defs.Ignore

namespace ignore.walk

recall DirEntry.path_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.path self ⦃ (result : FsPath) =>
      env.pathBytes result =
        match self.dent with
        | .Stdin => asciiBytes "<stdin>"
        | .Walkdir wd => env.wdEntryPath wd
        | .Raw r => env.pathBufBytes r.path ⦄

recall DirEntry.into_path_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.into_path self ⦃ (result : FsPathBuf) =>
      env.pathBufBytes result =
        match self.dent with
        | .Stdin => asciiBytes "<stdin>"
        | .Walkdir wd => env.wdEntryPath wd
        | .Raw r => env.pathBufBytes r.path ⦄

recall DirEntry.path_is_symlink_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.path_is_symlink self ⦃ (result : Bool) =>
      result =
        match self.dent with
        | .Stdin => false
        | .Walkdir wd => env.wdEntryIsSymlink wd
        | .Raw r => env.fileTypeIsSymlink r.ty || r.follow_link ⦄

recall DirEntry.is_stdin_spec (self : DirEntry) :
    DirEntry.is_stdin self ⦃ (result : Bool) =>
      match self.dent with
      | .Stdin => result = true
      | .Walkdir _ | .Raw _ => result = false ⦄

recall DirEntry.metadata_spec (env : IgnoreEnv) (self : DirEntry)
    (h_io : IoErrOtherStrContract)
    (h_std : IgnoreStdExtContract env)
    (h_wd : IgnoreWalkdirExtContract env)
    (h_str : IgnoreStrExtContract env)
    (h_sh0 : IgnoreShared0TExtContract) :
    DirEntry.metadata self
      ⦃ (res : core.result.Result FsMetadata IgnoreError) =>
        match self.dent, res with
        | .Stdin, .Ok _ => False
        | .Stdin, .Err e => errorIsIo e = true
        | .Walkdir wd, .Ok md => env.wdEntryMetadata wd = some md
        | .Walkdir wd, .Err e => env.wdEntryMetadata wd = none ∧ errorIsIo e = true
        | .Raw r, .Ok md => env.pathMetadata (env.pathBufBytes r.path) r.follow_link = some md
        | .Raw r, .Err e =>
          env.pathMetadata (env.pathBufBytes r.path) r.follow_link = none ∧
          errorIsIo e = true ∧ errorDepth e = some r.depth ⦄

recall DirEntry.file_type_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.file_type self ⦃ (result : Option FsFileType) =>
      result =
        match self.dent with
        | .Stdin => none
        | .Walkdir wd => some (env.wdEntryFileType wd)
        | .Raw r => some r.ty ⦄

recall DirEntry.file_name_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.file_name self ⦃ (result : OsStrTy) =>
      env.osStrBytes result =
        match self.dent with
        | .Stdin => asciiBytes "<stdin>"
        | .Walkdir wd => env.wdEntryFileName wd
        | .Raw r =>
          (fileNameBytes (env.pathBufBytes r.path)).getD (env.pathBufBytes r.path) ⦄

recall DirEntry.depth_spec (env : IgnoreEnv) (self : DirEntry)
    (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.depth self ⦃ (result : Usize) =>
      result =
        match self.dent with
        | .Stdin => 0#usize
        | .Raw r => r.depth
        | .Walkdir wd => env.wdEntryDepth wd ⦄

recall DirEntry.ino_spec (env : IgnoreEnv) (self : DirEntry)
    (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.ino self ⦃ (result : Option U64) =>
      result =
        match self.dent with
        | .Stdin => none
        | .Raw r => some r.ino
        | .Walkdir wd => some (env.wdEntryIno wd) ⦄

recall DirEntry.error_spec (self : DirEntry) (h_opt : OptionAsRefClause) :
    DirEntry.error self ⦃ (result : Option IgnoreError) =>
      result = self.err ⦄

recall WalkBuilder.empty_spec (env : IgnoreEnv)
    (h_gi : GitignoreMatchesPoolContract env)
    (h_ty : TypesMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_alloc : IgnoreAllocExtContract env)
    (h_std : IgnoreStdExtContract env) :
    WalkBuilder.empty ⦃ (result : WalkBuilder) =>
      result.paths.val = [] ∧
      wbOpts result = defaultIgnoreOptions ∧
      gitignoreInvariant env (env.arcOverride result.ig_builder.overrides) ∧
      typesMatcherInvariant env (env.arcTypes result.ig_builder.types) ∧
      result.max_depth = none ∧
      result.min_depth = none ∧
      result.max_filesize = none ∧
      result.follow_links = false ∧
      result.same_file_system = false ∧
      result.sorter = none ∧
      result.threads = 0#usize ∧
      result.skip = none ∧
      result.filter = none ⦄

recall WalkBuilder.new_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (path : P) (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_arr : IgnoreArrayExtContract)
    (h_gi : GitignoreMatchesPoolContract env)
    (h_ty : TypesMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_alloc : IgnoreAllocExtContract env)
    (h_std : IgnoreStdExtContract env) :
    WalkBuilder.new asRefInst path ⦃ (result : WalkBuilder) =>
      wbRootBytes env result = [env.pathBytes p] ∧
      wbOpts result = defaultIgnoreOptions ∧
      gitignoreInvariant env (env.arcOverride result.ig_builder.overrides) ∧
      typesMatcherInvariant env (env.arcTypes result.ig_builder.types) ∧
      result.max_depth = none ∧
      result.min_depth = none ∧
      result.max_filesize = none ∧
      result.follow_links = false ∧
      result.same_file_system = false ∧
      result.sorter = none ∧
      result.threads = 0#usize ∧
      result.skip = none ∧
      result.filter = none ⦄

recall WalkBuilder.from_iter_spec {P I It : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (intoIterInst : IntoIterTy I P It)
    (paths : I) (elems : List P) (resolved : List FsPath)
    (h_dom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (h_gi : GitignoreMatchesPoolContract env)
    (h_ty : TypesMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_alloc : IgnoreAllocExtContract env)
    (h_std : IgnoreStdExtContract env) :
    WalkBuilder.from_iter asRefInst intoIterInst paths ⦃ (result : WalkBuilder) =>
      wbRootBytes env result = resolved.map env.pathBytes ∧
      wbOpts result = defaultIgnoreOptions ∧
      gitignoreInvariant env (env.arcOverride result.ig_builder.overrides) ∧
      typesMatcherInvariant env (env.arcTypes result.ig_builder.types) ∧
      result.max_depth = none ∧
      result.min_depth = none ∧
      result.max_filesize = none ∧
      result.follow_links = false ∧
      result.same_file_system = false ∧
      result.sorter = none ∧
      result.threads = 0#usize ∧
      result.skip = none ∧
      result.filter = none ⦄

recall WalkBuilder.build_spec (env : IgnoreEnv) (self : WalkBuilder)
    (h_inv : gitignoreInvariant env (env.arcOverride self.ig_builder.overrides) ∧
      typesMatcherInvariant env (env.arcTypes self.ig_builder.types))
    (h_cbs : walkCallbacksSafe env self.filter self.sorter)
    (h_min_depth : self.min_depth = none ∨ self.min_depth = some 0#usize)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    WalkBuilder.build self ⦃ (result : Walk) =>
      walkStateInvariant env result ∧
      result.it = none ∧
      (env.walkRemainingRoots result.its).map Prod.fst = wbRootBytes env self ∧
      result.max_depth = self.max_depth ∧
      result.max_filesize = self.max_filesize ∧
      result.skip.isSome = self.skip.isSome ∧
      result.filter.isSome = self.filter.isSome ⦄

recall WalkBuilder.build_matchers_spec (env : IgnoreEnv) (self : WalkBuilder)
    (h_inv : gitignoreInvariant env (env.arcOverride self.ig_builder.overrides) ∧
      typesMatcherInvariant env (env.arcTypes self.ig_builder.types))
    (h_inc : IgnoreIncrementalOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    WalkBuilder.build_matchers self
      ⦃ (result : alloc.vec.Vec IncrementalIgnore) =>
        result.length = self.paths.length ∧
        (∀ (i : Nat) (h1 : i < result.length) (h2 : i < self.paths.length),
          env.pathBufBytes (result.val[i]'h1).root =
            env.pathBufBytes (self.paths.val[i]'h2)) ∧
        (∀ inc, inc ∈ result.val → incrementalInvariant env inc) ⦄

recall WalkBuilder.build_parallel_spec (env : IgnoreEnv) (self : WalkBuilder)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    WalkBuilder.build_parallel self ⦃ (result : WalkParallelTy) =>
      parallelConfigMatches env self result ⦄

recall WalkBuilder.add_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : WalkBuilder) (path : P) (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_std : IgnoreStdExtContract env)
    (h_cap : self.paths.length < Usize.max) :
    WalkBuilder.add asRefInst self path
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbRootBytes env res = wbRootBytes env self ++ [env.pathBytes p] ∧
        res.ig_builder = self.ig_builder ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.sorter = self.sorter ∧
        res.threads = self.threads ∧
        res.skip = self.skip ∧
        res.filter = self.filter ∧
        res.global_gitignores_relative_to = self.global_gitignores_relative_to ∧
        back = id ⦄

recall WalkBuilder.add_overflow_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : WalkBuilder) (path : P) (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_std : IgnoreStdExtContract env)
    (h_full : self.paths.length = Usize.max) :
    WalkBuilder.add asRefInst self path = fail .panic

recall WalkBuilder.max_depth_spec (self : WalkBuilder) (depth : Option Usize)
    (h_ord : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.max_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_depth := clampMaxDepth self.min_depth depth }
          res back ⦄

recall WalkBuilder.min_depth_spec (self : WalkBuilder) (depth : Option Usize)
    (h_ord : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.min_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with min_depth := clampMinDepth self.max_depth depth }
          res back ⦄

recall WalkBuilder.follow_links_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.follow_links self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost
          { wbUpdateOpts self (fun o => { o with follow_links := yes }) with
            follow_links := yes }
          res back ⦄

recall WalkBuilder.max_filesize_spec
    (self : WalkBuilder) (filesize : Option U64) :
    WalkBuilder.impl.max_filesize self filesize
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_filesize := filesize } res back ⦄

recall WalkBuilder.threads_spec (self : WalkBuilder) (n : Usize) :
    WalkBuilder.impl.threads self n
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with threads := n } res back ⦄

recall WalkBuilder.add_ignore_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : WalkBuilder) (path : P) (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_cap : (wbExplicitIgnores self).length < Usize.max ∧
      match env.fileLines (env.pathBytes p) with
      | none => True
      | some ls => ls.length < Usize.max)
    (h_lib : IgnoreLibOpaqueBundle) (h_gi : IgnoreGitignoreOpaqueBundle env)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_ext : IgnoreExtBundle env) :
    WalkBuilder.add_ignore asRefInst self path
      ⦃ (err : Option IgnoreError) (res : WalkBuilder) =>
        res.paths = self.paths ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.threads = self.threads ∧
        res.ig_builder.opts = self.ig_builder.opts ∧
        (wbExplicitIgnores res).length = (wbExplicitIgnores self).length + 1 ∧
        (∀ e, err = some e → errorIsIo e = false) ⦄

recall WalkBuilder.add_custom_ignore_filename_spec {S : Type} (env : IgnoreEnv)
    (asRefInst : AsRef S OsStrTy) (self : WalkBuilder) (file_name : S)
    (os : OsStrTy)
    (h_asref : asRefReturns asRefInst file_name os)
    (h_cap : (wbCustomIgnoreNames self).length < Usize.max)
    (h_std : IgnoreStdExtContract env) :
    WalkBuilder.add_custom_ignore_filename asRefInst self file_name
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.paths = self.paths ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.sorter = self.sorter ∧
        res.threads = self.threads ∧
        res.skip = self.skip ∧
        res.filter = self.filter ∧
        res.ig_builder.opts = self.ig_builder.opts ∧
        (wbCustomIgnoreNames res).length = (wbCustomIgnoreNames self).length + 1 ∧
        ((wbCustomIgnoreNames res).getLast?.map env.osStringBytes) =
          some (env.osStrBytes os) ∧
        back = id ⦄

recall WalkBuilder.overrides_spec (env : IgnoreEnv) (self : WalkBuilder)
    (ov : Override) (h_arc : ArcWrapClause env) :
    WalkBuilder.overrides self ov
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        env.arcOverride res.ig_builder.overrides = ov ∧
        res.paths = self.paths ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.sorter = self.sorter ∧
        res.threads = self.threads ∧
        res.skip = self.skip ∧
        res.filter = self.filter ∧
        res.ig_builder.opts = self.ig_builder.opts ∧
        res.ig_builder.types = self.ig_builder.types ∧
        back = id ⦄

recall WalkBuilder.types_spec (env : IgnoreEnv) (self : WalkBuilder)
    (ty : Types) (h_arc : ArcWrapClause env) :
    WalkBuilder.types self ty
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        env.arcTypes res.ig_builder.types = ty ∧
        res.paths = self.paths ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.sorter = self.sorter ∧
        res.threads = self.threads ∧
        res.skip = self.skip ∧
        res.filter = self.filter ∧
        res.ig_builder.opts = self.ig_builder.opts ∧
        res.ig_builder.overrides = self.ig_builder.overrides ∧
        back = id ⦄

recall WalkBuilder.standard_filters_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.standard_filters self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => withStandardFilters o yes) res back ⦄

recall WalkBuilder.hidden_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.hidden self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with hidden := yes }) res back ⦄

recall WalkBuilder.parents_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.parents self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with parents := yes }) res back ⦄

recall WalkBuilder.ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore := yes }) res back ⦄

recall WalkBuilder.git_global_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_global self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_global := yes }) res back ⦄

recall WalkBuilder.git_ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_ignore := yes }) res back ⦄

recall WalkBuilder.git_exclude_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_exclude self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_exclude := yes }) res back ⦄

recall WalkBuilder.require_git_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.require_git self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with require_git := yes }) res back ⦄

recall WalkBuilder.ignore_case_insensitive_spec
    (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore_case_insensitive self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore_case_insensitive := yes })
          res back ⦄

recall WalkBuilder.sort_by_file_path_spec {F : Type}
    (fnInst : FnTy F (FsPath × FsPath) Ordering) (self : WalkBuilder) (cmp : F)
    (sr : SorterTy)
    (h_sorter : walk.dyn_cbs.sorter_by_path fnInst cmp ⦃ (r : SorterTy) => r = sr ⦄) :
    WalkBuilder.sort_by_file_path fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with sorter := some sr } res back ⦄

recall WalkBuilder.sort_by_file_name_spec {F : Type}
    (fnInst : FnTy F (OsStrTy × OsStrTy) Ordering) (self : WalkBuilder) (cmp : F)
    (sr : SorterTy)
    (h_sorter : walk.dyn_cbs.sorter_by_name fnInst cmp ⦃ (r : SorterTy) => r = sr ⦄) :
    WalkBuilder.sort_by_file_name fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with sorter := some sr } res back ⦄

recall WalkBuilder.same_file_system_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.same_file_system self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with same_file_system := yes } res back ⦄

recall WalkBuilder.skip_stdout_spec (env : IgnoreEnv) (self : WalkBuilder)
    (yes : Bool)
    (h_sf : IgnoreSameFileExtContract env)
    (h_alloc : IgnoreAllocExtContract env)
    (h_std : IgnoreStdExtContract env) :
    WalkBuilder.skip_stdout self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.paths = self.paths ∧
        res.ig_builder = self.ig_builder ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.sorter = self.sorter ∧
        res.threads = self.threads ∧
        res.filter = self.filter ∧
        res.global_gitignores_relative_to = self.global_gitignores_relative_to ∧
        (if yes = false then res.skip = none
         else match env.stdoutHandle with
           | none => res.skip = none
           | some h =>
             match res.skip with
             | none => True
             | some a => env.arcHandle a = h) ∧
        back = id ⦄

recall WalkBuilder.filter_entry_spec {P : Type} (env : IgnoreEnv)
    (fnInst : FnTy P DirEntry Bool) (self : WalkBuilder) (pred : P)
    (fl : FilterTy)
    (h_filter : walk.dyn_cbs.new_filter fnInst pred ⦃ (r : FilterTy) =>
      r = fl ∧ ∀ de, env.filterEval r de = fnInst.call pred de ⦄) :
    WalkBuilder.filter_entry fnInst self pred
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with filter := some fl } res back ⦄

recall Walk.new_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (path : P) (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    Walk.new asRefInst path ⦃ (result : Walk) =>
      walkStateInvariant env result ∧
      result.it = none ∧
      (env.walkRemainingRoots result.its).map Prod.fst = [env.pathBytes p] ∧
      result.max_depth = none ∧
      result.max_filesize = none ∧
      result.skip = none ∧
      result.filter = none ⦄

recall Walk.from_iter_spec {P I It : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (intoIterInst : IntoIterTy I P It)
    (paths : I) (elems : List P) (resolved : List FsPath)
    (h_dom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    Walk.from_iter asRefInst intoIterInst paths ⦃ (result : Walk) =>
      walkStateInvariant env result ∧
      result.it = none ∧
      (env.walkRemainingRoots result.its).map Prod.fst = resolved.map env.pathBytes ∧
      result.max_depth = none ∧
      result.max_filesize = none ∧
      result.skip = none ∧
      result.filter = none ⦄

recall Walk.next_spec (env : IgnoreEnv) (self : Walk)
    (h_inv : walkStateInvariant env self)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_lib : IgnoreLibOpaqueBundle) (h_ext : IgnoreExtBundle env) :
    walkNext self
      ⦃ (item : Option (core.result.Result DirEntry IgnoreError)) (w' : Walk) =>
        walkStepRel env self item w' ⦄

end ignore.walk
