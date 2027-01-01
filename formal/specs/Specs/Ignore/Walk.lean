import Proofs.Ignore.Walk

/-!
# Public Recalls for `ignore::walk` (`Specs.Ignore.Walk`)

Note: `WalkBuilder::current_dir` is explicitly deferred due to Aeneas
interior-mutability erasure on `std::sync::OnceLock::set`.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides ignore.types
open ignore.dir ignore.incremental ignore.walk
open core.convert core.ops.function core.iter.traits.collect
open Specs.Defs.AeneasCommon Specs.Defs.Ignore

namespace ignore.walk

recall DirEntry.path_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.path self ⦃ (p : FsPath) =>
      match self.dent with
      | .Stdin => env.pathBytes p = stringUtf8Bytes "<stdin>"
      | .Raw r => env.pathBytes p = env.pathBufBytes r.path
      | .Walkdir wd => env.pathBytes p = env.wdEntryPath wd ⦄

recall DirEntry.into_path_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.into_path self ⦃ (pb : FsPathBuf) =>
      match self.dent with
      | .Stdin => env.pathBufBytes pb = stringUtf8Bytes "<stdin>"
      | .Raw r => env.pathBufBytes pb = env.pathBufBytes r.path
      | .Walkdir wd => env.pathBufBytes pb = env.wdEntryPath wd ⦄

recall DirEntry.path_is_symlink_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.path_is_symlink self ⦃ (res : Bool) =>
      match self.dent with
      | .Stdin => res = false
      | .Raw r => res = (env.fileTypeIsSymlink r.ty || r.follow_link)
      | .Walkdir wd => res = env.wdEntryIsSymlink wd ⦄

recall DirEntry.is_stdin_spec (self : WalkDirEntry) :
    DirEntry.is_stdin self ⦃ (res : Bool) =>
      res = match self.dent with | .Stdin => true | _ => false ⦄

recall DirEntry.metadata_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hExt : IgnoreExtBundle env)
    (hIo : IoErrOtherStrContract) :
    DirEntry.metadata self
      ⦃ (res : core.result.Result FsMetadata IgnoreError) =>
        match self.dent with
        | .Stdin => ∃ ioe, res = .Err (.Io ioe)
        | .Raw r =>
          match env.pathMetadata (env.pathBufBytes r.path) r.follow_link, res with
          | some md, .Ok md' => md' = md
          | none, .Err (.WithPath pb (.WithDepth d (.Io _))) =>
            env.pathBufBytes pb = env.pathBufBytes r.path ∧ d = r.depth
          | _, _ => False
        | .Walkdir wd =>
          match env.wdEntryMetadata wd, res with
          | some md, .Ok md' => md' = md
          | none, .Err _ => True
          | _, _ => False ⦄

recall DirEntry.file_type_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.file_type self ⦃ (res : Option FsFileType) =>
      match self.dent with
      | .Stdin => res = none
      | .Raw r => res = some r.ty
      | .Walkdir wd => res = some (env.wdEntryFileType wd) ⦄

recall DirEntry.file_name_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hCore : IgnoreCoreExtContract env)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.file_name self ⦃ (nm : OsStrTy) =>
      match self.dent with
      | .Stdin => env.osStrBytes nm = stringUtf8Bytes "<stdin>"
      | .Raw r =>
        env.osStrBytes nm =
          (pathutilFileNameBytes (env.pathBufBytes r.path)).getD
            (env.pathBufBytes r.path)
      | .Walkdir wd => env.osStrBytes nm = env.wdEntryFileName wd ⦄

recall DirEntry.depth_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.depth self ⦃ (d : Usize) =>
      match self.dent with
      | .Stdin => d = 0#usize
      | .Raw r => d = r.depth
      | .Walkdir wd => d = env.wdEntryDepth wd ⦄

recall DirEntry.ino_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.ino self ⦃ (res : Option U64) =>
      match self.dent with
      | .Stdin => res = none
      | .Raw r => res = some r.ino
      | .Walkdir wd => res = some (env.wdEntryIno wd) ⦄

recall DirEntry.error_spec (self : WalkDirEntry)
    (hOpt : OptionAsRefClause) :
    DirEntry.error self ⦃ (res : Option IgnoreError) => res = self.err ⦄

recall WalkBuilder.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.empty ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = [] ∧ wbHasEmptyDefaults env wb ⦄

recall WalkBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.new asRefInst root ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = [env.pathBytes target] ∧
      wbHasEmptyDefaults env wb ⦄

recall WalkBuilder.from_iter_spec {P I It : Type}
    (asRefInst : AsRef P FsPath)
    (intoIterInst : IntoIterTy I P It)
    (env : IgnoreEnv) (paths : I) (elems : List P) (resolved : List FsPath)
    (hDom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.from_iter asRefInst intoIterInst paths ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = resolved.map env.pathBytes ∧
      wbHasEmptyDefaults env wb ⦄

recall WalkBuilder.build_spec (env : IgnoreEnv) (self : WalkBuilder)
    (hMin : supportedSeqMinDepth self.min_depth)
    (hCbs : walkCallbacksSafe env self.filter self.sorter)
    (hMatchers : ignoreBuilderMatchersValid env self.ig_builder)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    WalkBuilder.build self ⦃ (w : Walk) =>
      walkStateInvariant env w ∧
      w.it = none ∧
      (env.walkRemainingRoots w.its).map (fun r => env.pathBufBytes r.1) =
        wbRootBytes env self ∧
      (env.arcIgnoreInner w.ig_root.inner).opts = wbOpts self ∧
      w.max_depth = self.max_depth ∧
      w.max_filesize = self.max_filesize ∧
      w.skip = self.skip ∧
      (match w.filter, self.filter with
       | none, none => True
       | some f1, some f2 => ∀ de, env.filterEval f1 de = env.filterEval f2 de
       | _, _ => False) ⦄

recall WalkBuilder.build_matchers_spec (env : IgnoreEnv) (self : WalkBuilder)
    (hMatchers : ignoreBuilderMatchersValid env self.ig_builder)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hInc : IgnoreIncrementalOpaqueBundle env) :
    WalkBuilder.build_matchers self
      ⦃ (ms : alloc.vec.Vec IncrementalIgnore) =>
        ms.val.map (fun m => env.pathBufBytes m.root) = wbRootBytes env self ∧
        ∀ m, m ∈ ms.val →
          incrementalInvariant env m ∧
          m.options.min_depth = self.min_depth ∧
          m.options.max_depth = self.max_depth ∧
          m.options.max_filesize = self.max_filesize ∧
          m.options.follow_links = self.follow_links ∧
          (match m.ignore with
           | .Unloaded ig | .Loaded ig =>
             (env.arcIgnoreInner ig.inner).opts = wbOpts self
           | .NotDirectory | .Stdin => True) ⦄

recall WalkBuilder.build_parallel_spec (env : IgnoreEnv) (self : WalkBuilder)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hPar : WalkParallelNewContract env)
    (hCbInit : WalkDynCbsInitContract env)
    (hLogD : LogDiscoveredCwdContract)
    (hLogF : LogFailedCwdContract) :
    WalkBuilder.build_parallel self ⦃ (wp : WalkParallelTy) =>
      parallelConfigMatches env self wp ⦄

recall WalkBuilder.add_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : WalkBuilder) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hCap : self.paths.length < Usize.max)
    (hStd : IgnoreStdExtContract env) :
    WalkBuilder.add asRefInst self path
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbRootBytes env res = wbRootBytes env self ++ [env.pathBytes target] ∧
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
        back = id ⦄

recall WalkBuilder.add_overflow_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : WalkBuilder) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hFull : self.paths.length = Usize.max)
    (hStd : IgnoreStdExtContract env) :
    WalkBuilder.add asRefInst self path = fail .maximumSizeExceeded

recall WalkBuilder.max_depth_spec
    (self : WalkBuilder) (depth : Option Usize)
    (hOrd : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.max_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_depth := clampMaxDepth self.min_depth depth }
          res back ⦄

recall WalkBuilder.min_depth_spec
    (self : WalkBuilder) (depth : Option Usize)
    (hOrd : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.min_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with min_depth := clampMinDepth self.max_depth depth }
          res back ⦄

recall WalkBuilder.follow_links_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.follow_links self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost
          { wbUpdateOpts self (fun o => { o with follow_links := yes }) with
            follow_links := yes } res back ⦄

recall WalkBuilder.max_filesize_spec
    (self : WalkBuilder) (filesize : Option U64) :
    WalkBuilder.impl.max_filesize self filesize
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_filesize := filesize } res back ⦄

recall WalkBuilder.threads_spec (self : WalkBuilder) (n : Usize) :
    WalkBuilder.impl.threads self n
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with threads := n } res back ⦄

recall WalkBuilder.add_ignore_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : WalkBuilder) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hCap : (wbExplicitIgnores self).length < Usize.max)
    (hFileCap : ∀ ls, env.fileLines (env.pathBytes target) = some ls →
      (foldFileLines env.globCompiles false true ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hIo : IoErrOtherStringContract)
    (hLogD : LogDiscoveredCwdContract)
    (hLogF : LogFailedCwdContract) :
    WalkBuilder.add_ignore asRefInst self path
      ⦃ (err : Option IgnoreError) (b : WalkBuilder) =>
        b.paths = self.paths ∧
        b.max_depth = self.max_depth ∧
        b.min_depth = self.min_depth ∧
        b.max_filesize = self.max_filesize ∧
        b.follow_links = self.follow_links ∧
        b.same_file_system = self.same_file_system ∧
        b.threads = self.threads ∧
        b.sorter = self.sorter ∧
        b.skip = self.skip ∧
        b.filter = self.filter ∧
        wbOpts b = wbOpts self ∧
        let cwdKnown : Bool :=
          match env.onceLockVal self.global_gitignores_relative_to with
          | some (.Ok _) => true
          | some (.Err _) => false
          | none => env.currentDir.isSome
        if !cwdKnown then
          wbExplicitIgnores b = wbExplicitIgnores self ∧
          ∃ e, err = some e ∧ errorIsIo e = true
        else
          (wbExplicitIgnores b = wbExplicitIgnores self ∧ err.isSome = true) ∨
          (∃ gi, gitignoreInvariant env gi ∧
            wbExplicitIgnores b = wbExplicitIgnores self ++ [gi] ∧
            match env.fileLines (env.pathBytes target) with
            | none => ∃ e, err = some e ∧ errorIsIo e = true
            | some ls =>
              let summary := foldFileLines env.globCompiles false true ls
              err.isSome = !summary.taggedErrors.isEmpty) ⦄

recall WalkBuilder.add_custom_ignore_filename_spec {S : Type}
    (asRefInst : AsRef S OsStrTy)
    (env : IgnoreEnv) (self : WalkBuilder) (file_name : S) (target : OsStrTy)
    (hAsRef : asRefReturns asRefInst file_name target)
    (hCap : (wbCustomIgnoreNames self).length < Usize.max)
    (hStd : IgnoreStdExtContract env) :
    WalkBuilder.add_custom_ignore_filename asRefInst self file_name
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ os, env.osStringBytes os = env.osStrBytes target ∧
          wbCustomIgnoreNames res = wbCustomIgnoreNames self ++ [os] ∧
          res.paths = self.paths ∧
          res.max_depth = self.max_depth ∧
          res.min_depth = self.min_depth ∧
          res.max_filesize = self.max_filesize ∧
          res.follow_links = self.follow_links ∧
          res.same_file_system = self.same_file_system ∧
          res.threads = self.threads ∧
          res.sorter = self.sorter ∧
          res.skip = self.skip ∧
          res.filter = self.filter ∧
          res.ig_builder.dir_path = self.ig_builder.dir_path ∧
          res.ig_builder.overrides = self.ig_builder.overrides ∧
          res.ig_builder.types = self.ig_builder.types ∧
          res.ig_builder.explicit_ignores = self.ig_builder.explicit_ignores ∧
          res.ig_builder.global_gitignores_relative_to =
            self.ig_builder.global_gitignores_relative_to ∧
          wbOpts res = wbOpts self ∧
          back = id ⦄

recall WalkBuilder.overrides_spec (env : IgnoreEnv)
    (self : WalkBuilder) (overrides : Override)
    (hArc : ArcWrapOverrideClause env) :
    WalkBuilder.overrides self overrides
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ a, env.arcOverride a = overrides ∧
          res = { self with ig_builder := { self.ig_builder with overrides := a } } ∧
          back = id ⦄

recall WalkBuilder.types_spec (env : IgnoreEnv)
    (self : WalkBuilder) (types : Types)
    (hArc : ArcWrapTypesClause env) :
    WalkBuilder.types self types
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ a, env.arcTypes a = types ∧
          res = { self with ig_builder := { self.ig_builder with types := a } } ∧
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
    (fnInst : FnTy F (FsPath × FsPath) Ordering)
    (env : IgnoreEnv) (self : WalkBuilder) (cmp : F)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.sort_by_file_path fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ sr, res = { self with sorter := some sr } ∧
          (∀ p1 p2, env.sorterCompare sr p1 p2 = fnInst.call cmp (p1, p2)) ∧
          back = id ⦄

recall WalkBuilder.sort_by_file_name_spec {F : Type}
    (fnInst : FnTy F (OsStrTy × OsStrTy) Ordering)
    (env : IgnoreEnv) (self : WalkBuilder) (cmp : F)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.sort_by_file_name fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ sr, res = { self with sorter := some sr } ∧
          (∀ p1 p2 o1 o2, env.osStrBytes o1 = env.pathBytes p1 →
            env.osStrBytes o2 = env.pathBytes p2 →
            env.sorterCompare sr p1 p2 = fnInst.call cmp (o1, o2)) ∧
          back = id ⦄

recall WalkBuilder.same_file_system_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.same_file_system self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with same_file_system := yes } res back ⦄

recall WalkBuilder.skip_stdout_spec (env : IgnoreEnv)
    (self : WalkBuilder) (yes : Bool)
    (hSkip : SkipStdoutClause env) :
    WalkBuilder.skip_stdout self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.skip.map env.arcHandle = expectedSkipStdoutHandle env yes ∧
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
        back = id ⦄

recall WalkBuilder.filter_entry_spec {P : Type}
    (fnInst : FnTy P WalkDirEntry Bool)
    (env : IgnoreEnv) (self : WalkBuilder) (filter : P)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.filter_entry fnInst self filter
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ fl, res = { self with filter := some fl } ∧
          (∀ de, env.filterEval fl de = fnInst.call filter de) ∧
          back = id ⦄

recall Walk.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hTy : IgnoreTypesOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    Walk.new asRefInst root ⦃ (w : Walk) =>
      walkStateInvariant env w ∧
      w.it = none ∧
      (env.walkRemainingRoots w.its).map (fun r => env.pathBufBytes r.1) =
        [env.pathBytes target] ∧
      (env.arcIgnoreInner w.ig_root.inner).opts = defaultIgnoreOptions ∧
      w.max_depth = none ∧
      w.max_filesize = none ∧
      w.skip = none ∧
      w.filter = none ⦄

recall Walk.from_iter_spec {P I It : Type}
    (asRefInst : AsRef P FsPath)
    (intoIterInst : IntoIterTy I P It)
    (env : IgnoreEnv) (paths : I) (elems : List P) (resolved : List FsPath)
    (hDom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hTy : IgnoreTypesOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    Walk.from_iter asRefInst intoIterInst paths ⦃ (w : Walk) =>
      walkStateInvariant env w ∧
      w.it = none ∧
      (env.walkRemainingRoots w.its).map (fun r => env.pathBufBytes r.1) =
        resolved.map env.pathBytes ∧
      (env.arcIgnoreInner w.ig_root.inner).opts = defaultIgnoreOptions ∧
      w.max_depth = none ∧
      w.max_filesize = none ∧
      w.skip = none ∧
      w.filter = none ⦄

recall Walk.next_spec (env : IgnoreEnv) (self : Walk)
    (hInv : walkStateInvariant env self)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    walkNext self
      ⦃ (item : Option (core.result.Result WalkDirEntry IgnoreError)) (w' : Walk) =>
        walkStepRel env self item w' ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'ignore.walk.DirEntry.into_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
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
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.IntoIter.skip_current_dir,
 walkdir.WalkDir.follow_links,
 walkdir.WalkDir.max_depth,
 walkdir.WalkDir.min_depth,
 walkdir.WalkDir.new,
 walkdir.WalkDir.same_file_system,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 core.io.error.Error,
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
 core.io.error.Error.Insts.CoreConvertFromError.from,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms DirEntry.into_path_spec

/--
info: 'ignore.walk.DirEntry.path_is_symlink_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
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
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.IntoIter.skip_current_dir,
 walkdir.WalkDir.follow_links,
 walkdir.WalkDir.max_depth,
 walkdir.WalkDir.min_depth,
 walkdir.WalkDir.new,
 walkdir.WalkDir.same_file_system,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 core.io.error.Error,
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
 core.io.error.Error.Insts.CoreConvertFromError.from,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms DirEntry.path_is_symlink_spec

/--
info: 'ignore.walk.DirEntry.is_stdin_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.fs.FileType,
 std.path.PathBuf,
 walkdir.dent.DirEntry,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms DirEntry.is_stdin_spec

/--
info: 'ignore.walk.DirEntry.file_type_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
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
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.IntoIter.skip_current_dir,
 walkdir.WalkDir.follow_links,
 walkdir.WalkDir.max_depth,
 walkdir.WalkDir.min_depth,
 walkdir.WalkDir.new,
 walkdir.WalkDir.same_file_system,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 core.io.error.Error,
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
 core.io.error.Error.Insts.CoreConvertFromError.from,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms DirEntry.file_type_spec

/--
info: 'ignore.walk.DirEntry.file_name_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 core.hint.must_use,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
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
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.IntoIter.skip_current_dir,
 walkdir.WalkDir.follow_links,
 walkdir.WalkDir.max_depth,
 walkdir.WalkDir.min_depth,
 walkdir.WalkDir.new,
 walkdir.WalkDir.same_file_system,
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
 walkdir.IntoIter.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 walkdir.WalkDir.Insts.CoreIterTraitsCollectIntoIteratorResultDirEntryErrorIntoIter.into_iter,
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
 walkdir.dent.DirEntry.Insts.CoreCloneClone.clone,
 walkdir.dent.DirEntry.Insts.WalkdirDentDirEntryExt.ino,
 core.io.error.Error.Insts.CoreConvertFromError.from,
 core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms DirEntry.file_name_spec

/--
info: 'ignore.walk.DirEntry.depth_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.IntoIter.skip_current_dir,
 walkdir.WalkDir.follow_links,
 walkdir.WalkDir.max_depth,
 walkdir.WalkDir.min_depth,
 walkdir.WalkDir.new,
 walkdir.WalkDir.same_file_system,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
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
 walkdir.IntoIter.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 walkdir.WalkDir.Insts.CoreIterTraitsCollectIntoIteratorResultDirEntryErrorIntoIter.into_iter,
 walkdir.dent.DirEntry.Insts.CoreCloneClone.clone,
 walkdir.dent.DirEntry.Insts.WalkdirDentDirEntryExt.ino,
 core.io.error.Error.Insts.CoreConvertFromError.from]
-/
#guard_msgs in
#print axioms DirEntry.depth_spec

/--
info: 'ignore.walk.DirEntry.ino_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.IntoIter.skip_current_dir,
 walkdir.WalkDir.follow_links,
 walkdir.WalkDir.max_depth,
 walkdir.WalkDir.min_depth,
 walkdir.WalkDir.new,
 walkdir.WalkDir.same_file_system,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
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
 walkdir.IntoIter.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 walkdir.WalkDir.Insts.CoreIterTraitsCollectIntoIteratorResultDirEntryErrorIntoIter.into_iter,
 walkdir.dent.DirEntry.Insts.CoreCloneClone.clone,
 walkdir.dent.DirEntry.Insts.WalkdirDentDirEntryExt.ino,
 core.io.error.Error.Insts.CoreConvertFromError.from]
-/
#guard_msgs in
#print axioms DirEntry.ino_spec

/--
info: 'ignore.walk.DirEntry.error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.fs.FileType,
 std.path.PathBuf,
 walkdir.dent.DirEntry,
 core.io.error.Error,
 core.option.Option.as_ref]
-/
#guard_msgs in
#print axioms DirEntry.error_spec

/--
info: 'ignore.walk.WalkBuilder.empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 default_types.DEFAULT_TYPES,
 log_opened_gitignore,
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
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 file_io.lines,
 file_io.next_line,
 file_io.read_file_buffered,
 gitignore.matches_pool.MatchesPool,
 matches_pool.matched_glob_index,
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
 dirs_map.DirsMap,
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
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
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
 gitignore.matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 types.matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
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
#print axioms WalkBuilder.empty_spec

/--
info: 'ignore.walk.WalkBuilder.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 default_types.DEFAULT_TYPES,
 log_opened_gitignore,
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
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 file_io.lines,
 file_io.next_line,
 file_io.read_file_buffered,
 gitignore.matches_pool.MatchesPool,
 matches_pool.matched_glob_index,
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
 dirs_map.DirsMap,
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
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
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
 gitignore.matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 types.matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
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
#print axioms WalkBuilder.new_spec

/--
info: 'ignore.walk.WalkBuilder.from_iter_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 default_types.DEFAULT_TYPES,
 log_opened_gitignore,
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
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 file_io.lines,
 file_io.next_line,
 file_io.read_file_buffered,
 gitignore.matches_pool.MatchesPool,
 matches_pool.matched_glob_index,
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
 dirs_map.DirsMap,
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
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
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
 gitignore.matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 types.matches_pool.MatchesPool.Insts.CoreCloneClone.clone,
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
#print axioms WalkBuilder.from_iter_spec

/--
info: 'ignore.walk.WalkBuilder.add_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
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
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 core.io.error.Error,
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
 std.ffi.os_str.OsStr.as_encoded_bytes,
 std.ffi.os_str.OsStr.is_empty,
 std.ffi.os_str.OsStr.new,
 std.ffi.os_str.OsStr.to_os_string,
 std.ffi.os_str.OsString.as_os_str,
 std.sync.once_lock.OnceLock.get_or_init,
 std.sync.once_lock.OnceLock.new,
 std.sync.once_lock.OnceLock.set,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms WalkBuilder.add_spec

/--
info: 'ignore.walk.WalkBuilder.add_overflow_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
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
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 core.io.error.Error,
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
 std.ffi.os_str.OsStr.as_encoded_bytes,
 std.ffi.os_str.OsStr.is_empty,
 std.ffi.os_str.OsStr.new,
 std.ffi.os_str.OsStr.to_os_string,
 std.ffi.os_str.OsString.as_os_str,
 std.sync.once_lock.OnceLock.get_or_init,
 std.sync.once_lock.OnceLock.new,
 std.sync.once_lock.OnceLock.set,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms WalkBuilder.add_overflow_spec

/--
info: 'ignore.walk.WalkBuilder.max_depth_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp]
-/
#guard_msgs in
#print axioms WalkBuilder.max_depth_spec

/--
info: 'ignore.walk.WalkBuilder.min_depth_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp]
-/
#guard_msgs in
#print axioms WalkBuilder.min_depth_spec

/--
info: 'ignore.walk.WalkBuilder.follow_links_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.follow_links_spec

/--
info: 'ignore.walk.WalkBuilder.max_filesize_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.max_filesize_spec

/--
info: 'ignore.walk.WalkBuilder.threads_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.threads_spec

/--
info: 'ignore.walk.WalkBuilder.add_custom_ignore_filename_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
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
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 core.io.error.Error,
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
 std.ffi.os_str.OsStr.as_encoded_bytes,
 std.ffi.os_str.OsStr.is_empty,
 std.ffi.os_str.OsStr.new,
 std.ffi.os_str.OsStr.to_os_string,
 std.ffi.os_str.OsString.as_os_str,
 std.sync.once_lock.OnceLock.get_or_init,
 std.sync.once_lock.OnceLock.new,
 std.sync.once_lock.OnceLock.set,
 std.fs.FileType.Insts.CoreCloneClone.clone,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreCmpPartialEqShared0Path.eq,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreConvertFromOsString.from,
 std.path.PathBuf.Insts.CoreConvertFromShared0T.from,
 std.path.PathBuf.Insts.CoreConvertFromString.from,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes,
 std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.from_bytes,
 std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms WalkBuilder.add_custom_ignore_filename_spec

/--
info: 'ignore.walk.WalkBuilder.overrides_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 alloc.sync.Arc.new,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.overrides_spec

/--
info: 'ignore.walk.WalkBuilder.types_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 alloc.sync.Arc.new,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.types_spec

/--
info: 'ignore.walk.WalkBuilder.standard_filters_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.standard_filters_spec

/--
info: 'ignore.walk.WalkBuilder.hidden_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.hidden_spec

/--
info: 'ignore.walk.WalkBuilder.parents_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.parents_spec

/--
info: 'ignore.walk.WalkBuilder.ignore_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.ignore_spec

/--
info: 'ignore.walk.WalkBuilder.git_global_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.git_global_spec

/--
info: 'ignore.walk.WalkBuilder.git_ignore_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.git_ignore_spec

/--
info: 'ignore.walk.WalkBuilder.git_exclude_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.git_exclude_spec

/--
info: 'ignore.walk.WalkBuilder.require_git_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.require_git_spec

/--
info: 'ignore.walk.WalkBuilder.ignore_case_insensitive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.ignore_case_insensitive_spec

/--
info: 'ignore.walk.WalkBuilder.sort_by_file_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 dyn_cbs.new_filter,
 dyn_cbs.sorter_by_name,
 dyn_cbs.sorter_by_path,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock,
 dyn_cbs.Filter.Insts.CoreCloneClone.clone,
 dyn_cbs.Sorter.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms WalkBuilder.sort_by_file_path_spec

/--
info: 'ignore.walk.WalkBuilder.sort_by_file_name_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 dyn_cbs.new_filter,
 dyn_cbs.sorter_by_name,
 dyn_cbs.sorter_by_path,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock,
 dyn_cbs.Filter.Insts.CoreCloneClone.clone,
 dyn_cbs.Sorter.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms WalkBuilder.sort_by_file_name_spec

/--
info: 'ignore.walk.WalkBuilder.same_file_system_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 same_file.Handle,
 alloc.sync.Arc,
 gitignore.matches_pool.MatchesPool,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 core.io.error.Error,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.same_file_system_spec

/--
info: 'ignore.walk.WalkBuilder.skip_stdout_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 same_file.Handle.as_file,
 same_file.Handle.stdout,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 alloc.sync.Arc.new,
 core.io.error.Error,
 core.result.Result.is_ok_and,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.File.metadata,
 std.fs.Metadata.is_file,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms WalkBuilder.skip_stdout_spec

/--
info: 'ignore.walk.WalkBuilder.filter_entry_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 globset.GlobSetBuilder,
 same_file.Handle,
 walkdir.IntoIter,
 walkdir.WalkDir,
 alloc.sync.Arc,
 compiled_cache.CompiledCache,
 compiled_cache.ParentLink,
 file_io.Lines,
 gitignore.matches_pool.MatchesPool,
 globset.glob.Glob,
 globset.glob.GlobBuilder,
 dirs_map.DirsMap,
 std.fs.File,
 std.fs.FileType,
 std.fs.Metadata,
 std.path.Path,
 std.path.PathBuf,
 types.matches_pool.MatchesPool,
 types_map.TypesMap,
 dyn_cbs.Filter,
 dyn_cbs.Sorter,
 dyn_cbs.new_filter,
 dyn_cbs.sorter_by_name,
 dyn_cbs.sorter_by_path,
 parallel_walk.WalkParallel,
 walkdir.dent.DirEntry,
 walkdir.error.Error,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.sync.once_lock.OnceLock,
 dyn_cbs.Filter.Insts.CoreCloneClone.clone,
 dyn_cbs.Sorter.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms WalkBuilder.filter_entry_spec

-- === End axiom guards ===

end ignore.walk
