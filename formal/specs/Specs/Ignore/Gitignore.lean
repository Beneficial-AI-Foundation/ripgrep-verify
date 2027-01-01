import Proofs.Ignore.Gitignore

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.gitignore

recall Glob.from_spec (env : IgnoreEnv) (self : GiGlob)
    (hPath : PathBufAsPathClause env) :
    Glob.impl.from self ⦃ (res : Option FsPath) =>
      res.map env.pathBytes = self.«from».map env.pathBufBytes ⦄

recall Glob.original_spec (env : IgnoreEnv) (self : GiGlob)
    (hFit : StringFitsUsize self.original)
    (hStr : StringDerefClause env) :
    Glob.impl.original self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.original ∧
      ValidUtf8 res self.original ⦄

recall Glob.actual_spec (env : IgnoreEnv) (self : GiGlob)
    (hFit : StringFitsUsize self.actual)
    (hStr : StringDerefClause env) :
    Glob.impl.actual self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.actual ∧
      ValidUtf8 res self.actual ⦄

recall Glob.is_whitelist_spec (self : GiGlob) :
    Glob.impl.is_whitelist self ⦃ (res : Bool) => res = self.is_whitelist ⦄

recall Glob.is_only_dir_spec (self : GiGlob) :
    Glob.impl.is_only_dir self ⦃ (res : Bool) => res = self.is_only_dir ⦄

recall Gitignore.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    Gitignore.empty ⦃ (gi : Gitignore) =>
      gitignoreInvariant env gi ∧
      env.pathBufBytes gi.root = [] ∧
      env.globSetSpecs gi.set = [] ∧
      giGlobs gi = [] ∧
      giNumIgnores gi = 0#u64 ∧
      giNumWhitelists gi = 0#u64 ⦄

recall Gitignore.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (gitignore_path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst gitignore_path target)
    (hCap : ∀ ls, env.fileLines (env.pathBytes target) = some ls →
      (foldFileLines env.globCompiles false true ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    Gitignore.new asRefInst gitignore_path
      ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
        gitignoreInvariant env gi ∧
        match env.fileLines (env.pathBytes target) with
        | none =>
          giGlobs gi = [] ∧ env.globSetSpecs gi.set = [] ∧
          ∃ e, err = some e ∧ errorIsIo e = true
        | some ls =>
          let summary := foldFileLines env.globCompiles false true ls
          (giGlobs gi = [] ∧ env.globSetSpecs gi.set = [] ∧
            env.pathBufBytes gi.root = [] ∧ err.isSome = true ∧
            ¬ summary.addedRules.isEmpty) ∨
          (env.pathBufBytes gi.root =
              (stdParentBytes (env.pathBytes target)).getD [] ∧
            env.globSetSpecs gi.set = summary.addedRules.map Prod.snd ∧
            (giGlobs gi).length = summary.addedRules.length ∧
            (∀ (i : Nat) (h1 : i < (giGlobs gi).length)
               (h2 : i < summary.addedRules.length),
              let g := (giGlobs gi)[i]'h1
              let r := (summary.addedRules[i]'h2).1
              g.original = r.original ∧ g.actual = r.actual ∧
              g.is_whitelist = r.isWhitelist ∧ g.is_only_dir = r.isOnlyDir) ∧
            err.isSome = !summary.taggedErrors.isEmpty) ⦄

recall Gitignore.global_spec (env : IgnoreEnv)
    (hCap : ∀ p ls, resolveGitconfigExcludesPure env = some p →
      env.isFilePath p = true → env.fileLines p = some ls →
      (foldFileLines env.globCompiles false true ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    Gitignore.global ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
      gitignoreInvariant env gi ∧
      match resolveGitconfigExcludesPure env with
      | none =>
        env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
        env.globSetSpecs gi.set = [] ∧ err = none
      | some cfgPath =>
        if !env.isFilePath cfgPath then
          env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
          env.globSetSpecs gi.set = [] ∧ err = none
        else
          match env.fileLines cfgPath with
          | none =>
            env.pathBufBytes gi.root = env.currentDir.getD [] ∧
            giGlobs gi = [] ∧ env.globSetSpecs gi.set = [] ∧ err = none
          | some ls =>
            let summary := foldFileLines env.globCompiles false true ls
            (env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
              env.globSetSpecs gi.set = [] ∧ err.isSome = true ∧
              ¬ summary.addedRules.isEmpty) ∨
            (env.pathBufBytes gi.root = env.currentDir.getD [] ∧
              env.globSetSpecs gi.set = summary.addedRules.map Prod.snd ∧
              (giGlobs gi).length = summary.addedRules.length) ⦄

recall Gitignore.path_spec (env : IgnoreEnv) (self : Gitignore)
    (hDeref : PathBufDerefClause env) :
    Gitignore.path self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄

recall Gitignore.is_empty_spec (env : IgnoreEnv) (self : Gitignore)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetIsEmptyClause env) :
    Gitignore.is_empty self ⦃ (res : Bool) =>
      res = (giGlobs self).isEmpty ⦄

recall Gitignore.len_spec (env : IgnoreEnv) (self : Gitignore)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetLenClause env) :
    Gitignore.len self ⦃ (res : Usize) =>
      res.val = (giGlobs self).length ⦄

recall Gitignore.num_ignores_spec (self : Gitignore) :
    Gitignore.impl.num_ignores self ⦃ (res : U64) => res = giNumIgnores self ⦄

recall Gitignore.num_whitelists_spec (self : Gitignore) :
    Gitignore.impl.num_whitelists self ⦃ (res : U64) =>
      res = giNumWhitelists self ⦄

recall Gitignore.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Gitignore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Gitignore.matched asRefInst self path is_dir
      ⦃ (res : Match GiGlob) =>
        res = giDirectMatch env self (env.pathBytes target) is_dir ∧
        matchPolarityValid res ⦄

recall Gitignore.matched_path_or_any_parents_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Gitignore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hUnrooted : ¬ (giGlobs self).isEmpty →
      bytesHasRoot (giStrippedBytes env self (env.pathBytes target)) = false)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir
      ⦃ (res : Match GiGlob) =>
        res = giMatchOrParents env self (env.pathBytes target) is_dir ∧
        matchPolarityValid res ⦄

recall Gitignore.matched_path_or_any_parents_rooted_panic {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Gitignore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hNonEmpty : ¬ (giGlobs self).isEmpty)
    (hAsRef : asRefReturns asRefInst path target)
    (hRooted : bytesHasRoot (giStrippedBytes env self (env.pathBytes target)) = true)
    (hExt : IgnoreExtBundle env) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir =
      fail .assertionFailure

recall GitignoreBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env) :
    GitignoreBuilder.new asRefInst root ⦃ (b : GitignoreBuilder) =>
      gitignoreBuilderInvariant env b ∧
      env.pathBufBytes b.root = env.pathBytes target ∧
      gbGlobs b = [] ∧
      b.case_insensitive = false ∧
      b.allow_unclosed_class = true ⦄

recall GitignoreBuilder.build_spec (env : IgnoreEnv) (self : GitignoreBuilder)
    (hInv : gitignoreBuilderInvariant env self)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    GitignoreBuilder.build self
      ⦃ (res : core.result.Result Gitignore IgnoreError) =>
        match res with
        | .Ok gi =>
          gitignoreInvariant env gi ∧
          env.globSetSpecs gi.set = env.globSetBuilderSpecs self.builder ∧
          env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
          giGlobs gi = gbGlobs self
        | .Err _ => ¬ (gbGlobs self).isEmpty ⦄

recall GitignoreBuilder.build_global_spec (env : IgnoreEnv)
    (self : GitignoreBuilder)
    (hInv : gitignoreBuilderInvariant env self)
    (hCap : ∀ p ls, resolveGitconfigExcludesPure env = some p →
      env.isFilePath p = true → env.fileLines p = some ls →
      self.globs.length +
        (foldFileLines env.globCompiles self.case_insensitive
          self.allow_unclosed_class ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    GitignoreBuilder.build_global self
      ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
        gitignoreInvariant env gi ∧
        match resolveGitconfigExcludesPure env with
        | none =>
          env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
          env.globSetSpecs gi.set = [] ∧ giNumIgnores gi = 0#u64 ∧
          giNumWhitelists gi = 0#u64 ∧ err = none
        | some cfgPath =>
          if !env.isFilePath cfgPath then
            env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
            env.globSetSpecs gi.set = [] ∧ giNumIgnores gi = 0#u64 ∧
            giNumWhitelists gi = 0#u64 ∧ err = none
          else
            match env.fileLines cfgPath with
            | none =>
              (env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
                env.globSetSpecs gi.set = [] ∧ err.isSome = true ∧
                ¬ (gbGlobs self).isEmpty) ∨
              (env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
                giGlobs gi = gbGlobs self ∧
                env.globSetSpecs gi.set = env.globSetBuilderSpecs self.builder ∧
                err = none)
            | some ls =>
              let summary := foldFileLines env.globCompiles self.case_insensitive
                self.allow_unclosed_class ls
              (env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
                env.globSetSpecs gi.set = [] ∧ err.isSome = true ∧
                ¬ (gbGlobs self).isEmpty ∨ ¬ summary.addedRules.isEmpty) ∨
              (env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
                env.globSetSpecs gi.set =
                  env.globSetBuilderSpecs self.builder ++ summary.addedRules.map Prod.snd ∧
                (giGlobs gi).length = (gbGlobs self).length + summary.addedRules.length) ⦄

recall GitignoreBuilder.add_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : GitignoreBuilder) (path : P) (target : FsPath)
    (hInv : gitignoreBuilderInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hCap : ∀ ls, env.fileLines (env.pathBytes target) = some ls →
      self.globs.length +
        (foldFileLines env.globCompiles self.case_insensitive
          self.allow_unclosed_class ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    GitignoreBuilder.add asRefInst self path
      ⦃ (err : Option IgnoreError) (b : GitignoreBuilder) =>
        gitignoreBuilderInvariant env b ∧
        b.root = self.root ∧
        b.case_insensitive = self.case_insensitive ∧
        b.allow_unclosed_class = self.allow_unclosed_class ∧
        match env.fileLines (env.pathBytes target) with
        | none =>
          gbGlobs b = gbGlobs self ∧
          env.globSetBuilderSpecs b.builder = env.globSetBuilderSpecs self.builder ∧
          ∃ e, err = some e ∧ errorIsIo e = true
        | some ls =>
          let summary := foldFileLines env.globCompiles self.case_insensitive
            self.allow_unclosed_class ls
          env.globSetBuilderSpecs b.builder =
            env.globSetBuilderSpecs self.builder ++ summary.addedRules.map Prod.snd ∧
          (gbGlobs b).take (gbGlobs self).length = gbGlobs self ∧
          (gbGlobs b).length = (gbGlobs self).length + summary.addedRules.length ∧
          (∀ (i : Nat) (h1 : i < summary.addedRules.length)
             (h2 : (gbGlobs self).length + i < (gbGlobs b).length),
            let g := (gbGlobs b)[(gbGlobs self).length + i]'h2
            let r := (summary.addedRules[i]'h1).1
            g.original = r.original ∧ g.actual = r.actual ∧
            g.is_whitelist = r.isWhitelist ∧ g.is_only_dir = r.isOnlyDir) ∧
          err.isSome = !summary.taggedErrors.isEmpty ⦄

recall GitignoreBuilder.add_line_spec (env : IgnoreEnv)
    (self : GitignoreBuilder) («from» : Option FsPathBuf) (line : Str)
    (hInv : gitignoreBuilderInvariant env self)
    (hUtf8 : env.strIsValidUtf8 line)
    (hCap : self.globs.length < Usize.max)
    (hExt : IgnoreExtBundle env) :
    GitignoreBuilder.add_line self «from» line
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        match compileGiLinePure env.globCompiles self.case_insensitive
                self.allow_unclosed_class (env.strText line) with
        | .skip =>
          res = .Ok self ∧
          (∀ gb, back (.Ok gb) = gb) ∧
          (∀ e, back (.Err e) = self)
        | .added r spec =>
          ∃ b, res = .Ok b ∧
            gitignoreBuilderInvariant env b ∧
            b.root = self.root ∧
            b.case_insensitive = self.case_insensitive ∧
            b.allow_unclosed_class = self.allow_unclosed_class ∧
            env.globSetBuilderSpecs b.builder =
              env.globSetBuilderSpecs self.builder ++ [spec] ∧
            (∃ g, gbGlobs b = gbGlobs self ++ [g] ∧
              g.original = r.original ∧
              g.actual = r.actual ∧
              g.«from» = «from» ∧
              g.is_whitelist = r.isWhitelist ∧
              g.is_only_dir = r.isOnlyDir) ∧
            (∀ gb, back (.Ok gb) = gb) ∧
            (∀ e, back (.Err e) = b)
        | .globErr orig =>
          (∃ msg, res = .Err (.Glob (some orig) msg)) ∧
          (∀ r, back r = self) ⦄

recall GitignoreBuilder.case_insensitive_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.case_insensitive self yes
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        let expected := { self with case_insensitive := yes }
        res = .Ok expected ∧
        (∀ gb, back (.Ok gb) = gb) ∧
        (∀ e, back (.Err e) = expected) ⦄

recall GitignoreBuilder.allow_unclosed_class_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.allow_unclosed_class self yes
      ⦃ (res : GitignoreBuilder) (back : GitignoreBuilder → GitignoreBuilder) =>
        res = { self with allow_unclosed_class := yes } ∧ back = id ⦄

recall gitconfig_excludes_path_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hRead : GitignoreFileReadContract env) :
    gitconfig_excludes_path ⦃ (res : Option FsPathBuf) =>
      res.map env.pathBufBytes = resolveGitconfigExcludesPure env ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'ignore.gitignore.Glob.from_spec' depends on axioms: [propext,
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
 std.path.PathBuf.as_path,
 std.sync.once_lock.OnceLock]
-/
#guard_msgs in
#print axioms Glob.from_spec

/--
info: 'ignore.gitignore.Glob.original_spec' depends on axioms: [propext,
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
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms Glob.original_spec

/--
info: 'ignore.gitignore.Glob.actual_spec' depends on axioms: [propext,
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
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms Glob.actual_spec

/--
info: 'ignore.gitignore.Glob.is_whitelist_spec' depends on axioms: [propext, Classical.choice, Quot.sound, std.path.PathBuf]
-/
#guard_msgs in
#print axioms Glob.is_whitelist_spec

/--
info: 'ignore.gitignore.Glob.is_only_dir_spec' depends on axioms: [propext, Classical.choice, Quot.sound, std.path.PathBuf]
-/
#guard_msgs in
#print axioms Glob.is_only_dir_spec

/--
info: 'ignore.gitignore.Gitignore.empty_spec' depends on axioms: [propext,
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
#print axioms Gitignore.empty_spec

/--
info: 'ignore.gitignore.Gitignore.path_spec' depends on axioms: [propext,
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
#print axioms Gitignore.path_spec

/--
info: 'ignore.gitignore.Gitignore.is_empty_spec' depends on axioms: [propext,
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
#print axioms Gitignore.is_empty_spec

/--
info: 'ignore.gitignore.Gitignore.len_spec' depends on axioms: [propext,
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
 globset.GlobSet.len,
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
#print axioms Gitignore.len_spec

/--
info: 'ignore.gitignore.Gitignore.num_ignores_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 matches_pool.MatchesPool,
 std.path.PathBuf]
-/
#guard_msgs in
#print axioms Gitignore.num_ignores_spec

/--
info: 'ignore.gitignore.Gitignore.num_whitelists_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSet,
 matches_pool.MatchesPool,
 std.path.PathBuf]
-/
#guard_msgs in
#print axioms Gitignore.num_whitelists_spec

/--
info: 'ignore.gitignore.GitignoreBuilder.case_insensitive_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSetBuilder,
 std.path.PathBuf,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms GitignoreBuilder.case_insensitive_spec

/--
info: 'ignore.gitignore.GitignoreBuilder.allow_unclosed_class_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.GlobSetBuilder,
 std.path.PathBuf]
-/
#guard_msgs in
#print axioms GitignoreBuilder.allow_unclosed_class_spec

-- === End axiom guards ===

end ignore.gitignore
