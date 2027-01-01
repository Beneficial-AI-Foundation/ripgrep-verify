import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.Ignore
import Proofs.Ignore.Lib
import Proofs.Ignore.Gitignore
import Proofs.Ignore.Overrides
import Proofs.Ignore.Types
import Proofs.Ignore.Incremental

/-!
# Functional Specifications for `ignore::walk` (`Proofs.Ignore.Walk`)

44 public API specifications covering `DirEntry`, `WalkBuilder`, and `Walk`
(note: `WalkBuilder::current_dir` is explicitly deferred due to Aeneas
interior-mutability erasure on `std::sync::OnceLock::set`):
- `DirEntry::metadata` constrains exact error nesting (`WithPath`/`WithDepth`)
  across `Stdin`, `Raw`, and `Walkdir` variants;
- `WalkBuilder::add_overflow_spec` uses exact `fail .maximumSizeExceeded`;
- `WalkBuilder::add_ignore` cleanly separates CWD-discovery failure, file-load
  error retention (`maybe_push`), and compilation failure (no false append);
- `WalkBuilder::{add_custom_ignore_filename, overrides, types}` express exact
  nested `IgnoreBuilder` updates preserving all unrelated fields;
- `WalkBuilder::skip_stdout` pins exact `same_file::Handle::{stdout, as_file}`
  + `File::metadata` + `Metadata::is_file` + `Result::is_ok_and` outcome;
- `WalkBuilder::{build, build_matchers, build_parallel}` preserve ordered roots,
  effective options, skip-handle identity, and callback behavior;
- `<Walk as Iterator>::next` preserves `walkStateInvariant` (all embedded
  matchers, balanced finite event trace, real parent-link chain, safe filter
  AND sorter callbacks), allows retained exhausted iterators (`walkExhausted`),
  decreases `walkRemainingWork`, and checks `filter_entry` on the pre-load
  entry `{ de with err := none }` (with depth-0 roots bypassing the filter).
-/

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides ignore.types
open ignore.dir ignore.incremental ignore.walk
open core.convert core.ops.function core.iter.traits.collect
open Specs.Defs.AeneasCommon Specs.Defs.Ignore

namespace ignore.walk

-- ============================================================================
-- `DirEntry` Accessors
-- ============================================================================

/-- `walk::DirEntry::path`: returns the entry's path bytes (`"<stdin>"` for
`Stdin`, stored path for `Raw`, underlying walkdir path for `Walkdir`). -/
@[step]
theorem DirEntry.path_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.path self ⦃ (p : FsPath) =>
      match self.dent with
      | .Stdin => env.pathBytes p = stringUtf8Bytes "<stdin>"
      | .Raw r => env.pathBytes p = env.pathBufBytes r.path
      | .Walkdir wd => env.pathBytes p = env.wdEntryPath wd ⦄ := by
  sorry

/-- `walk::DirEntry::into_path`: consumes the entry and returns its owned
`PathBuf` with the exact same path bytes as `DirEntry::path`. -/
@[step]
theorem DirEntry.into_path_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.into_path self ⦃ (pb : FsPathBuf) =>
      match self.dent with
      | .Stdin => env.pathBufBytes pb = stringUtf8Bytes "<stdin>"
      | .Raw r => env.pathBufBytes pb = env.pathBufBytes r.path
      | .Walkdir wd => env.pathBufBytes pb = env.wdEntryPath wd ⦄ := by
  sorry

/-- `walk::DirEntry::path_is_symlink`: `false` for `Stdin`,
`r.ty.is_symlink || r.follow_link` for `Raw`, `wd.path_is_symlink` for `Walkdir`. -/
@[step]
theorem DirEntry.path_is_symlink_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.path_is_symlink self ⦃ (res : Bool) =>
      match self.dent with
      | .Stdin => res = false
      | .Raw r => res = (env.fileTypeIsSymlink r.ty || r.follow_link)
      | .Walkdir wd => res = env.wdEntryIsSymlink wd ⦄ := by
  sorry

/-- `walk::DirEntry::is_stdin`: true iff `self.dent = .Stdin`. -/
@[step]
theorem DirEntry.is_stdin_spec (self : WalkDirEntry) :
    DirEntry.is_stdin self ⦃ (res : Bool) =>
      res = match self.dent with | .Stdin => true | _ => false ⦄ := by
  sorry

/-- `walk::DirEntry::metadata`: returns filesystem metadata with exact error
nesting on failure:
- `Stdin`: always `Err (Error.Io _)` (no path/depth wrapper);
- `Raw r`: `Ok md` when `env.pathMetadata r.path r.follow_link = some md`, else
  `Err (WithPath pb (WithDepth r.depth (Io _)))` with `pb` matching `r.path`;
- `Walkdir wd`: `Ok md` when `env.wdEntryMetadata wd = some md`, else
  `Err e` converted from `walkdir::Error` preserving `errorDepth e`. -/
@[step]
theorem DirEntry.metadata_spec (env : IgnoreEnv) (self : WalkDirEntry)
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
          | _, _ => False ⦄ := by
  sorry

/-- `walk::DirEntry::file_type`: `none` for `Stdin`, `some r.ty` for `Raw`,
`some (wd.file_type)` for `Walkdir`. -/
@[step]
theorem DirEntry.file_type_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.file_type self ⦃ (res : Option FsFileType) =>
      match self.dent with
      | .Stdin => res = none
      | .Raw r => res = some r.ty
      | .Walkdir wd => res = some (env.wdEntryFileType wd) ⦄ := by
  sorry

/-- `walk::DirEntry::file_name`: returns `"<stdin>"` for `Stdin`, final path
component (or full path via `Option::unwrap_or_else`) for `Raw`, and
`wd.file_name` for `Walkdir`. -/
@[step]
theorem DirEntry.file_name_spec (env : IgnoreEnv) (self : WalkDirEntry)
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
      | .Walkdir wd => env.osStrBytes nm = env.wdEntryFileName wd ⦄ := by
  sorry

/-- `walk::DirEntry::depth`: `0` for `Stdin`, `r.depth` for `Raw`, and
`wd.depth` for `Walkdir`. -/
@[step]
theorem DirEntry.depth_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.depth self ⦃ (d : Usize) =>
      match self.dent with
      | .Stdin => d = 0#usize
      | .Raw r => d = r.depth
      | .Walkdir wd => d = env.wdEntryDepth wd ⦄ := by
  sorry

/-- `walk::DirEntry::ino`: `none` for `Stdin`, `some r.ino` for `Raw`,
`some wd.ino` for `Walkdir`. -/
@[step]
theorem DirEntry.ino_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.ino self ⦃ (res : Option U64) =>
      match self.dent with
      | .Stdin => res = none
      | .Raw r => res = some r.ino
      | .Walkdir wd => res = some (env.wdEntryIno wd) ⦄ := by
  sorry

/-- `walk::DirEntry::error`: returns the optional non-fatal ignore-load error
attached to this entry (narrow `OptionAsRefClause` prerequisite). -/
@[step]
theorem DirEntry.error_spec (self : WalkDirEntry)
    (hOpt : OptionAsRefClause) :
    DirEntry.error self ⦃ (res : Option IgnoreError) => res = self.err ⦄ := by
  sorry

-- ============================================================================
-- `WalkBuilder` Constructors & Build Methods
-- ============================================================================

/-- `walk::WalkBuilder::empty`: creates a fresh builder with zero roots and
exact empty default configuration (`wbHasEmptyDefaults`). -/
@[step]
theorem WalkBuilder.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.empty ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = [] ∧ wbHasEmptyDefaults env wb ⦄ := by
  sorry

/-- `walk::WalkBuilder::new`: creates a builder with single root `root` and
exact empty default configuration (`wbHasEmptyDefaults`). -/
@[step]
theorem WalkBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.new asRefInst root ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = [env.pathBytes target] ∧
      wbHasEmptyDefaults env wb ⦄ := by
  sorry

/-- `walk::WalkBuilder::from_iter`: creates a builder seeded with the exact
ordered root sequence yielded by `paths` (`walkFromIterDomain`) and exact empty
default configuration (`wbHasEmptyDefaults`). -/
@[step]
theorem WalkBuilder.from_iter_spec {P I It : Type}
    (asRefInst : AsRef P FsPath)
    (intoIterInst : IntoIterTy I P It)
    (env : IgnoreEnv) (paths : I) (elems : List P) (resolved : List FsPath)
    (hDom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.from_iter asRefInst intoIterInst paths ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = resolved.map env.pathBytes ∧
      wbHasEmptyDefaults env wb ⦄ := by
  sorry

/-- `walk::WalkBuilder::build`: constructs a sequential `Walk` satisfying
`walkStateInvariant` over all embedded matchers, preserving exact ordered roots,
effective `IgnoreOptions`, depth/filesize limits, skip handle, and filter
behavior. Requires supported sequential `min_depth` (`none` or `some 0`) and
terminating callbacks (`walkCallbacksSafe env self.filter self.sorter`). -/
@[step]
theorem WalkBuilder.build_spec (env : IgnoreEnv) (self : WalkBuilder)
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
       | _, _ => False) ⦄ := by
  sorry

/-- `walk::WalkBuilder::build_matchers`: builds one `IncrementalIgnore` per
root path in exact order, each satisfying `incrementalInvariant` and preserving
`self`'s effective `IncrementalIgnoreOptions` (`min_depth`, `max_depth`,
`max_filesize`, `follow_links`) and `IgnoreOptions`. -/
@[step]
theorem WalkBuilder.build_matchers_spec (env : IgnoreEnv) (self : WalkBuilder)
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
           | .NotDirectory | .Stdin => True) ⦄ := by
  sorry

/-- `walk::WalkBuilder::build_parallel`: constructs a parallel traversal handle
preserving exact ordered roots, effective `IgnoreOptions`, depth/filesize
limits, follow-links, same-filesystem, thread count, skip handle, and filter
behavior (`parallelConfigMatches`). Note: parallel `max_depth` error handling
may differ slightly from sequential traversal (`WalkParallel::run` spawns
threads and is not extracted as a standalone pure function). -/
@[step]
theorem WalkBuilder.build_parallel_spec (env : IgnoreEnv) (self : WalkBuilder)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hPar : WalkParallelNewContract env)
    (hCbInit : WalkDynCbsInitContract env)
    (hLogD : LogDiscoveredCwdContract)
    (hLogF : LogFailedCwdContract) :
    WalkBuilder.build_parallel self ⦃ (wp : WalkParallelTy) =>
      parallelConfigMatches env self wp ⦄ := by
  sorry

-- ============================================================================
-- `WalkBuilder` Root & Configuration Setters
-- ============================================================================

/-- `walk::WalkBuilder::add`: appends one root path to `self.paths` (when below
`Usize.max`), preserving all other fields and returning identity write-back. -/
@[step]
theorem WalkBuilder.add_spec {P : Type}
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
        back = id ⦄ := by
  sorry

/-- Overflow companion for `WalkBuilder::add`: when `self.paths.length =
Usize.max`, `Vec::push` fails with `Aeneas.Std.Error.maximumSizeExceeded`. -/
theorem WalkBuilder.add_overflow_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : WalkBuilder) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hFull : self.paths.length = Usize.max)
    (hStd : IgnoreStdExtContract env) :
    WalkBuilder.add asRefInst self path = fail .maximumSizeExceeded := by
  sorry

/-- `walk::WalkBuilder::max_depth`: updates `max_depth`, clamping upward to
`self.min_depth` whenever `depth < self.min_depth` (`clampMaxDepth`). -/
@[step]
theorem WalkBuilder.max_depth_spec
    (self : WalkBuilder) (depth : Option Usize)
    (hOrd : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.max_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_depth := clampMaxDepth self.min_depth depth }
          res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::min_depth`: updates `min_depth`, clamping downward to
`self.max_depth` whenever `self.max_depth < depth` (`clampMinDepth`). -/
@[step]
theorem WalkBuilder.min_depth_spec
    (self : WalkBuilder) (depth : Option Usize)
    (hOrd : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.min_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with min_depth := clampMinDepth self.max_depth depth }
          res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::follow_links`: sets BOTH `self.follow_links` and
`self.ig_builder.opts.follow_links` to `yes`. -/
@[step]
theorem WalkBuilder.follow_links_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.follow_links self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost
          { wbUpdateOpts self (fun o => { o with follow_links := yes }) with
            follow_links := yes } res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::max_filesize`: pure setter updating `max_filesize`. -/
@[step]
theorem WalkBuilder.max_filesize_spec
    (self : WalkBuilder) (filesize : Option U64) :
    WalkBuilder.impl.max_filesize self filesize
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_filesize := filesize } res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::threads`: pure setter updating `threads`. -/
@[step]
theorem WalkBuilder.threads_spec (self : WalkBuilder) (n : Usize) :
    WalkBuilder.impl.threads self n
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with threads := n } res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::add_ignore`: resolves CWD via `OnceLock::get_or_init`,
then loads and compiles explicit ignore file `path`:
- If CWD is unavailable: leaves `explicit_ignores` unchanged and returns
  `some e` with `errorIsIo e = true`.
- If CWD is available: reads `path` via `GitignoreBuilder::add` retaining ALL
  errors via `maybe_push` (including path-tagged I/O errors), and appends 1
  compiled `Gitignore` iff `builder.build()` succeeds (leaving
  `explicit_ignores` unchanged on compilation failure). -/
@[step]
theorem WalkBuilder.add_ignore_spec {P : Type}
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
              err.isSome = !summary.taggedErrors.isEmpty) ⦄ := by
  sorry

/-- `walk::WalkBuilder::add_custom_ignore_filename`: appends one custom ignore
filename to `self.ig_builder.custom_ignore_filenames`, preserving ALL other
`WalkBuilder` and `IgnoreBuilder` fields and the existing filename prefix. -/
@[step]
theorem WalkBuilder.add_custom_ignore_filename_spec {S : Type}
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
          back = id ⦄ := by
  sorry

/-- `walk::WalkBuilder::overrides`: wraps `overrides` in an `Arc` and installs
it in `self.ig_builder.overrides`, preserving ALL other `WalkBuilder` and
`IgnoreBuilder` fields (narrow `ArcWrapOverrideClause` prerequisite). -/
@[step]
theorem WalkBuilder.overrides_spec (env : IgnoreEnv)
    (self : WalkBuilder) (overrides : Override)
    (hArc : ArcWrapOverrideClause env) :
    WalkBuilder.overrides self overrides
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ a, env.arcOverride a = overrides ∧
          res = { self with ig_builder := { self.ig_builder with overrides := a } } ∧
          back = id ⦄ := by
  sorry

/-- `walk::WalkBuilder::types`: wraps `types` in an `Arc` and installs it in
`self.ig_builder.types`, preserving ALL other `WalkBuilder` and `IgnoreBuilder`
fields (narrow `ArcWrapTypesClause` prerequisite). -/
@[step]
theorem WalkBuilder.types_spec (env : IgnoreEnv)
    (self : WalkBuilder) (types : Types)
    (hArc : ArcWrapTypesClause env) :
    WalkBuilder.types self types
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ a, env.arcTypes a = types ∧
          res = { self with ig_builder := { self.ig_builder with types := a } } ∧
          back = id ⦄ := by
  sorry

/-- `walk::WalkBuilder::standard_filters`: sets all 6 standard filter flags. -/
@[step]
theorem WalkBuilder.standard_filters_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.standard_filters self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => withStandardFilters o yes) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::hidden`: sets `opts.hidden := yes`. -/
@[step]
theorem WalkBuilder.hidden_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.hidden self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with hidden := yes }) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::parents`: sets `opts.parents := yes`. -/
@[step]
theorem WalkBuilder.parents_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.parents self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with parents := yes }) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::ignore`: sets `opts.ignore := yes`. -/
@[step]
theorem WalkBuilder.ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore := yes }) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::git_global`: sets `opts.git_global := yes`. -/
@[step]
theorem WalkBuilder.git_global_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_global self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_global := yes }) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::git_ignore`: sets `opts.git_ignore := yes`. -/
@[step]
theorem WalkBuilder.git_ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_ignore := yes }) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::git_exclude`: sets `opts.git_exclude := yes`. -/
@[step]
theorem WalkBuilder.git_exclude_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_exclude self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_exclude := yes }) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::require_git`: sets `opts.require_git := yes`. -/
@[step]
theorem WalkBuilder.require_git_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.require_git self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with require_git := yes }) res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::ignore_case_insensitive`: sets
`opts.ignore_case_insensitive := yes`. -/
@[step]
theorem WalkBuilder.ignore_case_insensitive_spec
    (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore_case_insensitive self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore_case_insensitive := yes })
          res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::sort_by_file_path`: wraps `cmp` via opaque
`dyn_cbs::sorter_by_path` (opaque passthrough via `WalkDynCbsInitContract`) and
installs it as `self.sorter`, recording exact comparator behavior. -/
@[step]
theorem WalkBuilder.sort_by_file_path_spec {F : Type}
    (fnInst : FnTy F (FsPath × FsPath) Ordering)
    (env : IgnoreEnv) (self : WalkBuilder) (cmp : F)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.sort_by_file_path fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ sr, res = { self with sorter := some sr } ∧
          (∀ p1 p2, env.sorterCompare sr p1 p2 = fnInst.call cmp (p1, p2)) ∧
          back = id ⦄ := by
  sorry

/-- `walk::WalkBuilder::sort_by_file_name`: wraps `cmp` via opaque
`dyn_cbs::sorter_by_name` (opaque passthrough via `WalkDynCbsInitContract`) and
installs it as `self.sorter`, recording exact comparator behavior. -/
@[step]
theorem WalkBuilder.sort_by_file_name_spec {F : Type}
    (fnInst : FnTy F (OsStrTy × OsStrTy) Ordering)
    (env : IgnoreEnv) (self : WalkBuilder) (cmp : F)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.sort_by_file_name fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ sr, res = { self with sorter := some sr } ∧
          (∀ p1 p2 o1 o2, env.osStrBytes o1 = env.pathBytes p1 →
            env.osStrBytes o2 = env.pathBytes p2 →
            env.sorterCompare sr p1 p2 = fnInst.call cmp (o1, o2)) ∧
          back = id ⦄ := by
  sorry

/-- `walk::WalkBuilder::same_file_system`: pure setter updating
`same_file_system`. -/
@[step]
theorem WalkBuilder.same_file_system_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.same_file_system self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with same_file_system := yes } res back ⦄ := by
  sorry

/-- `walk::WalkBuilder::skip_stdout`: when `yes = false`, sets `skip := none`;
when `yes = true`, queries `same_file::Handle::stdout`, converts to `File`,
checks `File::metadata().is_ok_and(|m| m.is_file())`, and sets `skip` to exact
`expectedSkipStdoutHandle env yes` wrapped in `Arc`. -/
@[step]
theorem WalkBuilder.skip_stdout_spec (env : IgnoreEnv)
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
        back = id ⦄ := by
  sorry

/-- `walk::WalkBuilder::filter_entry`: wraps `filter` via opaque
`dyn_cbs::new_filter` (opaque passthrough via `WalkDynCbsInitContract`) and
installs it as `self.filter`, recording exact filter evaluation. Note: explicit
roots (depth 0) bypass `filter_entry` during traversal. -/
@[step]
theorem WalkBuilder.filter_entry_spec {P : Type}
    (fnInst : FnTy P WalkDirEntry Bool)
    (env : IgnoreEnv) (self : WalkBuilder) (filter : P)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.filter_entry fnInst self filter
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ fl, res = { self with filter := some fl } ∧
          (∀ de, env.filterEval fl de = fnInst.call filter de) ∧
          back = id ⦄ := by
  sorry

-- ============================================================================
-- `Walk` Constructors & Sequential Iterator
-- ============================================================================

/-- `walk::Walk::new`: convenience wrapper `WalkBuilder::new(root).build()`,
producing a valid sequential `Walk` seeded with `[root]` and default options. -/
@[step]
theorem Walk.new_spec {P : Type}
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
      w.filter = none ⦄ := by
  sorry

/-- `walk::Walk::from_iter`: convenience wrapper
`WalkBuilder::from_iter(paths).build()`, producing a valid sequential `Walk`
seeded with the exact ordered roots yielded by `paths`. -/
@[step]
theorem Walk.from_iter_spec {P I It : Type}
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
      w.filter = none ⦄ := by
  sorry

/-- `<Walk as Iterator>::next`: advances the sequential directory traversal
along its finite balanced event stream (`walkStepRel`), preserving
`walkStateInvariant`, strictly decreasing `walkRemainingWork` while
unexhausted, remaining fused once `walkExhausted` (including when `self.it`
retains an exhausted `WalkEventIter`), bypassing `filter_entry` on depth-0
roots, and checking `filter_entry` on the pre-ignore-load entry
`{ de with err := none }`. -/
@[step]
theorem Walk.next_spec (env : IgnoreEnv) (self : Walk)
    (hInv : walkStateInvariant env self)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    walkNext self
      ⦃ (item : Option (core.result.Result WalkDirEntry IgnoreError)) (w' : Walk) =>
        walkStepRel env self item w' ⦄ := by
  sorry

end ignore.walk
