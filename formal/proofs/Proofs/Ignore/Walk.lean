import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore
import Proofs.Ignore.Lib
import Proofs.Ignore.Gitignore
import Proofs.Ignore.Overrides
import Proofs.Ignore.Types
import Proofs.Ignore.Incremental

/-!
# Walk & DirEntry Specifications (`Proofs.Ignore.Walk`)

Note on deferred API: `WalkBuilder::current_dir` is explicitly deferred at this
stage because `std::sync::OnceLock::set` mutates interior state that Aeneas's
value-only extraction erases (`OnceLock::set` returns only `Result () PathBuf`
without an updated lock), making subsequent `get_or_init` observations
unrepresentable without a state-aware `OnceLock` extraction model.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.walk ignore.overrides ignore.types ignore.incremental
open core.convert
open Specs.Defs.Ignore

namespace ignore.walk

-- ============================================================================
-- DirEntry (10; private `DirEntry::new_stdin` omitted from public API)
-- ============================================================================

/-- **Spec theorem for `walk::DirEntry::path`**

Returns `"<stdin>"` for `.Stdin`, `wd.path()` for `.Walkdir wd`, and
`&r.path` for `.Raw r`.
Claim: `conditional` on `h_std` and `h_wd`. -/
@[step]
theorem DirEntry.path_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.path self ⦃ (result : FsPath) =>
      env.pathBytes result =
        match self.dent with
        | .Stdin => asciiBytes "<stdin>"
        | .Walkdir wd => env.wdEntryPath wd
        | .Raw r => env.pathBufBytes r.path ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::into_path`**

Consumes `self` and returns owned `PathBuf`: `"<stdin>"` for `.Stdin`,
`wd.into_path()` for `.Walkdir wd`, and `r.path` for `.Raw r`.
Claim: `conditional` on `h_std` and `h_wd`. -/
@[step]
theorem DirEntry.into_path_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.into_path self ⦃ (result : FsPathBuf) =>
      env.pathBufBytes result =
        match self.dent with
        | .Stdin => asciiBytes "<stdin>"
        | .Walkdir wd => env.wdEntryPath wd
        | .Raw r => env.pathBufBytes r.path ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::path_is_symlink`**

Returns `false` for `.Stdin`, `wd.path_is_symlink()` for `.Walkdir wd`, and
`r.ty.is_symlink() || r.follow_link` for `.Raw r`.
Claim: `conditional` on `h_std` and `h_wd`. -/
@[step]
theorem DirEntry.path_is_symlink_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.path_is_symlink self ⦃ (result : Bool) =>
      result =
        match self.dent with
        | .Stdin => false
        | .Walkdir wd => env.wdEntryIsSymlink wd
        | .Raw r => env.fileTypeIsSymlink r.ty || r.follow_link ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::is_stdin`**
Claim: `exact`. -/
@[step]
theorem DirEntry.is_stdin_spec (self : DirEntry) :
    DirEntry.is_stdin self ⦃ (result : Bool) =>
      match self.dent with
      | .Stdin => result = true
      | .Walkdir _ | .Raw _ => result = false ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::metadata`**

Always returns `Err (WithPath "<stdin>" (Io _))` on `.Stdin`; delegates to
`walkdir::DirEntry::metadata` on `.Walkdir wd`; queries `fs::metadata` (when
`r.follow_link`) or `fs::symlink_metadata` (when `!r.follow_link`) on `.Raw r`,
tagging I/O failures with the entry path and depth.
Claim: `conditional` on `h_io`, `h_std`, `h_wd`, `h_str`, and `h_sh0`. -/
@[step]
theorem DirEntry.metadata_spec (env : IgnoreEnv) (self : DirEntry)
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
          errorIsIo e = true ∧ errorDepth e = some r.depth ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::file_type`**

Returns `none` for `.Stdin`, `some (wd.file_type())` for `.Walkdir wd`, and
`some r.ty` for `.Raw r`.
Claim: `conditional` on `h_std` and `h_wd`. -/
@[step]
theorem DirEntry.file_type_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.file_type self ⦃ (result : Option FsFileType) =>
      result =
        match self.dent with
        | .Stdin => none
        | .Walkdir wd => some (env.wdEntryFileType wd)
        | .Raw r => some r.ty ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::file_name`**

Returns `"<stdin>"` for `.Stdin`, `wd.file_name()` for `.Walkdir wd`, and
`r.path.file_name().unwrap_or(r.path.as_os_str())` for `.Raw r`.
Claim: `conditional` on `h_std` and `h_wd`. -/
@[step]
theorem DirEntry.file_name_spec (env : IgnoreEnv) (self : DirEntry)
    (h_std : IgnoreStdExtContract env) (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.file_name self ⦃ (result : OsStrTy) =>
      env.osStrBytes result =
        match self.dent with
        | .Stdin => asciiBytes "<stdin>"
        | .Walkdir wd => env.wdEntryFileName wd
        | .Raw r =>
          (fileNameBytes (env.pathBufBytes r.path)).getD (env.pathBufBytes r.path) ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::depth`**

Returns `0` for `.Stdin`, `r.depth` for `.Raw r`, and `wd.depth()` for
`.Walkdir wd`.
Claim: `conditional` on `h_wd`. -/
@[step]
theorem DirEntry.depth_spec (env : IgnoreEnv) (self : DirEntry)
    (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.depth self ⦃ (result : Usize) =>
      result =
        match self.dent with
        | .Stdin => 0#usize
        | .Raw r => r.depth
        | .Walkdir wd => env.wdEntryDepth wd ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::ino`**

Returns `none` for `.Stdin`, `some r.ino` for `.Raw r`, and `some (wd.ino())`
for `.Walkdir wd` (Unix).
Claim: `conditional` on `h_wd`. -/
@[step]
theorem DirEntry.ino_spec (env : IgnoreEnv) (self : DirEntry)
    (h_wd : IgnoreWalkdirExtContract env) :
    DirEntry.ino self ⦃ (result : Option U64) =>
      result =
        match self.dent with
        | .Stdin => none
        | .Raw r => some r.ino
        | .Walkdir wd => some (env.wdEntryIno wd) ⦄ := by
  sorry

/-- **Spec theorem for `walk::DirEntry::error`**

Forwards to `core::option::Option::as_ref` on `self.err`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`core::option::Option::as_ref`; assumed clause: `OptionAsRefClause`). -/
@[step]
theorem DirEntry.error_spec (self : DirEntry) (h_opt : OptionAsRefClause) :
    DirEntry.error self ⦃ (result : Option IgnoreError) =>
      result = self.err ⦄ := by
  sorry

-- ============================================================================
-- WalkBuilder constructors & builders (6)
-- ============================================================================

/-- **Spec theorem for `walk::WalkBuilder::empty`**

Creates a default `WalkBuilder` with empty `paths`, `defaultIgnoreOptions`,
empty valid `Override` and `Types` matchers, `max_depth = none`,
`min_depth = none`, `max_filesize = none`, `follow_links = false`,
`same_file_system = false`, `sorter = none`, `threads = 0`, `skip = none`,
and `filter = none`.
Claim: `conditional` on `h_gi`, `h_ty`, `h_gs`, `h_alloc`, and `h_std`. -/
@[step]
theorem WalkBuilder.empty_spec (env : IgnoreEnv)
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
      result.filter = none ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::new`**

Creates a default `WalkBuilder` initialized with the single root path `path`
(preserving exact path bytes via singleton `Array::into_iter`).
Claim: `conditional` on `h_asref`, `h_arr`, `h_gi`, `h_ty`, `h_gs`, `h_alloc`,
and `h_std`. -/
@[step]
theorem WalkBuilder.new_spec {P : Type} (env : IgnoreEnv)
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
      result.filter = none ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::from_iter`**

Creates a default `WalkBuilder` populated in order with every root path from
the finite iterator `paths` (`walkFromIterDomain` supplies termination, per-item
`AsRef` conversion, and capacity).
Claim: `conditional` on `h_dom`, `h_gi`, `h_ty`, `h_gs`, `h_alloc`, and `h_std`. -/
@[step]
theorem WalkBuilder.from_iter_spec {P I It : Type} (env : IgnoreEnv)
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
      result.filter = none ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::build`**

Constructs a single-threaded `Walk` iterator over the configured roots,
establishing `walkStateInvariant env result`, preserving ordered root paths and
traversal options (`max_depth`, `max_filesize`, `skip`, `filter`), and wiring
special `"-"` stdin roots.
Note: `h_min_depth` records the upstream stack-balance precondition (upstream
`min_depth` filtering in `walkdir` can skip depth-0 directory entry events and
unbalance the sequential ignore stack when `min_depth > Some 0` with parent
matching disabled).
Claim: `conditional` on `h_inv`, `h_cbs`, `h_min_depth`, `h_walk`, `h_dir`,
`h_gi`, `h_ty`, and `h_ext`. -/
@[step]
theorem WalkBuilder.build_spec (env : IgnoreEnv) (self : WalkBuilder)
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
      result.filter.isSome = self.filter.isSome ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::build_matchers`**

Builds one `IncrementalIgnore` matcher per configured root path in order,
preserving each root path and establishing `incrementalInvariant` on every
returned matcher.
Claim: `conditional` on `h_inv`, `h_inc`, `h_dir`, `h_gi`, `h_ty`, and `h_ext`. -/
@[step]
theorem WalkBuilder.build_matchers_spec (env : IgnoreEnv) (self : WalkBuilder)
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
        (∀ inc, inc ∈ result.val → incrementalInvariant env inc) ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::build_parallel`**

Constructs a `WalkParallel` handle via opaque `parallel_walk::new_walk_parallel`,
forwarding all configured roots, depth/size limits, symlink/fs flags, threads,
skip handle, and entry filter.
Note: faithful to upstream code, parallel workers at `max_depth` call
`work.add_ignore()` and may attach ignore-file load errors that sequential
`Walk` avoids at `max_depth`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`parallel_walk::new_walk_parallel`; assumed contracts: `WalkParallelContract`
in `h_walk`, plus `h_dir`, `h_gi`, `h_ty`, `h_ext`). -/
@[step]
theorem WalkBuilder.build_parallel_spec (env : IgnoreEnv) (self : WalkBuilder)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    WalkBuilder.build_parallel self ⦃ (result : WalkParallelTy) =>
      parallelConfigMatches env self result ⦄ := by
  sorry

-- ============================================================================
-- WalkBuilder setters (25 = 24 setters + add overflow companion;
-- `WalkBuilder::current_dir` deferred due to OnceLock::set erasure)
-- ============================================================================

/-- **Spec theorem for `walk::WalkBuilder::add`**

Appends `path` to `self.paths` when `self.paths.length < Usize.max`, preserving
every other builder field and returning identity write-back.
Note: `h_cap` bounds the extracted `Usize` element count; Rust allocations
additionally enforce `isize::MAX` byte size for non-ZST `PathBuf`.
Claim: `conditional` on `h_asref`, `h_std`, and `h_cap`. -/
@[step]
theorem WalkBuilder.add_spec {P : Type} (env : IgnoreEnv)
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
        back = id ⦄ := by
  sorry

/-- **Capacity-overflow companion for `walk::WalkBuilder::add`**

When `self.paths.length = Usize.max`, `Vec::push` hits the pinned Aeneas
`Usize.max` element capacity limit and fails (`fail .panic`).
Claim: `conditional` on `h_asref`, `h_std`, and `h_full`. -/
theorem WalkBuilder.add_overflow_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : WalkBuilder) (path : P) (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_std : IgnoreStdExtContract env)
    (h_full : self.paths.length = Usize.max) :
    WalkBuilder.add asRefInst self path = fail .panic := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::max_depth`**

Updates `max_depth` using `clampMaxDepth self.min_depth depth` (via axiomatic
`Option<usize>::partial_cmp`), preserving all other fields and identity
write-back.
Claim: `conditional` on `h_ord` (`OptionUsizePartialOrdClause`). -/
@[step]
theorem WalkBuilder.max_depth_spec (self : WalkBuilder) (depth : Option Usize)
    (h_ord : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.max_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_depth := clampMaxDepth self.min_depth depth }
          res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::min_depth`**

Updates `min_depth` using `clampMinDepth self.max_depth depth` (via axiomatic
`Option<usize>::partial_cmp`), preserving all other fields and identity
write-back.
Claim: `conditional` on `h_ord` (`OptionUsizePartialOrdClause`). -/
@[step]
theorem WalkBuilder.min_depth_spec (self : WalkBuilder) (depth : Option Usize)
    (h_ord : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.min_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with min_depth := clampMinDepth self.max_depth depth }
          res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::follow_links`**

Sets both `self.follow_links` and `self.ig_builder.opts.follow_links` to `yes`,
preserving every other builder field with identity write-back.
Claim: `exact`. -/
@[step]
theorem WalkBuilder.follow_links_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.follow_links self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost
          { wbUpdateOpts self (fun o => { o with follow_links := yes }) with
            follow_links := yes }
          res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::max_filesize`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.max_filesize_spec
    (self : WalkBuilder) (filesize : Option U64) :
    WalkBuilder.impl.max_filesize self filesize
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_filesize := filesize } res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::threads`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.threads_spec (self : WalkBuilder) (n : Usize) :
    WalkBuilder.impl.threads self n
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with threads := n } res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::add_ignore`**

Reads and appends an explicit gitignore file at `path` to
`self.ig_builder.explicit_ignores`, preserving all other builder fields and
returning any non-I/O partial parse error (suppressing pure I/O errors as in
`Gitignore::new`).
Claim: `conditional` on `h_asref`, `h_cap`, `h_lib`, `h_gi`, `h_walk`, and `h_ext`. -/
@[step]
theorem WalkBuilder.add_ignore_spec {P : Type} (env : IgnoreEnv)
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
        (∀ e, err = some e → errorIsIo e = false) ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::add_custom_ignore_filename`**

Appends `file_name` to `self.ig_builder.custom_ignore_filenames` when below
`Usize.max`, preserving all other builder fields with identity write-back.
Claim: `conditional` on `h_asref`, `h_cap`, and `h_std`. -/
@[step]
theorem WalkBuilder.add_custom_ignore_filename_spec {S : Type} (env : IgnoreEnv)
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
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::overrides`**

Installs `Arc::new(ov)` into `self.ig_builder.overrides`, preserving all other
builder fields with identity write-back.
Claim: `conditional` on `h_arc` (`ArcWrapClause`). -/
@[step]
theorem WalkBuilder.overrides_spec (env : IgnoreEnv) (self : WalkBuilder)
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
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::types`**

Installs `Arc::new(ty)` into `self.ig_builder.types`, preserving all other
builder fields with identity write-back.
Claim: `conditional` on `h_arc` (`ArcWrapClause`). -/
@[step]
theorem WalkBuilder.types_spec (env : IgnoreEnv) (self : WalkBuilder)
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
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::standard_filters`**

Sets all six standard filter options (`hidden`, `parents`, `ignore`,
`git_ignore`, `git_global`, `git_exclude`) to `yes`, preserving every other
builder field with identity write-back.
Claim: `exact`. -/
@[step]
theorem WalkBuilder.standard_filters_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.standard_filters self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => withStandardFilters o yes) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::hidden`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.hidden_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.hidden self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with hidden := yes }) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::parents`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.parents_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.parents self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with parents := yes }) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::ignore`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore := yes }) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::git_global`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.git_global_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_global self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_global := yes }) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::git_ignore`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.git_ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_ignore := yes }) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::git_exclude`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.git_exclude_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_exclude self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_exclude := yes }) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::require_git`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.require_git_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.require_git self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with require_git := yes }) res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::ignore_case_insensitive`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.ignore_case_insensitive_spec
    (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore_case_insensitive self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore_case_insensitive := yes })
          res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::sort_by_file_path`**

Installs the wrapped path-comparator handle `sr` into `self.sorter` (separate
from deferred traversal-time execution), preserving every other builder field
with identity write-back.
Claim: `conditional` on `h_sorter`. -/
@[step]
theorem WalkBuilder.sort_by_file_path_spec {F : Type}
    (fnInst : FnTy F (FsPath × FsPath) Ordering) (self : WalkBuilder) (cmp : F)
    (sr : SorterTy)
    (h_sorter : walk.dyn_cbs.sorter_by_path fnInst cmp ⦃ (r : SorterTy) => r = sr ⦄) :
    WalkBuilder.sort_by_file_path fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with sorter := some sr } res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::sort_by_file_name`**

Installs the wrapped filename-comparator handle `sr` into `self.sorter`
(separate from deferred traversal-time execution), preserving every other
builder field with identity write-back.
Claim: `conditional` on `h_sorter`. -/
@[step]
theorem WalkBuilder.sort_by_file_name_spec {F : Type}
    (fnInst : FnTy F (OsStrTy × OsStrTy) Ordering) (self : WalkBuilder) (cmp : F)
    (sr : SorterTy)
    (h_sorter : walk.dyn_cbs.sorter_by_name fnInst cmp ⦃ (r : SorterTy) => r = sr ⦄) :
    WalkBuilder.sort_by_file_name fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with sorter := some sr } res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::same_file_system`**
Claim: `exact`. -/
@[step]
theorem WalkBuilder.same_file_system_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.same_file_system self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with same_file_system := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::skip_stdout`**

When `yes = false`, clears `self.skip := none`. When `yes = true`, queries
`same_file::Handle::stdout` and sets `skip := some (Arc::new h)` iff stdout is
an accessible regular file handle (else `none`). Preserves every other builder
field with identity write-back.
Claim: `conditional` on `h_sf`, `h_alloc`, and `h_std`. -/
@[step]
theorem WalkBuilder.skip_stdout_spec (env : IgnoreEnv) (self : WalkBuilder)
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
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `walk::WalkBuilder::filter_entry`**

Installs the wrapped filter handle `fl` into `self.filter` (separate from
traversal-time predicate evaluation), preserving every other builder field with
identity write-back.
Claim: `conditional` on `h_filter`. -/
@[step]
theorem WalkBuilder.filter_entry_spec {P : Type} (env : IgnoreEnv)
    (fnInst : FnTy P DirEntry Bool) (self : WalkBuilder) (pred : P)
    (fl : FilterTy)
    (h_filter : walk.dyn_cbs.new_filter fnInst pred ⦃ (r : FilterTy) =>
      r = fl ∧ ∀ de, env.filterEval r de = fnInst.call pred de ⦄) :
    WalkBuilder.filter_entry fnInst self pred
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with filter := some fl } res back ⦄ := by
  sorry

-- ============================================================================
-- Walk (3)
-- ============================================================================

/-- **Spec theorem for `walk::Walk::new`**

Creates a default single-threaded `Walk` over `path`, establishing
`walkStateInvariant env result` with `[env.pathBytes p]` as its remaining root
and default options (`max_depth = none`, `max_filesize = none`, `skip = none`,
`filter = none`).
Claim: `conditional` on `h_asref`, `h_walk`, `h_dir`, `h_gi`, `h_ty`, and `h_ext`. -/
@[step]
theorem Walk.new_spec {P : Type} (env : IgnoreEnv)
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
      result.filter = none ⦄ := by
  sorry

/-- **Spec theorem for `walk::Walk::from_iter`**

Creates a default single-threaded `Walk` over the finite root sequence `paths`,
establishing `walkStateInvariant env result` with `resolved.map env.pathBytes`
as its ordered remaining roots.
Claim: `conditional` on `h_dom`, `h_walk`, `h_dir`, `h_gi`, `h_ty`, and `h_ext`. -/
@[step]
theorem Walk.from_iter_spec {P I It : Type} (env : IgnoreEnv)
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
      result.filter = none ⦄ := by
  sorry

/-- **Spec theorem for `<walk::Walk as Iterator>::next`**

Advances a valid sequential traversal (`walkStateInvariant env self`), yielding
`some (Ok entry)`, `some (Err err)`, or `none` (fused exhaustion) according to
`walkStepRel env self item w'`.
Note: faithful to upstream code, explicit depth-0 roots and stdin (`"-"`)
bypass `filter_entry` (upstream `skip_entry` returns `false` immediately at
depth 0).
Claim: `conditional` on `h_inv`, `h_walk`, `h_dir`, `h_gi`, `h_ty`, `h_lib`,
and `h_ext`. -/
@[step]
theorem Walk.next_spec (env : IgnoreEnv) (self : Walk)
    (h_inv : walkStateInvariant env self)
    (h_walk : IgnoreWalkOpaqueBundle env) (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ty : IgnoreTypesOpaqueBundle env)
    (h_lib : IgnoreLibOpaqueBundle) (h_ext : IgnoreExtBundle env) :
    walkNext self
      ⦃ (item : Option (core.result.Result DirEntry IgnoreError)) (w' : Walk) =>
        walkStepRel env self item w' ⦄ := by
  sorry

end ignore.walk
