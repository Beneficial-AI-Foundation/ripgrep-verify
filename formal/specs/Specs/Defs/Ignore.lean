import Aeneas
import Ripgrep.Extraction.Ignore.Ignore

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides ignore.types
open ignore.dir ignore.incremental ignore.walk
open core.convert core.io core.ops.function core.iter.traits.collect
open std.fs std.path std.ffi.os_str

noncomputable section

namespace Specs.Defs.Ignore

section Aliases
open walk.parallel_walk
open walk.dyn_cbs
open gitignore.matches_pool
open types.types_map
open incremental.dirs_map

/-- Alias for `ignore::Error` (avoids collision with `Aeneas.Std.Error`). -/
abbrev IgnoreError := ignore.Error

/-- Alias for `core::io::error::Error`. -/
abbrev IoError := error.Error

/-- Alias for `std::path::Path`. -/
abbrev FsPath := Path

/-- Alias for `std::path::PathBuf`. -/
abbrev FsPathBuf := PathBuf

/-- Alias for `std::ffi::OsStr`. -/
abbrev OsStrTy := OsStr

/-- Alias for `std::ffi::OsString`. -/
abbrev OsStringTy := OsString

/-- Alias for `std::fs::File`. -/
abbrev FsFile := File

/-- Alias for `std::fs::FileType`. -/
abbrev FsFileType := FileType

/-- Alias for `std::fs::Metadata`. -/
abbrev FsMetadata := Metadata

/-- Alias for `ignore::walk::parallel_walk::WalkParallel`. -/
abbrev WalkParallelTy := WalkParallel

/-- Alias for `ignore::walk::dyn_cbs::Sorter`. -/
abbrev SorterTy := Sorter

/-- Alias for `ignore::walk::dyn_cbs::Filter`. -/
abbrev FilterTy := walk.dyn_cbs.Filter

/-- Alias for `ignore::walk::DirEntry`. -/
abbrev WalkDirEntry := walk.DirEntry

/-- Alias for `ignore::gitignore::Glob`. -/
abbrev GiGlob := gitignore.Glob

/-- Alias for `ignore::overrides::Glob`. -/
abbrev OvGlob := overrides.Glob

/-- Alias for `ignore::types::Glob`. -/
abbrev TyGlob := types.Glob

/-- Alias for `globset::GlobSet`. -/
abbrev GlobSetTy := globset.GlobSet

/-- Alias for `core::ops::function::FnOnce`. -/
abbrev FnOnceTy := FnOnce

/-- Alias for `core::ops::function::Fn`. -/
abbrev FnTy := Fn

/-- Alias for `core::iter::traits::collect::IntoIterator`. -/
abbrev IntoIterTy := IntoIterator
end Aliases

section InstAliases
open ignore.Error.Insts
abbrev errFromIo := CoreConvertFromError.from
end InstAliases

section WalkNextAlias
open ignore.walk.Walk.Insts
abbrev walkNext := CoreIterTraitsIteratorIteratorResultDirEntryError.next
end WalkNextAlias

-- ============================================================================
-- Pure Models (0 sorry)
-- ============================================================================

/-- Pure recursive predicate matching `ignore::Error::is_partial`. -/
def errorIsPartial : IgnoreError → Bool
  | .Partial _ => true
  | .WithLineNumber _ err => errorIsPartial err
  | .WithPath _ err => errorIsPartial err
  | .WithDepth _ err => errorIsPartial err
  | _ => false

/-- Pure recursive predicate matching `ignore::Error::is_io`: unwraps
`WithLineNumber`/`WithPath`/`WithDepth`, and unwraps `Partial` only when
it contains a single element (`errs.val.length = 1`). -/
def errorIsIo : IgnoreError → Bool
  | .Partial ⟨1, .cons e .nil, _⟩ => errorIsIo e
  | .Partial _ => false
  | .WithLineNumber _ err => errorIsIo err
  | .WithPath _ err => errorIsIo err
  | .WithDepth _ err => errorIsIo err
  | .Io _ => true
  | _ => false

/-- Pure recursive extractor matching `ignore::Error::io_error` and
`ignore::Error::into_io_error`. -/
def errorIoError : IgnoreError → Option IoError
  | .Partial ⟨1, .cons e .nil, _⟩ => errorIoError e
  | .Partial _ => none
  | .WithLineNumber _ err => errorIoError err
  | .WithPath _ err => errorIoError err
  | .WithDepth _ err => errorIoError err
  | .Io ioErr => some ioErr
  | _ => none

/-- Pure recursive extractor matching `ignore::Error::depth`: unwraps only
`WithPath` and returns `some d` for `WithDepth d _`, else `none`. -/
def errorDepth : IgnoreError → Option Usize
  | .WithPath _ err => errorDepth err
  | .WithDepth d _ => some d
  | _ => none

/-- Pure involution matching `ignore::Match::invert`. -/
def matchInvert {T : Type _} : Match T → Match T
  | .None => .None
  | .Ignore t => .Whitelist t
  | .Whitelist t => .Ignore t

/-- Pure fallback matching `ignore::Match::or`. -/
def matchOr {T : Type _} (a b : Match T) : Match T :=
  match a with
  | .None => b
  | other => other

/-- Pure payload extractor matching `ignore::Match::inner`. -/
def matchInner {T : Type _} : Match T → Option T
  | .None => none
  | .Ignore t => some t
  | .Whitelist t => some t

/-- Pure clamping semantics of `WalkBuilder::max_depth`: when `minD = some m`
and `newMax = some k` with `k.val < m.val`, clamps to `some m`. -/
def clampMaxDepth (minD newMax : Option Usize) : Option Usize :=
  match minD, newMax with
  | some m, some k => if k.val < m.val then some m else some k
  | _, d => d

/-- Pure clamping semantics of `WalkBuilder::min_depth`: when `maxD = some m`
and `newMin = some k` with `m.val < k.val`, clamps to `some m`. -/
def clampMinDepth (maxD newMin : Option Usize) : Option Usize :=
  match maxD, newMin with
  | some m, some k => if m.val < k.val then some m else some k
  | _, d => d

/-- Length of an `alloc.vec.Vec` as `Nat` (avoids deep field chains). -/
def vecLen {α : Type _} (v : alloc.vec.Vec α) : Nat := v.val.length

/-- Accessor for `WalkBuilder`'s `IgnoreOptions` (avoids deep field chains). -/
def wbOpts (wb : WalkBuilder) : IgnoreOptions := wb.ig_builder.opts

/-- Field projection for `Gitignore.num_ignores` (avoids `Override` dot-method shadowing). -/
def giNumIgnores (gi : Gitignore) : U64 := gi.num_ignores

/-- Field projection for `Gitignore.num_whitelists` (avoids `Override` dot-method shadowing). -/
def giNumWhitelists (gi : Gitignore) : U64 := gi.num_whitelists

/-- Helper returning `IgnoreOptions` with all 6 standard filter flags set to `yes`. -/
def withStandardFilters (opts : IgnoreOptions) (yes : Bool) : IgnoreOptions :=
  { opts with
    hidden := yes
    parents := yes
    ignore := yes
    git_ignore := yes
    git_global := yes
    git_exclude := yes }

/-- Contract for a caller-supplied `AsRef<Path>`. -/
def asRefPathOk {P : Type _} (inst : AsRef P FsPath) (p : P) : Prop :=
  inst.as_ref p ⦃ (_ : FsPath) => True ⦄

/-- Contract for a caller-supplied `AsRef<OsStr>`. -/
def asRefOsStrOk {S : Type _} (inst : AsRef S OsStrTy) (s : S) : Prop :=
  inst.as_ref s ⦃ (_ : OsStrTy) => True ⦄

-- ============================================================================
-- External & Opaque Boundary Contracts (1-to-1 with externals.json record IDs)
-- ============================================================================

section Contracts
open incremental.dirs_map

/-- Opaque contract for `ignore::lib` error/io helpers.
Records: `opaque-094`..`opaque-098`. -/
def IgnoreLibOpaqueContract : Prop :=
  (∀ s : Str, io_err_other_str s ⦃ (_ : IoError) => True ⦄) ∧
  (∀ s : String, io_err_other_string s ⦃ (_ : IoError) => True ⦄) ∧
  (∀ e : IoError, clone_io_error e ⦃ (_ : IoError) => True ⦄)

/-- Opaque contract for `ignore::gitignore` pool, file I/O, and logging helpers.
Records: `opaque-112`, `opaque-113`, `opaque-118`, `opaque-119`, `opaque-123`. -/
def IgnoreGitignoreOpaqueContract : Prop :=
  (gitignore.matches_pool.none ⦃ (_ : gitignore.matches_pool.MatchesPool) => True ⦄) ∧
  (gitignore.matches_pool.some ⦃ (_ : gitignore.matches_pool.MatchesPool) => True ⦄) ∧
  (∀ (mp : gitignore.matches_pool.MatchesPool) (gs : GlobSetTy) (p : FsPath)
     (globs : Slice GiGlob) (isDir : Bool),
    gitignore.matches_pool.matched_glob_index mp gs p globs isDir
      ⦃ (res : Option Usize) =>
        match res with
        | none => True
        | some idx => idx.val < globs.length ⦄) ∧
  (∀ p : FsPath, gitignore.file_io.read_file_buffered p
    ⦃ (_ : Option (alloc.vec.Vec U8)) => True ⦄) ∧
  (∀ f : FsFile, gitignore.file_io.lines f ⦃ (_ : gitignore.file_io.Lines) => True ⦄) ∧
  (∀ (lvl : U32) (p : FsPath), gitignore.log_opened_gitignore lvl p ⦃ (_ : Unit) => True ⦄)

/-- Opaque contract for `ignore::overrides` clone/debug helpers.
Records: `opaque-099`, `opaque-106`. -/
def IgnoreOverridesOpaqueContract : Prop :=
  ∀ gi : overrides.GlobInner,
    overrides.clone_override_glob_inner gi ⦃ (_ : overrides.GlobInner) => True ⦄

/-- Opaque contract for `ignore::types` map, pool, and default-type helpers.
Records: `opaque-100`, `opaque-107`, `opaque-108`, `opaque-110`, `opaque-111`,
`opaque-114`, `opaque-115`, `opaque-121`, `opaque-122`. -/
def IgnoreTypesOpaqueContract : Prop :=
  (types.matches_pool.new ⦃ (_ : types.matches_pool.MatchesPool) => True ⦄) ∧
  (∀ (mp : types.matches_pool.MatchesPool) (gs : GlobSetTy) (nm : OsStrTy),
    types.matches_pool.matches_last mp gs nm ⦃ (_ : Option Usize) => True ⦄) ∧
  (types.types_map.new ⦃ (_ : types.types_map.TypesMap) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap) (k : Str),
    types.types_map.get_cloned m k ⦃ (_ : Option FileTypeDef) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap),
    types.types_map.values_cloned m ⦃ (_ : alloc.vec.Vec FileTypeDef) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap) (k : Str),
    types.types_map.remove m k ⦃ (_ : types.types_map.TypesMap) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap) (k : Str) (g : String),
    types.types_map.insert_glob m k g ⦃ (_ : types.types_map.TypesMap) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap) (k : Str),
    types.types_map.contains_key m k ⦃ (_ : Bool) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap) (k : Str),
    types.types_map.get_globs_cloned m k ⦃ (_ : Option (alloc.vec.Vec String)) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap) (s : alloc.vec.Vec (Selection Unit)),
    types.types_map.push_select_all m s ⦃ (_ : alloc.vec.Vec (Selection Unit)) => True ⦄) ∧
  (∀ (m : types.types_map.TypesMap) (s : alloc.vec.Vec (Selection Unit)),
    types.types_map.push_negate_all m s ⦃ (_ : alloc.vec.Vec (Selection Unit)) => True ⦄) ∧
  (∀ tb : TypesBuilder, types.add_default_types tb ⦃ (_ : TypesBuilder) => True ⦄) ∧
  (∀ g : TyGlob, types.glob_file_type_def g ⦃ (_ : Option FileTypeDef) => True ⦄)

/-- Opaque contract for `ignore::dir` cache, I/O, and logging helpers.
Records: `opaque-101`..`opaque-103`, `opaque-109`, `opaque-120`, `opaque-125`,
`opaque-126`, `opaque-132`, `opaque-133`. -/
def IgnoreDirOpaqueContract : Prop :=
  (dir.compiled_cache.new ⦃ (_ : dir.compiled_cache.CompiledCache) => True ⦄) ∧
  (dir.compiled_cache.none_parent ⦃ (_ : dir.compiled_cache.ParentLink) => True ⦄) ∧
  (∀ (f : FsFile), dir.read_first_line f
    ⦃ (_ : Option (core.result.Result String IoError)) => True ⦄) ∧
  (∀ (lvl : U32), dir.log_no_cwd lvl ⦃ (_ : Unit) => True ⦄) ∧
  (∀ (lvl : U32) (e : IgnoreError), dir.log_global_err lvl e ⦃ (_ : Unit) => True ⦄)

/-- Opaque contract for `ignore::incremental` map and log helpers.
Records: `opaque-116`, `opaque-117`, `opaque-124`. -/
def IgnoreIncrementalOpaqueContract : Prop :=
  (incremental.dirs_map.new ⦃ (_ : DirsMap) => True ⦄) ∧
  (∀ (dm : DirsMap) (k : OsStrTy),
    DirsMap.get dm k ⦃ (_ : Option CachedDir) => True ⦄) ∧
  (∀ (dm : DirsMap) (k : OsStringTy) (v : CachedDir),
    DirsMap.insert dm k v ⦃ (_ : DirsMap) => True ⦄) ∧
  (∀ (lvl : U32) (e : IgnoreError), incremental.log_load_err lvl e ⦃ (_ : Unit) => True ⦄)

/-- Opaque contract for `ignore::walk` dynamic callbacks, parallel walker, and logs.
Records: `opaque-104`, `opaque-105`, `opaque-127`..`opaque-131`,
`opaque-134`..`opaque-137`. -/
def IgnoreWalkOpaqueContract : Prop :=
  (∀ (fl : FilterTy) (de : WalkDirEntry),
    walk.dyn_cbs.filter_matches fl de ⦃ (_ : Bool) => True ⦄) ∧
  (∀ (wd : walkdir.WalkDir) (sr : SorterTy),
    walk.dyn_cbs.apply_sorter wd sr ⦃ (_ : walkdir.WalkDir) => True ⦄) ∧
  (∀ (lvl : U32) (p : FsPath), walk.log_discovered_cwd lvl p ⦃ (_ : Unit) => True ⦄) ∧
  (∀ (lvl : U32) (p : FsPath) (m : Match IgnoreMatch),
    walk.log_ignoring_entry lvl p m ⦃ (_ : Unit) => True ⦄) ∧
  (∀ (lvl : U32) (p : FsPath) (m : Match IgnoreMatch),
    walk.log_whitelisting_entry lvl p m ⦃ (_ : Unit) => True ⦄) ∧
  (∀ (lvl : U32) (p : FsPath) (sz : U64),
    walk.log_skip_filesize lvl p sz ⦃ (_ : Unit) => True ⦄)

/-- External contract for unstitched dependencies of `ignore`
(`globset`, `memchr`, `regex_automata`, `same_file`, `walkdir`, `std`, `alloc`, `core`).
Records: `ext-ignore-globset`, `ext-ignore-memchr_1`, `ext-ignore-regex_automata`,
`ext-ignore-same_file`, `ext-ignore-walkdir`, `ext-ignore-std`,
`ext-ignore-alloc`, `ext-ignore-core`. -/
def IgnoreExtContract : Prop :=
  (globset.GlobSet.empty ⦃ (_ : GlobSetTy) => True ⦄) ∧
  (∀ gs : GlobSetTy, globset.GlobSet.is_empty gs ⦃ (_ : Bool) => True ⦄) ∧
  (∀ gs : GlobSetTy, globset.GlobSet.len gs ⦃ (_ : Usize) => True ⦄) ∧
  (∀ (needle : U8) (haystack : Slice U8),
    memchr_1.memchr.memchr needle haystack ⦃ (_ : Option Usize) => True ⦄) ∧
  (std.env.current_dir ⦃ (_ : core.result.Result FsPathBuf IoError) => True ⦄)

end Contracts

-- ============================================================================
-- Concrete Joint Returning Witnesses (0 sorry, non-vacuity)
-- ============================================================================

/-- Parameterized shape of a returning `matched_glob_index` oracle that respects
the `idx.val < globs.length` bounds invariant. -/
def MatchedGlobIndexModel
    (fn : Slice GiGlob → Result (Option Usize)) : Prop :=
  ∀ globs : Slice GiGlob, fn globs ⦃ (res : Option Usize) =>
    match res with
    | none => True
    | some idx => idx.val < globs.length ⦄

/-- Concrete joint returning witness proving `MatchedGlobIndexModel` is
inhabited and non-vacuous. -/
theorem ignore_matched_glob_index_witness : ∃ fn, MatchedGlobIndexModel fn :=
  ⟨fun _ => ok none, fun _ => by simp⟩

/-- Concrete witness proving `matchInvert`, `matchOr`, `errorIsPartial`,
`errorDepth`, `clampMaxDepth`, and `clampMinDepth` reduce cleanly on
representative inputs. -/
theorem ignore_pure_witness :
    matchInvert (Match.Ignore 1) = Match.Whitelist 1 ∧
    matchInvert (matchInvert (Match.Whitelist 2)) = Match.Whitelist 2 ∧
    matchOr (Match.None : Match Nat) (Match.Ignore 3) = Match.Ignore 3 ∧
    errorIsPartial (.WithLineNumber 1#u64 .InvalidDefinition) = false ∧
    errorDepth (.WithDepth 4#usize .InvalidDefinition) = some 4#usize ∧
    clampMaxDepth (some 5#usize) (some 2#usize) = some 5#usize ∧
    clampMinDepth (some 3#usize) (some 7#usize) = some 3#usize := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end Specs.Defs.Ignore
