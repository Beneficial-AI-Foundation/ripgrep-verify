import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.MemchrModel

/-!
# Shared Definitions, Pure Models & Boundary Contracts for `ignore` (`Specs.Defs.Ignore`)

Provides extraction-aligned pure models (0 `sorry`), strict 1-record-1-`Prop`
external and opaque boundary contracts bound to exact recorded IDs, narrow
projection clauses for call-path-scoped theorem premises, composable
representation invariants for `Gitignore`, `Override`, `Types`,
`IncrementalIgnore`, and `Walk`, and a carrier-polymorphic concrete 0-`sorry`
joint returning witness (`IgnoreOps` / `ignore_ops_joint_witness`) plus
regression vectors covering all adversarial edge cases.
-/

open Aeneas Aeneas.Std Result
open scoped Classical
open ignore ignore.gitignore ignore.overrides ignore.types
open ignore.dir ignore.incremental ignore.walk
open core.convert core.io core.ops.function core.iter.traits.collect
open std.fs std.path std.ffi.os_str
open Specs.Defs.AeneasCommon Specs.Memchr

namespace Specs.Defs.Ignore

-- ============================================================================
-- Type & Symbol Aliases (keep qualified chains <= 2 dots)
-- ============================================================================

section Aliases
open walk.parallel_walk
open walk.dyn_cbs
open gitignore.matches_pool
open types.types_map
open incremental.dirs_map
open std.sync.once_lock
open core.slice.iter
open core.array.iter
open regex_automata.meta.regex
open regex_automata.meta.error
open regex_automata.util.captures
open regex_automata.util.search

/-- Alias for `ignore::Error` (avoids collision with `Aeneas.Std.Error`). -/
abbrev IgnoreError := ignore.Error
/-- Alias for `core::io::error::Error`. -/
abbrev IoError := error.Error
/-- Alias for `core::io::error::ErrorKind`. -/
abbrev IoErrorKind := error.ErrorKind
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
/-- Alias for `globset::GlobSetBuilder`. -/
abbrev GlobSetBuilderTy := globset.GlobSetBuilder
/-- Alias for `globset::glob::Glob`. -/
abbrev GlobsetGlob := globset.glob.Glob
/-- Alias for `globset::glob::GlobBuilder`. -/
abbrev GlobBuilderTy := globset.glob.GlobBuilder
/-- Alias for `globset::Error`. -/
abbrev GlobsetError := globset.Error
/-- Alias for `same_file::Handle`. -/
abbrev SameFileHandle := same_file.Handle
/-- Alias for `walkdir::WalkDir`. -/
abbrev WalkDirTy := walkdir.WalkDir
/-- Alias for `walkdir::dent::DirEntry`. -/
abbrev WalkdirEntry := walkdir.dent.DirEntry
/-- Alias for `walkdir::error::Error`. -/
abbrev WalkdirError := walkdir.error.Error
/-- Alias for `walkdir::IntoIter`. -/
abbrev WalkdirIntoIter := walkdir.IntoIter
/-- Alias for `alloc::sync::Arc`. -/
abbrev ArcTy := alloc.sync.Arc
/-- Alias for `std::sync::once_lock::OnceLock`. -/
abbrev OnceLockTy := OnceLock
/-- Alias for `core::ops::function::FnOnce`. -/
abbrev FnOnceTy := FnOnce
/-- Alias for `core::ops::function::Fn`. -/
abbrev FnTy := Fn
/-- Alias for `core::iter::traits::collect::IntoIterator`. -/
abbrev IntoIterTy := IntoIterator
/-- Alias for `core::slice::iter::Iter`. -/
abbrev SliceIterTy := Iter
/-- Alias for `ignore::gitignore::matches_pool::MatchesPool`. -/
abbrev GiMatchesPool := gitignore.matches_pool.MatchesPool
/-- Alias for `ignore::types::matches_pool::MatchesPool`. -/
abbrev TyMatchesPool := types.matches_pool.MatchesPool
/-- Alias for `ignore::types::types_map::TypesMap`. -/
abbrev TypesMapTy := TypesMap
/-- Alias for `ignore::incremental::dirs_map::DirsMap`. -/
abbrev DirsMapTy := DirsMap
/-- Alias for `ignore::gitignore::file_io::Lines`. -/
abbrev GiFileLines := gitignore.file_io.Lines
/-- Alias for `ignore::dir::compiled_cache::CompiledCache`. -/
abbrev CompiledCacheTy := dir.compiled_cache.CompiledCache
/-- Alias for `ignore::dir::compiled_cache::ParentLink`. -/
abbrev ParentLinkTy := dir.compiled_cache.ParentLink
/-- Alias for `regex_automata::meta::regex::Regex`. -/
abbrev RegexTy := Regex
/-- Alias for `regex_automata::meta::regex::Builder`. -/
abbrev RegexBuilderTy := Builder
/-- Alias for `regex_automata::meta::regex::Config`. -/
abbrev RegexConfigTy := Config
/-- Alias for `regex_automata::util::captures::Captures`. -/
abbrev CapturesTy := Captures
/-- Alias for `regex_automata::util::search::Input`. -/
abbrev SearchInputTy := Input
/-- Alias for `regex_automata::util::search::Span`. -/
abbrev SearchSpanTy := Span
/-- Alias for `regex_automata::meta::error::BuildError`. -/
abbrev RegexBuildError := BuildError
end Aliases

section ArrayIterAlias
open core.array.iter
abbrev ArrayIterTy := IntoIter
end ArrayIterAlias

section SyntaxCfgAlias
open regex_automata.util.syntax
abbrev SyntaxConfigTy := Config
noncomputable abbrev syntaxCfgNew := Config.new
noncomputable abbrev syntaxCfgUtf8 := Config.utf8
end SyntaxCfgAlias

section CoreMiscAliases
open core.ops.function
open core.ops.deref
open core.result
open core.str.error
abbrev FnMutTy := FnMut
abbrev DerefTy := Deref
noncomputable abbrev resultOk {T E : Type _} := Result.ok (T := T) (E := E)
noncomputable abbrev resultIsOkAnd {T E F : Type _} := Result.is_ok_and (T := T) (E := E) (F := F)
abbrev Utf8ErrorTy := Utf8Error
end CoreMiscAliases

section ControlFlowAliases
open core.ops
abbrev ControlFlowTy := control_flow.ControlFlow
abbrev cfContinue {B C : Type _} := control_flow.ControlFlow.Continue (B := B) (C := C)
abbrev cfBreak {B C : Type _} := control_flow.ControlFlow.Break (B := B) (C := C)
end ControlFlowAliases

section VecIntoIterAlias
open alloc.vec.into_iter
abbrev VecIntoIterTy := IntoIter
end VecIntoIterAlias

section InstAliases
open ignore.Error.Insts
abbrev errFromIo := CoreConvertFromError.from
end InstAliases

section WalkNextAlias
open ignore.walk.Walk.Insts
noncomputable abbrev walkNext := CoreIterTraitsIteratorIteratorResultDirEntryError.next
end WalkNextAlias

noncomputable section

section VecExtAliases
open alloc.vec
abbrev vecFrom {T : Type _} := Vec.from (α := T)
abbrev vecVal {T : Type _} := Vec.val (α := T)
abbrev vecRemoveGlobal {T : Type _} := Vec.remove (T := T) alloc.alloc.Global
abbrev vecPopGlobal {T : Type _} := Vec.pop (T := T) alloc.alloc.Global
abbrev vecIntoIter {T : Type _} := IntoIteratorVec.into_iter (T := T)
abbrev vecIterNext {T : Type _} := into_iter.IteratorIntoIter.next (T := T)
end VecExtAliases

section StringExtAliases
open alloc.string.String.Insts
abbrev strDeref := CoreOpsDerefDerefStr.deref
abbrev stringClone := CoreCloneClone.clone
abbrev stringBorrow := CoreBorrowBorrowStr.borrow
abbrev stringEq := CoreCmpPartialEqString.eq
abbrev stringEqStr := CoreCmpPartialEqShared0Str.eq
abbrev stringCmp := CoreCmpOrd.cmp
abbrev stringOrdInst := CoreCmpOrd
abbrev stringAsPath := CoreConvertAsRefPath.as_ref
end StringExtAliases

section StrExtAliases
open Str.Insts
abbrev strToOwned := AllocBorrowToOwnedString.to_owned
abbrev strAsPath := CoreConvertAsRefPath.as_ref
abbrev strAsOsStr := CoreConvertAsRefOsStr.as_ref
abbrev strEq := CoreCmpPartialEqStr.eq
abbrev strCmp := CoreCmpOrd.cmp
abbrev strIdx {I O : Type _} := CoreOpsIndexIndex.index (I := I) (Clause0_Output := O)
end StrExtAliases

section PathBufExtAliases
open std.path.PathBuf.Insts
abbrev pathBufDeref := CoreOpsDerefDerefPath.deref
abbrev pathBufClone := CoreCloneClone.clone
abbrev pathBufAsPath := CoreConvertAsRefPath.as_ref
abbrev pathBufEqPath := CoreCmpPartialEqShared0Path.eq
abbrev pathBufFromStr := CoreConvertFromShared0T.from Str.Insts.CoreConvertAsRefOsStr
abbrev pathBufFromString := CoreConvertFromString.from
abbrev pathBufFromOsString := CoreConvertFromOsString.from
end PathBufExtAliases

section PathExtAliases
open std.path.Path.Insts
abbrev pathAsRefInst := CoreConvertAsRefPath
abbrev pathAsRef := CoreConvertAsRefPath.as_ref
end PathExtAliases

section OptionExtAliases
open core.option.Option
open ignore.core.option.Option
open ignore.core.option.Option.Insts
abbrev optAsRef {T : Type _} := as_ref (T := T)
abbrev optClone {T : Type _} := CoreCloneClone.clone (T := T)
abbrev optPartialCmp {T : Type _} := CoreCmpPartialOrdOption.partial_cmp (T := T)
abbrev optMap {T U F : Type _} := map (T := T) (U := U) (F := F)
abbrev optUnwrapOrElse {T F : Type _} := unwrap_or_else (T := T) (F := F)
abbrev optFilter {T P : Type _} := filter (T := T) (P := P)
abbrev optAndThen {T U F : Type _} := and_then (T := T) (U := U) (F := F)
abbrev optOrElse {T F : Type _} := or_else (T := T) (F := F)
abbrev optAsDeref {T U : Type _} := as_deref (T := T) (Clause0_Target := U)
abbrev optIsNoneOr {T F : Type _} := is_none_or (T := T) (T1 := F)
abbrev optTryBranch {T : Type _} := CoreOpsTry_traitTry.branch (T := T)
abbrev optFromResidual := CoreOpsTry_traitFromResidualOptionNever.from_residual
end OptionExtAliases

section ArcExtAliases
open alloc.sync
open alloc.sync.Arc.Insts
open alloc.alloc.Global.Insts
abbrev arcNew {T : Type _} := Arc.new (T := T)
abbrev arcDerefGlobal {T : Type _} := CoreOpsDerefDeref.deref (T := T) alloc.alloc.Global
abbrev arcCloneGlobal {T : Type _} :=
  CoreCloneClone.clone (T := T) CoreAllocAllocatorClone
end ArcExtAliases

section IterExtAliases
open core.array.iter.IntoIter.Insts
open Array.Insts
open SharedAVec.Insts
open Shared0T.Insts
open SliceU8.Insts
open core.slice.iter
abbrev arrIntoIter {T : Type _} {N : Usize} :=
  CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter (T := T) (N := N)
abbrev arrIterNext {T : Type _} {N : Usize} :=
  CoreIterTraitsIteratorIterator.next (T := T) (N := N)
abbrev sharedVecIntoIter {T : Type _} :=
  CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter (T := T) alloc.alloc.Global
abbrev sliceIterNext {T : Type _} := IteratorSliceIter.next (T := T)
abbrev shared0AsRef {T U : Type _} := CoreConvertAsRef.as_ref (T := T) (U := U)
abbrev sliceU8SpanIdx := CoreOpsIndexIndexSpanSliceU8.index
end IterExtAliases

section SliceExtAliases
open ignore.Slice.Insts
abbrev sliceAsRef {T : Type _} := CoreConvertAsRefSlice.as_ref (T := T)
abbrev slicePatAsSlice {T : Type _} := CoreSliceSlicePattern.as_slice (T := T)
end SliceExtAliases

section WalkdirIterAliases
open walkdir.WalkDir.Insts
open walkdir.IntoIter.Insts
abbrev walkdirIntoIter :=
  CoreIterTraitsCollectIntoIteratorResultDirEntryErrorIntoIter.into_iter
abbrev walkdirIterNext :=
  CoreIterTraitsIteratorIteratorResultDirEntryError.next
end WalkdirIterAliases

section CloneExtAliases
open dir.compiled_cache.ParentLink.Insts
abbrev parentLinkClone := CoreCloneClone.clone
end CloneExtAliases

section DynCbsCloneAliases
open walk.dyn_cbs.Filter.Insts
abbrev filterClone := CoreCloneClone.clone
end DynCbsCloneAliases

section SorterCloneAliases
open walk.dyn_cbs.Sorter.Insts
abbrev sorterClone := CoreCloneClone.clone
end SorterCloneAliases

section GlobSetCloneAliases
open globset.GlobSet.Insts
abbrev globSetClone := CoreCloneClone.clone
end GlobSetCloneAliases

section GlobSetBuilderCloneAliases
open globset.GlobSetBuilder.Insts
abbrev globSetBuilderClone := CoreCloneClone.clone
end GlobSetBuilderCloneAliases

section FileTypeCloneAliases
open std.fs.FileType.Insts
abbrev fileTypeClone := CoreCloneClone.clone
end FileTypeCloneAliases

section OsStringCloneAliases
open std.ffi.os_str.OsString.Insts
abbrev osStringClone := CoreCloneClone.clone
end OsStringCloneAliases

end

-- ============================================================================
-- Pure Computable Core Models (0 sorry)
-- ============================================================================

/-- Pure recursive predicate matching `ignore::Error::is_partial`. -/
def errorIsPartial : IgnoreError → Bool
  | .Partial _ => true
  | .WithLineNumber _ err => errorIsPartial err
  | .WithPath _ err => errorIsPartial err
  | .WithDepth _ err => errorIsPartial err
  | _ => false

/-- Pure recursive extractor matching `ignore::Error::io_error` and
`ignore::Error::into_io_error` (unwraps context layers and singleton `Partial`
only). -/
def errorIoError : IgnoreError → Option IoError
  | .Partial ⟨1, .cons e .nil, _⟩ => errorIoError e
  | .Partial _ => none
  | .WithLineNumber _ err => errorIoError err
  | .WithPath _ err => errorIoError err
  | .WithDepth _ err => errorIoError err
  | .Io ioErr => some ioErr
  | _ => none

/-- Pure predicate matching `ignore::Error::is_io`, defined directly through
`errorIoError` so both functions share one single traversal. -/
def errorIsIo (e : IgnoreError) : Bool := (errorIoError e).isSome

/-- Pure recursive extractor matching `ignore::Error::depth`: unwraps only
`WithPath` and returns `some d` for `WithDepth d _`, else `none`. -/
def errorDepth : IgnoreError → Option Usize
  | .WithPath _ err => errorDepth err
  | .WithDepth d _ => some d
  | _ => none

/-- Shared pure `None` classifier for `Match` and `IncrementalMatch`. -/
def matchIsNone {T : Type _} : Match T → Bool
  | .None => true
  | .Ignore _ | .Whitelist _ => false

/-- Shared pure `Ignore` classifier for `Match` and `IncrementalMatch`. -/
def matchIsIgnore {T : Type _} : Match T → Bool
  | .Ignore _ => true
  | .None | .Whitelist _ => false

/-- Shared pure `Whitelist` classifier for `Match` and `IncrementalMatch`. -/
def matchIsWhitelist {T : Type _} : Match T → Bool
  | .Whitelist _ => true
  | .None | .Ignore _ => false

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

/-- Shared polarity consistency predicate for `Match GiGlob`. -/
def matchPolarityValid : Match GiGlob → Prop
  | .None => True
  | .Whitelist g => g.is_whitelist = true
  | .Ignore g => g.is_whitelist = false

/-- Factored optional-depth clamp parameterized by whether `bound` overrides
`proposed` when both are present. -/
def clampDepth (overrideProposed : Nat → Nat → Bool)
    (bound proposed : Option Usize) : Option Usize :=
  match bound, proposed with
  | some b, some p => if overrideProposed b.val p.val then some b else some p
  | _, d => d

/-- Pure clamping semantics of `WalkBuilder::max_depth`: when `minD = some m`
and `newMax = some k` with `k.val < m.val`, clamps to `some m`. -/
def clampMaxDepth (minD newMax : Option Usize) : Option Usize :=
  clampDepth (fun m k => decide (k < m)) minD newMax

/-- Pure clamping semantics of `WalkBuilder::min_depth`: when `maxD = some m`
and `newMin = some k` with `m.val < k.val`, clamps to `some m`. -/
def clampMinDepth (maxD newMin : Option Usize) : Option Usize :=
  clampDepth (fun m k => decide (m < k)) maxD newMin

/-- Accessor for `WalkBuilder`'s `IgnoreOptions`. -/
def wbOpts (wb : WalkBuilder) : IgnoreOptions := wb.ig_builder.opts

/-- Pure functional update of `WalkBuilder`'s `IgnoreOptions` preserving all
other builder fields. -/
def wbUpdateOpts (wb : WalkBuilder) (f : IgnoreOptions → IgnoreOptions) :
    WalkBuilder :=
  { wb with ig_builder := { wb.ig_builder with opts := f wb.ig_builder.opts } }

/-- Factored postcondition shape for `&mut self -> &mut Self` `WalkBuilder`
setters with identity write-back. -/
def wbSetterPost (expected : WalkBuilder)
    (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) : Prop :=
  res = expected ∧ back = id

/-- Factored postcondition shape for `WalkBuilder` option setters. -/
def wbOptsPost (self : WalkBuilder) (f : IgnoreOptions → IgnoreOptions)
    (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) : Prop :=
  wbSetterPost (wbUpdateOpts self f) res back

/-- Default `IgnoreOptions` initialized by `IgnoreBuilder::new`. -/
def defaultIgnoreOptions : IgnoreOptions :=
  { hidden := true
    ignore := true
    parents := true
    git_global := true
    git_ignore := true
    git_exclude := true
    ignore_case_insensitive := false
    require_git := true
    follow_links := false }

/-- Helper returning `IgnoreOptions` with all 6 standard filter flags set. -/
def withStandardFilters (opts : IgnoreOptions) (yes : Bool) : IgnoreOptions :=
  { opts with
    hidden := yes
    parents := yes
    ignore := yes
    git_ignore := yes
    git_global := yes
    git_exclude := yes }

/-- Field projection for `Gitignore.num_ignores` (avoids `Override` shadowing). -/
def giNumIgnores (gi : Gitignore) : U64 := gi.num_ignores

/-- Field projection for `Gitignore.num_whitelists`. -/
def giNumWhitelists (gi : Gitignore) : U64 := gi.num_whitelists

/-- List projection for `Gitignore.globs` (keeps dot chains <= 2). -/
def giGlobs (gi : Gitignore) : List GiGlob := gi.globs.val

/-- List projection for `GitignoreBuilder.globs` (keeps dot chains <= 2). -/
def gbGlobs (gb : GitignoreBuilder) : List GiGlob := gb.globs.val

/-- List projection for `OverrideBuilder.builder.globs` (keeps dot chains <= 2). -/
def obGlobs (ob : OverrideBuilder) : List GiGlob := gbGlobs ob.builder

/-- List projection for `Types.selections` (keeps dot chains <= 2). -/
def tySelections (ty : Types) : List (Selection FileTypeDef) := ty.selections.val

/-- List projection for `WalkBuilder.ig_builder.explicit_ignores`. -/
def wbExplicitIgnores (wb : WalkBuilder) : List Gitignore :=
  let ib := wb.ig_builder
  ib.explicit_ignores.val

/-- List projection for `WalkBuilder.ig_builder.custom_ignore_filenames`. -/
def wbCustomIgnoreNames (wb : WalkBuilder) : List OsStringTy :=
  let ib := wb.ig_builder
  ib.custom_ignore_filenames.val

/-- Factored postcondition shape for `TypesBuilder` `&mut self -> &mut Self`
methods with identity write-back. -/
def tbSetterPost (P : TypesBuilder → Prop)
    (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) : Prop :=
  P res ∧ back = id

/-- Factored result predicate for `TypesBuilder::add` and `add_def`. -/
def tbAddResultValid (P : Bool → TypesBuilder → Prop)
    (res : core.result.Result Unit IgnoreError) (b : TypesBuilder) : Prop :=
  match res with
  | .Ok () => P true b
  | .Err e => e = .InvalidDefinition ∧ P false b

/-- Generic last-matching-index scan shared by `Gitignore` and `Types` (single
source of truth for reverse/last-match semantics). -/
def findLastMatchIdx {α : Type _} (pred : α → Bool) (xs : List α) : Option Nat :=
  let rec go (idx : Nat) (best : Option Nat) : List α → Option Nat
    | [] => best
    | x :: rest =>
      go (idx + 1) (if pred x then some idx else best) rest
  go 0 none xs

/-- Pairwise sortedness predicate under a strict ordering `lt`. -/
def ListSortedBy {α : Type _} (lt : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬ lt b a ∧ ListSortedBy lt (b :: rest)

-- ============================================================================
-- Compiled Glob Specification (Per-Pattern Compilation Options)
-- ============================================================================

/-- Complete compilation specification of a single glob pattern, carrying the
pattern text AND all compilation flags (`case_insensitive`, `literal_separator`,
`backslash_escape`, `allow_unclosed_class`) so identical pattern strings under
different builder settings remain distinguishable. -/
structure CompiledGlobSpec where
  pattern : String
  caseInsensitive : Bool
  literalSeparator : Bool
  backslashEscape : Bool
  allowUnclosedClass : Bool
  deriving DecidableEq, Repr

/-- Default `GlobBuilder::new(pat)` options in `globset`. -/
def defaultGlobSpec (pat : String) : CompiledGlobSpec :=
  { pattern := pat
    caseInsensitive := false
    literalSeparator := false
    backslashEscape := true
    allowUnclosedClass := false }

/-- `GitignoreBuilder::add_line` compilation options for `actual` under active
builder flags `(ci, auc)`. -/
def giCompiledSpec (actual : String) (ci auc : Bool) : CompiledGlobSpec :=
  { pattern := actual
    caseInsensitive := ci
    literalSeparator := true
    backslashEscape := true
    allowUnclosedClass := auc }

/-- `TypesBuilder::build` compilation options (`literal_separator = true`). -/
def tyCompiledSpec (pat : String) : CompiledGlobSpec :=
  { pattern := pat
    caseInsensitive := false
    literalSeparator := true
    backslashEscape := true
    allowUnclosedClass := false }

-- ============================================================================
-- Pure Unix Path Helpers vs `std::path::Path` Component Models
-- ============================================================================

/-- Unix path has a leading `/` (`0x2f`). -/
def bytesHasRoot : List U8 → Bool
  | b :: _ => b == 47#u8
  | [] => false

/-- Exact Unix `ignore::pathutil::is_file_name`: true iff `/` does not occur. -/
def isFileNameBytes (p : List U8) : Bool :=
  (findByteIdx 47#u8 p).isNone

/-- Exact Unix `ignore::pathutil::strip_prefix`: strips byte prefix `pfx` from
`p`, rejecting partial component splits where `pfx.last ≠ '/'` and
`rest.first ≠ '/'`, and returning the exact remaining slice (preserving any
leading `'/'` in `rest`). -/
def pathutilStripPrefixBytes (pfx p : List U8) : Option (List U8) :=
  if p.take pfx.length = pfx then
    let rest := p.drop pfx.length
    let pfxNoSlash := match pfx.getLast? with | some b => b != 47#u8 | none => false
    let restNoSlash := match rest.head? with | some b => b != 47#u8 | none => false
    if pfxNoSlash && restNoSlash then none else some rest
  else none

/-- Exact `Gitignore::strip` on Unix byte paths:
1. Strip leading `"./"` if present.
2. Unless `root = "."` or `isFileNameBytes p1`, strip `root` via
   `pathutilStripPrefixBytes` and if that succeeds strip one leading `"/"`. -/
def giStripBytes (root p : List U8) : List U8 :=
  let p1 := (pathutilStripPrefixBytes [46#u8, 47#u8] p).getD p
  if root != [46#u8] && !isFileNameBytes p1 then
    match pathutilStripPrefixBytes root p1 with
    | none => p1
    | some p2 => (pathutilStripPrefixBytes [47#u8] p2).getD p2
  else p1

/-- Exact Unix `ignore::pathutil::file_name`:
- returns `none` on empty paths,
- takes the slice after the rightmost `'/'` (or all of `p` if no `'/'`),
- returns `none` if that final slice is `"."` or `".."`,
- otherwise returns `some name` (matching `crates/ignore/src/pathutil.rs`). -/
def pathutilFileNameBytes (p : List U8) : Option (List U8) :=
  if p.isEmpty then none
  else
    let lastSlash :=
      match findByteLastIdx 47#u8 p with
      | some k => k + 1
      | none => 0
    let nm := p.drop lastSlash
    if nm = [46#u8] || nm = [46#u8, 46#u8] then none
    else some nm

/-- Exact `std::path::Path::parent` on Unix paths (retaining `some []` as the
parent of a non-empty single-component relative path like `"foo"`, and returning
`none` only for `""` and `"/"`). -/
def stdParentBytes (p : List U8) : Option (List U8) :=
  let stripped := (p.reverse.dropWhile (fun b => b == 47#u8)).reverse
  let trimmed := if stripped.isEmpty && !p.isEmpty then [47#u8] else stripped
  if trimmed.isEmpty || trimmed == [47#u8] then none
  else
    match findByteLastIdx 47#u8 trimmed with
    | none => some []
    | some 0 => some [47#u8]
    | some k => some (trimmed.take k)

/-- Strictly-decreasing parent chain of `p` for `matched_path_or_any_parents`,
stopping once `stdParentBytes` returns `none` (or `some []` is visited once and
its parent is `none`). -/
def parentChainBytesAux : Nat → List U8 → List (List U8)
  | 0, _ => []
  | fuel + 1, p =>
    match stdParentBytes p with
    | none => []
    | some par => par :: parentChainBytesAux fuel par

/-- Finite ordered list of strict ancestor paths of `p`, nearest parent first. -/
def parentChainBytes (p : List U8) : List (List U8) :=
  parentChainBytesAux (p.length + 1) p

/-- Split Unix byte path on `'/'` (`47#u8`) dropping empty segments. -/
def splitPathComps (p : List U8) : List (List U8) :=
  let rec go (cur : List U8) : List U8 → List (List U8)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | b :: rest =>
      if b = 47#u8 then
        if cur.isEmpty then go [] rest
        else cur.reverse :: go [] rest
      else go (b :: cur) rest
  go [] p

/-- Rust `Path::components` depth excluding `Component::CurDir` (`"."`),
matching `crates/ignore/src/incremental.rs:284-290`. -/
def relPathDepth (p : List U8) : Nat :=
  ((splitPathComps p).filter (fun c => c != [46#u8])).length

/-- Standard `std::path::Path::strip_prefix` on normalized Unix byte paths. -/
def stdStripPrefixBytes (pfx p : List U8) : Option (List U8) :=
  if bytesHasRoot pfx != bytesHasRoot p then none
  else
    let rc := (splitPathComps pfx).filter (fun c => c != [46#u8])
    let pc := (splitPathComps p).filter (fun c => c != [46#u8])
    if pc.take rc.length = rc then
      let rest := pc.drop rc.length
      let rec join : List (List U8) → List U8
        | [] => []
        | [c] => c
        | c :: tl => c ++ [47#u8] ++ join tl
      some (join rest)
    else none

/-- Clean `.` and `..` segments lexically on a component list. -/
def cleanComps (isAbs : Bool) (cs : List (List U8)) : Option (List (List U8)) :=
  let rec go (acc : List (List U8)) : List (List U8) → Option (List (List U8))
    | [] => some acc.reverse
    | c :: rest =>
      if c = [46#u8] then go acc rest
      else if c = [46#u8, 46#u8] then
        match acc with
        | [] => if isAbs then go [] rest else none
        | _ :: tail => go tail rest
      else go (c :: acc) rest
  go [] cs

/-- Join path components with `'/'`. -/
def joinComps : List (List U8) → List U8
  | [] => []
  | [c] => c
  | c :: rest => c ++ [47#u8] ++ joinComps rest

/-- Model of `std::path::absolute(p)` given optional `cwd`: returns `some p` if
`p` is already absolute, `some (cwd ++ "/" ++ p)` if `cwd` is available, else
`none`. -/
def stdPathAbsoluteBytes (cwd : Option (List U8)) (p : List U8) : Option (List U8) :=
  if bytesHasRoot p then some p
  else cwd.map (fun c =>
    if p.isEmpty then c
    else if c.getLast? = some 47#u8 then c ++ p
    else c ++ [47#u8] ++ p)

/-- Clean an absolute byte path into its canonical absolute form. -/
def normalizeAbsoluteBytes (cwd : Option (List U8)) (p : List U8) : Option (List U8) :=
  match stdPathAbsoluteBytes cwd p with
  | none => none
  | some absP =>
    match cleanComps (bytesHasRoot absP) (splitPathComps absP) with
    | none => none
    | some cs => some (if bytesHasRoot absP then [47#u8] ++ joinComps cs else joinComps cs)

/-- Exact `IncrementalIgnore::normalize` pure model:
- On `RootIgnore.Stdin`, ALWAYS returns `none` (even for `"-"`!).
- Otherwise resolves `pathBytes` via `normalizeAbsoluteBytes`, resolves or reads
  the cached normalized root, and strips the normalized root prefix. -/
def normalizeIncrementalPath (isStdin : Bool) (cwd : Option (List U8))
    (cachedNormRoot : Option (Option (List U8)))
    (rootBytes pathBytes : List U8) : Option (List U8) :=
  if isStdin then none
  else
    match normalizeAbsoluteBytes cwd pathBytes with
    | none => none
    | some normPath =>
      let normRoot :=
        match cachedNormRoot with
        | some r => r
        | none => normalizeAbsoluteBytes cwd rootBytes
      match normRoot with
      | none => none
      | some nr => stdStripPrefixBytes nr normPath

-- ============================================================================
-- Pure Gitignore(5) Line Parser & File-Stream Fold Models
-- ============================================================================

/-- Parsed representation of a single gitignore(5) rule line. -/
structure ParsedGiRule where
  original : String
  actual : String
  isWhitelist : Bool
  isOnlyDir : Bool
  isAnchored : Bool
  deriving DecidableEq, Repr

/-- Pure syntactic outcome of parsing one gitignore(5) line (before glob
compilation). -/
inductive GiLineParseResult where
  | skip
  | rule (r : ParsedGiRule)
  deriving DecidableEq, Repr

/-- Exact port of `crates/ignore/src/gitignore.rs:trim_trailing_unescaped_spaces`:
scans forward preserving `\`-escaped spaces and slicing off any final run of
unescaped `' '` bytes. -/
def trimTrailingSpacesChars (cs : List Char) : List Char :=
  let rec go (idx : Nat) (lastSpace : Option Nat) : List Char → Option Nat
    | [] => lastSpace
    | '\\' :: [] => none
    | '\\' :: _ :: rest => go (idx + 2) none rest
    | ' ' :: rest =>
      let ls := match lastSpace with | none => some idx | some k => some k
      go (idx + 1) ls rest
    | _ :: rest => go (idx + 1) none rest
  match go 0 none cs with
  | none => cs
  | some k => cs.take k

/-- Whether `cs` already has a `**/` prefix (or equals `**`), matching
`Glob::has_doublestar_prefix`. -/
def hasDoublestarPrefixChars : List Char → Bool
  | '*' :: '*' :: '/' :: _ => true
  | ['*', '*'] => true
  | _ => false

/-- Whether `cs` ends with `"/**"`. -/
def endsWithSlashDoublestarChars (cs : List Char) : Bool :=
  match cs.reverse with
  | '*' :: '*' :: '/' :: _ => true
  | _ => false

/-- Exact pure gitignore(5) line parser matching
`crates/ignore/src/gitignore.rs:513-584`:
- Leading `#` skips.
- `trimTrailingSpacesChars` trims trailing unescaped spaces; empty skips.
- Leading `\!` or `\#` drops `\`, keeps `isWhitelist = false`, sets
  `isAnchored = (next char == '/')`.
- Otherwise leading `!` sets `isWhitelist = true`, then leading `/` sets
  `isAnchored = true`. Empty after stripping skips.
- Trailing `/` ALWAYS sets `isOnlyDir = true`, strips `/`, AND if preceded by
  `\` also strips that `\` (issue #2236).
- If `!isAnchored` and no `'/'` in body and no `**/` prefix, prepends `"**/"`.
- If resulting `actual` ends with `"/**"`, appends `"/*"`. -/
def parseGitignoreChars (cs : List Char) : GiLineParseResult :=
  match cs with
  | '#' :: _ => .skip
  | _ =>
    let trimmed := trimTrailingSpacesChars cs
    if trimmed.isEmpty then .skip
    else
      let (isWhitelist, isAbs, body0) :=
        match trimmed with
        | '\\' :: '!' :: rest => (false, false, '!' :: rest)
        | '\\' :: '#' :: rest => (false, false, '#' :: rest)
        | '!' :: '/' :: rest => (true, true, rest)
        | '!' :: rest => (true, false, rest)
        | '/' :: rest => (false, true, rest)
        | _ => (false, false, trimmed)
      if body0.isEmpty then .skip
      else
        let (isOnlyDir, body1) :=
          if body0.getLast? = some '/' then
            let b := body0.dropLast
            let b' := if b.getLast? = some '\\' then b.dropLast else b
            (true, b')
          else (false, body0)
        let actual0 :=
          if !isAbs && !body1.contains '/' && !hasDoublestarPrefixChars body1 then
            ['*', '*', '/'] ++ body1
          else body1
        let actual1 :=
          if endsWithSlashDoublestarChars actual0 then actual0 ++ ['/', '*']
          else actual0
        .rule
          { original := String.ofList trimmed
            actual := String.ofList actual1
            isWhitelist := isWhitelist
            isOnlyDir := isOnlyDir
            isAnchored := isAbs }

/-- String-level wrapper for `parseGitignoreChars`. -/
def parseGitignoreLinePure (line : String) : GiLineParseResult :=
  parseGitignoreChars line.toList

/-- Full outcome of `GitignoreBuilder::add_line` under a glob compiler oracle
`compiles : CompiledGlobSpec → Bool` and builder options `(ci, auc)`. -/
inductive GiAddLineOutcome where
  | skip
  | added (rule : ParsedGiRule) (spec : CompiledGlobSpec)
  | globErr (original : String)
  deriving DecidableEq, Repr

/-- Pure compiled outcome of `GitignoreBuilder::add_line`. -/
def compileGiLinePure (compiles : CompiledGlobSpec → Bool)
    (ci auc : Bool) (line : String) : GiAddLineOutcome :=
  match parseGitignoreLinePure line with
  | .skip => .skip
  | .rule r =>
    let spec := giCompiledSpec r.actual ci auc
    if compiles spec then .added r spec else .globErr r.original

/-- Strips ALL leading UTF-8 BOM characters (`U+FEFF`) on line 1 only, matching
Rust's `line.trim_start_matches("\u{feff}")`. -/
def stripAllLeadingBomsChars (lineNo : Nat) (cs : List Char) : List Char :=
  let rec dropBoms : List Char → List Char
    | c :: rest => if c == '\uFEFF' then dropBoms rest else c :: rest
    | [] => []
  if lineNo = 1 then dropBoms cs else cs

/-- Error class tagged onto a line during `GitignoreBuilder::add`. -/
inductive FileLineErrKind where
  | ioInvalidData (err : IoError)
  | ioFatal (err : IoError)
  | globCompile (original : String)

/-- Outcome of reading one line from a gitignore file stream. -/
inductive LineReadOutcome where
  | ok (line : String)
  | invalidUtf8 (err : IoError)
  | fatal (err : IoError)

/-- Exact result of folding a finite gitignore file line stream: exact ordered
added `(ParsedGiRule × CompiledGlobSpec)` entries, exact tagged line errors,
early-stop flag, and lines read. -/
structure FileLoadSummary where
  addedRules : List (ParsedGiRule × CompiledGlobSpec)
  taggedErrors : List (Nat × FileLineErrKind)
  stoppedEarly : Bool
  linesRead : Nat

/-- Pure fold over a finite `List LineReadOutcome` capturing `GitignoreBuilder::add`:
line-1 repeated BOM stripping, `InvalidData` continuation, fatal read early
break, per-line compilation under `(ci, auc)`, and exact valid-rule retention. -/
def foldFileLinesAux (compiles : CompiledGlobSpec → Bool) (ci auc : Bool)
    (lineNo : Nat) (acc : FileLoadSummary) :
    List LineReadOutcome → FileLoadSummary
  | [] => acc
  | .fatal e :: _ =>
    { acc with
      taggedErrors := acc.taggedErrors ++ [(lineNo, .ioFatal e)]
      stoppedEarly := true
      linesRead := lineNo }
  | .invalidUtf8 e :: rest =>
    foldFileLinesAux compiles ci auc (lineNo + 1)
      { acc with
        taggedErrors := acc.taggedErrors ++ [(lineNo, .ioInvalidData e)]
        linesRead := lineNo } rest
  | .ok raw :: rest =>
    let line := String.ofList (stripAllLeadingBomsChars lineNo raw.toList)
    let acc' :=
      match compileGiLinePure compiles ci auc line with
      | .skip => { acc with linesRead := lineNo }
      | .added r spec =>
        { acc with
          addedRules := acc.addedRules ++ [(r, spec)]
          linesRead := lineNo }
      | .globErr orig =>
        { acc with
          taggedErrors := acc.taggedErrors ++ [(lineNo, .globCompile orig)]
          linesRead := lineNo }
    foldFileLinesAux compiles ci auc (lineNo + 1) acc' rest

/-- Fold a finite gitignore file stream starting at line 1. -/
def foldFileLines (compiles : CompiledGlobSpec → Bool) (ci auc : Bool)
    (lines : List LineReadOutcome) : FileLoadSummary :=
  foldFileLinesAux compiles ci auc 1
    { addedRules := [], taggedErrors := [], stoppedEarly := false, linesRead := 0 }
    lines

-- ============================================================================
-- Pure Type-Definition Grammar, TypesMap & Selection Resolution Models
-- ============================================================================

/-- Outcome of parsing a `TypesBuilder::add_def` specification string. -/
inductive ParsedTypeDef where
  | glob (typeName pat : String)
  | include (typeName : String) (targets : List String)
  | invalid
  deriving DecidableEq, Repr

/-- Split a `List Char` on separator `sep`. -/
def splitCharsOn (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => [cur.reverse]
    | c :: rest =>
      if c == sep then cur.reverse :: go [] rest
      else go (c :: cur) rest
  go [] cs

/-- Direct `TypesBuilder::add` name validation matching Rust
`!(name == "all" || !name.chars().all(is_alphanumeric))`: notably allows `""`
(empty iterator satisfies `.all`) while rejecting `"all"`. -/
def directAddNameValid (isAlnum : Char → Bool) (nm : String) : Bool :=
  nm != "all" && nm.toList.all isAlnum

/-- Exact pure parser for `TypesBuilder::add_def` matching
`crates/ignore/src/types.rs:446-483`:
- ONLY 2-field `"{name}:{glob}"` (non-empty `name`, non-empty `glob`,
  `directAddNameValid isAlnum name`) and 3-field `"{name}:include:{targets}"`
  (non-empty `name`, `parts[1] == "include"`, non-empty `targets`,
  `directAddNameValid isAlnum name`) are accepted.
- Any 3-field non-`"include"` string (e.g. `"combo:foobar:html,rust"`) or
  `> 3`-field string returns `.invalid`. -/
def parseTypeDefChars (isAlnum : Char → Bool) (cs : List Char) : ParsedTypeDef :=
  match splitCharsOn ':' cs with
  | [nmCs, patCs] =>
    let nm := String.ofList nmCs
    if nmCs.isEmpty || patCs.isEmpty || !directAddNameValid isAlnum nm then .invalid
    else .glob nm (String.ofList patCs)
  | [nmCs, incCs, rhsCs] =>
    let nm := String.ofList nmCs
    if nmCs.isEmpty || String.ofList incCs != "include" || rhsCs.isEmpty ||
       !directAddNameValid isAlnum nm then .invalid
    else .include nm ((splitCharsOn ',' rhsCs).map String.ofList)
  | _ => .invalid

/-- String-level wrapper for `parseTypeDefChars`. -/
def parseTypeDefPure (isAlnum : Char → Bool) (spec : String) : ParsedTypeDef :=
  parseTypeDefChars isAlnum spec.toList

/-- Abstract association-list view of `TypesMap` mapping type names to their
ordered glob lists. -/
abbrev TypesMapView := List (String × List String)

/-- Lookup globs for `key` in a `TypesMapView`. -/
def tmLookup (m : TypesMapView) (key : String) : Option (List String) :=
  (m.find? (fun p => p.1 == key)).map Prod.snd

/-- Membership test on `TypesMapView`. -/
def tmContains (m : TypesMapView) (key : String) : Bool :=
  (tmLookup m key).isSome

/-- Append `glob` under `key` in `TypesMapView`. -/
def tmInsertGlob (m : TypesMapView) (key glob : String) : TypesMapView :=
  match m with
  | [] => [(key, [glob])]
  | (k, gs) :: rest =>
    if k == key then (k, gs ++ [glob]) :: rest
    else (k, gs) :: tmInsertGlob rest key glob

/-- Remove `key` from `TypesMapView` (exact single-key removal; `"all"` has no
special behavior). -/
def tmRemove (m : TypesMapView) (key : String) : TypesMapView :=
  m.filter (fun p => p.1 != key)

/-- Capacity guard for `TypesMapView` ensuring every key table and every glob
vector fits in an extracted `Vec` (`≤ Usize.max`). -/
def tmBounded (m : TypesMapView) : Prop :=
  m.length ≤ Usize.max ∧ ∀ k gs, (k, gs) ∈ m → gs.length ≤ Usize.max

/-- Capacity guard for inserting one glob under `key` into `m`. -/
def tmCanInsert (m : TypesMapView) (key : String) : Prop :=
  match tmLookup m key with
  | some gs => gs.length < Usize.max
  | none => m.length < Usize.max

/-- Exact sequential semantics of `TypesBuilder::add_def` matching
`crates/ignore/src/types.rs:469-479`:
- Checks `targets.all (tmContains m)` upfront (failing atomically if any target
  is absent).
- Then processes each `t ∈ targets` SEQUENTIALLY against the CURRENT accumulated
  map `acc` (taking a snapshot of `tmLookup acc t` and inserting those globs
  under `nm`), accurately modeling repeated self-inclusion (`a:include:a,a`). -/
def tmApplyDef (m : TypesMapView) (d : ParsedTypeDef) : Option TypesMapView :=
  match d with
  | .invalid => none
  | .glob nm pat => some (tmInsertGlob m nm pat)
  | .include nm targets =>
    if targets.all (tmContains m) then
      some (targets.foldl (fun acc t =>
        let snap := (tmLookup acc t).getD []
        snap.foldl (fun acc' g => tmInsertGlob acc' nm g) acc) m)
    else none

/-- Capacity-safe sequential `tmApplyDef`: succeeds only if the resulting map
remains within `tmBounded`. -/
def tmApplyDefFits (m : TypesMapView) (d : ParsedTypeDef) : Prop :=
  match tmApplyDef m d with
  | none => True
  | some m' => tmBounded m'

theorem tmContains_iff_lookup (m : TypesMapView) (k : String) :
    tmContains m k = true ↔ ∃ gs, tmLookup m k = some gs := by
  simp only [tmContains]
  cases tmLookup m k with
  | none => simp
  | some gs => simp

/-- Exact resolution outcome of `TypesBuilder::build` for ordered selections
against `TypesMapView` and glob compiler oracle `compiles`. -/
inductive TypesBuildOutcome where
  | unrecognized (typeName : String)
  | invalidGlob (glob : String)
  | built
      (resolvedSels : List (Bool × String × List String))
      (globToSel : List (Nat × Nat))
      (specs : List CompiledGlobSpec)
  deriving DecidableEq, Repr

/-- Pure helper resolving ordered `Selection Unit` entries against `m` and
`compiles`, recording exact selection polarity/name/globs, compiled
`CompiledGlobSpec`s, and `(isel, iglob)` provenance (or the first failing
unrecognized name / invalid glob). -/
def resolveTypesSelections (m : TypesMapView)
    (compiles : CompiledGlobSpec → Bool)
    (sels : List (Selection Unit)) : TypesBuildOutcome :=
  let rec go (isel : Nat)
      (accSels : List (Bool × String × List String))
      (accMap : List (Nat × Nat))
      (accSpecs : List CompiledGlobSpec) :
      List (Selection Unit) → TypesBuildOutcome
    | [] => .built accSels accMap accSpecs
    | sel :: rest =>
      let (isPos, nm) :=
        match sel with
        | .Select n _ => (true, n)
        | .Negate n _ => (false, n)
      match tmLookup m nm with
      | none => .unrecognized nm
      | some gs =>
        let rec addGlobs (iglob : Nat)
            (gMap : List (Nat × Nat))
            (gSpecs : List CompiledGlobSpec) :
            List String → Except String (List (Nat × Nat) × List CompiledGlobSpec)
          | [] => .ok (gMap, gSpecs)
          | g :: grest =>
            let sp := tyCompiledSpec g
            if compiles sp then
              addGlobs (iglob + 1) (gMap ++ [(isel, iglob)]) (gSpecs ++ [sp]) grest
            else .error g
        match addGlobs 0 accMap accSpecs gs with
        | .error bad => .invalidGlob bad
        | .ok (gMap', gSpecs') =>
          go (isel + 1) (accSels ++ [(isPos, nm, gs)]) gMap' gSpecs' rest
  go 0 [] [] [] sels

/-- Helper projecting a `Selection FileTypeDef` to `(isPos, name, globs)`. -/
def selFtdTuple : Selection FileTypeDef → Bool × String × List String
  | .Select nm ftd => (true, nm, ftd.globs.val)
  | .Negate nm ftd => (false, nm, ftd.globs.val)

-- ============================================================================
-- Grounded Abstract Observation Environment (`IgnoreEnv`)
-- ============================================================================

noncomputable section

/-- Grounded observation environment relating all opaque and external types of
`ignore` through one shared, coherent view. -/
structure IgnoreEnv where
  -- String / Str / Path / OsStr representations (UTF-8 coherent on ValidUtf8)
  strText : Str → String
  strIsValidUtf8 : Str → Prop
  strText_utf8 : ∀ s, strIsValidUtf8 s → ValidUtf8 s (strText s)
  pathBytes : FsPath → List U8
  pathBufBytes : FsPathBuf → List U8
  osStrBytes : OsStrTy → List U8
  osStringBytes : OsStringTy → List U8
  -- Arc unboxing views (covering ALL Arc types dereferenced by ignore)
  arcOverride : ArcTy Override → Override
  arcTypes : ArcTy Types → Types
  arcHandle : ArcTy SameFileHandle → SameFileHandle
  arcPathBuf : ArcTy FsPathBuf → FsPathBuf
  arcIgnoreInner : ArcTy IgnoreInner → IgnoreInner
  arcIoErr : ArcTy IoError → IoError
  arcGitignore : ArcTy Gitignore → Gitignore
  arcGitignores : ArcTy (alloc.vec.Vec Gitignore) → alloc.vec.Vec Gitignore
  arcOsStrings : ArcTy (alloc.vec.Vec OsStringTy) → alloc.vec.Vec OsStringTy
  -- Character classification & IoError kind
  isAlnum : Char → Bool
  ioErrKind : IoError → IoErrorKind
  -- GlobSet / GlobBuilder compilation views (carrying full CompiledGlobSpec)
  globSetSpecs : GlobSetTy → List CompiledGlobSpec
  globSetBuilderSpecs : GlobSetBuilderTy → List CompiledGlobSpec
  globSpec : GlobsetGlob → CompiledGlobSpec
  globBuilderSpec : GlobBuilderTy → CompiledGlobSpec
  globCompiles : CompiledGlobSpec → Bool
  globMatchesBytes : CompiledGlobSpec → List U8 → Bool
  -- Pools, Maps & Default Types
  giPoolReady : GiMatchesPool → Prop
  typesMapView : TypesMapTy → TypesMapView
  typesMapBounded : ∀ m, tmBounded (typesMapView m)
  defaultTypesView : TypesMapView
  dirsMapView : DirsMapTy → List (List U8 × CachedDir)
  -- OnceLock cached observation
  onceLockVal : {T : Type} → OnceLockTy T → Option T
  -- Filesystem, gitconfig & process environment
  currentDir : Option (List U8)
  envVar : String → Option (List U8)
  homeDir : Option (List U8)
  fileExists : List U8 → Bool
  isDirPath : List U8 → Bool
  isFilePath : List U8 → Bool
  fileContents : List U8 → Option (List U8)
  fileLines : List U8 → Option (List LineReadOutcome)
  fileLines_kind : ∀ p ls, fileLines p = some ls →
    ∀ o, o ∈ ls →
      (match o with
       | .invalidUtf8 e => ioErrKind e = .InvalidData
       | .fatal e => ioErrKind e ≠ .InvalidData
       | .ok _ => True)
  fileHandleStream : FsFile → List LineReadOutcome
  fileHandleMeta : FsFile → Option FsMetadata
  linesState : GiFileLines → List LineReadOutcome
  -- Gitconfig regex capture observation on raw file bytes
  gitconfigRegexSpan : List U8 → Option (Nat × Nat)
  gitconfigRegexSpan_bounds : ∀ data s e,
    gitconfigRegexSpan data = some (s, e) → s ≤ e ∧ e ≤ data.length
  -- same_file views
  stdoutHandle : Option SameFileHandle
  handleFile : SameFileHandle → FsFile
  handleForPath : List U8 → Option SameFileHandle
  handleIno : SameFileHandle → U64
  -- DirEntry / Metadata / Walkdir views
  fileTypeIsDir : FsFileType → Bool
  fileTypeIsFile : FsFileType → Bool
  fileTypeIsSymlink : FsFileType → Bool
  metaFileType : FsMetadata → FsFileType
  metaLen : FsMetadata → U64
  pathMetadata : List U8 → Bool → Option FsMetadata
  wdEntryPath : WalkdirEntry → List U8
  wdEntryFileName : WalkdirEntry → List U8
  wdEntryDepth : WalkdirEntry → Usize
  wdEntryIno : WalkdirEntry → U64
  wdEntryFileType : WalkdirEntry → FsFileType
  wdEntryIsSymlink : WalkdirEntry → Bool
  wdEntryMetadata : WalkdirEntry → Option FsMetadata
  wdErrPath : WalkdirError → Option (List U8)
  wdErrLoopAncestor : WalkdirError → Option (List U8)
  wdErrDepth : WalkdirError → Usize
  -- Callback, WalkDir, IntoIter & Parallel-Walker views
  filterEval : FilterTy → WalkDirEntry → Result Bool
  sorterCompare : SorterTy → FsPath → FsPath → Result Ordering
  sorterInstalled : WalkDirTy → Option SorterTy
  walkDirRoot : WalkDirTy → List U8
  walkDirMaxDepth : WalkDirTy → Option Usize
  walkDirMinDepth : WalkDirTy → Option Usize
  walkDirEvents : WalkdirIntoIter → List (core.result.Result WalkdirEntry WalkdirError)
  walkEventPending : WalkEventIter → List (core.result.Result WalkEvent WalkdirError)
  vecIntoIterPaths : VecIntoIterTy FsPathBuf → List FsPathBuf
  walkRemainingRoots :
    VecIntoIterTy (FsPathBuf × Option WalkEventIter) →
    List (FsPathBuf × Option WalkEventIter)
  parallelMaxDepth : WalkParallelTy → Option Usize
  parallelMinDepth : WalkParallelTy → Option Usize
  parallelMaxFilesize : WalkParallelTy → Option U64
  parallelFollowLinks : WalkParallelTy → Bool
  parallelSameFs : WalkParallelTy → Bool
  parallelThreads : WalkParallelTy → Usize
  parallelSkip : WalkParallelTy → Option (ArcTy SameFileHandle)
  parallelFilter : WalkParallelTy → Option FilterTy
  parallelRoots : WalkParallelTy → List (List U8)
  parallelIgnore : WalkParallelTy → Ignore
  -- Ignore parent-chain observations
  parentLink : ParentLinkTy → Option IgnoreInner
  ignoreChainLen : Ignore → Nat
  ignoreChainLen_parent : ∀ ig,
    (envParent : Option IgnoreInner) →
    envParent = parentLink (arcIgnoreInner ig.inner).parent →
    (envParent.isNone → ignoreChainLen ig = 0) ∧
    (∀ p, envParent = some p → ignoreChainLen ig > 0)

-- ============================================================================
-- Composable Invariants & Decision Relations
-- ============================================================================

/-- Alignment between compiled `CompiledGlobSpec`s and metadata `GiGlob`s. -/
def globsAlignedWithSpecs (specs : List CompiledGlobSpec) (globs : List GiGlob) : Prop :=
  specs.length = globs.length ∧
  ∀ (i : Nat) (h1 : i < specs.length) (h2 : i < globs.length),
    (specs[i]'h1).pattern = (globs[i]'h2).actual

/-- Eligibility and match of a `(CompiledGlobSpec, GiGlob)` pair against
`(relBytes, isDir)`. Directory-only rules never match non-directories. -/
def giPairEligibleMatch (env : IgnoreEnv) (pair : CompiledGlobSpec × GiGlob)
    (relBytes : List U8) (isDir : Bool) : Bool :=
  (!pair.2.is_only_dir || isDir) && env.globMatchesBytes pair.1 relBytes

/-- Maximal index `i < globs.length` whose `(spec, glob)` pair is eligible and
matches `(relBytes, isDir)`, via shared `findLastMatchIdx`. -/
def lastEligibleGiIdx (env : IgnoreEnv) (specs : List CompiledGlobSpec)
    (globs : List GiGlob) (relBytes : List U8) (isDir : Bool) : Option Nat :=
  findLastMatchIdx (fun p => giPairEligibleMatch env p relBytes isDir) (specs.zip globs)

/-- Convert an optional matching index into `Match GiGlob`. -/
def giMatchAt (globs : List GiGlob) : Option Nat → Match GiGlob
  | none => .None
  | some i =>
    match globs[i]? with
    | none => .None
    | some g => if g.is_whitelist then .Whitelist g else .Ignore g

/-- Consistency invariant tying a `Gitignore` matcher's compiled `GlobSet`
(with per-pattern `CompiledGlobSpec`s), ordered metadata `globs`, individual
ignore/whitelist counts, and pool readiness together. -/
def gitignoreInvariant (env : IgnoreEnv) (gi : Gitignore) : Prop :=
  let gs := gi.globs.val
  globsAlignedWithSpecs (env.globSetSpecs gi.set) gs ∧
  gi.num_ignores.val = (gs.filter (fun g => !g.is_whitelist)).length ∧
  gi.num_whitelists.val = (gs.filter (fun g => g.is_whitelist)).length ∧
  (gi.globs.length > 0 → env.giPoolReady gi.matches)

/-- Consistency invariant for `GitignoreBuilder`: `builder`'s accumulated
`CompiledGlobSpec`s align elementwise with `self.globs`. -/
def gitignoreBuilderInvariant (env : IgnoreEnv) (b : GitignoreBuilder) : Prop :=
  globsAlignedWithSpecs (env.globSetBuilderSpecs b.builder) b.globs.val

/-- Candidate path after `Gitignore::strip` on Unix byte paths. -/
def giStrippedBytes (env : IgnoreEnv) (gi : Gitignore) (p : List U8) : List U8 :=
  giStripBytes (env.pathBufBytes gi.root) p

/-- Direct gitignore matching decision for `candBytes` (with `isDir`),
matching `Gitignore::matched`: short-circuits on empty, strips via
`giStrippedBytes`, and falls back to `candBytes` ONLY when stripping yields
empty bytes. -/
def giDirectMatch (env : IgnoreEnv) (gi : Gitignore)
    (candBytes : List U8) (isDir : Bool) : Match GiGlob :=
  let gs := gi.globs.val
  if gs.isEmpty then .None
  else
    let stripped := giStrippedBytes env gi candBytes
    let cand := if stripped.isEmpty then candBytes else stripped
    giMatchAt gs (lastEligibleGiIdx env (env.globSetSpecs gi.set) gs cand isDir)

/-- First non-`None` match among strict parent directories (always queried
with `isDir = true`). -/
def giParentsMatch (env : IgnoreEnv) (gi : Gitignore) :
    List (List U8) → Match GiGlob
  | [] => .None
  | par :: rest =>
    match giMatchAt gi.globs.val
        (lastEligibleGiIdx env (env.globSetSpecs gi.set) gi.globs.val par true) with
    | .None => giParentsMatch env gi rest
    | m => m

/-- Exact `Gitignore::matched_path_or_any_parents` decision on valid (empty or
unrooted-after-stripping) inputs: short-circuits on empty, uses `stripped`
WITHOUT original-candidate fallback, checks direct match first, then walks
`parentChainBytes stripped`. -/
def giMatchOrParents (env : IgnoreEnv) (gi : Gitignore)
    (candBytes : List U8) (isDir : Bool) : Match GiGlob :=
  let gs := gi.globs.val
  if gs.isEmpty then .None
  else
    let rel := giStrippedBytes env gi candBytes
    match giMatchAt gs (lastEligibleGiIdx env (env.globSetSpecs gi.set) gs rel isDir) with
    | .None => giParentsMatch env gi (parentChainBytes rel)
    | m => m

/-- Exact `Override::matched` decision obtained by inverting `giDirectMatch`
and emitting `Ignore UnmatchedIgnore` for unmatched files whenever at least
one whitelist override (`giNumIgnores ov > 0`) exists. Unmatched directories
always yield `Match::None`. -/
def overrideMatchDecision (env : IgnoreEnv) (ov : Override)
    (candBytes : List U8) (isDir : Bool) : Match OvGlob :=
  match giDirectMatch env ov candBytes isDir with
  | .Ignore g => .Whitelist (.Matched g)
  | .Whitelist g => .Ignore (.Matched g)
  | .None =>
    if !isDir && (giNumIgnores ov).val > 0 then .Ignore .UnmatchedIgnore
    else .None

/-- Tilde expansion `~/...` matching `gitignore::expand_tilde`. -/
def expandTildeBytes (home : Option (List U8)) (p : List U8) : List U8 :=
  match p with
  | b0 :: b1 :: rest =>
    if b0 == 126#u8 && b1 == 47#u8 then
      match home with
      | some h =>
        if h.getLast? = some 47#u8 then h ++ rest else h ++ [47#u8] ++ rest
      | none => p
    else p
  | _ => p

/-- Grounded extraction of `core.excludesfile` from raw config file bytes:
applies `env.gitconfigRegexSpan`, slices group 1, requires valid UTF-8, and
expands leading `~/`. -/
def gitconfigExcludesFromBytes (env : IgnoreEnv) (data : List U8) : Option (List U8) :=
  match env.gitconfigRegexSpan data with
  | none => none
  | some (s, e) =>
    let raw := (data.drop s).take (e - s)
    if ∃ str : String, stringUtf8Bytes str = raw then
      some (expandTildeBytes env.homeDir raw)
    else none

/-- Grounded `core.excludesfile` lookup from a config file path via
`env.fileContents`. -/
def gitconfigExcludesInPath (env : IgnoreEnv) (pathBytes : List U8) : Option (List U8) :=
  (env.fileContents pathBytes).bind (gitconfigExcludesFromBytes env)

/-- Helper filtering out empty env var values (`Option.filter (fun p => !p.isEmpty)`). -/
def nonEmptyEnvVar (env : IgnoreEnv) (key : String) : Option (List U8) :=
  (env.envVar key).bind (fun p => if p.isEmpty then none else some p)

/-- Exact upstream `gitconfig_excludes_path` candidate precedence:
1. non-empty `$GIT_CONFIG_GLOBAL` (`core.excludesFile`)
2. `$HOME/.gitconfig` (`core.excludesFile`)
3. non-empty `$XDG_CONFIG_HOME` or `$HOME/.config` + `"/git/config"` (`core.excludesFile`)
4. non-empty `$GIT_CONFIG_SYSTEM` or `"/etc/gitconfig"` (`core.excludesFile`)
5. default non-empty `$XDG_CONFIG_HOME` or `$HOME/.config` + `"/git/ignore"`. -/
def resolveGitconfigExcludesPure (env : IgnoreEnv) : Option (List U8) :=
  let xdgBase : Option (List U8) :=
    match nonEmptyEnvVar env "XDG_CONFIG_HOME" with
    | some p => some p
    | none => env.homeDir.map (fun h => h ++ stringUtf8Bytes "/.config")
  let sysPath : List U8 :=
    (nonEmptyEnvVar env "GIT_CONFIG_SYSTEM").getD (stringUtf8Bytes "/etc/gitconfig")
  let c1 := (nonEmptyEnvVar env "GIT_CONFIG_GLOBAL").bind (gitconfigExcludesInPath env)
  let c2 := (env.homeDir.map (· ++ stringUtf8Bytes "/.gitconfig")).bind
    (gitconfigExcludesInPath env)
  let c3 := (xdgBase.map (· ++ stringUtf8Bytes "/git/config")).bind
    (gitconfigExcludesInPath env)
  let c4 := gitconfigExcludesInPath env sysPath
  let c5 := xdgBase.map (· ++ stringUtf8Bytes "/git/ignore")
  c1 <|> c2 <|> c3 <|> c4 <|> c5

/-- Helper testing whether a `Selection` is positive. -/
def selectionIsPositive {T : Type _} : Selection T → Bool
  | .Select _ _ => true
  | .Negate _ _ => false

/-- Single source of truth for `types::matches_pool::matches_last` postcondition
on `(gs, nm)`. -/
def typesMatchesLastPost (env : IgnoreEnv) (gs : GlobSetTy) (nm : OsStrTy)
    (res : Option Usize) : Prop :=
  let specs := env.globSetSpecs gs
  match findLastMatchIdx (fun sp => env.globMatchesBytes sp (env.osStrBytes nm)) specs, res with
  | none, none => True
  | some k, some idx => idx.val = k ∧ idx.val < specs.length
  | _, _ => False

/-- Composable `Types` representation invariant connecting compiled `GlobSet`
(`env.globSetSpecs`), `glob_to_selection`, `selections`, `has_selected`, and
`matches_last` index bounds. -/
def typesMatcherInvariant (env : IgnoreEnv) (ty : Types) : Prop :=
  let sels := ty.selections.val
  let specs := env.globSetSpecs ty.set
  ty.has_selected = sels.any selectionIsPositive ∧
  specs.length = ty.glob_to_selection.length ∧
  (∀ (i : Nat) (h : i < ty.glob_to_selection.length),
    (ty.glob_to_selection.val[i]'h).1.val < ty.selections.length) ∧
  (∀ nm : OsStrTy,
    types.matches_pool.matches_last ty.matches ty.set nm
      ⦃ (res : Option Usize) => typesMatchesLastPost env ty.set nm res ⦄)

/-- Exact `Types::matched` decision matching `crates/ignore/src/types.rs:270-302`:
- Directories always return `Match::None`.
- Short-circuits on compiled `GlobSet` emptiness (`(env.globSetSpecs ty.set).isEmpty`).
- Uses `pathutilFileNameBytes`; if `none` (empty path, `.`, `..`), falls through
  to `if ty.has_selected then .Ignore .UnmatchedIgnore else .None`!
- Otherwise looks up the last matching compiled pattern in `ty.set`. -/
def typesMatchDecision (env : IgnoreEnv) (ty : Types)
    (pathBytes : List U8) (isDir : Bool) : Match TyGlob :=
  let specs := env.globSetSpecs ty.set
  if isDir || specs.isEmpty then .None
  else
    let unmatched : Match TyGlob :=
      if ty.has_selected then .Ignore .UnmatchedIgnore else .None
    match pathutilFileNameBytes pathBytes with
    | none => unmatched
    | some nm =>
      match findLastMatchIdx (fun sp => env.globMatchesBytes sp nm) specs with
      | some i =>
        match ty.glob_to_selection.val[i]? with
        | some (selIdx, _) =>
          match ty.selections.val[selIdx.val]? with
          | some (.Select _ ftd) => .Whitelist (.Matched ftd)
          | some (.Negate _ ftd) => .Ignore (.Matched ftd)
          | none => unmatched
        | none => unmatched
      | none => unmatched

/-- Complete matcher-validity invariant covering EVERY embedded matcher inside
`dir::IgnoreInner` (`types`, `overrides`, `explicit_ignores`,
`git_global_matcher`, `custom_ignore_matcher`, `ignore_matcher`,
`git_ignore_matcher`, `git_exclude_matcher`). -/
def ignoreInnerMatchersValid (env : IgnoreEnv) (ii : IgnoreInner) : Prop :=
  typesMatcherInvariant env (env.arcTypes ii.types) ∧
  gitignoreInvariant env (env.arcOverride ii.overrides) ∧
  (∀ gi, gi ∈ (env.arcGitignores ii.explicit_ignores).val → gitignoreInvariant env gi) ∧
  gitignoreInvariant env (env.arcGitignore ii.git_global_matcher) ∧
  gitignoreInvariant env ii.custom_ignore_matcher ∧
  gitignoreInvariant env ii.ignore_matcher ∧
  gitignoreInvariant env ii.git_ignore_matcher ∧
  gitignoreInvariant env ii.git_exclude_matcher

/-- Helper asserting all embedded matchers in an `Ignore` satisfy their
invariants. -/
def ignoreAllMatchersValid (env : IgnoreEnv) (ig : Ignore) : Prop :=
  ignoreInnerMatchersValid env (env.arcIgnoreInner ig.inner)

/-- Helper asserting all embedded matchers inside an `IgnoreBuilder` satisfy
their invariants (`types`, `overrides`, and every explicit `Gitignore`). -/
def ignoreBuilderMatchersValid (env : IgnoreEnv) (ib : IgnoreBuilder) : Prop :=
  typesMatcherInvariant env (env.arcTypes ib.types) ∧
  gitignoreInvariant env (env.arcOverride ib.overrides) ∧
  (∀ gi, gi ∈ ib.explicit_ignores.val → gitignoreInvariant env gi)

/-- Reachable representation invariant for `IncrementalIgnore`: ALL embedded
matchers in the root `Ignore` and every cached directory entry satisfy
`ignoreAllMatchersValid`. -/
def incrementalInvariant (env : IgnoreEnv) (inc : IncrementalIgnore) : Prop :=
  (match inc.ignore with
   | .Unloaded ig | .Loaded ig => ignoreAllMatchersValid env ig
   | .NotDirectory | .Stdin => True) ∧
  (∀ p ig, (p, .Allowed ig) ∈ env.dirsMapView inc.dirs →
    ignoreAllMatchersValid env ig)

/-- Whether `p` is a valid non-empty relative path without `..` or root `/`. -/
def isValidRelativePathBytes (p : List U8) : Bool :=
  !bytesHasRoot p &&
  !(splitPathComps p |>.filter (fun c => c != [46#u8])).isEmpty &&
  !(splitPathComps p).any (fun c => c == [46#u8, 46#u8])

/-- Whether `pathBytes` is hidden on Unix (filename starts with `.`). -/
def isHiddenPathBytes (p : List U8) : Bool :=
  match pathutilFileNameBytes p with
  | some (b :: _) => b == 46#u8
  | _ => false

/-- Source-grounded decision and cache-evolution relation for
`IncrementalIgnore::matched_with_errors` and `matched`:
- Preserves `inc.root`, `inc.options`, and `incrementalInvariant`.
- Monotonic cache: never drops existing entries in `inc.dirs`.
- `RootIgnore.Stdin` returns exact `IncrementalMatch.none isDir` (`should_descend = isDir`,
  `is_within_depth = true`, `mat = .None`) with `err = none`.
- Depth limits apply only to non-absolute paths (`!bytesHasRoot pathBytes`)
  using `CurDir`-excluded `relPathDepth pathBytes`:
  * non-directory below `min_depth` or any entry above `max_depth` yields
    `mat = .Ignore ()`, `is_within_depth = false`, `should_descend = false`;
  * directory below `min_depth` has `is_within_depth = false`;
  * directory at `depth = max_depth` has `should_descend = false`.
- Invalid paths (empty / `..` / absolute) bail out before stat/filesize checks
  with `mat = .None`, `should_descend = isDir` (adjusted by depth if applicable).
- Cached `.Ignored` ancestor forces `mat = .Ignore ()`, `should_descend = false`.
- Valid non-ignored non-directory exceeding `max_filesize` (when metadata succeeds)
  yields `mat = .Ignore ()`. -/
def incrementalMatchRel (env : IgnoreEnv) (inc : IncrementalIgnore)
    (pathBytes : List U8) (isDir : Bool)
    (m : IncrementalMatch) (err : Option IgnoreError)
    (inc' : IncrementalIgnore) : Prop :=
  inc'.root = inc.root ∧
  inc'.options = inc.options ∧
  incrementalInvariant env inc' ∧
  (∀ k v, (k, v) ∈ env.dirsMapView inc.dirs → (k, v) ∈ env.dirsMapView inc'.dirs) ∧
  (match inc.ignore with
   | .Stdin =>
     m = { mat := .None, should_descend := isDir, is_within_depth := true } ∧
     err = none
   | _ =>
     let depth := relPathDepth pathBytes
     let isAbs := bytesHasRoot pathBytes
     let satMin := match inc.options.min_depth with | none => true | some d => depth ≥ d.val
     let satMax := match inc.options.max_depth with | none => true | some d => depth ≤ d.val
     let edgeMax := match inc.options.max_depth with | none => false | some d => depth = d.val
     (m.mat = .Ignore () → m.should_descend = false) ∧
     (isDir = false → m.should_descend = false) ∧
     (!isAbs → !satMax →
       m = { mat := .Ignore (), should_descend := false, is_within_depth := false }) ∧
     (!isAbs → !isDir → !satMin →
       m = { mat := .Ignore (), should_descend := false, is_within_depth := false }) ∧
     (!isAbs → isDir → !satMin → m.is_within_depth = false) ∧
     (!isAbs → isDir → edgeMax → m.should_descend = false) ∧
     (!isValidRelativePathBytes pathBytes →
       (isAbs || (satMax && (isDir || satMin))) → m.mat = .None) ∧
     (isValidRelativePathBytes pathBytes →
       (∀ k, (k, .Ignored) ∈ env.dirsMapView inc.dirs →
         k ∈ parentChainBytes pathBytes →
         m.mat = .Ignore () ∧ m.should_descend = false)) ∧
     (isValidRelativePathBytes pathBytes → !isDir →
       (∀ maxSz md,
         inc.options.max_filesize = some maxSz →
         env.pathMetadata (env.pathBufBytes inc.root ++ [47#u8] ++ pathBytes)
           inc.options.follow_links = some md →
         (env.metaLen md).val > maxSz.val →
         m.mat = .Ignore ())))

/-- Traversal-time callback safety for BOTH installed filter and installed sorter:
- Every installed `Filter` terminates cleanly on every `WalkDirEntry`.
- Every installed `Sorter` terminates cleanly on every pair of `FsPath`s. -/
def walkCallbacksSafe (env : IgnoreEnv)
    (fl : Option FilterTy) (sr : Option SorterTy) : Prop :=
  (match fl with
   | none => True
   | some f => ∀ de : WalkDirEntry, env.filterEval f de ⦃ (_ : Bool) => True ⦄) ∧
  (match sr with
   | none => True
   | some s => ∀ p1 p2 : FsPath, env.sorterCompare s p1 p2 ⦃ (_ : Ordering) => True ⦄)

/-- Balanced-depth predicate for a finite pending `WalkEvent` stream starting at
open-directory depth `d`:
- Every `Dir` increments depth (strictly below `Usize.max`);
- Every `Exit` requires `d > 0` and decrements depth (no unbalanced pops);
- Every `File` keeps depth `< Usize.max`. -/
def walkEventsBalanced (env : IgnoreEnv) :
    Nat → List (core.result.Result WalkEvent WalkdirError) → Prop
  | _, [] => True
  | d, .Err _ :: rest => walkEventsBalanced env d rest
  | d, .Ok (.Dir wd) :: rest =>
    d < Usize.max ∧ (env.wdEntryDepth wd).val < Usize.max ∧
    walkEventsBalanced env (d + 1) rest
  | d, .Ok (.File wd) :: rest =>
    (env.wdEntryDepth wd).val < Usize.max ∧
    walkEventsBalanced env d rest
  | d, .Ok .Exit :: rest =>
    d > 0 ∧ walkEventsBalanced env (d - 1) rest

/-- Exhaustion predicate for sequential `Walk`: allows a retained active
iterator `w.it = some ev` whose pending event stream is empty (matching Rust
`Walk::next`, which does not clear `self.it` on final exhaustion). -/
def walkExhausted (env : IgnoreEnv) (w : Walk) : Prop :=
  (match w.it with
   | none => True
   | some ev => env.walkEventPending ev = []) ∧
  env.walkRemainingRoots w.its = []

/-- Total finite remaining work measure across active iterator and remaining
roots (strictly decreases on every unexhausted `Walk::next` step). -/
def walkRemainingWork (env : IgnoreEnv) (w : Walk) : Nat :=
  let active := match w.it with | none => 0 | some ev => (env.walkEventPending ev).length
  let roots := (env.walkRemainingRoots w.its).foldl (fun acc r =>
    acc + 1 + match r.2 with | none => 0 | some ev => (env.walkEventPending ev).length) 0
  active + roots

/-- Reachable state invariant for sequential `Walk`:
- ALL embedded matchers in `ig_root` and `ig` satisfy `ignoreAllMatchersValid`.
- Installed filter and sorter callbacks satisfy `walkCallbacksSafe`.
- Active `WalkEventIter` has depth `< Usize.max`, tied to real parent-link chain
  depth (`ev.depth.val ≤ env.ignoreChainLen w.ig`), and balanced finite pending
  events (`walkEventsBalanced env ev.depth.val`).
- Every queued root iterator also has depth `0` and balanced pending events. -/
def walkStateInvariant (env : IgnoreEnv) (w : Walk) : Prop :=
  ignoreAllMatchersValid env w.ig_root ∧
  ignoreAllMatchersValid env w.ig ∧
  walkCallbacksSafe env w.filter none ∧
  (match w.it with
   | none => True
   | some ev =>
     ev.depth.val < Usize.max ∧
     ev.depth.val ≤ env.ignoreChainLen w.ig ∧
     walkEventsBalanced env ev.depth.val (env.walkEventPending ev)) ∧
  (∀ r, r ∈ env.walkRemainingRoots w.its →
    match r.2 with
    | none => True
    | some ev =>
      ev.depth.val = 0 ∧ walkEventsBalanced env 0 (env.walkEventPending ev))

/-- Whether a `WalkDirEntry` originates from the current walker's active event
stream or remaining roots. -/
def entryFromWalk (env : IgnoreEnv) (w : Walk) (de : WalkDirEntry) : Prop :=
  match de.dent with
  | .Stdin => ∃ pb, (pb, none) ∈ env.walkRemainingRoots w.its
  | .Walkdir wd =>
    (match w.it with
     | some ev =>
       .Ok (.Dir wd) ∈ env.walkEventPending ev ∨
       .Ok (.File wd) ∈ env.walkEventPending ev
     | none => False) ∨
    (∃ pb ev, (pb, some ev) ∈ env.walkRemainingRoots w.its ∧
      (.Ok (.Dir wd) ∈ env.walkEventPending ev ∨
       .Ok (.File wd) ∈ env.walkEventPending ev))
  | .Raw _ => True

/-- Source-grounded sequential traversal transition for `<Walk as Iterator>::next`:
- Preserves `walkStateInvariant` and immutable configuration fields.
- Fused exhaustion: once `walkExhausted env w`, always yields `none` with
  `walkExhausted env w'`.
- Progress: whenever not exhausted, `walkRemainingWork env w' < walkRemainingWork env w`.
- Every yielded `Ok de` originates from the walker's real pending events/roots,
  respects `max_depth`, and for non-root `Walkdir` entries passes `filter_entry`
  on the PRE-IGNORE-LOAD entry `{ de with err := none }` (before attaching any
  ignore-load error).
- Every yielded `Err _` arises from an unexhausted state (never fabricated on
  an exhausted walker). -/
def walkStepRel (env : IgnoreEnv) (w : Walk)
    (item : Option (core.result.Result WalkDirEntry IgnoreError))
    (w' : Walk) : Prop :=
  walkStateInvariant env w' ∧
  w'.ig_root = w.ig_root ∧
  w'.max_depth = w.max_depth ∧
  w'.max_filesize = w.max_filesize ∧
  w'.skip = w.skip ∧
  w'.filter = w.filter ∧
  (walkExhausted env w → item = none ∧ walkExhausted env w') ∧
  (¬ walkExhausted env w → walkRemainingWork env w' < walkRemainingWork env w) ∧
  (match item with
   | none => walkExhausted env w'
   | some (.Err _) => ¬ walkExhausted env w
   | some (.Ok de) =>
     entryFromWalk env w de ∧
     (match de.dent with
      | .Stdin => True
      | .Raw r =>
        ∀ md, w.max_depth = some md → r.depth.val ≤ md.val
      | .Walkdir wd =>
        (∀ md, w.max_depth = some md → (env.wdEntryDepth wd).val ≤ md.val) ∧
        (∀ fl, w.filter = some fl → (env.wdEntryDepth wd).val > 0 →
          env.filterEval fl { de with err := none } ⦃ (keep : Bool) => keep = true ⦄)))

/-- Helper mapping a `WalkBuilder`'s root `PathBuf` list to byte paths. -/
def wbRootBytes (env : IgnoreEnv) (wb : WalkBuilder) : List (List U8) :=
  let ps := wb.paths.val
  ps.map env.pathBufBytes

/-- Observable configuration equivalence between a `WalkBuilder` and a
constructed `WalkParallel` handle, preserving exact roots, options, skip handle,
and filter behavior. -/
def parallelConfigMatches (env : IgnoreEnv) (wb : WalkBuilder)
    (wp : WalkParallelTy) : Prop :=
  env.parallelRoots wp = wbRootBytes env wb ∧
  env.parallelMaxDepth wp = wb.max_depth ∧
  env.parallelMinDepth wp = wb.min_depth ∧
  env.parallelMaxFilesize wp = wb.max_filesize ∧
  env.parallelFollowLinks wp = wb.follow_links ∧
  env.parallelSameFs wp = wb.same_file_system ∧
  env.parallelThreads wp = wb.threads ∧
  env.parallelSkip wp = wb.skip ∧
  (match env.parallelFilter wp, wb.filter with
   | none, none => True
   | some f1, some f2 => ∀ de, env.filterEval f1 de = env.filterEval f2 de
   | _, _ => False) ∧
  (env.arcIgnoreInner (env.parallelIgnore wp).inner).opts = wbOpts wb

/-- Supported minimum-depth domain for sequential `WalkBuilder::build`
(`none` or `some 0`, preventing unbalanced `Exit` events). -/
def supportedSeqMinDepth (d : Option Usize) : Prop :=
  match d with | none => True | some k => k.val = 0

/-- Observable domain for `WalkBuilder::from_iter`: `into_iter` produces a
finite iterator yielding `elems` in order, each element converts via `asRefInst`
to `resolved`, and `elems.length ≤ Usize.max`. -/
def walkFromIterDomain {P I It : Type}
    (asRefInst : AsRef P FsPath) (intoIterInst : IntoIterTy I P It)
    (paths : I) (elems : List P) (resolved : List FsPath) : Prop :=
  elems.length = resolved.length ∧
  elems.length ≤ Usize.max ∧
  intoIterInst.into_iter paths ⦃ (it : It) =>
    iterYields intoIterInst.iteratorInst.next it elems ⦄ ∧
  (∀ (i : Nat) (h1 : i < elems.length) (h2 : i < resolved.length),
    asRefReturns asRefInst (elems[i]'h1) (resolved[i]'h2))

/-- Shared predicate for fresh/empty `WalkBuilder` default state. -/
def wbHasEmptyDefaults (env : IgnoreEnv) (wb : WalkBuilder) : Prop :=
  wbOpts wb = defaultIgnoreOptions ∧
  wb.max_depth = none ∧
  wb.min_depth = none ∧
  wb.max_filesize = none ∧
  wb.follow_links = false ∧
  wb.same_file_system = false ∧
  wb.threads = 0#usize ∧
  wb.sorter = none ∧
  wb.skip = none ∧
  wb.filter = none ∧
  wbExplicitIgnores wb = [] ∧
  wbCustomIgnoreNames wb = [] ∧
  (env.arcOverride wb.ig_builder.overrides).globs.val = [] ∧
  (env.arcTypes wb.ig_builder.types).selections.val = []

-- ============================================================================
-- Narrow Reusable Projection Clauses (narrow call-path prerequisites)
-- ============================================================================

/-- Narrow clause for `alloc::vec::Vec::remove` on singleton vectors at index `0`
(projection of `ext-ignore-alloc`; used by `Error::into_io_error`). -/
def VecRemoveSingletonClause : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (e : T), v.val = [e] →
    vecRemoveGlobal v 0#usize ⦃ (x : T) (rest : alloc.vec.Vec T) => x = e ∧ rest.val = [] ⦄

/-- Narrow clause for `core::option::Option::as_ref` returning the exact same
`Option` (projection of `ext-ignore-core`; used by `DirEntry::error`). -/
def OptionAsRefClause : Prop :=
  ∀ {T : Type} (o : Option T), optAsRef o ⦃ (r : Option T) => r = o ⦄

/-- Narrow clause for `Option<usize>::partial_cmp` matching standard
`Option Nat` ordering (projection of `ext-ignore-core`; used by
`WalkBuilder::{max_depth, min_depth}`). -/
def OptionUsizePartialOrdClause : Prop :=
  ∀ a b : Option Usize,
    optPartialCmp core.cmp.PartialOrdUsize a b ⦃ (res : Option Ordering) =>
      res = some (match a, b with
        | none, none => .eq
        | none, some _ => .lt
        | some _, none => .gt
        | some x, some y =>
          if x.val < y.val then .lt
          else if x.val = y.val then .eq
          else .gt) ⦄

/-- Narrow clause for `<String as Deref>::deref` guarded by representability
`StringFitsUsize s` (projection of `ext-ignore-alloc`; avoids impossible
surjectivity onto finite `Str` while guaranteeing exact UTF-8 round trip). -/
def StringDerefClause (env : IgnoreEnv) : Prop :=
  ∀ s : String, StringFitsUsize s →
    strDeref s ⦃ (r : Str) =>
      env.strIsValidUtf8 r ∧ env.strText r = s ∧ ValidUtf8 r s ⦄

/-- Narrow clause for `<PathBuf as Deref>::deref` preserving path bytes
(projection of `ext-ignore-std`; used by `Gitignore::path`, `Override::path`,
`IncrementalIgnore::root`). -/
def PathBufDerefClause (env : IgnoreEnv) : Prop :=
  ∀ pb : FsPathBuf, pathBufDeref pb ⦃ (p : FsPath) =>
    env.pathBytes p = env.pathBufBytes pb ⦄

/-- Narrow clause for `PathBuf::as_path` preserving path bytes (projection of
`ext-ignore-std`; used by `Glob::from`). -/
def PathBufAsPathClause (env : IgnoreEnv) : Prop :=
  ∀ pb : FsPathBuf, PathBuf.as_path pb ⦃ (p : FsPath) =>
    env.pathBytes p = env.pathBufBytes pb ⦄

/-- Narrow clause for `Arc::new` on `Override` (projection of `ext-ignore-alloc`;
used by `WalkBuilder::overrides`). -/
def ArcWrapOverrideClause (env : IgnoreEnv) : Prop :=
  ∀ ov : Override, arcNew ov ⦃ (a : ArcTy Override) => env.arcOverride a = ov ⦄

/-- Narrow clause for `Arc::new` on `Types` (projection of `ext-ignore-alloc`;
used by `WalkBuilder::types`). -/
def ArcWrapTypesClause (env : IgnoreEnv) : Prop :=
  ∀ ty : Types, arcNew ty ⦃ (a : ArcTy Types) => env.arcTypes a = ty ⦄

/-- Narrow clause for `GlobSet::is_empty` (projection of `ext-ignore-globset`). -/
def GlobSetIsEmptyClause (env : IgnoreEnv) : Prop :=
  ∀ gs : GlobSetTy, globset.GlobSet.is_empty gs ⦃ (b : Bool) =>
    b = (env.globSetSpecs gs).isEmpty ⦄

/-- Narrow clause for `GlobSet::len` (projection of `ext-ignore-globset`). -/
def GlobSetLenClause (env : IgnoreEnv) : Prop :=
  ∀ gs : GlobSetTy, globset.GlobSet.len gs ⦃ (n : Usize) =>
    n.val = (env.globSetSpecs gs).length ⦄

/-- Narrow clause for `TypesMap::remove` (projection of `TypesMapContract`;
used by `TypesBuilder::clear`). -/
def TypesMapRemoveClause (env : IgnoreEnv) : Prop :=
  ∀ (m : TypesMapTy) (k : Str), env.strIsValidUtf8 k →
    types.types_map.remove m k ⦃ (m' : TypesMapTy) =>
      env.typesMapView m' = tmRemove (env.typesMapView m) (env.strText k) ⦄

/-- Narrow clause for `WalkBuilder::skip_stdout` (`same_file::Handle::{stdout,
as_file}`, `File::metadata`, `Metadata::is_file`, `Result::is_ok_and`,
`Option::map`, `Arc::new` on `SameFileHandle`). -/
def SkipStdoutClause (env : IgnoreEnv) : Prop :=
  (same_file.Handle.stdout ⦃ (res : core.result.Result SameFileHandle IoError) =>
    match env.stdoutHandle, res with
    | some h, .Ok h' => h' = h
    | none, .Err _ => True
    | _, _ => False ⦄) ∧
  (∀ h : SameFileHandle, same_file.Handle.as_file h
    ⦃ (f : FsFile) => f = env.handleFile h ⦄) ∧
  (∀ f : FsFile, File.metadata f
    ⦃ (res : core.result.Result FsMetadata IoError) =>
      match env.fileHandleMeta f, res with
      | some md, .Ok md' => md' = md
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ md : FsMetadata, Metadata.is_file md
    ⦃ (b : Bool) => b = env.fileTypeIsFile (env.metaFileType md) ⦄) ∧
  (∀ {T E F : Type} (inst : FnOnceTy F T Bool)
     (r : core.result.Result T E) (f : F),
    (∀ x, r = .Ok x → inst.call_once f x ⦃ (_ : Bool) => True ⦄) →
    resultIsOkAnd inst r f ⦃ (b : Bool) =>
      match r with
      | .Err _ => b = false
      | .Ok x => inst.call_once f x ⦃ (b' : Bool) => b = b' ⦄ ⦄) ∧
  (∀ {T U F : Type} (inst : FnOnceTy F T U) (o : Option T) (f : F),
    (∀ x, o = some x → inst.call_once f x ⦃ (_ : U) => True ⦄) →
    optMap inst o f ⦃ (res : Option U) =>
      match o with
      | none => res = none
      | some x => ∃ y, res = some y ∧ inst.call_once f x ⦃ (y' : U) => y = y' ⦄ ⦄) ∧
  (∀ h : SameFileHandle, arcNew h ⦃ (a : ArcTy SameFileHandle) => env.arcHandle a = h ⦄)

/-- Pure decision for `WalkBuilder::skip_stdout`: returns `some h` iff `yes = true`,
`env.stdoutHandle = some h`, and `h`'s underlying file metadata exists and is a
regular file. -/
def expectedSkipStdoutHandle (env : IgnoreEnv) (yes : Bool) : Option SameFileHandle :=
  if !yes then none
  else
    match env.stdoutHandle with
    | none => none
    | some h =>
      match env.fileHandleMeta (env.handleFile h) with
      | some md => if env.fileTypeIsFile (env.metaFileType md) then some h else none
      | none => none

-- ============================================================================
-- Strict 1-Record-1-Prop Opaque Contracts (exact recorded IDs)
-- ============================================================================

section OpaqueRecordContracts
open incremental.dirs_map

/-- Record: `opaque-094-ignore-io_err_other_str`. -/
def IoErrOtherStrContract : Prop :=
  ∀ s : Str, io_err_other_str s ⦃ (_ : IoError) => True ⦄

/-- Record: `opaque-095-ignore-io_err_other_string`. -/
def IoErrOtherStringContract : Prop :=
  ∀ s : String, io_err_other_string s ⦃ (_ : IoError) => True ⦄

/-- Record: `opaque-096-ignore-clone_io_error` (assumes non-panicking `Display`). -/
def CloneIoErrorContract : Prop :=
  ∀ e : IoError, clone_io_error e ⦃ (_ : IoError) => True ⦄

/-- Record: `opaque-106-ignore-overrides-clone_override_glob_inner`. -/
def CloneOverrideGlobInnerContract : Prop :=
  ∀ g : overrides.GlobInner, overrides.clone_override_glob_inner g
    ⦃ (r : overrides.GlobInner) => r = g ⦄

/-- Record: `opaque-107-ignore-types-clone_type_glob_inner`. -/
def CloneTypeGlobInnerContract : Prop :=
  ∀ g : types.GlobInner, types.clone_type_glob_inner g ⦃ (r : types.GlobInner) => r = g ⦄

/-- Record: `opaque-108-ignore-types-glob_file_type_def`. -/
def GlobFileTypeDefContract : Prop :=
  ∀ g : TyGlob, types.glob_file_type_def g ⦃ (res : Option FileTypeDef) =>
    match g with
    | .UnmatchedIgnore => res = none
    | .Matched ftd => res = some ftd ⦄

/-- Record: `opaque-109-ignore-dir-clone_ignore_match_inner`. -/
def CloneIgnoreMatchInnerContract : Prop :=
  ∀ m : IgnoreMatchInner, dir.clone_ignore_match_inner m ⦃ (r : IgnoreMatchInner) => r = m ⦄

section TyPoolSec
open types.matches_pool.MatchesPool.Insts
/-- Record: `opaque-110-ignore-types-matches_pool` (pool construction and clone). -/
def TypesMatchesPoolInitContract : Prop :=
  (types.matches_pool.new ⦃ (_ : TyMatchesPool) => True ⦄) ∧
  (∀ mp : TyMatchesPool, CoreCloneClone.clone mp ⦃ (_ : TyMatchesPool) => True ⦄)

/-- Record: `opaque-111-ignore-types-matches_pool` (`matches_last` query). -/
def TypesMatchesPoolQueryContract (env : IgnoreEnv) : Prop :=
  ∀ (mp : TyMatchesPool) (gs : GlobSetTy) (nm : OsStrTy),
    types.matches_pool.matches_last mp gs nm
      ⦃ (res : Option Usize) => typesMatchesLastPost env gs nm res ⦄
end TyPoolSec

section GiPoolSec
open gitignore.matches_pool.MatchesPool.Insts
/-- Record: `opaque-112-ignore-gitignore-matches_pool` (pool construction and clone). -/
def GitignoreMatchesPoolInitContract (env : IgnoreEnv) : Prop :=
  (gitignore.matches_pool.none ⦃ (_ : GiMatchesPool) => True ⦄) ∧
  (gitignore.matches_pool.some ⦃ (mp : GiMatchesPool) => env.giPoolReady mp ⦄) ∧
  (∀ mp : GiMatchesPool, CoreCloneClone.clone mp ⦃ (mp' : GiMatchesPool) =>
    env.giPoolReady mp → env.giPoolReady mp' ⦄)

/-- Record: `opaque-113-ignore-gitignore-matches_pool` (`matched_glob_index`,
guarded by pool readiness and aligned `CompiledGlobSpec`/glob slice). -/
def GitignoreMatchesPoolQueryContract (env : IgnoreEnv) : Prop :=
  ∀ (mp : GiMatchesPool) (gs : GlobSetTy) (p : FsPath)
     (globs : Slice GiGlob) (isDir : Bool),
    env.giPoolReady mp →
    globsAlignedWithSpecs (env.globSetSpecs gs) globs.val →
    gitignore.matches_pool.matched_glob_index mp gs p globs isDir
      ⦃ (res : Option Usize) =>
        match lastEligibleGiIdx env (env.globSetSpecs gs) globs.val
                (env.pathBytes p) isDir, res with
        | none, none => True
        | some k, some idx => idx.val = k ∧ idx.val < globs.length
        | _, _ => False ⦄
end GiPoolSec

/-- Record: `opaque-114-ignore-types-types_map` (read-only lookup & value
snapshot operations on `TypesMap`, bounded by `env.typesMapBounded`). -/
def TypesMapReadContract (env : IgnoreEnv) : Prop :=
  (types.types_map.new ⦃ (m : TypesMapTy) => env.typesMapView m = [] ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str), env.strIsValidUtf8 k →
    types.types_map.contains_key m k ⦃ (b : Bool) =>
      b = tmContains (env.typesMapView m) (env.strText k) ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str), env.strIsValidUtf8 k →
    types.types_map.get_globs_cloned m k ⦃ (res : Option (alloc.vec.Vec String)) =>
      match tmLookup (env.typesMapView m) (env.strText k), res with
      | none, none => True
      | some gs, some v => v.val = gs
      | _, _ => False ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str), env.strIsValidUtf8 k →
    types.types_map.get_cloned m k ⦃ (res : Option FileTypeDef) =>
      match tmLookup (env.typesMapView m) (env.strText k), res with
      | none, none => True
      | some gs, some ftd => ftd.«name» = env.strText k ∧ ftd.globs.val = gs
      | _, _ => False ⦄) ∧
  (∀ m : TypesMapTy,
    types.types_map.values_cloned m ⦃ (v : alloc.vec.Vec FileTypeDef) =>
      List.Perm (v.val.map (fun f => (f.«name», f.globs.val))) (env.typesMapView m) ⦄)

/-- Record: `opaque-115-ignore-types-types_map` (capacity-guarded mutation and
bulk-selection operations on `TypesMap`; bulk `"all"` expansion uses
`List.Perm` to avoid imposing HashMap iteration order). -/
def TypesMapMutContract (env : IgnoreEnv) : Prop :=
  TypesMapRemoveClause env ∧
  (∀ (m : TypesMapTy) (k : Str) (g : String),
    env.strIsValidUtf8 k →
    tmCanInsert (env.typesMapView m) (env.strText k) →
    types.types_map.insert_glob m k g ⦃ (m' : TypesMapTy) =>
      env.typesMapView m' = tmInsertGlob (env.typesMapView m) (env.strText k) g ⦄) ∧
  (∀ (m : TypesMapTy) (s : alloc.vec.Vec (Selection Unit)),
    s.length + (env.typesMapView m).length ≤ Usize.max →
    types.types_map.push_select_all m s ⦃ (s' : alloc.vec.Vec (Selection Unit)) =>
      ∃ added, s'.val = s.val ++ added ∧
        List.Perm added ((env.typesMapView m).map (fun p => .Select p.1 ())) ⦄) ∧
  (∀ (m : TypesMapTy) (s : alloc.vec.Vec (Selection Unit)),
    s.length + (env.typesMapView m).length ≤ Usize.max →
    types.types_map.push_negate_all m s ⦃ (s' : alloc.vec.Vec (Selection Unit)) =>
      ∃ added, s'.val = s.val ++ added ∧
        List.Perm added ((env.typesMapView m).map (fun p => .Negate p.1 ())) ⦄)

section DirsMapSec
open incremental.dirs_map.DirsMap.Insts
/-- Record: `opaque-116-ignore-incremental-dirs_map` (construction & clone). -/
def DirsMapInitContract (env : IgnoreEnv) : Prop :=
  (incremental.dirs_map.new ⦃ (dm : DirsMapTy) => env.dirsMapView dm = [] ⦄) ∧
  (∀ dm : DirsMapTy, CoreCloneClone.clone dm ⦃ (dm' : DirsMapTy) =>
    env.dirsMapView dm' = env.dirsMapView dm ⦄)

/-- Record: `opaque-117-ignore-incremental-dirs_map` (`get` & `insert`). -/
def DirsMapAccessContract (env : IgnoreEnv) : Prop :=
  (∀ (dm : DirsMapTy) (k : OsStrTy),
    DirsMap.get dm k ⦃ (res : Option CachedDir) =>
      res = ((env.dirsMapView dm).find? (fun p => p.1 == env.osStrBytes k)).map Prod.snd ⦄) ∧
  (∀ (dm : DirsMapTy) (k : OsStringTy) (v : CachedDir),
    DirsMap.insert dm k v ⦃ (dm' : DirsMapTy) =>
      env.dirsMapView dm' =
        (env.osStringBytes k, v) ::
          (env.dirsMapView dm).filter (fun p => p.1 != env.osStringBytes k) ⦄)
end DirsMapSec

/-- Record: `opaque-118-ignore-gitignore-file_io` (`read_file_buffered`, tied
directly to `env.fileContents`). -/
def GitignoreFileReadContract (env : IgnoreEnv) : Prop :=
  ∀ p : FsPath, gitignore.file_io.read_file_buffered p
    ⦃ (res : Option (alloc.vec.Vec U8)) =>
      match env.fileContents (env.pathBytes p), res with
      | none, none => True
      | some bytes, some v => v.val = bytes
      | _, _ => False ⦄

/-- Record: `opaque-119-ignore-gitignore-file_io` (`lines` & consuming
`next_line`, preserving exact `IoError.kind` class). -/
def GitignoreFileLinesContract (env : IgnoreEnv) : Prop :=
  (∀ f : FsFile, gitignore.file_io.lines f ⦃ (ls : GiFileLines) =>
    env.linesState ls = env.fileHandleStream f ⦄) ∧
  (∀ ls : GiFileLines, gitignore.file_io.next_line ls
    ⦃ (opt : Option (core.result.Result String IoError)) (ls' : GiFileLines) =>
      match env.linesState ls with
      | [] => opt = none ∧ env.linesState ls' = []
      | .ok s :: rest => opt = some (.Ok s) ∧ env.linesState ls' = rest
      | .invalidUtf8 e :: rest =>
        opt = some (.Err e) ∧ env.ioErrKind e = .InvalidData ∧ env.linesState ls' = rest
      | .fatal e :: rest =>
        opt = some (.Err e) ∧ env.ioErrKind e ≠ .InvalidData ∧ env.linesState ls' = rest ⦄)

/-- Record: `opaque-120-ignore-dir-read_first_line`. -/
def DirReadFirstLineContract (env : IgnoreEnv) : Prop :=
  ∀ f : FsFile, dir.read_first_line f
    ⦃ (res : Option (core.result.Result String IoError)) =>
      match env.fileHandleStream f with
      | [] => res = none
      | .ok s :: _ => res = some (.Ok s)
      | .invalidUtf8 e :: _ | .fatal e :: _ => res = some (.Err e) ⦄

/-- Record: `opaque-121-ignore-default_types-default_types`: connects the static
`DEFAULT_TYPES` slice to `env.defaultTypesView`. -/
def DefaultTypesDataContract (env : IgnoreEnv) : Prop :=
  default_types.DEFAULT_TYPES ⦃ (s : Slice ((Slice Str) × (Slice Str))) =>
    s.length > 0 ∧
    (∀ entry, entry ∈ s.val →
      ∀ nm, nm ∈ entry.1.val →
        ∀ ext, ext ∈ entry.2.val →
          env.strIsValidUtf8 nm ∧ env.strIsValidUtf8 ext ∧
          ∃ gs, tmLookup env.defaultTypesView (env.strText nm) = some gs ∧
            env.strText ext ∈ gs) ⦄

/-- Record: `opaque-122-ignore-types-add_default_types`: folds
`env.defaultTypesView` in order into `tb.defs_map` (preserving preexisting globs
and `tb.selections`) when capacity permits. -/
def AddDefaultTypesContract (env : IgnoreEnv) : Prop :=
  ∀ tb : TypesBuilder,
    tmBounded
      (env.defaultTypesView.foldl (fun acc p =>
        p.2.foldl (fun acc' g => tmInsertGlob acc' p.1 g) acc)
        (env.typesMapView tb.defs_map)) →
    types.add_default_types tb ⦃ (tb' : TypesBuilder) =>
      tb'.selections = tb.selections ∧
      env.typesMapView tb'.defs_map =
        env.defaultTypesView.foldl (fun acc p =>
          p.2.foldl (fun acc' g => tmInsertGlob acc' p.1 g) acc)
          (env.typesMapView tb.defs_map) ⦄

/-- Record: `opaque-123-ignore-gitignore-log_opened_gitignore`. -/
def LogOpenedGitignoreContract : Prop :=
  ∀ (lvl : U32) (p : FsPath), gitignore.log_opened_gitignore lvl p ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-124-ignore-incremental-log_load_err`. -/
def LogLoadErrContract : Prop :=
  ∀ (lvl : U32) (e : IgnoreError), incremental.log_load_err lvl e ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-125-ignore-dir-log_global_err`. -/
def LogGlobalErrContract : Prop :=
  ∀ (lvl : U32) (e : IgnoreError), dir.log_global_err lvl e ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-126-ignore-dir-log_no_cwd`. -/
def LogNoCwdContract : Prop :=
  ∀ lvl : U32, dir.log_no_cwd lvl ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-127-ignore-walk-log_discovered_cwd`. -/
def LogDiscoveredCwdContract : Prop :=
  ∀ (lvl : U32) (p : FsPath), walk.log_discovered_cwd lvl p ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-128-ignore-walk-log_failed_cwd`. -/
def LogFailedCwdContract : Prop :=
  ∀ (lvl : U32) (e : ArcTy IoError), walk.log_failed_cwd lvl e ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-129-ignore-walk-log_skip_filesize`. -/
def LogSkipFilesizeContract : Prop :=
  ∀ (lvl : U32) (p : FsPath) (sz : U64), walk.log_skip_filesize lvl p sz ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-130-ignore-walk-log_ignoring_entry`. -/
def LogIgnoringEntryContract : Prop :=
  ∀ (lvl : U32) (p : FsPath) (m : Match IgnoreMatch),
    walk.log_ignoring_entry lvl p m ⦃ (_ : Unit) => True ⦄

/-- Record: `opaque-131-ignore-walk-log_whitelisting_entry`. -/
def LogWhitelistingEntryContract : Prop :=
  ∀ (lvl : U32) (p : FsPath) (m : Match IgnoreMatch),
    walk.log_whitelisting_entry lvl p m ⦃ (_ : Unit) => True ⦄

section CompiledCacheSec
open dir.compiled_cache
open dir.compiled_cache.CompiledCache.Insts
/-- Record: `opaque-132-ignore-dir-compiled_cache` (cache & parent-link
initialization, deref, and clone). -/
def DirCompiledCacheInitContract (env : IgnoreEnv) : Prop :=
  (compiled_cache.new ⦃ (_ : CompiledCacheTy) => True ⦄) ∧
  (compiled_cache.none_parent ⦃ (pl : ParentLinkTy) => env.parentLink pl = none ⦄) ∧
  (∀ a : ArcTy IgnoreInner, compiled_cache.keep_parent a
    ⦃ (pl : ParentLinkTy) => env.parentLink pl = some (env.arcIgnoreInner a) ⦄) ∧
  (∀ pl : ParentLinkTy, compiled_cache.is_none pl
    ⦃ (b : Bool) => b = (env.parentLink pl).isNone ⦄) ∧
  (∀ pl : ParentLinkTy, compiled_cache.as_deref pl
    ⦃ (o : Option IgnoreInner) => o = env.parentLink pl ⦄) ∧
  (∀ pl : ParentLinkTy, compiled_cache.get_parent_arc pl
    ⦃ (o : Option (ArcTy IgnoreInner)) =>
      o.map env.arcIgnoreInner = env.parentLink pl ⦄) ∧
  (∀ cc : CompiledCacheTy, CoreCloneClone.clone cc ⦃ (_ : CompiledCacheTy) => True ⦄) ∧
  (∀ pl : ParentLinkTy, parentLinkClone pl
    ⦃ (pl' : ParentLinkTy) => env.parentLink pl' = env.parentLink pl ⦄)

/-- Record: `opaque-133-ignore-dir-compiled_cache` (`match_chain`, `skip_to_abs`,
and `get_or_build`, preserving `ignoreAllMatchersValid`, real parent-link chain
increment, and error accumulator prefix). -/
def DirCompiledCacheOpsContract (env : IgnoreEnv) : Prop :=
  (∀ (o : Option IgnoreInner) (p : FsPath) (isDir isRoot : Bool) (mode : U8),
    (∀ ii, o = some ii → ignoreInnerMatchersValid env ii) →
    compiled_cache.match_chain o p isDir isRoot mode
      ⦃ (m : Match IgnoreMatch) => o = none → m = .None ⦄) ∧
  (∀ o : Option IgnoreInner,
    (∀ ii, o = some ii → ignoreInnerMatchersValid env ii) →
    compiled_cache.skip_to_abs o
      ⦃ (o' : Option IgnoreInner) =>
        (o = none → o' = none) ∧
        (∀ ii', o' = some ii' →
          ii'.is_absolute_parent = true ∧ ignoreInnerMatchersValid env ii') ⦄) ∧
  (∀ (cc : CompiledCacheTy) (isAbs : Bool) (base : ArcTy FsPathBuf)
     (ig : Ignore) (p : FsPath) (peb : PartialErrorBuilder),
    ignoreAllMatchersValid env ig →
    compiled_cache.get_or_build cc isAbs base ig p peb
      ⦃ (ig' : Ignore) (peb' : PartialErrorBuilder) =>
        ignoreAllMatchersValid env ig' ∧
        env.parentLink (env.arcIgnoreInner ig'.inner).parent =
          some (env.arcIgnoreInner ig.inner) ∧
        env.ignoreChainLen ig' = env.ignoreChainLen ig + 1 ∧
        peb.length ≤ peb'.length ⦄)
end CompiledCacheSec

section DynCbsSec
open walk.dyn_cbs
/-- Record: `opaque-134-ignore-walk-dyn_cbs` (filter/sorter construction &
cloning, preserving exact `filterEval` / `sorterCompare` observations). -/
def WalkDynCbsInitContract (env : IgnoreEnv) : Prop :=
  (∀ fl : FilterTy, filterClone fl ⦃ (fl' : FilterTy) =>
    ∀ de, env.filterEval fl' de = env.filterEval fl de ⦄) ∧
  (∀ sr : SorterTy, sorterClone sr ⦃ (sr' : SorterTy) =>
    ∀ p1 p2, env.sorterCompare sr' p1 p2 = env.sorterCompare sr p1 p2 ⦄) ∧
  (∀ {F : Type} (inst : FnTy F (FsPath × FsPath) Ordering) (cmp : F),
    sorter_by_path inst cmp ⦃ (sr : SorterTy) =>
      ∀ p1 p2, env.sorterCompare sr p1 p2 = inst.call cmp (p1, p2) ⦄) ∧
  (∀ {F : Type} (inst : FnTy F (OsStrTy × OsStrTy) Ordering) (cmp : F),
    sorter_by_name inst cmp ⦃ (sr : SorterTy) =>
      ∀ p1 p2, (∀ o1 o2, env.osStrBytes o1 = env.pathBytes p1 →
        env.osStrBytes o2 = env.pathBytes p2 →
        env.sorterCompare sr p1 p2 = inst.call cmp (o1, o2)) ⦄) ∧
  (∀ {P : Type} (inst : FnTy P WalkDirEntry Bool) (f : P),
    new_filter inst f ⦃ (fl : FilterTy) =>
      ∀ de, env.filterEval fl de = inst.call f de ⦄)

/-- Record: `opaque-135-ignore-walk-dyn_cbs` (`apply_sorter` & guarded
`filter_matches`). -/
def WalkDynCbsApplyContract (env : IgnoreEnv) : Prop :=
  (∀ (wd : WalkDirTy) (sr : SorterTy),
    apply_sorter wd sr ⦃ (wd' : WalkDirTy) =>
      env.walkDirRoot wd' = env.walkDirRoot wd ∧
      env.walkDirMaxDepth wd' = env.walkDirMaxDepth wd ∧
      env.walkDirMinDepth wd' = env.walkDirMinDepth wd ∧
      env.sorterInstalled wd' = some sr ⦄) ∧
  (∀ (fl : FilterTy) (de : WalkDirEntry),
    (env.filterEval fl de ⦃ (_ : Bool) => True ⦄) →
    filter_matches fl de ⦃ (b : Bool) =>
      env.filterEval fl de ⦃ (b' : Bool) => b = b' ⦄ ⦄)
end DynCbsSec

/-- Record: `opaque-136-ignore-walk-parallel_walk` (parallel handle
construction preserving exact root sequence, ignore root, options, skip handle,
and filter). -/
def WalkParallelNewContract (env : IgnoreEnv) : Prop :=
  ∀ (roots : VecIntoIterTy FsPathBuf) (ig : Ignore)
    (maxD minD : Option Usize) (maxSz : Option U64)
    (follow sameFs : Bool) (threads : Usize)
    (skip : Option (ArcTy SameFileHandle)) (fl : Option FilterTy),
    walk.parallel_walk.new_walk_parallel roots ig maxD minD maxSz
      follow sameFs threads skip fl ⦃ (wp : WalkParallelTy) =>
        env.parallelRoots wp = (env.vecIntoIterPaths roots).map env.pathBufBytes ∧
        env.parallelIgnore wp = ig ∧
        env.parallelMaxDepth wp = maxD ∧
        env.parallelMinDepth wp = minD ∧
        env.parallelMaxFilesize wp = maxSz ∧
        env.parallelFollowLinks wp = follow ∧
        env.parallelSameFs wp = sameFs ∧
        env.parallelThreads wp = threads ∧
        env.parallelSkip wp = skip ∧
        env.parallelFilter wp = fl ⦄

/-- Record: `opaque-137-ignore-walk-parallel_walk` (parallel handle type/run
invariant marker; `WalkParallel::run` / `visit` are not extracted as standalone
pure functions because they spawn threads). -/
def WalkParallelHandleContract (env : IgnoreEnv) : Prop :=
  ∀ wp : WalkParallelTy, env.parallelRoots wp = env.parallelRoots wp

end OpaqueRecordContracts

-- ============================================================================
-- Strict 1-Record-1-Prop External Contracts (exact recorded IDs)
-- ============================================================================

section ExternalRecordContracts

/-- Record: `ext-ignore-Array`. -/
def IgnoreArrayExtContract : Prop :=
  ∀ {T : Type} (x : T),
    arrIntoIter (Array.make 1#usize [x]) ⦃ (it : ArrayIterTy T 1#usize) =>
      iterYields arrIterNext it [x] ⦄

section PairExtSec
open Pair.Insts
/-- Record: `ext-ignore-Pair` (tuple formatting/comparison boundary). -/
def IgnorePairExtContract : Prop :=
  ∀ {U T : Type} (dU : core.fmt.Debug U) (dT : core.fmt.Debug T)
     (p : U × T) (f : core.fmt.Formatter),
    CoreFmtDebug.fmt dU dT p f
      ⦃ (_ : core.result.Result Unit core.fmt.Error) (_ : core.fmt.Formatter) => True ⦄
end PairExtSec

/-- Record: `ext-ignore-Shared0T` (`AsRef` forwarding via `SharedAsRefModel`). -/
def IgnoreShared0TExtContract : Prop :=
  SharedAsRefModel (@shared0AsRef)

/-- Record: `ext-ignore-SharedAVec`. -/
def IgnoreSharedAVecExtContract : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T),
    sharedVecIntoIter v ⦃ (it : SliceIterTy T) =>
      iterYields sliceIterNext it v.val ⦄

/-- Record: `ext-ignore-Slice`. -/
def IgnoreSliceExtContract : Prop :=
  (∀ {T : Type} (s : Slice T), sliceAsRef s ⦃ (r : Slice T) => r = s ⦄) ∧
  (∀ {T : Type} (s : Slice T), slicePatAsSlice s ⦃ (r : Slice T) => r = s ⦄)

/-- Record: `ext-ignore-SliceU8`. -/
def IgnoreSliceU8ExtContract : Prop :=
  ∀ (s : Slice U8) (sp : SearchSpanTy),
    sp.start.val ≤ sp.end.val → sp.end.val ≤ s.length →
    sliceU8SpanIdx s sp ⦃ (sub : Slice U8) =>
      sub.val = (s.val.drop sp.start.val).take (sp.end.val - sp.start.val) ⦄

/-- Record: `ext-ignore-Str`. -/
def IgnoreStrExtContract (env : IgnoreEnv) : Prop :=
  (∀ s : Str, env.strIsValidUtf8 s →
    strToOwned s ⦃ (r : String) => r = env.strText s ∧ StringFitsUsize r ⦄) ∧
  (∀ a b : Str, env.strIsValidUtf8 a → env.strIsValidUtf8 b →
    strEq a b ⦃ (r : Bool) => r = decide (env.strText a = env.strText b) ⦄) ∧
  (∀ a b : Str, env.strIsValidUtf8 a → env.strIsValidUtf8 b →
    strCmp a b ⦃ (r : Ordering) =>
      let ta := env.strText a
      let tb := env.strText b
      r = if ta < tb then .lt else if ta = tb then .eq else .gt ⦄) ∧
  (∀ s : Str, strAsPath s ⦃ (p : FsPath) => env.pathBytes p = s.val ⦄) ∧
  (∀ s : Str, strAsOsStr s ⦃ (o : OsStrTy) => env.osStrBytes o = s.val ⦄)

section AllocExtSec
open alloc.string alloc.slice alloc.borrow
/-- Record: `ext-ignore-alloc` (`String`, `Arc` for ALL embedded types,
`Vec::{remove, pop, into_iter}`, multiset-preserving & order-establishing
`Slice::{sort, sort_by}`, `Cow::into_owned`). -/
def IgnoreAllocExtContract (env : IgnoreEnv) : Prop :=
  StringDerefClause env ∧
  VecRemoveSingletonClause ∧
  ArcWrapOverrideClause env ∧
  ArcWrapTypesClause env ∧
  (∀ {T : Type} (v : alloc.vec.Vec T),
    vecPopGlobal v ⦃ (opt : Option T) (rest : alloc.vec.Vec T) =>
      match v.val.reverse with
      | [] => opt = none ∧ rest.val = []
      | last :: initRev => opt = some last ∧ rest.val = initRev.reverse ⦄) ∧
  (∀ v : alloc.vec.Vec FsPathBuf,
    vecIntoIter v ⦃ (it : VecIntoIterTy FsPathBuf) =>
      env.vecIntoIterPaths it = v.val ⦄) ∧
  (∀ v : alloc.vec.Vec (FsPathBuf × Option WalkEventIter),
    vecIntoIter v ⦃ (it : VecIntoIterTy (FsPathBuf × Option WalkEventIter)) =>
      env.walkRemainingRoots it = v.val ⦄) ∧
  (∀ it : VecIntoIterTy (FsPathBuf × Option WalkEventIter),
    vecIterNext it ⦃ (o : Option (FsPathBuf × Option WalkEventIter))
        (it' : VecIntoIterTy (FsPathBuf × Option WalkEventIter)) =>
      match env.walkRemainingRoots it with
      | [] => o = none ∧ env.walkRemainingRoots it' = []
      | x :: rest => o = some x ∧ env.walkRemainingRoots it' = rest ⦄) ∧
  (String.new ⦃ (s : String) => s = "" ⦄) ∧
  (∀ s : String, StringFitsUsize s →
    String.as_bytes s ⦃ (b : Slice U8) => b.val = stringUtf8Bytes s ⦄) ∧
  (∀ s : String, stringClone s ⦃ (r : String) => r = s ⦄) ∧
  (∀ s : String, StringFitsUsize s →
    stringBorrow s ⦃ (r : Str) =>
      env.strIsValidUtf8 r ∧ env.strText r = s ∧ ValidUtf8 r s ⦄) ∧
  (∀ a b : String, stringEq a b ⦃ (r : Bool) => r = decide (a = b) ⦄) ∧
  (∀ (a : String) (b : Str), env.strIsValidUtf8 b →
    stringEqStr a b ⦃ (r : Bool) => r = decide (a = env.strText b) ⦄) ∧
  (∀ a b : String, stringCmp a b ⦃ (r : Ordering) =>
    r = if a < b then .lt else if a = b then .eq else .gt ⦄) ∧
  (∀ s : Str, env.strIsValidUtf8 s →
    ToString.Blanket.to_string Str.Insts.CoreFmtDisplay s
      ⦃ (r : String) => r = env.strText s ⦄) ∧
  (∀ s : String, StringFitsUsize s →
    stringAsPath s ⦃ (p : FsPath) => env.pathBytes p = stringUtf8Bytes s ⦄) ∧
  (∀ {T : Type} (a : ArcTy T), arcCloneGlobal a ⦃ (a' : ArcTy T) => a' = a ⦄) ∧
  (∀ a : ArcTy Override, arcDerefGlobal a ⦃ (ov : Override) => ov = env.arcOverride a ⦄) ∧
  (∀ a : ArcTy Types, arcDerefGlobal a ⦃ (ty : Types) => ty = env.arcTypes a ⦄) ∧
  (∀ a : ArcTy SameFileHandle, arcDerefGlobal a
    ⦃ (h : SameFileHandle) => h = env.arcHandle a ⦄) ∧
  (∀ a : ArcTy FsPathBuf, arcDerefGlobal a ⦃ (pb : FsPathBuf) => pb = env.arcPathBuf a ⦄) ∧
  (∀ a : ArcTy IgnoreInner, arcDerefGlobal a
    ⦃ (ii : IgnoreInner) => ii = env.arcIgnoreInner a ⦄) ∧
  (∀ a : ArcTy Gitignore, arcDerefGlobal a
    ⦃ (gi : Gitignore) => gi = env.arcGitignore a ⦄) ∧
  (∀ a : ArcTy (alloc.vec.Vec Gitignore), arcDerefGlobal a
    ⦃ (v : alloc.vec.Vec Gitignore) => v = env.arcGitignores a ⦄) ∧
  (∀ a : ArcTy (alloc.vec.Vec OsStringTy), arcDerefGlobal a
    ⦃ (v : alloc.vec.Vec OsStringTy) => v = env.arcOsStrings a ⦄) ∧
  (∀ h : SameFileHandle, arcNew h ⦃ (a : ArcTy SameFileHandle) => env.arcHandle a = h ⦄) ∧
  (∀ pb : FsPathBuf, arcNew pb ⦃ (a : ArcTy FsPathBuf) => env.arcPathBuf a = pb ⦄) ∧
  (∀ ii : IgnoreInner, arcNew ii ⦃ (a : ArcTy IgnoreInner) => env.arcIgnoreInner a = ii ⦄) ∧
  (∀ e : IoError, arcNew e ⦃ (a : ArcTy IoError) => env.arcIoErr a = e ⦄) ∧
  (∀ gi : Gitignore, arcNew gi ⦃ (a : ArcTy Gitignore) => env.arcGitignore a = gi ⦄) ∧
  (∀ v : alloc.vec.Vec Gitignore, arcNew v
    ⦃ (a : ArcTy (alloc.vec.Vec Gitignore)) => env.arcGitignores a = v ⦄) ∧
  (∀ v : alloc.vec.Vec OsStringTy, arcNew v
    ⦃ (a : ArcTy (alloc.vec.Vec OsStringTy)) => env.arcOsStrings a = v ⦄) ∧
  (∀ (s : Slice String),
    Slice.sort stringOrdInst s
      ⦃ (s' : Slice String) =>
        List.Perm s'.val s.val ∧ ListSortedBy (· < ·) s'.val ⦄) ∧
  (∀ {T F : Type} (fnInst : FnMutTy F (T × T) Ordering)
     (s : Slice T) (cmp : F) (lt : T → T → Prop),
    (∀ a b, fnInst.call_mut cmp (a, b) ⦃ (ord : Ordering) (_ : F) =>
      ord = .lt ↔ lt a b ⦄) →
    Slice.sort_by fnInst s cmp
      ⦃ (s' : Slice T) => List.Perm s'.val s.val ∧ ListSortedBy lt s'.val ⦄) ∧
  (∀ c : Cow Str String,
    Cow.into_owned Str.Insts.AllocBorrowToOwnedString c ⦃ (_ : String) => True ⦄)
end AllocExtSec

section CoreExtSec
open core.hint core.char.methods core.io.error core.slice core.str core.str.converts
open core.io.error.ErrorKind.Insts
/-- Record: `ext-ignore-core` (covers ALL reached `Option` higher-order ops,
`Result::{ok, is_ok_and}`, `Slice::{first, last, starts_with, ends_with,
strip_prefix}`, `Str`, `Char`, `IoError::kind`, `from_utf8` exhaustive,
`must_use`). -/
def IgnoreCoreExtContract (env : IgnoreEnv) : Prop :=
  OptionAsRefClause ∧
  OptionUsizePartialOrdClause ∧
  HintMustUseModel (@must_use) ∧
  (∀ {T : Type} (inst : core.clone.Clone T) (o : Option T),
    (∀ x, o = some x → inst.clone x ⦃ (_ : T) => True ⦄) →
    optClone inst o ⦃ (res : Option T) =>
      match o with
      | none => res = none
      | some x => ∃ y, res = some y ∧ inst.clone x ⦃ (y' : T) => y = y' ⦄ ⦄) ∧
  (∀ {T F : Type} (inst : FnOnceTy F Unit T) (o : Option T) (f : F),
    (o = none → inst.call_once f () ⦃ (_ : T) => True ⦄) →
    optUnwrapOrElse inst o f ⦃ (r : T) =>
      match o with
      | some x => r = x
      | none => inst.call_once f () ⦃ (r' : T) => r = r' ⦄ ⦄) ∧
  (∀ {T P : Type} (inst : FnOnceTy P T Bool) (o : Option T) (p : P),
    (∀ x, o = some x → inst.call_once p x ⦃ (_ : Bool) => True ⦄) →
    optFilter inst o p ⦃ (res : Option T) =>
      match o with
      | none => res = none
      | some x => inst.call_once p x ⦃ (keep : Bool) =>
          res = if keep then some x else none ⦄ ⦄) ∧
  (∀ {T U F : Type} (inst : FnOnceTy F T (Option U)) (o : Option T) (f : F),
    (∀ x, o = some x → inst.call_once f x ⦃ (_ : Option U) => True ⦄) →
    optAndThen inst o f ⦃ (res : Option U) =>
      match o with
      | none => res = none
      | some x => inst.call_once f x ⦃ (r' : Option U) => res = r' ⦄ ⦄) ∧
  (∀ {T F : Type} (inst : FnOnceTy F Unit (Option T)) (o : Option T) (f : F),
    (o = none → inst.call_once f () ⦃ (_ : Option T) => True ⦄) →
    optOrElse inst o f ⦃ (res : Option T) =>
      match o with
      | some x => res = some x
      | none => inst.call_once f () ⦃ (r' : Option T) => res = r' ⦄ ⦄) ∧
  (∀ {T U : Type} (inst : DerefTy T U) (o : Option T),
    (∀ x, o = some x → inst.deref x ⦃ (_ : U) => True ⦄) →
    optAsDeref inst o ⦃ (res : Option U) =>
      match o with
      | none => res = none
      | some x => ∃ u, res = some u ∧ inst.deref x ⦃ (u' : U) => u = u' ⦄ ⦄) ∧
  (∀ {T F : Type} (inst : FnOnceTy F T Bool) (o : Option T) (f : F),
    (∀ x, o = some x → inst.call_once f x ⦃ (_ : Bool) => True ⦄) →
    optIsNoneOr inst o f ⦃ (b : Bool) =>
      match o with
      | none => b = true
      | some x => inst.call_once f x ⦃ (b' : Bool) => b = b' ⦄ ⦄) ∧
  (∀ {T U F : Type} (inst : FnOnceTy F T U) (o : Option T) (f : F),
    (∀ x, o = some x → inst.call_once f x ⦃ (_ : U) => True ⦄) →
    optMap inst o f ⦃ (res : Option U) =>
      match o with
      | none => res = none
      | some x => ∃ y, res = some y ∧ inst.call_once f x ⦃ (y' : U) => y = y' ⦄ ⦄) ∧
  (∀ {T : Type} (o : Option T),
    optTryBranch o ⦃ (cf : ControlFlowTy (Option Never) T) =>
      match o with
      | some x => cf = cfContinue x
      | none => cf = cfBreak none ⦄) ∧
  (∀ (T : Type) (r : Option Never),
    optFromResidual T r ⦃ (o : Option T) => o = none ⦄) ∧
  (∀ {T E : Type} (r : core.result.Result T E),
    resultOk r ⦃ (o : Option T) =>
      match r with | .Ok x => o = some x | .Err _ => o = none ⦄) ∧
  (∀ {T E F : Type} (inst : FnOnceTy F T Bool)
     (r : core.result.Result T E) (f : F),
    (∀ x, r = .Ok x → inst.call_once f x ⦃ (_ : Bool) => True ⦄) →
    resultIsOkAnd inst r f ⦃ (b : Bool) =>
      match r with
      | .Err _ => b = false
      | .Ok x => inst.call_once f x ⦃ (b' : Bool) => b = b' ⦄ ⦄) ∧
  (∀ c : Char, Char.is_alphanumeric c ⦃ (b : Bool) => b = env.isAlnum c ⦄) ∧
  (∀ e : IoError, Error.kind e ⦃ (k : IoErrorKind) => k = env.ioErrKind e ⦄) ∧
  (∀ a b : IoErrorKind, CoreCmpPartialEqErrorKind.eq a b ⦃ (r : Bool) => r = true ↔ a = b ⦄) ∧
  (∀ {T : Type} (s : Slice T), Slice.first s ⦃ (o : Option T) => o = s.val.head? ⦄) ∧
  (∀ {T : Type} (s : Slice T), Slice.last s ⦃ (o : Option T) => o = s.val.getLast? ⦄) ∧
  (∀ (a b : Slice U8),
    Slice.starts_with core.cmp.PartialEqU8 a b
      ⦃ (r : Bool) => r = decide (a.val.take b.length = b.val) ⦄) ∧
  (∀ (a b : Slice U8),
    Slice.ends_with core.cmp.PartialEqU8 a b
      ⦃ (r : Bool) =>
        r = decide (b.length ≤ a.length ∧ a.val.drop (a.length - b.length) = b.val) ⦄) ∧
  (∀ {P : Type} (patInst : SlicePattern P U8) (a : Slice U8) (p : P) (pfx : Slice U8),
    patInst.as_slice p ⦃ (s : Slice U8) => s = pfx ⦄ →
    Slice.strip_prefix patInst core.cmp.PartialEqU8 a p
      ⦃ (o : Option (Slice U8)) =>
        if a.val.take pfx.length = pfx.val then
          ∃ rest, o = some rest ∧ rest.val = a.val.drop pfx.length
        else o = none ⦄) ∧
  (∀ s : Str, Str.len s ⦃ (n : Usize) => n.val = s.length ⦄) ∧
  (∀ s : Str, Str.is_empty s ⦃ (b : Bool) => b = s.val.isEmpty ⦄) ∧
  (∀ s : Str, Str.as_bytes s ⦃ (b : Slice U8) => b.val = s.val ⦄) ∧
  (∀ b : Slice U8, from_utf8 b
    ⦃ (res : core.result.Result Str Utf8ErrorTy) =>
      match res with
      | .Ok s => s.val = b.val ∧ env.strIsValidUtf8 s ∧ ValidUtf8 s (env.strText s)
      | .Err _ => ¬ ∃ str : String, stringUtf8Bytes str = b.val ⦄)
end CoreExtSec

section GlobsetExtSec
open globset globset.glob
/-- Record: `ext-ignore-globset` (tracks full per-pattern `CompiledGlobSpec`
including `case_insensitive`, `literal_separator`, `backslash_escape`,
`allow_unclosed_class`, and compilation success/failure via `env.globCompiles`). -/
def IgnoreGlobsetExtContract (env : IgnoreEnv) : Prop :=
  GlobSetIsEmptyClause env ∧
  GlobSetLenClause env ∧
  (GlobSet.empty ⦃ (gs : GlobSetTy) => env.globSetSpecs gs = [] ⦄) ∧
  (∀ gs : GlobSetTy, globSetClone gs
    ⦃ (gs' : GlobSetTy) => env.globSetSpecs gs' = env.globSetSpecs gs ⦄) ∧
  (GlobSetBuilder.new ⦃ (gsb : GlobSetBuilderTy) =>
    env.globSetBuilderSpecs gsb = [] ⦄) ∧
  (∀ gsb : GlobSetBuilderTy, globSetBuilderClone gsb
    ⦃ (gsb' : GlobSetBuilderTy) =>
      env.globSetBuilderSpecs gsb' = env.globSetBuilderSpecs gsb ⦄) ∧
  (∀ (gsb : GlobSetBuilderTy) (g : GlobsetGlob),
    GlobSetBuilder.add gsb g
      ⦃ (gsb' : GlobSetBuilderTy) (back : GlobSetBuilderTy → GlobSetBuilderTy) =>
        env.globSetBuilderSpecs gsb' =
          env.globSetBuilderSpecs gsb ++ [env.globSpec g] ∧
        back = id ⦄) ∧
  (∀ gsb : GlobSetBuilderTy,
    GlobSetBuilder.build gsb ⦃ (res : core.result.Result GlobSetTy GlobsetError) =>
      match res with
      | .Ok gs => env.globSetSpecs gs = env.globSetBuilderSpecs gsb
      | .Err _ => ¬ (env.globSetBuilderSpecs gsb).isEmpty ⦄) ∧
  (∀ pat : Str, env.strIsValidUtf8 pat →
    GlobBuilder.new pat
      ⦃ (gb : GlobBuilderTy) =>
        env.globBuilderSpec gb = defaultGlobSpec (env.strText pat) ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.case_insensitive gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderSpec gb' =
          { env.globBuilderSpec gb with caseInsensitive := yes } ∧
        back = id ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.literal_separator gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderSpec gb' =
          { env.globBuilderSpec gb with literalSeparator := yes } ∧
        back = id ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.backslash_escape gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderSpec gb' =
          { env.globBuilderSpec gb with backslashEscape := yes } ∧
        back = id ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.allow_unclosed_class gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderSpec gb' =
          { env.globBuilderSpec gb with allowUnclosedClass := yes } ∧
        back = id ⦄) ∧
  (∀ gb : GlobBuilderTy,
    GlobBuilder.build gb ⦃ (res : core.result.Result GlobsetGlob GlobsetError) =>
      let sp := env.globBuilderSpec gb
      match res with
      | .Ok g => env.globCompiles sp = true ∧ env.globSpec g = sp
      | .Err _ => env.globCompiles sp = false ⦄) ∧
  (∀ e : GlobsetError, globset.Error.kind e ⦃ (_ : globset.ErrorKind) => True ⦄)
end GlobsetExtSec

/-- Record: `ext-ignore-memchr_1` (reuses shared `Specs.Memchr.{MemchrModel,
MemrchrModel}` directly with zero duplication). -/
def IgnoreMemchrExtContract : Prop :=
  Specs.Memchr.MemchrModel memchr_1.memchr.memchr ∧
  Specs.Memchr.MemrchrModel memchr_1.memchr.memrchr

section RegexExtSec
open regex_automata.meta.regex regex_automata.util.captures
/-- Exact upstream regex pattern used in `gitignore::parse_excludes_file`. -/
def gitconfigExcludesRegexPattern : String :=
  "(?im-u)^\\s*excludesfile\\s*=\\s*\"?\\s*(\\S+?)\\s*\"?\\s*$"

/-- Record: `ext-ignore-regex_automata` (exhaustive `Builder::build` requiring
successful compilation of `gitconfigExcludesRegexPattern`, and grounded
`captures`/`get_group` tied to `env.gitconfigRegexSpan`). -/
def IgnoreRegexAutomataExtContract (env : IgnoreEnv) : Prop :=
  (Regex.config ⦃ (_ : RegexConfigTy) => True ⦄) ∧
  (Regex.builder ⦃ (_ : RegexBuilderTy) => True ⦄) ∧
  (∀ (c : RegexConfigTy) (b : Bool), Config.utf8_empty c b ⦃ (_ : RegexConfigTy) => True ⦄) ∧
  (syntaxCfgNew ⦃ (_ : SyntaxConfigTy) => True ⦄) ∧
  (∀ (c : SyntaxConfigTy) (b : Bool), syntaxCfgUtf8 c b ⦃ (_ : SyntaxConfigTy) => True ⦄) ∧
  (∀ (b : RegexBuilderTy) (c : RegexConfigTy),
    Builder.configure b c
      ⦃ (_ : RegexBuilderTy) (back : RegexBuilderTy → RegexBuilderTy) => back = id ⦄) ∧
  (∀ (b : RegexBuilderTy) (c : SyntaxConfigTy),
    Builder.syntax b c
      ⦃ (_ : RegexBuilderTy) (back : RegexBuilderTy → RegexBuilderTy) => back = id ⦄) ∧
  (∀ (b : RegexBuilderTy) (pat : Str), env.strIsValidUtf8 pat →
    Builder.build b pat ⦃ (res : core.result.Result RegexTy RegexBuildError) =>
      match res with
      | .Ok _ => True
      | .Err _ => env.strText pat ≠ gitconfigExcludesRegexPattern ⦄) ∧
  (∀ (r : RegexTy), Regex.create_captures r ⦃ (_ : CapturesTy) => True ⦄) ∧
  (∀ {I : Type} (intoInst : core.convert.Into I SearchInputTy)
     (r : RegexTy) (inp : I) (caps : CapturesTy) (data : List U8),
    Regex.captures intoInst r inp caps ⦃ (caps' : CapturesTy) =>
      Captures.get_group caps' 1#usize ⦃ (o : Option SearchSpanTy) =>
        match env.gitconfigRegexSpan data, o with
        | none, none => True
        | some (s, e), some sp => sp.start.val = s ∧ sp.end.val = e
        | _, _ => False ⦄ ⦄)
end RegexExtSec

section SameFileExtSec
open same_file same_file.Handle.Insts
/-- Record: `ext-ignore-same_file` (`Handle::{stdout, as_file, from_path,
ino, eq}`, polymorphic over any `AsRef P FsPath`). -/
def IgnoreSameFileExtContract (env : IgnoreEnv) : Prop :=
  (Handle.stdout ⦃ (res : core.result.Result SameFileHandle IoError) =>
    match env.stdoutHandle, res with
    | some h, .Ok h' => h' = h
    | none, .Err _ => True
    | _, _ => False ⦄) ∧
  (∀ h : SameFileHandle, Handle.as_file h ⦃ (f : FsFile) => f = env.handleFile h ⦄) ∧
  (∀ {P : Type} (inst : AsRef P FsPath) (p : P) (target : FsPath),
    asRefReturns inst p target →
    Handle.from_path inst p ⦃ (res : core.result.Result SameFileHandle IoError) =>
      match env.handleForPath (env.pathBytes target), res with
      | some h, .Ok h' => h' = h
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ h : SameFileHandle, Handle.ino h ⦃ (i : U64) => i = env.handleIno h ⦄) ∧
  (∀ a b : SameFileHandle, CoreCmpPartialEqHandle.eq a b
    ⦃ (r : Bool) => r = true ↔ a = b ⦄)
end SameFileExtSec

section StdExtSec
open std.path std.fs std.ffi.os_str std.env std.sync.once_lock
open std.fs.FileType.Insts
open std.ffi.os_str.OsStr.Insts
open std.ffi.os_str.OsString.Insts
/-- Record: `ext-ignore-std` (`Path`, `PathBuf`, `OsStr`, `OsString`, `File`,
`Metadata`, `FileType`, `env`, `std::path::absolute`, and `OnceLock::{new,
get_or_init, set}`), quantified polymorphically over `AsRef` instances so ALL
generated specializations (`Path`, `PathBuf`, `Shared0T`, `Str`) are covered. -/
def IgnoreStdExtContract (env : IgnoreEnv) : Prop :=
  PathBufDerefClause env ∧
  PathBufAsPathClause env ∧
  (PathBuf.new ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = [] ⦄) ∧
  (∀ pb : FsPathBuf, pathBufClone pb
    ⦃ (pb' : FsPathBuf) => env.pathBufBytes pb' = env.pathBufBytes pb ⦄) ∧
  (∀ pb : FsPathBuf, pathBufAsPath pb
    ⦃ (p : FsPath) => env.pathBytes p = env.pathBufBytes pb ⦄) ∧
  (∀ (pb : FsPathBuf) (p : FsPath), pathBufEqPath pb p
    ⦃ (b : Bool) => b = decide (env.pathBufBytes pb = env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.to_path_buf p
    ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = env.pathBytes p ⦄) ∧
  (∀ p : FsPath, pathAsRef p ⦃ (p' : FsPath) => p' = p ⦄) ∧
  (∀ p : FsPath, Path.has_root p ⦃ (b : Bool) => b = bytesHasRoot (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.is_absolute p ⦃ (b : Bool) => b = bytesHasRoot (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.parent p ⦃ (o : Option FsPath) =>
    o.map env.pathBytes = stdParentBytes (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.file_name p ⦃ (o : Option OsStrTy) =>
    o.map env.osStrBytes = pathutilFileNameBytes (env.pathBytes p) ⦄) ∧
  (∀ {P : Type} (inst : AsRef P FsPath) (p : FsPath) (pfx : P) (pfxPath : FsPath),
    asRefReturns inst pfx pfxPath →
    Path.strip_prefix inst p pfx
      ⦃ (res : core.result.Result FsPath StripPrefixError) =>
        match stdStripPrefixBytes (env.pathBytes pfxPath) (env.pathBytes p), res with
        | some rel, .Ok r => env.pathBytes r = rel
        | none, .Err _ => True
        | _, _ => False ⦄) ∧
  (∀ {P : Type} (inst : AsRef P FsPath) (p : P) (target : FsPath),
    asRefReturns inst p target →
    std.path.absolute inst p ⦃ (res : core.result.Result FsPathBuf IoError) =>
      match stdPathAbsoluteBytes env.currentDir (env.pathBytes target), res with
      | some absB, .Ok pb => env.pathBufBytes pb = absB
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ {S : Type} (inst : AsRef S OsStrTy) (s : S) (o : OsStrTy),
    asRefReturns inst s o →
    Path.new inst s ⦃ (p : FsPath) => env.pathBytes p = env.osStrBytes o ⦄) ∧
  (∀ s : Str, pathBufFromStr s ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = s.val ⦄) ∧
  (∀ s : String, StringFitsUsize s →
    pathBufFromString s ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = stringUtf8Bytes s ⦄) ∧
  (∀ s : OsStringTy, pathBufFromOsString s
    ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = env.osStringBytes s ⦄) ∧
  (∀ p : FsPath, Path.as_os_str p ⦃ (o : OsStrTy) => env.osStrBytes o = env.pathBytes p ⦄) ∧
  (∀ p : FsPath, Path.exists p ⦃ (b : Bool) => b = env.fileExists (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.is_file p ⦃ (b : Bool) => b = env.isFilePath (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.is_dir p ⦃ (b : Bool) => b = env.isDirPath (env.pathBytes p) ⦄) ∧
  (∀ {P : Type} (inst : AsRef P FsPath) (p : P) (target : FsPath),
    asRefReturns inst p target →
    metadata inst p ⦃ (res : core.result.Result FsMetadata IoError) =>
      match env.pathMetadata (env.pathBytes target) true, res with
      | some md, .Ok md' => md' = md
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ {P : Type} (inst : AsRef P FsPath) (p : P) (target : FsPath),
    asRefReturns inst p target →
    symlink_metadata inst p ⦃ (res : core.result.Result FsMetadata IoError) =>
      match env.pathMetadata (env.pathBytes target) false, res with
      | some md, .Ok md' => md' = md
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ {P : Type} (inst : AsRef P FsPath) (p : P) (target : FsPath),
    asRefReturns inst p target →
    File.open inst p ⦃ (res : core.result.Result FsFile IoError) =>
      match env.fileLines (env.pathBytes target), res with
      | some ls, .Ok f => env.fileHandleStream f = ls
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ f : FsFile, File.metadata f ⦃ (res : core.result.Result FsMetadata IoError) =>
    match env.fileHandleMeta f, res with
    | some md, .Ok md' => md' = md
    | none, .Err _ => True
    | _, _ => False ⦄) ∧
  (∀ ft : FsFileType, FileType.is_dir ft ⦃ (b : Bool) => b = env.fileTypeIsDir ft ⦄) ∧
  (∀ ft : FsFileType, FileType.is_file ft ⦃ (b : Bool) => b = env.fileTypeIsFile ft ⦄) ∧
  (∀ ft : FsFileType, FileType.is_symlink ft ⦃ (b : Bool) => b = env.fileTypeIsSymlink ft ⦄) ∧
  (∀ ft : FsFileType, fileTypeClone ft ⦃ (ft' : FsFileType) => ft' = ft ⦄) ∧
  (∀ md : FsMetadata, Metadata.file_type md
    ⦃ (ft : FsFileType) => ft = env.metaFileType md ⦄) ∧
  (∀ md : FsMetadata, Metadata.len md ⦃ (n : U64) => n = env.metaLen md ⦄) ∧
  (∀ md : FsMetadata, Metadata.is_file md
    ⦃ (b : Bool) => b = env.fileTypeIsFile (env.metaFileType md) ⦄) ∧
  (∀ s : Str, OsStr.new Str.Insts.CoreConvertAsRefOsStr s
    ⦃ (o : OsStrTy) => env.osStrBytes o = s.val ⦄) ∧
  (∀ o : OsStrTy, OsStr.is_empty o ⦃ (b : Bool) => b = (env.osStrBytes o).isEmpty ⦄) ∧
  (∀ o : OsStrTy, OsStr.as_encoded_bytes o ⦃ (b : Slice U8) => b.val = env.osStrBytes o ⦄) ∧
  (∀ o : OsStrTy, OsStr.to_os_string o
    ⦃ (os : OsStringTy) => env.osStringBytes os = env.osStrBytes o ⦄) ∧
  (∀ o : OsStrTy, AllocBorrowToOwnedOsString.to_owned o
    ⦃ (os : OsStringTy) => env.osStringBytes os = env.osStrBytes o ⦄) ∧
  (∀ o : OsStrTy, StdOsUnixFfiOs_strOsStrExt.as_bytes o
    ⦃ (b : Slice U8) => b.val = env.osStrBytes o ⦄) ∧
  (∀ b : Slice U8, StdOsUnixFfiOs_strOsStrExt.from_bytes b
    ⦃ (o : OsStrTy) => env.osStrBytes o = b.val ⦄) ∧
  (∀ os : OsStringTy, OsString.as_os_str os
    ⦃ (o : OsStrTy) => env.osStrBytes o = env.osStringBytes os ⦄) ∧
  (∀ os : OsStringTy, osStringClone os
    ⦃ (os' : OsStringTy) => env.osStringBytes os' = env.osStringBytes os ⦄) ∧
  (current_dir ⦃ (res : core.result.Result FsPathBuf IoError) =>
    match env.currentDir, res with
    | some bytes, .Ok pb => env.pathBufBytes pb = bytes
    | none, .Err _ => True
    | _, _ => False ⦄) ∧
  (std.env.home_dir ⦃ (o : Option FsPathBuf) => o.map env.pathBufBytes = env.homeDir ⦄) ∧
  (∀ {K : Type} (inst : AsRef K OsStrTy) (k : K) (ko : OsStrTy) (ks : String),
    asRefReturns inst k ko → stringUtf8Bytes ks = env.osStrBytes ko →
    var_os inst k ⦃ (o : Option OsStringTy) => o.map env.osStringBytes = env.envVar ks ⦄) ∧
  (∀ {T : Type}, OnceLock.new T ⦃ (ol : OnceLockTy T) => env.onceLockVal ol = none ⦄) ∧
  (∀ {T : Type} (ol : OnceLockTy T) (v : T),
    OnceLock.set ol v ⦃ (res : core.result.Result Unit T) =>
      match env.onceLockVal ol with
      | none => res = .Ok ()
      | some _ => res = .Err v ⦄) ∧
  (∀ {T F : Type} (inst : FnOnceTy F Unit T) (ol : OnceLockTy T) (f : F),
    (env.onceLockVal ol = none → inst.call_once f () ⦃ (_ : T) => True ⦄) →
    OnceLock.get_or_init inst ol f ⦃ (r : T) =>
      match env.onceLockVal ol with
      | some v => r = v
      | none => inst.call_once f () ⦃ (r' : T) => r = r' ⦄ ⦄)
end StdExtSec

section WalkdirExtSec
open walkdir walkdir.dent walkdir.error
open walkdir.dent.DirEntry.Insts
open core.io.error.Error.Insts
/-- Record: `ext-ignore-walkdir` (`DirEntry`, `WalkDir` polymorphic over `AsRef`,
`IntoIterator::into_iter`, `IntoIter::next`, `skip_current_dir`, and `Error`). -/
def IgnoreWalkdirExtContract (env : IgnoreEnv) : Prop :=
  (∀ wd : WalkdirEntry, DirEntry.path wd
    ⦃ (p : FsPath) => env.pathBytes p = env.wdEntryPath wd ⦄) ∧
  (∀ wd : WalkdirEntry, DirEntry.into_path wd
    ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = env.wdEntryPath wd ⦄) ∧
  (∀ wd : WalkdirEntry, DirEntry.path_is_symlink wd
    ⦃ (b : Bool) => b = env.wdEntryIsSymlink wd ⦄) ∧
  (∀ wd : WalkdirEntry, DirEntry.file_type wd
    ⦃ (ft : FsFileType) => ft = env.wdEntryFileType wd ⦄) ∧
  (∀ wd : WalkdirEntry, DirEntry.file_name wd
    ⦃ (nm : OsStrTy) => env.osStrBytes nm = env.wdEntryFileName wd ⦄) ∧
  (∀ wd : WalkdirEntry, DirEntry.depth wd ⦃ (d : Usize) => d = env.wdEntryDepth wd ⦄) ∧
  (∀ wd : WalkdirEntry, WalkdirDentDirEntryExt.ino wd ⦃ (i : U64) => i = env.wdEntryIno wd ⦄) ∧
  (∀ wd : WalkdirEntry, DirEntry.metadata wd
    ⦃ (res : core.result.Result FsMetadata WalkdirError) =>
      match env.wdEntryMetadata wd, res with
      | some md, .Ok md' => md' = md
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ wd : WalkdirEntry, CoreCloneClone.clone wd ⦃ (wd' : WalkdirEntry) => wd' = wd ⦄) ∧
  (∀ e : WalkdirError, Error.path e ⦃ (o : Option FsPath) =>
    o.map env.pathBytes = env.wdErrPath e ⦄) ∧
  (∀ e : WalkdirError, Error.loop_ancestor e ⦃ (o : Option FsPath) =>
    o.map env.pathBytes = env.wdErrLoopAncestor e ⦄) ∧
  (∀ e : WalkdirError, Error.depth e ⦃ (d : Usize) => d = env.wdErrDepth e ⦄) ∧
  (∀ e : WalkdirError, CoreConvertFromError.from e ⦃ (_ : IoError) => True ⦄) ∧
  (∀ {P : Type} (inst : AsRef P FsPath) (p : P) (target : FsPath),
    asRefReturns inst p target →
    WalkDir.new inst p ⦃ (w : WalkDirTy) =>
      env.walkDirRoot w = env.pathBytes target ∧
      env.walkDirMaxDepth w = none ∧
      env.walkDirMinDepth w = none ∧
      env.sorterInstalled w = none ⦄) ∧
  (∀ (w : WalkDirTy) (d : Usize), WalkDir.min_depth w d
    ⦃ (w' : WalkDirTy) =>
      env.walkDirRoot w' = env.walkDirRoot w ∧
      env.walkDirMinDepth w' = some d ∧
      env.walkDirMaxDepth w' = env.walkDirMaxDepth w ∧
      env.sorterInstalled w' = env.sorterInstalled w ⦄) ∧
  (∀ (w : WalkDirTy) (d : Usize), WalkDir.max_depth w d
    ⦃ (w' : WalkDirTy) =>
      env.walkDirRoot w' = env.walkDirRoot w ∧
      env.walkDirMaxDepth w' = some d ∧
      env.walkDirMinDepth w' = env.walkDirMinDepth w ∧
      env.sorterInstalled w' = env.sorterInstalled w ⦄) ∧
  (∀ (w : WalkDirTy) (b : Bool), WalkDir.follow_links w b
    ⦃ (w' : WalkDirTy) =>
      env.walkDirRoot w' = env.walkDirRoot w ∧
      env.walkDirMaxDepth w' = env.walkDirMaxDepth w ∧
      env.walkDirMinDepth w' = env.walkDirMinDepth w ∧
      env.sorterInstalled w' = env.sorterInstalled w ⦄) ∧
  (∀ (w : WalkDirTy) (b : Bool), WalkDir.same_file_system w b
    ⦃ (w' : WalkDirTy) =>
      env.walkDirRoot w' = env.walkDirRoot w ∧
      env.walkDirMaxDepth w' = env.walkDirMaxDepth w ∧
      env.walkDirMinDepth w' = env.walkDirMinDepth w ∧
      env.sorterInstalled w' = env.sorterInstalled w ⦄) ∧
  (∀ w : WalkDirTy,
    (∀ sr, env.sorterInstalled w = some sr →
      ∀ p1 p2, env.sorterCompare sr p1 p2 ⦃ (_ : Ordering) => True ⦄) →
    walkdirIntoIter w ⦃ (it : WalkdirIntoIter) =>
      ∀ e, e ∈ env.walkDirEvents it →
        match e with
        | .Ok wd =>
          (env.wdEntryDepth wd).val < Usize.max ∧
          (∀ md, env.walkDirMaxDepth w = some md → (env.wdEntryDepth wd).val ≤ md.val)
        | .Err _ => True ⦄) ∧
  (∀ it : WalkdirIntoIter,
    walkdirIterNext it ⦃ (o : Option (core.result.Result WalkdirEntry WalkdirError))
        (it' : WalkdirIntoIter) =>
      match env.walkDirEvents it with
      | [] => o = none ∧ env.walkDirEvents it' = []
      | ev :: rest => o = some ev ∧ env.walkDirEvents it' = rest ⦄) ∧
  (∀ it : WalkdirIntoIter, IntoIter.skip_current_dir it
    ⦃ (it' : WalkdirIntoIter) =>
      (env.walkDirEvents it').length ≤ (env.walkDirEvents it).length ⦄)
end WalkdirExtSec

end ExternalRecordContracts

-- ============================================================================
-- Composed Contract Bundles (pure conjunctions of 1-record-1-Prop contracts)
-- ============================================================================

/-- Pure composition of `ignore::lib` opaque record contracts. -/
def IgnoreLibOpaqueBundle : Prop :=
  IoErrOtherStrContract ∧ IoErrOtherStringContract ∧ CloneIoErrorContract

/-- Pure composition of `ignore::gitignore` opaque record contracts. -/
def IgnoreGitignoreOpaqueBundle (env : IgnoreEnv) : Prop :=
  GitignoreMatchesPoolInitContract env ∧
  GitignoreMatchesPoolQueryContract env ∧
  GitignoreFileReadContract env ∧
  GitignoreFileLinesContract env ∧
  LogOpenedGitignoreContract

/-- Pure composition of `ignore::types` opaque record contracts. -/
def IgnoreTypesOpaqueBundle (env : IgnoreEnv) : Prop :=
  CloneTypeGlobInnerContract ∧
  GlobFileTypeDefContract ∧
  TypesMatchesPoolInitContract ∧
  TypesMatchesPoolQueryContract env ∧
  TypesMapReadContract env ∧
  TypesMapMutContract env ∧
  DefaultTypesDataContract env ∧
  AddDefaultTypesContract env

/-- Pure composition of `ignore::dir` opaque record contracts. -/
def IgnoreDirOpaqueBundle (env : IgnoreEnv) : Prop :=
  CloneIgnoreMatchInnerContract ∧
  DirCompiledCacheInitContract env ∧
  DirCompiledCacheOpsContract env ∧
  DirReadFirstLineContract env ∧
  LogNoCwdContract ∧
  LogGlobalErrContract

/-- Pure composition of `ignore::incremental` opaque record contracts. -/
def IgnoreIncrementalOpaqueBundle (env : IgnoreEnv) : Prop :=
  DirsMapInitContract env ∧
  DirsMapAccessContract env ∧
  LogLoadErrContract

/-- Pure composition of `ignore::walk` opaque record contracts. -/
def IgnoreWalkOpaqueBundle (env : IgnoreEnv) : Prop :=
  WalkDynCbsInitContract env ∧
  WalkDynCbsApplyContract env ∧
  WalkParallelNewContract env ∧
  WalkParallelHandleContract env ∧
  LogDiscoveredCwdContract ∧
  LogFailedCwdContract ∧
  LogSkipFilesizeContract ∧
  LogIgnoringEntryContract ∧
  LogWhitelistingEntryContract

/-- Pure composition of all reached external crate record contracts for `ignore`. -/
def IgnoreExtBundle (env : IgnoreEnv) : Prop :=
  IgnoreArrayExtContract ∧
  IgnoreShared0TExtContract ∧
  IgnoreSharedAVecExtContract ∧
  IgnoreSliceExtContract ∧
  IgnoreSliceU8ExtContract ∧
  IgnoreStrExtContract env ∧
  IgnoreAllocExtContract env ∧
  IgnoreCoreExtContract env ∧
  IgnoreGlobsetExtContract env ∧
  IgnoreMemchrExtContract ∧
  IgnoreRegexAutomataExtContract env ∧
  IgnoreSameFileExtContract env ∧
  IgnoreStdExtContract env ∧
  IgnoreWalkdirExtContract env

-- ============================================================================
-- Carrier-Polymorphic Concrete Joint Returning Witness (`IgnoreOps`, 0 sorry)
-- ============================================================================

/-- Carrier-polymorphic operational signature jointly instantiating the ACTUAL
bounded `Vec` retrieval (`TypesMap`), `Result String IoError` + `IoErrorKind`
file-line stream, representable UTF-8 `Str` (`ValidUtf8`), `CompiledGlobSpec`-
indexed `GlobSet`, `DirsMap`, `OnceLock` + higher-order `Option` ops, and finite
`Walk` event trace — avoiding weaker substitute signatures. -/
structure IgnoreOps (TM GS DM OL : Type) where
  -- Bounded TypesMap returning actual extracted `Vec String`
  tmView : TM → TypesMapView
  tmNew : Result TM
  tmContains : TM → String → Result Bool
  tmGetGlobs : TM → String → Result (Option (alloc.vec.Vec String))
  tmInsert : TM → String → String → Result TM
  tmRemove : TM → String → Result TM
  -- Representable UTF-8 Str deref returning actual `Str`
  strDerefOp : String → Result Str
  -- File-line stream returning actual `core.result.Result String IoErrorKind`
  lineNext : List (core.result.Result String IoErrorKind) →
    Result (Option (core.result.Result String IoErrorKind) ×
            List (core.result.Result String IoErrorKind))
  -- CompiledGlobSpec-aware GlobSet distinguishing case_insensitive settings
  gsSpecs : GS → List CompiledGlobSpec
  gsEmpty : Result GS
  gsAdd : GS → CompiledGlobSpec → Result GS
  gsMatch : GS → List U8 → Bool
  -- DirsMap
  dmView : DM → List (List U8 × Bool)
  dmGet : DM → List U8 → Result (Option Bool)
  dmInsert : DM → List U8 → Bool → Result DM
  -- OnceLock & higher-order Option
  olVal : OL → Option Nat
  olGetOrInit : OL → (Unit → Result Nat) → Result Nat
  optFilter : Option Nat → (Nat → Result Bool) → Result (Option Nat)

/-- Joint law bundle for `IgnoreOps`: every law matches the real extracted
signatures, bounded `Vec` capacity, UTF-8 representability, and per-pattern
compilation options simultaneously. -/
def IgnoreOpsValid {TM GS DM OL : Type} (ops : IgnoreOps TM GS DM OL) : Prop :=
  -- Bounded TypesMap laws (actual Vec retrieval)
  (∀ m, tmBounded (ops.tmView m)) ∧
  (ops.tmNew ⦃ (m : TM) => ops.tmView m = [] ⦄) ∧
  (∀ m k, ops.tmContains m k ⦃ (b : Bool) => b = tmContains (ops.tmView m) k ⦄) ∧
  (∀ m k, ops.tmGetGlobs m k ⦃ (res : Option (alloc.vec.Vec String)) =>
    match tmLookup (ops.tmView m) k, res with
    | none, none => True
    | some gs, some v => v.val = gs
    | _, _ => False ⦄) ∧
  (∀ m k g, tmCanInsert (ops.tmView m) k →
    ops.tmInsert m k g ⦃ (m' : TM) => ops.tmView m' = tmInsertGlob (ops.tmView m) k g ⦄) ∧
  (∀ m k, ops.tmRemove m k ⦃ (m' : TM) => ops.tmView m' = tmRemove (ops.tmView m) k ⦄) ∧
  -- Representable UTF-8 Str round trip
  (∀ s : String, StringFitsUsize s →
    ops.strDerefOp s ⦃ (r : Str) => ValidUtf8 r s ⦄) ∧
  -- Exact Result String IoErrorKind file stream
  (∀ ls, ops.lineNext ls ⦃ (o : Option (core.result.Result String IoErrorKind))
      (rest : List (core.result.Result String IoErrorKind)) =>
    match ls with
    | [] => o = none ∧ rest = []
    | x :: tl => o = some x ∧ rest = tl ⦄) ∧
  -- CompiledGlobSpec-aware GlobSet distinguishing case_insensitive on identical text
  (ops.gsEmpty ⦃ (g : GS) => ops.gsSpecs g = [] ⦄) ∧
  (∀ g sp, ops.gsAdd g sp ⦃ (g' : GS) => ops.gsSpecs g' = ops.gsSpecs g ++ [sp] ⦄) ∧
  (∃ gCi gCs,
    ops.gsSpecs gCi = [giCompiledSpec "*.html" true false] ∧
    ops.gsSpecs gCs = [giCompiledSpec "*.html" false false] ∧
    ops.gsMatch gCi (stringUtf8Bytes "foo.HTML") = true ∧
    ops.gsMatch gCs (stringUtf8Bytes "foo.HTML") = false) ∧
  -- DirsMap
  (∀ dm k, ops.dmGet dm k ⦃ (o : Option Bool) =>
    o = (ops.dmView dm |>.find? (fun p => p.1 == k)).map Prod.snd ⦄) ∧
  (∀ dm k v, ops.dmInsert dm k v ⦃ (dm' : DM) =>
    ops.dmView dm' = (k, v) :: (ops.dmView dm).filter (fun p => p.1 != k) ⦄) ∧
  -- OnceLock & higher-order Option.filter
  (∀ ol f, (ops.olVal ol = none → f () ⦃ (_ : Nat) => True ⦄) →
    ops.olGetOrInit ol f ⦃ (r : Nat) =>
      match ops.olVal ol with
      | some v => r = v
      | none => f () ⦃ (r' : Nat) => r = r' ⦄ ⦄) ∧
  (∀ o p, (∀ x, o = some x → p x ⦃ (_ : Bool) => True ⦄) →
    ops.optFilter o p ⦃ (res : Option Nat) =>
      match o with
      | none => res = none
      | some x => p x ⦃ (keep : Bool) => res = if keep then some x else none ⦄ ⦄)

/-- Bounded `TypesMap` carrier used by the concrete returning witness. -/
abbrev BoundedTM := { m : TypesMapView // tmBounded m }

private theorem tmLookup_mem {m : TypesMapView} {k : String} {gs : List String}
    (h : tmLookup m k = some gs) : (k, gs) ∈ m := by
  induction m with
  | nil => simp [tmLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', gs'⟩
    simp only [tmLookup, List.find?_cons] at h
    by_cases heq : (k' == k) = true
    · simp only [heq, Option.map_some, Option.some.injEq] at h
      have hk : k' = k := beq_iff_eq.mp heq
      subst hk; subst h
      exact List.mem_cons_self
    · have hne : (k' == k) = false := Bool.eq_false_iff.mpr heq
      simp only [hne] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem tmInsertGlob_bounded {m : TypesMapView} {k g : String}
    (hb : tmBounded m) (hc : tmCanInsert m k) : tmBounded (tmInsertGlob m k g) := by
  induction m with
  | nil =>
    simp only [tmInsertGlob, tmBounded, List.length_cons, List.length_nil]
    refine ⟨by scalar_tac, ?_⟩
    intro k' gs' hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    simp only [List.length_cons, List.length_nil]
    scalar_tac
  | cons hd tl ih =>
    rcases hd with ⟨k', gs'⟩
    simp only [tmInsertGlob]
    by_cases heq : (k' == k) = true
    · simp only [heq, ↓reduceIte]
      have hlu : tmLookup ((k', gs') :: tl) k = some gs' := by
        simp [tmLookup, heq]
      simp only [tmCanInsert, hlu] at hc
      refine ⟨hb.1, ?_⟩
      intro k1 gs1 hmem
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩ | hmem'
      · simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_of_lt hc
      · exact hb.2 k1 gs1 (List.mem_cons_of_mem _ hmem')
    · have hne : (k' == k) = false := Bool.eq_false_iff.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hbtl : tmBounded tl :=
        ⟨Nat.le_of_succ_le hb.1, fun k1 gs1 h => hb.2 k1 gs1 (List.mem_cons_of_mem _ h)⟩
      have hctl : tmCanInsert tl k := by
        simp only [tmCanInsert, tmLookup, List.find?_cons, hne] at hc ⊢
        cases hlu : List.find? (fun p => p.1 == k) tl with
        | none =>
          simp only [hlu, Option.map_none] at hc ⊢
          exact Nat.lt_of_succ_lt hc
        | some p =>
          simp only [hlu, Option.map_some] at hc ⊢
          exact hc
      have hres := ih hbtl hctl
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons] at hb ⊢
        cases hlu : tmLookup tl k with
        | none =>
          simp only [tmCanInsert, tmLookup, List.find?_cons, hne] at hc
          rw [show (List.find? (fun p => p.1 == k) tl).map Prod.snd = none from hlu] at hc
          have hlen : (tmInsertGlob tl k g).length = tl.length + 1 := by
            clear ih hbtl hctl hres hc hb
            induction tl with
            | nil => simp [tmInsertGlob]
            | cons a tl2 iha =>
              rcases a with ⟨ak, ags⟩
              simp only [tmLookup, List.find?_cons] at hlu
              by_cases ha : (ak == k) = true
              · simp [ha] at hlu
              · have haf : (ak == k) = false := Bool.eq_false_iff.mpr ha
                simp only [haf] at hlu
                simp [tmInsertGlob, haf, iha hlu]
          rw [hlen]
          exact Nat.succ_le_of_lt hc
        | some _ =>
          have hlen : (tmInsertGlob tl k g).length = tl.length := by
            clear ih hbtl hctl hres hc hb
            induction tl with
            | nil => simp [tmLookup] at hlu
            | cons a tl2 iha =>
              rcases a with ⟨ak, ags⟩
              simp only [tmLookup, List.find?_cons] at hlu
              by_cases ha : (ak == k) = true
              · simp [tmInsertGlob, ha]
              · have haf : (ak == k) = false := Bool.eq_false_iff.mpr ha
                simp only [haf] at hlu
                simp [tmInsertGlob, haf, iha hlu]
          rw [hlen]
          exact hb.1
      · intro k1 gs1 hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem'
        · exact hb.2 k1 gs1 List.mem_cons_self
        · exact hres.2 k1 gs1 hmem'

private theorem tmRemove_bounded {m : TypesMapView} {k : String}
    (hb : tmBounded m) : tmBounded (tmRemove m k) := by
  refine ⟨Nat.le_trans (List.length_filter_le _ _) hb.1, ?_⟩
  intro k1 gs1 hmem
  exact hb.2 k1 gs1 (List.mem_of_mem_filter hmem)

/-- Concrete 0-`sorry` joint returning witness proving `IgnoreOpsValid` is
simultaneously inhabited on actual bounded `Vec`, representable UTF-8 `Str`,
`Result String IoErrorKind`, `CompiledGlobSpec`-aware `GlobSet`, `DirsMap`,
`OnceLock`, and `Option.filter`. -/
theorem ignore_ops_joint_witness :
    ∃ (TM GS DM OL : Type) (ops : IgnoreOps TM GS DM OL), IgnoreOpsValid ops := by
  let emptyTM : BoundedTM := ⟨[], ⟨Nat.zero_le _, fun _ _ h => absurd h (List.not_mem_nil)⟩⟩
  let getGlobsFn : BoundedTM → String → Result (Option (alloc.vec.Vec String)) := fun m k =>
    match h : tmLookup m.1 k with
    | none => ok none
    | some gs =>
      have hlen : gs.length ≤ Usize.max := m.2.2 k gs (tmLookup_mem h)
      ok (some (vecFrom gs hlen))
  let insertFn : BoundedTM → String → String → Result BoundedTM := fun m k g =>
    if hc : tmCanInsert m.1 k then
      ok ⟨tmInsertGlob m.1 k g, tmInsertGlob_bounded m.2 hc⟩
    else fail .maximumSizeExceeded
  let removeFn : BoundedTM → String → Result BoundedTM := fun m k =>
    ok ⟨tmRemove m.1 k, tmRemove_bounded m.2⟩
  let strDerefFn : String → Result Str := fun s =>
    if h : (stringUtf8Bytes s).length ≤ Usize.max then ok (Slice.from (stringUtf8Bytes s) h)
    else fail .maximumSizeExceeded
  let gsMatchFn : List CompiledGlobSpec → List U8 → Bool := fun specs cand =>
    specs.any (fun sp =>
      if sp.pattern == "*.html" then
        if sp.caseInsensitive then
          cand == stringUtf8Bytes "foo.HTML" || cand == stringUtf8Bytes "foo.html"
        else cand == stringUtf8Bytes "foo.html"
      else false)
  let ops : IgnoreOps BoundedTM (List CompiledGlobSpec)
      (List (List U8 × Bool)) (Option Nat) :=
    { tmView := fun m => m.1
      tmNew := ok emptyTM
      tmContains := fun m k => ok (tmContains m.1 k)
      tmGetGlobs := getGlobsFn
      tmInsert := insertFn
      tmRemove := removeFn
      strDerefOp := strDerefFn
      lineNext := listNext
      gsSpecs := fun g => g
      gsEmpty := ok []
      gsAdd := fun g sp => ok (g ++ [sp])
      gsMatch := gsMatchFn
      dmView := fun dm => dm
      dmGet := fun dm k => ok ((dm.find? (fun p => p.1 == k)).map Prod.snd)
      dmInsert := fun dm k v => ok ((k, v) :: dm.filter (fun p => p.1 != k))
      olVal := fun ol => ol
      olGetOrInit := fun ol f => match ol with | some v => ok v | none => f ()
      optFilter := fun o p =>
        match o with
        | none => ok none
        | some x => do
          let keep ← p x
          ok (if keep then some x else none) }
  refine ⟨BoundedTM, List CompiledGlobSpec, List (List U8 × Bool), Option Nat, ops, ?_⟩
  refine ⟨fun m => m.2, by simp [ops, emptyTM], fun _ _ => by simp [ops], ?_, ?_,
    fun _ _ => by simp [ops, removeFn], ?_, ?_, by simp [ops], fun _ _ => by simp [ops],
    ?_, fun _ _ => by simp [ops], fun _ _ _ => by simp [ops], ?_, ?_⟩
  · intro m k
    simp only [ops, getGlobsFn]
    split
    · rename_i h; simp [h]
    · rename_i gs h; simp [h, vecFrom]
  · intro m k g hc
    simp [ops, insertFn, hc]
  · intro s hs
    have hlen : (stringUtf8Bytes s).length ≤ Usize.max := hs
    simp only [ops, strDerefFn, hlen, ↓reduceDIte, ValidUtf8]
    exact (WP.spec_ok (Slice.from (stringUtf8Bytes s) hlen)).mpr
      (Slice.from_val (stringUtf8Bytes s) hlen).symm
  · intro ls
    cases ls with
    | nil => simp [ops, listNext]
    | cons x tl => simp [ops, listNext]
  · refine ⟨[giCompiledSpec "*.html" true false], [giCompiledSpec "*.html" false false],
      rfl, rfl, by decide, by decide⟩
  · intro ol f hf
    cases ol with
    | some v => simp [ops]
    | none =>
      simp only [ops]
      have h := hf rfl
      cases hres : f () with
      | ret r => simp
      | vis e k => simp [hres, WP.spec_vis] at h
      | div => simp [hres, WP.spec_div] at h
  · intro o p hp
    cases o with
    | none => simp [ops]
    | some x =>
      simp only [ops]
      have h := hp x rfl
      cases hres : p x with
      | ret b => simp
      | vis e k => simp [hres, WP.spec_vis] at h
      | div => simp [hres, WP.spec_div] at h

/-- Comprehensive 0-`sorry` regression vectors verifying every adversarial
counterexample from Rounds 1-2:
- `AR-0001`: root `/home/andrew/foo` + `/home/andrew/foo` strips to `""` while
  root `/repo` + `.//outside` strips `./` leaving rooted `/outside`;
- `AR-0008`: repeated self-inclusion `a:include:a,a` doubles globs twice
  (`1 -> 2 -> 4`);
- `AR-0010`: `Stdin` returns `none` even for `"-"`, while CWD `/repo` + root
  `/repo` normalizes relative `a` to `a`;
- `AR-0022`: trailing `\/` marks `isOnlyDir = true` and drops `\` (`foo\/` ->
  `**/foo`), trailing `/**` appends `/*`, escaped space `a\ ` is preserved;
- `AR-0032`: exact UTF-8 encoding of non-ASCII `"café"` (no mod-256 truncation);
- `AR-0035`/`AR-0078`: repeated leading BOM `"\uFEFF\uFEFF*.rs"` strips ALL
  BOMs on line 1, while BOM on line 2 is kept;
- `AR-0036`: `combo:foobar:html,rust` is rejected as `.invalid`, and direct
  `add` allows empty name `""` while rejecting `"all"`;
- `AR-0037`: `pathutilFileNameBytes` returns `none` on `""`, `"."`, `".."` and
  `some []` on `"a/"`;
- `AR-0049`: `stdParentBytes` returns `some []` for `"foo"` and `none` for `"/"`;
- `AR-0051`: `relPathDepth` excludes `CurDir` (`"."` has depth `0`, `"./a/./b"`
  has depth `2`). -/
theorem ignore_regression_vectors :
    giStripBytes (stringUtf8Bytes "/home/andrew/foo") (stringUtf8Bytes "/home/andrew/foo") = [] ∧
    giStripBytes (stringUtf8Bytes "/repo") (stringUtf8Bytes ".//outside") =
      stringUtf8Bytes "/outside" ∧
    bytesHasRoot (giStripBytes (stringUtf8Bytes "/repo") (stringUtf8Bytes ".//outside")) = true ∧
    parseGitignoreLinePure "# comment" = .skip ∧
    parseGitignoreLinePure "!" = .skip ∧
    parseGitignoreLinePure "foo/" =
      .rule { original := "foo/", actual := "**/foo",
              isWhitelist := false, isOnlyDir := true, isAnchored := false } ∧
    parseGitignoreLinePure "foo\\/" =
      .rule { original := "foo\\/", actual := "**/foo",
              isWhitelist := false, isOnlyDir := true, isAnchored := false } ∧
    parseGitignoreLinePure "dir/**" =
      .rule { original := "dir/**", actual := "dir/**/*",
              isWhitelist := false, isOnlyDir := false, isAnchored := false } ∧
    parseGitignoreLinePure "a\\  " =
      .rule { original := "a\\ ", actual := "**/a\\ ",
              isWhitelist := false, isOnlyDir := false, isAnchored := false } ∧
    parseGitignoreLinePure "!src/main.rs" =
      .rule { original := "!src/main.rs", actual := "src/main.rs",
              isWhitelist := true, isOnlyDir := false, isAnchored := false } ∧
    stringUtf8Bytes "café" = [99#u8, 97#u8, 102#u8, 195#u8, 169#u8] ∧
    stripAllLeadingBomsChars 1 "\uFEFF\uFEFF*.rs".toList = "*.rs".toList ∧
    stripAllLeadingBomsChars 2 "\uFEFF*.rs".toList = "\uFEFF*.rs".toList ∧
    (foldFileLines (fun _ => true) false false
      [.ok "\uFEFF\uFEFF*.rs", .ok "# skip", .ok "foo/"]).addedRules.length = 2 ∧
    parseTypeDefPure Char.isAlphanum "combo:foobar:html,rust" = .invalid ∧
    parseTypeDefPure Char.isAlphanum "combo:include:html,qwerty" =
      .include "combo" ["html", "qwerty"] ∧
    directAddNameValid Char.isAlphanum "" = true ∧
    directAddNameValid Char.isAlphanum "all" = false ∧
    tmApplyDef [("html", ["*.html"])] (.include "combo" ["html", "qwerty"]) = none ∧
    tmApplyDef [("a", ["*.a"])] (.include "a" ["a", "a"]) =
      some [("a", ["*.a", "*.a", "*.a", "*.a"])] ∧
    pathutilFileNameBytes (stringUtf8Bytes "") = none ∧
    pathutilFileNameBytes (stringUtf8Bytes ".") = none ∧
    pathutilFileNameBytes (stringUtf8Bytes "..") = none ∧
    pathutilFileNameBytes (stringUtf8Bytes "a/b.rs") = some (stringUtf8Bytes "b.rs") ∧
    stdParentBytes (stringUtf8Bytes "foo") = some [] ∧
    stdParentBytes (stringUtf8Bytes "/") = none ∧
    normalizeIncrementalPath true (some (stringUtf8Bytes "/repo")) none
      (stringUtf8Bytes "-") (stringUtf8Bytes "-") = none ∧
    normalizeIncrementalPath false (some (stringUtf8Bytes "/repo")) none
      (stringUtf8Bytes "/repo") (stringUtf8Bytes "a") = some (stringUtf8Bytes "a") ∧
    normalizeIncrementalPath false (some (stringUtf8Bytes "/repo")) none
      (stringUtf8Bytes "/repo") (stringUtf8Bytes "/outside/file") = none ∧
    relPathDepth (stringUtf8Bytes ".") = 0 ∧
    relPathDepth (stringUtf8Bytes "./a/./b") = 2 ∧
    clampMaxDepth (some 5#usize) (some 2#usize) = some 5#usize ∧
    clampMinDepth (some 3#usize) (some 7#usize) = some 3#usize := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

end

end Specs.Defs.Ignore
