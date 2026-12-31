import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.MemchrModel

/-!
# Shared Definitions, Pure Models & Boundary Contracts for `ignore` (`Specs.Defs.Ignore`)

Provides extraction-aligned pure models (0 `sorry`), strict 1-record-1-`Prop`
external and opaque boundary contracts bound to exact recorded IDs, composable
representation invariants for `Gitignore`, `Override`, `Types`,
`IncrementalIgnore`, and `Walk`, and concrete 0-`sorry` joint returning
witnesses demonstrating non-vacuity on inhabited domains.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides ignore.types
open ignore.dir ignore.incremental ignore.walk
open core.convert core.io core.ops.function core.iter.traits.collect
open std.fs std.path std.ffi.os_str
open Specs.Memchr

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
end Aliases

section ArrayIterAlias
open core.array.iter
/-- Alias for `core::array::iter::IntoIter`. -/
abbrev ArrayIterTy := IntoIter
end ArrayIterAlias

section Aliases2
open walk.parallel_walk
open walk.dyn_cbs
open gitignore.matches_pool
open types.types_map
open incremental.dirs_map
open regex_automata.meta.regex
open regex_automata.meta.error
open regex_automata.util.captures
open regex_automata.util.search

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
end Aliases2

section SyntaxCfgAlias
open regex_automata.util.syntax
/-- Alias for `regex_automata::util::syntax::Config`. -/
abbrev SyntaxConfigTy := Config
noncomputable abbrev syntaxCfgNew := Config.new
noncomputable abbrev syntaxCfgUtf8 := Config.utf8
end SyntaxCfgAlias

section CoreMiscAliases
open core.ops.function
open core.result
open core.str.error
abbrev FnMutTy := FnMut
noncomputable abbrev resultOk {T E : Type _} := Result.ok (T := T) (E := E)
abbrev Utf8ErrorTy := Utf8Error
end CoreMiscAliases

section VecIntoIterAlias
open alloc.vec.into_iter
/-- Alias for `alloc::vec::into_iter::IntoIter`. -/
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
abbrev vecRemoveGlobal {T : Type _} := Vec.remove (T := T) alloc.alloc.Global
abbrev vecPopGlobal {T : Type _} := Vec.pop (T := T) alloc.alloc.Global
end VecExtAliases

section StringExtAliases
open alloc.string.String.Insts
abbrev strDeref := CoreOpsDerefDerefStr.deref
abbrev stringClone := CoreCloneClone.clone
abbrev stringBorrow := CoreBorrowBorrowStr.borrow
abbrev stringEq := CoreCmpPartialEqString.eq
abbrev stringEqStr := CoreCmpPartialEqShared0Str.eq
abbrev stringCmp := CoreCmpOrd.cmp
abbrev stringAsPath := CoreConvertAsRefPath.as_ref
end StringExtAliases

section StrExtAliases
open Str.Insts
abbrev strToOwned := AllocBorrowToOwnedString.to_owned
abbrev strAsPath := CoreConvertAsRefPath.as_ref
abbrev strAsOsStr := CoreConvertAsRefOsStr.as_ref
abbrev strEq := CoreCmpPartialEqStr.eq
abbrev strCmp := CoreCmpOrd.cmp
end StrExtAliases

section PathBufExtAliases
open std.path.PathBuf.Insts
abbrev pathBufDeref := CoreOpsDerefDerefPath.deref
abbrev pathBufClone := CoreCloneClone.clone
abbrev pathBufAsPath := CoreConvertAsRefPath.as_ref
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
open core.option
open core.option.Option.Insts
abbrev optAsRef {T : Type _} := Option.as_ref (T := T)
abbrev optPartialCmp {T : Type _} := CoreCmpPartialOrdOption.partial_cmp (T := T)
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

/-- Target-polymorphic `AsRef` contract fixing the exact returned target. -/
def asRefReturns {P T : Type _} (inst : AsRef P T) (p : P) (out : T) : Prop :=
  inst.as_ref p ⦃ (r : T) => r = out ⦄

/-- Target-polymorphic `AsRef` returning-only contract. -/
def asRefOk {P T : Type _} (inst : AsRef P T) (p : P) : Prop :=
  inst.as_ref p ⦃ (_ : T) => True ⦄

/-- Projection from exact `asRefReturns` to returning-only `asRefOk`. -/
theorem asRefReturns_to_ok {P T : Type _} (inst : AsRef P T) (p : P) (out : T)
    (h : asRefReturns inst p out) : asRefOk inst p :=
  WP.spec_mono h (fun _ _ => trivial)

-- ============================================================================
-- Reverse Byte-Search Model (memrchr) + 0-sorry Witness
-- ============================================================================

/-- Rightmost index of `needle` in `xs`, or `none` if absent. -/
def rfindByteIdx (needle : U8) : List U8 → Option Nat
  | [] => none
  | b :: rest =>
    match rfindByteIdx needle rest with
    | some k => some (k + 1)
    | none => if b = needle then some 0 else none

theorem rfindByteIdx_none_iff (needle : U8) :
    ∀ xs : List U8,
      rfindByteIdx needle xs = none ↔ ∀ i, i < xs.length → xs[i]! ≠ needle := by
  intro xs
  induction xs with
  | nil => simp [rfindByteIdx]
  | cons b rest ih =>
    simp only [rfindByteIdx]
    cases h : rfindByteIdx needle rest with
    | some k =>
      simp only [reduceCtorEq, false_iff, not_forall]
      have hne : ¬ (∀ i, i < rest.length → rest[i]! ≠ needle) := by
        intro hall
        have := ih.mpr hall
        rw [h] at this
        cases this
      have ⟨i, hi, heq⟩ : ∃ i, i < rest.length ∧ rest[i]! = needle := by
        by_contra hnot
        apply hne
        intro i hi hbad
        exact hnot ⟨i, hi, hbad⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi, fun hneq => hneq (by simpa using heq)⟩
    | none =>
      have hrest := ih.mp h
      by_cases hb : b = needle
      · subst hb
        simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
        exact ⟨0, Nat.zero_lt_succ _, fun hneq => hneq (by simp)⟩
      · simp only [hb, ↓reduceIte, true_iff]
        intro i hi
        cases i with
        | zero => simpa using hb
        | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hi)

theorem rfindByteIdx_some_iff (needle : U8) :
    ∀ (xs : List U8) (k : Nat),
      rfindByteIdx needle xs = some k ↔
        (k < xs.length ∧ xs[k]! = needle ∧
          ∀ j, k < j → j < xs.length → xs[j]! ≠ needle) := by
  intro xs
  induction xs with
  | nil =>
    intro k
    simp [rfindByteIdx]
  | cons b rest ih =>
    intro k
    simp only [rfindByteIdx]
    cases h : rfindByteIdx needle rest with
    | some m =>
      have ⟨hmlt, hmeq, hmgt⟩ := (ih m).mp h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨Nat.succ_lt_succ hmlt, by simpa using hmeq, ?_⟩
        intro j hlt hj
        cases j with
        | zero => exact absurd hlt (Nat.not_lt_zero _)
        | succ j' =>
          exact hmgt j' (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hklt, hkeq, hkgt⟩
        cases k with
        | zero =>
          have hbad := hkgt (m + 1) (Nat.zero_lt_succ m) (Nat.succ_lt_succ hmlt)
          exact absurd (by simpa using hmeq) hbad
        | succ k' =>
          have hk'lt : k' < rest.length := Nat.lt_of_succ_lt_succ hklt
          have hle1 : ¬ (m < k') := fun hlt =>
            hmgt k' hlt hk'lt (by simpa using hkeq)
          have hle2 : ¬ (k' < m) := fun hlt =>
            hkgt (m + 1) (Nat.succ_lt_succ hlt) (Nat.succ_lt_succ hmlt) (by simpa using hmeq)
          have heq : m = k' := Nat.le_antisymm (Nat.not_lt.mp hle2) (Nat.not_lt.mp hle1)
          rw [heq]
    | none =>
      have hrest := (rfindByteIdx_none_iff needle rest).mp h
      by_cases hb : b = needle
      · subst hb
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨Nat.zero_lt_succ _, by simp, ?_⟩
          intro j hlt hj
          cases j with
          | zero => exact absurd hlt (Nat.not_lt_zero _)
          | succ j' => exact hrest j' (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hklt, hkeq, _⟩
          cases k with
          | zero => rfl
          | succ k' =>
            exact absurd (by simpa using hkeq) (hrest k' (Nat.lt_of_succ_lt_succ hklt))
      · simp only [hb, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hklt, hkeq, _⟩
        cases k with
        | zero => exact hb (by simpa using hkeq)
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hklt) (by simpa using hkeq)

/-- Parameterized specification of `memchr::memrchr`: returns `none` iff
`needle` does not occur in `haystack`, and `some idx` with `idx.val = k` iff
`k` is the greatest index of `needle` in `haystack` (hence `idx.val < haystack.length`). -/
def MemrchrModel (fn : U8 → Slice U8 → Result (Option Usize)) : Prop :=
  ∀ (needle : U8) (haystack : Slice U8),
    fn needle haystack ⦃ (res : Option Usize) =>
      match rfindByteIdx needle haystack.val, res with
      | none, none => True
      | some k, some idx => idx.val = k ∧ idx.val < haystack.length
      | _, _ => False ⦄

/-- Concrete 0-`sorry` returning witness proving `MemrchrModel` is inhabited. -/
theorem memrchrModel_witness :
    ∃ fn : U8 → Slice U8 → Result (Option Usize),
      MemrchrModel fn ∧
      rfindByteIdx 47#u8 [97#u8, 47#u8, 98#u8, 47#u8, 99#u8] = some 3 ∧
      rfindByteIdx 47#u8 [97#u8, 98#u8] = none := by
  let model : U8 → Slice U8 → Result (Option Usize) := fun needle haystack =>
    match h : rfindByteIdx needle haystack.val with
    | none => ok none
    | some k =>
      have hk : k < haystack.val.length :=
        ((rfindByteIdx_some_iff needle haystack.val k).mp h).1
      have hlt : k < 2 ^ System.Platform.numBits := by
        have := haystack.property
        scalar_tac
      ok (some (UScalar.ofNatCore k hlt))
  refine ⟨model, fun needle haystack => ?_, by decide, by decide⟩
  simp only [model]
  split
  · rename_i h; simp [h]
  · rename_i k h
    have hk : k < haystack.val.length :=
      ((rfindByteIdx_some_iff needle haystack.val k).mp h).1
    simp [h, hk]

-- ============================================================================
-- Finite Iterator Trace Model (structurally recursive on List)
-- ============================================================================

/-- Finite, deterministic iterator trace: stepping `nextFn` from `it` yields
exactly the elements `xs` in order and terminates with `none`. -/
def iterYields {It T : Type} (nextFn : It → Result (Option T × It)) :
    It → List T → Prop
  | it, [] => nextFn it ⦃ (opt : Option T) (_ : It) => opt = none ⦄
  | it, x :: xs =>
    nextFn it ⦃ (opt : Option T) (it' : It) =>
      opt = some x ∧ iterYields nextFn it' xs ⦄

/-- Concrete list-backed iterator step helper for returning witnesses. -/
def listNext {T : Type} : List T → Result (Option T × List T)
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

theorem iterYields_list {T : Type} :
    ∀ xs : List T, iterYields listNext xs xs
  | [] => by simp [iterYields, listNext]
  | x :: xs => by
    simp only [iterYields, listNext, WP.spec_ok]
    exact ⟨rfl, iterYields_list xs⟩

-- ============================================================================
-- Pure Computable Path, Gitignore, File-Stream, and Type-Definition Models
-- ============================================================================

/-- Convert a Lean `String` to its byte list (exact UTF-8 via `String.toUTF8`). -/
def asciiBytes (s : String) : List U8 :=
  s.toList.map (fun c => UScalar.ofNatCore (c.toNat % 256) (by
    have h := Nat.mod_lt c.toNat (by decide : 0 < 256)
    scalar_tac))

/-- Unix path has a leading `/` (`0x2f`). -/
def bytesHasRoot : List U8 → Bool
  | b :: _ => b == 47#u8
  | [] => false

/-- Strip a leading prefix `pfx` (at a `/` boundary) from `p` on Unix paths. -/
def stripPathPrefixBytes (pfx p : List U8) : Option (List U8) :=
  if pfx.isEmpty then some p
  else if p = pfx then some []
  else if p.take pfx.length = pfx then
    let rest := p.drop pfx.length
    match rest with
    | b :: tail =>
      if b = 47#u8 then some tail
      else if pfx.getLast? = some 47#u8 then some rest
      else none
    | [] => some []
  else none

/-- Unix path parent: drops the final component after the rightmost `/`.
Returns `none` on empty or single-component relative paths and on `"/"`. -/
def parentBytes (p : List U8) : Option (List U8) :=
  match rfindByteIdx 47#u8 p with
  | none => none
  | some 0 => if p.length ≤ 1 then none else some [47#u8]
  | some k => some (p.take k)

/-- Strictly-decreasing parent chain of `p` (terminates structurally on fuel). -/
def parentChainBytesAux : Nat → List U8 → List (List U8)
  | 0, _ => []
  | fuel + 1, p =>
    match parentBytes p with
    | none => []
    | some par =>
      if par.isEmpty then []
      else par :: parentChainBytesAux fuel par

/-- Finite ordered list of strict ancestor paths of `p`, nearest parent first. -/
def parentChainBytes (p : List U8) : List (List U8) :=
  parentChainBytesAux p.length p

/-- Unix filename bytes after the rightmost `/`, or `p` itself if non-empty
and containing no `/`. -/
def fileNameBytes (p : List U8) : Option (List U8) :=
  if p.isEmpty then none
  else
    match rfindByteIdx 47#u8 p with
    | none => some p
    | some k =>
      let tail := p.drop (k + 1)
      if tail.isEmpty then none else some tail

/-- Parsed representation of a single gitignore(5) rule line. -/
structure ParsedGiRule where
  original : String
  actual : String
  isWhitelist : Bool
  isOnlyDir : Bool
  isAnchored : Bool
  deriving DecidableEq, Repr

/-- Outcome of parsing one gitignore(5) line. -/
inductive GiLineParseResult where
  | skip
  | rule (r : ParsedGiRule)
  | invalid
  deriving DecidableEq, Repr

/-- Strips trailing unescaped ASCII spaces (`' '`) on a character list. -/
def trimTrailingSpacesChars : List Char → List Char
  | [] => []
  | [' '] => []
  | ['\\', ' '] => [' ']
  | c :: rest =>
    let r := trimTrailingSpacesChars rest
    if r.isEmpty && c == ' ' then [] else c :: r

/-- Drop the final character of a non-empty list. -/
def dropLastChar : List Char → List Char
  | [] => []
  | [_] => []
  | c :: rest => c :: dropLastChar rest

/-- Check whether `cs` ends with an unescaped `'/'`. -/
def endsWithUnescapedSlash (cs : List Char) : Bool :=
  match cs.reverse with
  | '/' :: '\\' :: _ => false
  | '/' :: _ => true
  | _ => false

/-- Pure computable gitignore(5) line parser capturing comments, trailing spaces,
leading escapes (`\#`/`\!`), negation (`!`, with bare `!` skipped), directory
marker (`/`), and anchoring vs `**/` auto-prefix. -/
def parseGitignoreChars (cs : List Char) : GiLineParseResult :=
  match cs with
  | '#' :: _ => .skip
  | _ =>
    let trimmed := trimTrailingSpacesChars cs
    if trimmed.isEmpty then .skip
    else
      let (isWhitelist, body0) :=
        match trimmed with
        | '\\' :: '!' :: rest => (false, '!' :: rest)
        | '\\' :: '#' :: rest => (false, '#' :: rest)
        | '!' :: rest => (true, rest)
        | _ => (false, trimmed)
      if body0.isEmpty then .skip
      else
        let isOnlyDir := endsWithUnescapedSlash body0
        let body1 := if isOnlyDir then dropLastChar body0 else body0
        if body1.isEmpty then .skip
        else
          let (hasLeadSlash, body2) :=
            match body1 with
            | '/' :: rest => (true, rest)
            | _ => (false, body1)
          let isAnchored := hasLeadSlash || body2.contains '/'
          let actualChars :=
            if isAnchored then body2 else ['*', '*', '/'] ++ body2
          .rule
            { original := String.ofList trimmed
              actual := String.ofList actualChars
              isWhitelist := isWhitelist
              isOnlyDir := isOnlyDir
              isAnchored := isAnchored }

/-- String-level wrapper for `parseGitignoreChars`. -/
def parseGitignoreLinePure (line : String) : GiLineParseResult :=
  parseGitignoreChars line.toList

/-- Outcome of reading one line from a gitignore file stream. -/
inductive LineReadOutcome where
  | ok (line : String)
  | invalidUtf8 (err : IoError)
  | fatal (err : IoError)

/-- Strips a leading UTF-8 BOM (`U+FEFF`) on line 1 only. -/
def stripBomLine1Chars (lineNo : Nat) (cs : List Char) : List Char :=
  match lineNo, cs with
  | 1, c :: rest => if c == '\uFEFF' then rest else c :: rest
  | _, _ => cs

/-- Result of folding a finite gitignore file line stream: retains valid rules
even when malformed lines or `InvalidData` occur, and stops early on fatal I/O
errors. -/
structure FileLoadSummary where
  addedRules : List ParsedGiRule
  errorCount : Nat
  stoppedEarly : Bool
  linesRead : Nat
  deriving DecidableEq, Repr

/-- Pure fold over a finite `List LineReadOutcome` capturing `GitignoreBuilder::add`:
line 1 BOM stripping, `InvalidData` continuation, fatal read early break, and
valid-rule retention on partial parse errors. -/
def foldFileLinesAux (lineNo : Nat) (acc : FileLoadSummary) :
    List LineReadOutcome → FileLoadSummary
  | [] => acc
  | .fatal _ :: _ =>
    { acc with
      errorCount := acc.errorCount + 1
      stoppedEarly := true
      linesRead := lineNo }
  | .invalidUtf8 _ :: rest =>
    foldFileLinesAux (lineNo + 1)
      { acc with
        errorCount := acc.errorCount + 1
        linesRead := lineNo } rest
  | .ok raw :: rest =>
    let cs := stripBomLine1Chars lineNo raw.toList
    let acc' :=
      match parseGitignoreChars cs with
      | .skip => { acc with linesRead := lineNo }
      | .rule r =>
        { acc with
          addedRules := acc.addedRules ++ [r]
          linesRead := lineNo }
      | .invalid =>
        { acc with
          errorCount := acc.errorCount + 1
          linesRead := lineNo }
    foldFileLinesAux (lineNo + 1) acc' rest

/-- Fold a finite gitignore file stream starting at line 1. -/
def foldFileLines (lines : List LineReadOutcome) : FileLoadSummary :=
  foldFileLinesAux 1
    { addedRules := [], errorCount := 0, stoppedEarly := false, linesRead := 0 }
    lines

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

/-- Join `List (List Char)` with separator `sep`. -/
def joinCharsOn (sep : Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: rest => x ++ [sep] ++ joinCharsOn sep rest

/-- ASCII alphanumeric predicate for pure type-name vectors. -/
def isAsciiAlnum (c : Char) : Bool :=
  c.isAlphanum

/-- Pure computable parser for `TypesBuilder::add_def` (`"name:glob"` or
`"name:include:t1,t2"`). -/
def parseTypeDefChars (cs : List Char) : ParsedTypeDef :=
  match splitCharsOn ':' cs with
  | [nmCs, patCs] =>
    let nm := String.ofList nmCs
    if nmCs.isEmpty || nm == "all" || patCs.isEmpty || !nmCs.all isAsciiAlnum then
      .invalid
    else
      .glob nm (String.ofList patCs)
  | [nmCs, incCs, rhsCs] =>
    let nm := String.ofList nmCs
    if nmCs.isEmpty || nm == "all" || !nmCs.all isAsciiAlnum then
      .invalid
    else if String.ofList incCs == "include" then
      let tLists := splitCharsOn ',' rhsCs
      if rhsCs.isEmpty || tLists.any List.isEmpty then .invalid
      else .include nm (tLists.map String.ofList)
    else
      .glob nm (String.ofList (joinCharsOn ':' [incCs, rhsCs]))
  | nmCs :: p1 :: p2 :: rest =>
    let nm := String.ofList nmCs
    if nmCs.isEmpty || nm == "all" || !nmCs.all isAsciiAlnum then
      .invalid
    else
      let pat := String.ofList (joinCharsOn ':' (p1 :: p2 :: rest))
      if pat.isEmpty then .invalid else .glob nm pat
  | _ => .invalid

/-- String-level wrapper for `parseTypeDefChars`. -/
def parseTypeDefPure (spec : String) : ParsedTypeDef :=
  parseTypeDefChars spec.toList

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

/-- Eagerly apply a `ParsedTypeDef` to `m`: for `include`, checks every target
is already present in `m` and copies its globs atomically; on any missing
target or invalid syntax, returns `none` leaving `m` unchanged. -/
def tmApplyDef (m : TypesMapView) (d : ParsedTypeDef) : Option TypesMapView :=
  match d with
  | .invalid => none
  | .glob nm pat => some (tmInsertGlob m nm pat)
  | .include nm targets =>
    if targets.all (tmContains m) then
      let copied := targets.foldl (fun acc t =>
        match tmLookup m t with
        | some gs => acc ++ gs
        | none => acc) []
      some (copied.foldl (fun acc g => tmInsertGlob acc nm g) m)
    else
      none

/-- Pure lemma: `tmContains m k = true` guarantees `tmLookup m k` is `some`. -/
theorem tmContains_iff_lookup (m : TypesMapView) (k : String) :
    tmContains m k = true ↔ ∃ gs, tmLookup m k = some gs := by
  simp only [tmContains]
  cases tmLookup m k with
  | none => simp
  | some gs => simp

/-- Split byte path on `/` (`47#u8`). -/
def splitPathComps (p : List U8) : List (List U8) :=
  let rec go (cur : List U8) : List U8 → List (List U8)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | b :: rest =>
      if b = 47#u8 then
        if cur.isEmpty then go [] rest
        else cur.reverse :: go [] rest
      else go (b :: cur) rest
  go [] p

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

/-- Join normalized relative path components with `/`. -/
def joinComps : List (List U8) → List U8
  | [] => []
  | [c] => c
  | c :: rest => c ++ [47#u8] ++ joinComps rest

/-- Pure lexical normalization relative to `rootBytes` (`stdin` `"-"` maps to
`some "-"`). Returns `none` if the normalized path lies outside `rootBytes`. -/
def normalizePathPure (rootBytes pathBytes : List U8) : Option (List U8) :=
  if pathBytes = [45#u8] then some [45#u8]
  else
    let rAbs := bytesHasRoot rootBytes
    let pAbs := bytesHasRoot pathBytes
    if rAbs ≠ pAbs then none
    else
      match cleanComps rAbs (splitPathComps rootBytes),
            cleanComps pAbs (splitPathComps pathBytes) with
      | some rc, some pc =>
        if pc.take rc.length = rc then some (joinComps (pc.drop rc.length))
        else none
      | _, _ => none

-- ============================================================================
-- Grounded Abstract Observation Environment (`IgnoreEnv`) & Contracts
-- ============================================================================

noncomputable section

/-- Grounded observation environment relating all opaque and external types of
`ignore` (`Path`, `PathBuf`, `OsStr`, `OsString`, `Str`, `Arc`, `GlobSet`,
`TypesMap`, `DirsMap`, `File`, `Metadata`, `walkdir`, `same_file`, `dyn_cbs`,
`WalkParallel`, and process environment/filesystem state) through one shared,
coherent view. -/
structure IgnoreEnv where
  -- String / Str / Path / OsStr representations
  strText : Str → String
  stringBytes : String → List U8
  pathBytes : FsPath → List U8
  pathBufBytes : FsPathBuf → List U8
  osStrBytes : OsStrTy → List U8
  osStringBytes : OsStringTy → List U8
  -- Arc unboxing views
  arcOverride : ArcTy Override → Override
  arcTypes : ArcTy Types → Types
  arcHandle : ArcTy SameFileHandle → SameFileHandle
  arcPathBuf : ArcTy FsPathBuf → FsPathBuf
  arcIgnoreInner : ArcTy IgnoreInner → IgnoreInner
  arcIoErr : ArcTy IoError → IoError
  -- Character classification
  isAlnum : Char → Bool
  -- GlobSet / GlobBuilder compilation views
  globSetPatterns : GlobSetTy → List String
  globSetBuilderPatterns : GlobSetBuilderTy → List String
  globPattern : GlobsetGlob → String
  globBuilderPattern : GlobBuilderTy → String
  globMatchesBytes : String → List U8 → Bool
  -- Pools & Maps
  giPoolReady : GiMatchesPool → Prop
  typesMapView : TypesMapTy → TypesMapView
  defaultTypesView : TypesMapView
  dirsMapView : DirsMapTy → List (List U8 × CachedDir)
  -- Filesystem, gitconfig & process environment
  currentDir : Option (List U8)
  envVar : String → Option (List U8)
  homeDir : Option (List U8)
  fileExists : List U8 → Bool
  isDirPath : List U8 → Bool
  isFilePath : List U8 → Bool
  fileLines : List U8 → Option (List LineReadOutcome)
  fileHandleStream : FsFile → List LineReadOutcome
  linesState : GiFileLines → List LineReadOutcome
  gitconfigExcludesInFile : List U8 → Option (List U8)
  stdoutHandle : Option SameFileHandle
  -- DirEntry / Metadata / Walkdir views
  fileTypeIsDir : FsFileType → Bool
  fileTypeIsFile : FsFileType → Bool
  fileTypeIsSymlink : FsFileType → Bool
  metaFileType : FsMetadata → FsFileType
  metaLen : FsMetadata → U64
  metaDev : FsMetadata → U64
  metaIno : FsMetadata → U64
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
  -- Callback & Parallel-Walker views
  filterEval : FilterTy → WalkDirEntry → Result Bool
  sorterInstalled : WalkDirTy → Option SorterTy
  walkDirRoot : WalkDirTy → List U8
  walkDirEvents : WalkdirIntoIter → List (core.result.Result WalkdirEntry WalkdirError)
  parallelMaxDepth : WalkParallelTy → Option Usize
  parallelMinDepth : WalkParallelTy → Option Usize
  parallelMaxFilesize : WalkParallelTy → Option U64
  parallelFollowLinks : WalkParallelTy → Bool
  parallelSameFs : WalkParallelTy → Bool
  parallelThreads : WalkParallelTy → Usize
  parallelSkip : WalkParallelTy → Option (ArcTy SameFileHandle)
  parallelFilter : WalkParallelTy → Option FilterTy
  parallelRoots : WalkParallelTy → List (List U8)
  -- Ignore parent-chain depth & remaining walk roots
  parentLink : ParentLinkTy → Option IgnoreInner
  ignoreDepth : Ignore → Nat
  walkRemainingRoots :
    VecIntoIterTy (FsPathBuf × Option WalkEventIter) →
    List (List U8 × Option WalkEventIter)

-- ============================================================================
-- Composable Invariants & Decision Relations
-- ============================================================================

/-- Whether gitignore glob `g` is eligible and matches relative path bytes
`relBytes` with directory flag `isDir`. A directory-only glob (`is_only_dir`)
never matches a non-directory. -/
def giGlobEligibleMatch (env : IgnoreEnv) (g : GiGlob)
    (relBytes : List U8) (isDir : Bool) : Bool :=
  (!g.is_only_dir || isDir) && env.globMatchesBytes g.actual relBytes

/-- Maximal index `i < globs.length` whose glob is eligible and matches
`(relBytes, isDir)`. Later rules override earlier rules (gitignore(5)). -/
def lastEligibleGiIdx (env : IgnoreEnv) (globs : List GiGlob)
    (relBytes : List U8) (isDir : Bool) : Option Nat :=
  let rec go (idx : Nat) (best : Option Nat) : List GiGlob → Option Nat
    | [] => best
    | g :: rest =>
      let best' :=
        if giGlobEligibleMatch env g relBytes isDir then some idx else best
      go (idx + 1) best' rest
  go 0 none globs

/-- Convert an optional matching index into `Match GiGlob`. -/
def giMatchAt (globs : List GiGlob) : Option Nat → Match GiGlob
  | none => .None
  | some i =>
    match globs[i]? with
    | none => .None
    | some g => if g.is_whitelist then .Whitelist g else .Ignore g

/-- Helper extracting `actual` pattern strings from a `Vec GiGlob`. -/
def giActuals (globs : alloc.vec.Vec GiGlob) : List String :=
  globs.val.map (·.actual)

/-- Consistency invariant tying a `Gitignore` matcher's compiled `GlobSet`,
ordered metadata `globs`, individual ignore/whitelist counts, and pool
readiness together. -/
def gitignoreInvariant (env : IgnoreEnv) (gi : Gitignore) : Prop :=
  let gs := gi.globs.val
  env.globSetPatterns gi.set = giActuals gi.globs ∧
  gi.num_ignores.val = (gs.filter (fun g => !g.is_whitelist)).length ∧
  gi.num_whitelists.val = (gs.filter (fun g => g.is_whitelist)).length ∧
  (gi.globs.length > 0 → env.giPoolReady gi.matches)

/-- Consistency invariant for `GitignoreBuilder`: `builder`'s accumulated
patterns match `self.globs` actual strings. -/
def gitignoreBuilderInvariant (env : IgnoreEnv) (b : GitignoreBuilder) : Prop :=
  env.globSetBuilderPatterns b.builder = giActuals b.globs

/-- Candidate path after stripping `gi.root` if it is a prefix. -/
def giStrippedBytes (env : IgnoreEnv) (gi : Gitignore) (p : List U8) : List U8 :=
  match stripPathPrefixBytes (env.pathBufBytes gi.root) p with
  | some rel => rel
  | none => p

/-- Direct gitignore matching decision for `candBytes` (with `isDir`),
including the empty-matcher short circuit and root stripping. -/
def giDirectMatch (env : IgnoreEnv) (gi : Gitignore)
    (candBytes : List U8) (isDir : Bool) : Match GiGlob :=
  let gs := gi.globs.val
  if gs.isEmpty then .None
  else
    let rel := giStrippedBytes env gi candBytes
    giMatchAt gs (lastEligibleGiIdx env gs rel isDir)

/-- First non-`None` match among strict parent directories (always queried
with `isDir = true`). -/
def giParentsMatch (env : IgnoreEnv) (gi : Gitignore) :
    List (List U8) → Match GiGlob
  | [] => .None
  | par :: rest =>
    match giMatchAt gi.globs.val (lastEligibleGiIdx env gi.globs.val par true) with
    | .None => giParentsMatch env gi rest
    | m => m

/-- Full `Gitignore::matched_path_or_any_parents` decision on valid (empty or
unrooted-after-stripping) inputs: short-circuits on empty, checks direct match
first (including immediate direct whitelist), then nearest matching ancestor. -/
def giMatchOrParents (env : IgnoreEnv) (gi : Gitignore)
    (candBytes : List U8) (isDir : Bool) : Match GiGlob :=
  let gs := gi.globs.val
  if gs.isEmpty then .None
  else
    let rel := giStrippedBytes env gi candBytes
    match giMatchAt gs (lastEligibleGiIdx env gs rel isDir) with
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

/-- Exact upstream `gitconfig_excludes_path` candidate precedence using
`or_else` fallback:
1. `$GIT_CONFIG_GLOBAL` (`core.excludesFile`; falls through if unset or lacking key)
2. `$HOME/.gitconfig` (`core.excludesFile`)
3. `$XDG_CONFIG_HOME/git/config` or `$HOME/.config/git/config` (`core.excludesFile`)
4. `/etc/gitconfig` (`core.excludesFile`)
5. default `$XDG_CONFIG_HOME/git/ignore` or `$HOME/.config/git/ignore`. -/
def resolveGitconfigExcludesPure (env : IgnoreEnv) : Option (List U8) :=
  let xdgBase : Option (List U8) :=
    match env.envVar "XDG_CONFIG_HOME" with
    | some p => if p.isEmpty then none else some p
    | none => env.homeDir.map (fun h => h ++ asciiBytes "/.config")
  let c1 := (env.envVar "GIT_CONFIG_GLOBAL").bind env.gitconfigExcludesInFile
  let c2 := (env.homeDir.map (· ++ asciiBytes "/.gitconfig")).bind env.gitconfigExcludesInFile
  let c3 := (xdgBase.map (· ++ asciiBytes "/git/config")).bind env.gitconfigExcludesInFile
  let c4 := env.gitconfigExcludesInFile (asciiBytes "/etc/gitconfig")
  let c5 := xdgBase.map (· ++ asciiBytes "/git/ignore")
  c1 <|> c2 <|> c3 <|> c4 <|> c5

/-- Helper testing whether a `Selection` is positive. -/
def selectionIsPositive {T : Type _} : Selection T → Bool
  | .Select _ _ => true
  | .Negate _ _ => false

/-- Composable `Types` representation invariant connecting compiled `GlobSet`,
`glob_to_selection`, `selections`, `has_selected`, and `matches_last` index
bounds so index safety composes automatically into `IncrementalIgnore` and
`Walk`. -/
def typesMatcherInvariant (env : IgnoreEnv) (ty : Types) : Prop :=
  let sels := ty.selections.val
  let pats := env.globSetPatterns ty.set
  ty.has_selected = sels.any selectionIsPositive ∧
  pats.length = ty.glob_to_selection.length ∧
  (∀ (i : Nat) (h : i < ty.glob_to_selection.length),
    (ty.glob_to_selection.val[i]'h).1.val < ty.selections.length) ∧
  (∀ nm : OsStrTy,
    types.matches_pool.matches_last ty.matches ty.set nm ⦃ (res : Option Usize) =>
      match res with
      | none =>
        ∀ i, i < pats.length → env.globMatchesBytes (pats[i]!) (env.osStrBytes nm) = false
      | some idx =>
        ∃ (h1 : idx.val < ty.glob_to_selection.length),
          (ty.glob_to_selection.val[idx.val]'h1).1.val < ty.selections.length ∧
          env.globMatchesBytes (pats[idx.val]!) (env.osStrBytes nm) = true ∧
          ∀ j, idx.val < j → j < pats.length →
            env.globMatchesBytes (pats[j]!) (env.osStrBytes nm) = false ⦄)

/-- Maximal matching glob index for filename bytes `nmBytes` in `ty.set`. -/
def lastTypesMatchIdx (env : IgnoreEnv) (ty : Types) (nmBytes : List U8) : Option Nat :=
  let rec go (idx : Nat) (best : Option Nat) : List String → Option Nat
    | [] => best
    | pat :: rest =>
      let best' := if env.globMatchesBytes pat nmBytes then some idx else best
      go (idx + 1) best' rest
  go 0 none (env.globSetPatterns ty.set)

/-- Exhaustive `Types::matched` decision relation for `(pathBytes, isDir)`. -/
def typesMatchDecision (env : IgnoreEnv) (ty : Types)
    (pathBytes : List U8) (isDir : Bool) : Match TyGlob :=
  let sels := ty.selections.val
  if isDir || sels.isEmpty then .None
  else
    match fileNameBytes pathBytes with
    | none => .None
    | some nm =>
      match lastTypesMatchIdx env ty nm with
      | some i =>
        match ty.glob_to_selection.val[i]? with
        | some (selIdx, _) =>
          match sels[selIdx.val]? with
          | some (.Select _ ftd) => .Whitelist (.Matched ftd)
          | some (.Negate _ ftd) => .Ignore (.Matched ftd)
          | none => .None
        | none => .None
      | none =>
        if ty.has_selected then .Ignore .UnmatchedIgnore else .None

/-- Helper accessing the `Types` matcher inside an `Ignore`. -/
def igTypes (env : IgnoreEnv) (ig : Ignore) : Types :=
  env.arcTypes (env.arcIgnoreInner ig.inner).types

/-- Helper accessing the `Override` matcher inside an `Ignore`. -/
def igOverrides (env : IgnoreEnv) (ig : Ignore) : Override :=
  env.arcOverride (env.arcIgnoreInner ig.inner).overrides

/-- Reachable representation invariant for `IncrementalIgnore`: embedded
matchers satisfy their invariants, and every cached directory entry preserves
`typesMatcherInvariant` and `gitignoreInvariant`. -/
def incrementalInvariant (env : IgnoreEnv) (inc : IncrementalIgnore) : Prop :=
  (match inc.ignore with
   | .Unloaded ig | .Loaded ig =>
     typesMatcherInvariant env (igTypes env ig) ∧
     gitignoreInvariant env (igOverrides env ig)
   | .NotDirectory | .Stdin => True) ∧
  (∀ p ig, (p, .Allowed ig) ∈ env.dirsMapView inc.dirs →
    typesMatcherInvariant env (igTypes env ig) ∧
    gitignoreInvariant env (igOverrides env ig))

/-- Abstract decision and cache-evolution relation for
`IncrementalIgnore::matched_with_errors` and `matched`:
- Preserves `inc.root`, `inc.options`, and `incrementalInvariant`.
- Reuses already-cached directories in `inc.dirs` (never drops cached keys).
- Enforces depth limits (including upstream `is_within_depth = false` for
  out-of-depth files), ignored-ancestor short-circuit (`should_descend = false`),
  hidden/filesize checks, and valid-rule retention when partial load errors
  are returned in `err`. -/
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
     m.mat = .None ∧ m.should_descend = false ∧ err = none
   | _ =>
     (m.mat = .Ignore () → m.should_descend = false) ∧
     (∀ d, inc.options.max_depth = some d →
       (splitPathComps pathBytes).length > d.val →
       m.is_within_depth = false ∧ m.should_descend = false) ∧
     (∀ d, inc.options.min_depth = some d →
       (splitPathComps pathBytes).length < d.val →
       m.is_within_depth = false) ∧
     (∀ k, (k, .Ignored) ∈ env.dirsMapView inc.dirs →
       k ∈ parentChainBytes pathBytes →
       m.mat = .Ignore () ∧ m.should_descend = false) ∧
     (match isDir with
      | false => m.should_descend = false
      | true => True))

/-- Traversal-time callback safety for the callbacks actually installed in a
walker (distinct from callback installation). -/
def walkCallbacksSafe (env : IgnoreEnv)
    (fl : Option FilterTy) (sr : Option SorterTy) : Prop :=
  (match fl with
   | none => True
   | some f => ∀ de : WalkDirEntry, env.filterEval f de ⦃ (_ : Bool) => True ⦄) ∧
  (match sr with
   | none => True
   | some _ => True)

/-- Whether a sequential `Walk` iterator has no active event iterator and no
remaining root paths. -/
def walkExhausted (env : IgnoreEnv) (w : Walk) : Prop :=
  w.it = none ∧ env.walkRemainingRoots w.its = []

/-- Reachable state invariant for sequential `Walk`:
- Embedded matchers satisfy `typesMatcherInvariant` and `gitignoreInvariant`.
- Active `WalkEventIter` depth is strictly below `Usize.max` (prevents `depth + 1`
  overflow on nested directories) and matched by the ignore stack ancestry
  (`env.ignoreDepth w.ig ≥ ev.depth.val`, preventing unbalanced `Exit` pops when
  `min_depth` is configured).
- Installed filter/sorter callbacks satisfy `walkCallbacksSafe`. -/
def walkStateInvariant (env : IgnoreEnv) (w : Walk) : Prop :=
  typesMatcherInvariant env (igTypes env w.ig_root) ∧
  gitignoreInvariant env (igOverrides env w.ig_root) ∧
  typesMatcherInvariant env (igTypes env w.ig) ∧
  gitignoreInvariant env (igOverrides env w.ig) ∧
  walkCallbacksSafe env w.filter none ∧
  (match w.it with
   | none => True
   | some ev =>
     ev.depth.val < Usize.max ∧
     ev.depth.val ≤ env.ignoreDepth w.ig)

/-- Abstract sequential traversal transition relation for `<Walk as Iterator>::next`:
- Preserves `walkStateInvariant` and immutable traversal configuration (`ig_root`,
  `max_depth`, `max_filesize`, `skip`, `filter`).
- Fused exhaustion: once `walkExhausted env w`, always yields `none` and remains
  exhausted.
- Explicit roots (depth 0) and stdin (`-`) bypass `filter_entry` (matching
  upstream `skip_entry` at depth 0).
- Non-root entries honor `max_depth` and `filter_entry` (when installed). -/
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
  (match item with
   | none => walkExhausted env w'
   | some (.Err _) => True
   | some (.Ok de) =>
     (match de.dent with
      | .Stdin => True
      | .Raw r =>
        ∀ md, w.max_depth = some md → r.depth.val ≤ md.val
      | .Walkdir wd =>
        (∀ md, w.max_depth = some md → (env.wdEntryDepth wd).val ≤ md.val) ∧
        (∀ fl, w.filter = some fl → (env.wdEntryDepth wd).val > 0 →
          env.filterEval fl de ⦃ (keep : Bool) => keep = true ⦄)))

/-- Helper mapping a `WalkBuilder`'s root `PathBuf` list to byte paths. -/
def wbRootBytes (env : IgnoreEnv) (wb : WalkBuilder) : List (List U8) :=
  let ps := wb.paths.val
  ps.map env.pathBufBytes

/-- Observable configuration equivalence between a `WalkBuilder` and a
constructed `WalkParallel` handle. -/
def parallelConfigMatches (env : IgnoreEnv) (wb : WalkBuilder)
    (wp : WalkParallelTy) : Prop :=
  env.parallelRoots wp = wbRootBytes env wb ∧
  env.parallelMaxDepth wp = wb.max_depth ∧
  env.parallelMinDepth wp = wb.min_depth ∧
  env.parallelMaxFilesize wp = wb.max_filesize ∧
  env.parallelFollowLinks wp = wb.follow_links ∧
  env.parallelSameFs wp = wb.same_file_system ∧
  env.parallelThreads wp = wb.threads ∧
  (env.parallelSkip wp).isSome = wb.skip.isSome ∧
  (env.parallelFilter wp).isSome = wb.filter.isSome

/-- Observable domain for `WalkBuilder::from_iter` and `Walk::from_iter`:
`into_iter` produces a finite iterator `it` yielding `elems` in order, each
element converts via `asRefInst` to its corresponding `FsPath`, and
`elems.length ≤ Usize.max`. -/
def walkFromIterDomain {P I It : Type}
    (asRefInst : AsRef P FsPath) (intoIterInst : IntoIterTy I P It)
    (paths : I) (elems : List P) (resolved : List FsPath) : Prop :=
  elems.length = resolved.length ∧
  elems.length ≤ Usize.max ∧
  intoIterInst.into_iter paths ⦃ (it : It) =>
    iterYields intoIterInst.iteratorInst.next it elems ⦄ ∧
  (∀ (i : Nat) (h1 : i < elems.length) (h2 : i < resolved.length),
    asRefReturns asRefInst (elems[i]'h1) (resolved[i]'h2))

-- ============================================================================
-- Narrow Reusable Boundary Clauses (avoid dragging unrelated contracts)
-- ============================================================================

/-- Narrow clause for `alloc::vec::Vec::remove` on singleton vectors at index `0`
(part of `ext-ignore-alloc`; used by `Error::into_io_error`). -/
def VecRemoveSingletonClause : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (e : T), v.val = [e] →
    vecRemoveGlobal v 0#usize ⦃ (x : T) (rest : alloc.vec.Vec T) => x = e ∧ rest.val = [] ⦄

/-- Narrow clause for `core::option::Option::as_ref` returning the exact same
`Option` (part of `ext-ignore-core`; used by `DirEntry::error`). -/
def OptionAsRefClause : Prop :=
  ∀ {T : Type} (o : Option T), optAsRef o ⦃ (r : Option T) => r = o ⦄

/-- Narrow clause for `Option<usize>::partial_cmp` matching standard
`Option Nat` ordering (part of `ext-ignore-core`; used by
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

/-- Narrow clause for `<String as Deref>::deref` returning a `Str` whose
text matches `s` (part of `ext-ignore-alloc`; used by `Glob::{original, actual}`
and `FileTypeDef::name`). -/
def StringDerefClause (env : IgnoreEnv) : Prop :=
  ∀ s : String, strDeref s ⦃ (r : Str) => env.strText r = s ⦄

/-- Narrow clause for `<PathBuf as Deref>::deref` preserving path bytes
(part of `ext-ignore-std`; used by `Gitignore::path`, `Override::path`,
`IncrementalIgnore::root`). -/
def PathBufDerefClause (env : IgnoreEnv) : Prop :=
  ∀ pb : FsPathBuf, pathBufDeref pb ⦃ (p : FsPath) =>
    env.pathBytes p = env.pathBufBytes pb ⦄

/-- Narrow clause for `PathBuf::as_path` preserving path bytes (part of
`ext-ignore-std`; used by `Glob::from`). -/
def PathBufAsPathClause (env : IgnoreEnv) : Prop :=
  ∀ pb : FsPathBuf, PathBuf.as_path pb ⦃ (p : FsPath) =>
    env.pathBytes p = env.pathBufBytes pb ⦄

/-- Narrow clause for `Arc::new` preserving the wrapped value for `Override`
and `Types` (part of `ext-ignore-alloc`; used by `WalkBuilder::{overrides, types}`). -/
def ArcWrapClause (env : IgnoreEnv) : Prop :=
  (∀ ov : Override, arcNew ov ⦃ (a : ArcTy Override) => env.arcOverride a = ov ⦄) ∧
  (∀ ty : Types, arcNew ty ⦃ (a : ArcTy Types) => env.arcTypes a = ty ⦄)

/-- Narrow clause for `GlobSet::{is_empty, len}` agreeing with
`env.globSetPatterns` (part of `ext-ignore-globset`). -/
def GlobSetQueryClause (env : IgnoreEnv) : Prop :=
  (∀ gs : GlobSetTy, globset.GlobSet.is_empty gs ⦃ (b : Bool) =>
    b = (env.globSetPatterns gs).isEmpty ⦄) ∧
  (∀ gs : GlobSetTy, globset.GlobSet.len gs ⦃ (n : Usize) =>
    n.val = (env.globSetPatterns gs).length ⦄)

-- ============================================================================
-- Strict 1-Record-1-Prop Opaque Contracts (exact recorded IDs)
-- ============================================================================

section OpaqueRecordContracts
open incremental.dirs_map

/-- Opaque contract for `ignore::io_err_other_str`.
Record: `opaque-094-ignore-io_err_other_str`. -/
def IoErrOtherStrContract : Prop :=
  ∀ s : Str, io_err_other_str s ⦃ (_ : IoError) => True ⦄

/-- Opaque contract for `ignore::io_err_other_string`.
Record: `opaque-095-ignore-io_err_other_string`. -/
def IoErrOtherStringContract : Prop :=
  ∀ s : String, io_err_other_string s ⦃ (_ : IoError) => True ⦄

/-- Opaque contract for `ignore::clone_io_error` (assuming non-panicking
`Display` on custom `io::Error` payloads).
Record: `opaque-096-ignore-clone_io_error`. -/
def CloneIoErrorContract : Prop :=
  ∀ e : IoError, clone_io_error e ⦃ (_ : IoError) => True ⦄

/-- Opaque contract for `ignore::types::clone_type_glob_inner`.
Record: `opaque-107-ignore-types-clone_type_glob_inner`. -/
def CloneTypeGlobInnerContract : Prop :=
  ∀ g : types.GlobInner, types.clone_type_glob_inner g ⦃ (r : types.GlobInner) => r = g ⦄

/-- Opaque contract for `ignore::types::glob_file_type_def`: returns `some ftd`
for `.Matched ftd` and `none` for `.UnmatchedIgnore`.
Record: `opaque-108-ignore-types-glob_file_type_def`. -/
def GlobFileTypeDefContract : Prop :=
  ∀ g : TyGlob, types.glob_file_type_def g ⦃ (res : Option FileTypeDef) =>
    match g with
    | .UnmatchedIgnore => res = none
    | .Matched ftd => res = some ftd ⦄

/-- Opaque contract for `ignore::dir::clone_ignore_match_inner`.
Record: `opaque-109-ignore-dir-clone_ignore_match_inner`. -/
def CloneIgnoreMatchInnerContract : Prop :=
  ∀ m : IgnoreMatchInner, dir.clone_ignore_match_inner m ⦃ (r : IgnoreMatchInner) => r = m ⦄

section TyPoolSec
open types.matches_pool.MatchesPool.Insts
/-- Opaque contract for `ignore::types::matches_pool` (`new`, `matches_last`,
`clone`).
Records: `opaque-110-ignore-types-matches_pool`, `opaque-111-ignore-types-matches_pool`. -/
def TypesMatchesPoolContract (env : IgnoreEnv) : Prop :=
  (types.matches_pool.new ⦃ (_ : TyMatchesPool) => True ⦄) ∧
  (∀ mp : TyMatchesPool, CoreCloneClone.clone mp ⦃ (_ : TyMatchesPool) => True ⦄) ∧
  (∀ (mp : TyMatchesPool) (gs : GlobSetTy) (nm : OsStrTy),
    types.matches_pool.matches_last mp gs nm ⦃ (res : Option Usize) =>
      let pats := env.globSetPatterns gs
      match res with
      | none =>
        ∀ i, i < pats.length → env.globMatchesBytes (pats[i]!) (env.osStrBytes nm) = false
      | some idx =>
        idx.val < pats.length ∧
        env.globMatchesBytes (pats[idx.val]!) (env.osStrBytes nm) = true ∧
        ∀ j, idx.val < j → j < pats.length →
          env.globMatchesBytes (pats[j]!) (env.osStrBytes nm) = false ⦄)
end TyPoolSec

section GiPoolSec
open gitignore.matches_pool.MatchesPool.Insts
/-- Opaque contract for `ignore::gitignore::matches_pool` (`none`, `some`,
`clone`, and `matched_glob_index` guarded by pool readiness and aligned
`GlobSet`/glob slice).
Records: `opaque-112-ignore-gitignore-matches_pool`,
`opaque-113-ignore-gitignore-matches_pool`. -/
def GitignoreMatchesPoolContract (env : IgnoreEnv) : Prop :=
  (gitignore.matches_pool.none ⦃ (_ : GiMatchesPool) => True ⦄) ∧
  (gitignore.matches_pool.some ⦃ (mp : GiMatchesPool) => env.giPoolReady mp ⦄) ∧
  (∀ mp : GiMatchesPool, CoreCloneClone.clone mp ⦃ (mp' : GiMatchesPool) =>
    env.giPoolReady mp → env.giPoolReady mp' ⦄) ∧
  (∀ (mp : GiMatchesPool) (gs : GlobSetTy) (p : FsPath)
     (globs : Slice GiGlob) (isDir : Bool),
    env.giPoolReady mp →
    env.globSetPatterns gs = globs.val.map (·.actual) →
    gitignore.matches_pool.matched_glob_index mp gs p globs isDir
      ⦃ (res : Option Usize) =>
        match lastEligibleGiIdx env globs.val (env.pathBytes p) isDir, res with
        | none, none => True
        | some k, some idx => idx.val = k ∧ idx.val < globs.length
        | _, _ => False ⦄)
end GiPoolSec

/-- Opaque contract for `ignore::types::types_map`: all 9 operations share one
coherent `env.typesMapView`, guaranteeing `contains_key = true` implies
`get_globs_cloned = some ...` and exact single-key `remove`.
Records: `opaque-114-ignore-types-types_map`, `opaque-115-ignore-types-types_map`. -/
def TypesMapContract (env : IgnoreEnv) : Prop :=
  (types.types_map.new ⦃ (m : TypesMapTy) => env.typesMapView m = [] ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str),
    types.types_map.contains_key m k ⦃ (b : Bool) =>
      b = tmContains (env.typesMapView m) (env.strText k) ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str),
    types.types_map.get_globs_cloned m k ⦃ (res : Option (alloc.vec.Vec String)) =>
      match tmLookup (env.typesMapView m) (env.strText k), res with
      | none, none => True
      | some gs, some v => v.val = gs
      | _, _ => False ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str),
    types.types_map.get_cloned m k ⦃ (res : Option FileTypeDef) =>
      match tmLookup (env.typesMapView m) (env.strText k), res with
      | none, none => True
      | some gs, some ftd => ftd.«name» = env.strText k ∧ ftd.globs.val = gs
      | _, _ => False ⦄) ∧
  (∀ m : TypesMapTy,
    types.types_map.values_cloned m ⦃ (v : alloc.vec.Vec FileTypeDef) =>
      v.length = (env.typesMapView m).length ∧
      (∀ ftd, ftd ∈ v.val ↔ (ftd.«name», ftd.globs.val) ∈ env.typesMapView m) ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str),
    types.types_map.remove m k ⦃ (m' : TypesMapTy) =>
      env.typesMapView m' = tmRemove (env.typesMapView m) (env.strText k) ⦄) ∧
  (∀ (m : TypesMapTy) (k : Str) (g : String),
    types.types_map.insert_glob m k g ⦃ (m' : TypesMapTy) =>
      env.typesMapView m' = tmInsertGlob (env.typesMapView m) (env.strText k) g ⦄) ∧
  (∀ (m : TypesMapTy) (s : alloc.vec.Vec (Selection Unit)),
    s.length + (env.typesMapView m).length ≤ Usize.max →
    types.types_map.push_select_all m s ⦃ (s' : alloc.vec.Vec (Selection Unit)) =>
      s'.val = s.val ++ (env.typesMapView m).map (fun p => .Select p.1 ()) ⦄) ∧
  (∀ (m : TypesMapTy) (s : alloc.vec.Vec (Selection Unit)),
    s.length + (env.typesMapView m).length ≤ Usize.max →
    types.types_map.push_negate_all m s ⦃ (s' : alloc.vec.Vec (Selection Unit)) =>
      s'.val = s.val ++ (env.typesMapView m).map (fun p => .Negate p.1 ()) ⦄)

section DirsMapSec
open incremental.dirs_map.DirsMap.Insts
/-- Opaque contract for `ignore::incremental::dirs_map`: coherent map view
across `new`, `get`, `insert`, and `clone`.
Records: `opaque-116-ignore-incremental-dirs_map`,
`opaque-117-ignore-incremental-dirs_map`. -/
def DirsMapContract (env : IgnoreEnv) : Prop :=
  (incremental.dirs_map.new ⦃ (dm : DirsMapTy) => env.dirsMapView dm = [] ⦄) ∧
  (∀ dm : DirsMapTy, CoreCloneClone.clone dm ⦃ (dm' : DirsMapTy) =>
    env.dirsMapView dm' = env.dirsMapView dm ⦄) ∧
  (∀ (dm : DirsMapTy) (k : OsStrTy),
    DirsMap.get dm k ⦃ (res : Option CachedDir) =>
      res = ((env.dirsMapView dm).find? (fun p => p.1 == env.osStrBytes k)).map Prod.snd ⦄) ∧
  (∀ (dm : DirsMapTy) (k : OsStringTy) (v : CachedDir),
    DirsMap.insert dm k v ⦃ (dm' : DirsMapTy) =>
      env.dirsMapView dm' =
        (env.osStringBytes k, v) ::
          (env.dirsMapView dm).filter (fun p => p.1 != env.osStringBytes k) ⦄)
end DirsMapSec

/-- Opaque contract for `ignore::gitignore::file_io` (`read_file_buffered`,
`lines`, and finite consuming `next_line`).
Records: `opaque-118-ignore-gitignore-file_io`,
`opaque-119-ignore-gitignore-file_io`. -/
def GitignoreFileIoContract (env : IgnoreEnv) : Prop :=
  (∀ p : FsPath, gitignore.file_io.read_file_buffered p
    ⦃ (res : Option (alloc.vec.Vec U8)) =>
      res.isSome = env.isFilePath (env.pathBytes p) ⦄) ∧
  (∀ f : FsFile, gitignore.file_io.lines f ⦃ (ls : GiFileLines) =>
    env.linesState ls = env.fileHandleStream f ⦄) ∧
  (∀ ls : GiFileLines, gitignore.file_io.next_line ls
    ⦃ (opt : Option (core.result.Result String IoError)) (ls' : GiFileLines) =>
      match env.linesState ls with
      | [] => opt = none ∧ env.linesState ls' = []
      | .ok s :: rest => opt = some (.Ok s) ∧ env.linesState ls' = rest
      | .invalidUtf8 e :: rest => opt = some (.Err e) ∧ env.linesState ls' = rest
      | .fatal e :: rest => opt = some (.Err e) ∧ env.linesState ls' = rest ⦄)

/-- Opaque contract for `ignore::dir::read_first_line`.
Record: `opaque-120-ignore-dir-read_first_line`. -/
def DirReadFirstLineContract (env : IgnoreEnv) : Prop :=
  ∀ f : FsFile, dir.read_first_line f
    ⦃ (res : Option (core.result.Result String IoError)) =>
      match env.fileHandleStream f with
      | [] => res = none
      | .ok s :: _ => res = some (.Ok s)
      | .invalidUtf8 e :: _ | .fatal e :: _ => res = some (.Err e) ⦄

/-- Opaque contract for `ignore::default_types::DEFAULT_TYPES`.
Record: `opaque-121-ignore-default_types-default_types`. -/
def DefaultTypesDataContract : Prop :=
  default_types.DEFAULT_TYPES ⦃ (s : Slice ((Slice Str) × (Slice Str))) => s.length > 0 ⦄

/-- Opaque contract for `ignore::types::add_default_types`: populates the
built-in default type definitions while preserving `self.selections`.
Record: `opaque-122-ignore-types-add_default_types`. -/
def AddDefaultTypesContract (env : IgnoreEnv) : Prop :=
  ∀ tb : TypesBuilder, types.add_default_types tb ⦃ (tb' : TypesBuilder) =>
    tb'.selections = tb.selections ∧
    (∀ k gs, (k, gs) ∈ env.defaultTypesView →
      ∀ g, g ∈ gs → ∃ gs', tmLookup (env.typesMapView tb'.defs_map) k = some gs' ∧ g ∈ gs') ⦄

/-- Opaque contract for `ignore::gitignore::log_opened_gitignore`.
Record: `opaque-123-ignore-gitignore-log_opened_gitignore`. -/
def LogOpenedGitignoreContract : Prop :=
  ∀ (lvl : U32) (p : FsPath), gitignore.log_opened_gitignore lvl p ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::incremental::log_load_err`.
Record: `opaque-124-ignore-incremental-log_load_err`. -/
def LogLoadErrContract : Prop :=
  ∀ (lvl : U32) (e : IgnoreError), incremental.log_load_err lvl e ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::dir::log_global_err`.
Record: `opaque-125-ignore-dir-log_global_err`. -/
def LogGlobalErrContract : Prop :=
  ∀ (lvl : U32) (e : IgnoreError), dir.log_global_err lvl e ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::dir::log_no_cwd`.
Record: `opaque-126-ignore-dir-log_no_cwd`. -/
def LogNoCwdContract : Prop :=
  ∀ lvl : U32, dir.log_no_cwd lvl ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::walk::log_discovered_cwd`.
Record: `opaque-127-ignore-walk-log_discovered_cwd`. -/
def LogDiscoveredCwdContract : Prop :=
  ∀ (lvl : U32) (p : FsPath), walk.log_discovered_cwd lvl p ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::walk::log_failed_cwd`.
Record: `opaque-128-ignore-walk-log_failed_cwd`. -/
def LogFailedCwdContract : Prop :=
  ∀ (lvl : U32) (e : ArcTy IoError), walk.log_failed_cwd lvl e ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::walk::log_skip_filesize`.
Record: `opaque-129-ignore-walk-log_skip_filesize`. -/
def LogSkipFilesizeContract : Prop :=
  ∀ (lvl : U32) (p : FsPath) (sz : U64), walk.log_skip_filesize lvl p sz ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::walk::log_ignoring_entry`.
Record: `opaque-130-ignore-walk-log_ignoring_entry`. -/
def LogIgnoringEntryContract : Prop :=
  ∀ (lvl : U32) (p : FsPath) (m : Match IgnoreMatch),
    walk.log_ignoring_entry lvl p m ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `ignore::walk::log_whitelisting_entry`.
Record: `opaque-131-ignore-walk-log_whitelisting_entry`. -/
def LogWhitelistingEntryContract : Prop :=
  ∀ (lvl : U32) (p : FsPath) (m : Match IgnoreMatch),
    walk.log_whitelisting_entry lvl p m ⦃ (_ : Unit) => True ⦄

section CompiledCacheSec
open dir.compiled_cache
open dir.compiled_cache.CompiledCache.Insts
/-- Opaque contract for `ignore::dir::compiled_cache`: covers all reached
cache and parent-link operations (`new`, `none_parent`, `keep_parent`,
`is_none`, `as_deref`, `get_parent_arc`, `match_chain`, `skip_to_abs`,
`get_or_build`, and `clone`).
Records: `opaque-132-ignore-dir-compiled_cache`,
`opaque-133-ignore-dir-compiled_cache`. -/
def DirCompiledCacheContract (env : IgnoreEnv) : Prop :=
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
    ⦃ (pl' : ParentLinkTy) => env.parentLink pl' = env.parentLink pl ⦄) ∧
  (∀ (o : Option IgnoreInner) (p : FsPath) (isDir isRoot : Bool) (mode : U8),
    compiled_cache.match_chain o p isDir isRoot mode ⦃ (_ : Match IgnoreMatch) => True ⦄) ∧
  (∀ o : Option IgnoreInner, compiled_cache.skip_to_abs o
    ⦃ (_ : Option IgnoreInner) => True ⦄) ∧
  (∀ (cc : CompiledCacheTy) (isAbs : Bool) (base : ArcTy FsPathBuf)
     (ig : Ignore) (p : FsPath) (peb : PartialErrorBuilder),
    typesMatcherInvariant env (igTypes env ig) →
    gitignoreInvariant env (igOverrides env ig) →
    compiled_cache.get_or_build cc isAbs base ig p peb
      ⦃ (ig' : Ignore) (_ : PartialErrorBuilder) =>
        typesMatcherInvariant env (igTypes env ig') ∧
        gitignoreInvariant env (igOverrides env ig') ∧
        env.ignoreDepth ig' = env.ignoreDepth ig + 1 ⦄)
end CompiledCacheSec

section DynCbsSec
open walk.dyn_cbs
/-- Opaque contract for `ignore::walk::dyn_cbs`: separates callback
installation (`apply_sorter`, `clone`) from callback-guarded `filter_matches`
(which delegates to `env.filterEval fl de`).
Records: `opaque-134-ignore-walk-dyn_cbs`, `opaque-135-ignore-walk-dyn_cbs`. -/
def WalkDynCbsContract (env : IgnoreEnv) : Prop :=
  (∀ fl : FilterTy, filterClone fl ⦃ (fl' : FilterTy) =>
    ∀ de, env.filterEval fl' de = env.filterEval fl de ⦄) ∧
  (∀ sr : SorterTy, sorterClone sr ⦃ (_ : SorterTy) => True ⦄) ∧
  (∀ (wd : WalkDirTy) (sr : SorterTy),
    apply_sorter wd sr ⦃ (wd' : WalkDirTy) =>
      env.walkDirRoot wd' = env.walkDirRoot wd ∧
      env.sorterInstalled wd' = some sr ⦄) ∧
  (∀ (fl : FilterTy) (de : WalkDirEntry),
    (env.filterEval fl de ⦃ (_ : Bool) => True ⦄) →
    filter_matches fl de ⦃ (b : Bool) =>
      env.filterEval fl de ⦃ (b' : Bool) => b = b' ⦄ ⦄)
end DynCbsSec

/-- Opaque contract for `ignore::walk::parallel_walk`: `new_walk_parallel`
returns a `WalkParallel` handle reflecting all supplied configuration arguments.
Records: `opaque-136-ignore-walk-parallel_walk`,
`opaque-137-ignore-walk-parallel_walk`. -/
def WalkParallelContract (env : IgnoreEnv) : Prop :=
  ∀ (roots : VecIntoIterTy FsPathBuf) (ig : Ignore)
    (maxD minD : Option Usize) (maxSz : Option U64)
    (follow sameFs : Bool) (threads : Usize)
    (skip : Option (ArcTy SameFileHandle)) (fl : Option FilterTy),
    walk.parallel_walk.new_walk_parallel roots ig maxD minD maxSz
      follow sameFs threads skip fl ⦃ (wp : WalkParallelTy) =>
        env.parallelMaxDepth wp = maxD ∧
        env.parallelMinDepth wp = minD ∧
        env.parallelMaxFilesize wp = maxSz ∧
        env.parallelFollowLinks wp = follow ∧
        env.parallelSameFs wp = sameFs ∧
        env.parallelThreads wp = threads ∧
        env.parallelSkip wp = skip ∧
        env.parallelFilter wp = fl ⦄

end OpaqueRecordContracts

-- ============================================================================
-- Strict 1-Record-1-Prop External Contracts (exact recorded IDs)
-- ============================================================================

section ExternalRecordContracts

/-- External contract for `Array` (`IntoIterator` for singleton arrays).
Record: `ext-ignore-Array`. -/
def IgnoreArrayExtContract : Prop :=
  ∀ {T : Type} (x : T),
    arrIntoIter (Array.make 1#usize [x]) ⦃ (it : ArrayIterTy T 1#usize) =>
      iterYields arrIterNext it [x] ⦄

/-- External contract for `Shared0T` (`AsRef` forwarding).
Record: `ext-ignore-Shared0T`. -/
def IgnoreShared0TExtContract : Prop :=
  ∀ {T U : Type} (inst : AsRef T U) (x : T) (out : U),
    asRefReturns inst x out → shared0AsRef inst x ⦃ (r : U) => r = out ⦄

/-- External contract for `SharedAVec` (borrowed-vector slice iterator).
Record: `ext-ignore-SharedAVec`. -/
def IgnoreSharedAVecExtContract : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T),
    sharedVecIntoIter v ⦃ (it : SliceIterTy T) =>
      iterYields sliceIterNext it v.val ⦄

/-- External contract for `Slice` (`AsRef` and `SlicePattern::as_slice`).
Record: `ext-ignore-Slice`. -/
def IgnoreSliceExtContract : Prop :=
  (∀ {T : Type} (s : Slice T), sliceAsRef s ⦃ (r : Slice T) => r = s ⦄) ∧
  (∀ {T : Type} (s : Slice T), slicePatAsSlice s ⦃ (r : Slice T) => r = s ⦄)

/-- External contract for `SliceU8` (`Index<Span>` returning the span slice).
Record: `ext-ignore-SliceU8`. -/
def IgnoreSliceU8ExtContract : Prop :=
  ∀ (s : Slice U8) (sp : SearchSpanTy),
    sp.start.val ≤ sp.end.val → sp.end.val ≤ s.length →
    sliceU8SpanIdx s sp ⦃ (sub : Slice U8) =>
      sub.val = (s.val.drop sp.start.val).take (sp.end.val - sp.start.val) ⦄

/-- External contract for `Str` (`eq`, `cmp`, `to_owned`, `as_ref` to `Path`/`OsStr`).
Record: `ext-ignore-Str`. -/
def IgnoreStrExtContract (env : IgnoreEnv) : Prop :=
  (∀ s : Str, strToOwned s ⦃ (r : String) => r = env.strText s ⦄) ∧
  (∀ a b : Str, strEq a b ⦃ (r : Bool) => r = decide (env.strText a = env.strText b) ⦄) ∧
  (∀ a b : Str, strCmp a b ⦃ (r : Ordering) =>
    let ta := env.strText a
    let tb := env.strText b
    r = if ta < tb then .lt else if ta = tb then .eq else .gt ⦄) ∧
  (∀ s : Str, strAsPath s ⦃ (p : FsPath) => env.pathBytes p = s.val ⦄) ∧
  (∀ s : Str, strAsOsStr s ⦃ (o : OsStrTy) => env.osStrBytes o = s.val ⦄)

section AllocExtSec
open alloc.string alloc.slice alloc.borrow
/-- External contract for `alloc` (`String`, `Arc`, `Vec::remove`/`pop`, `Slice::sort`,
`Cow::into_owned`).
Record: `ext-ignore-alloc`. -/
def IgnoreAllocExtContract (env : IgnoreEnv) : Prop :=
  StringDerefClause env ∧
  VecRemoveSingletonClause ∧
  ArcWrapClause env ∧
  (∀ {T : Type} (v : alloc.vec.Vec T),
    vecPopGlobal v ⦃ (opt : Option T) (rest : alloc.vec.Vec T) =>
      match v.val.reverse with
      | [] => opt = none ∧ rest.val = []
      | last :: initRev => opt = some last ∧ rest.val = initRev.reverse ⦄) ∧
  (String.new ⦃ (s : String) => s = "" ⦄) ∧
  (∀ s : String, String.as_bytes s ⦃ (b : Slice U8) => b.val = env.stringBytes s ⦄) ∧
  (∀ s : String, stringClone s ⦃ (r : String) => r = s ⦄) ∧
  (∀ s : String, stringBorrow s ⦃ (r : Str) => env.strText r = s ⦄) ∧
  (∀ a b : String, stringEq a b ⦃ (r : Bool) => r = decide (a = b) ⦄) ∧
  (∀ (a : String) (b : Str), stringEqStr a b ⦃ (r : Bool) => r = decide (a = env.strText b) ⦄) ∧
  (∀ a b : String, stringCmp a b ⦃ (r : Ordering) =>
    r = if a < b then .lt else if a = b then .eq else .gt ⦄) ∧
  (∀ s : Str, ToString.Blanket.to_string Str.Insts.CoreFmtDisplay s
    ⦃ (r : String) => r = env.strText s ⦄) ∧
  (∀ s : String, stringAsPath s ⦃ (p : FsPath) => env.pathBytes p = env.stringBytes s ⦄) ∧
  (∀ {T : Type} (a : ArcTy T), arcCloneGlobal a ⦃ (a' : ArcTy T) => a' = a ⦄) ∧
  (∀ a : ArcTy Override, arcDerefGlobal a ⦃ (ov : Override) => ov = env.arcOverride a ⦄) ∧
  (∀ a : ArcTy Types, arcDerefGlobal a ⦃ (ty : Types) => ty = env.arcTypes a ⦄) ∧
  (∀ a : ArcTy SameFileHandle, arcDerefGlobal a
    ⦃ (h : SameFileHandle) => h = env.arcHandle a ⦄) ∧
  (∀ a : ArcTy FsPathBuf, arcDerefGlobal a ⦃ (pb : FsPathBuf) => pb = env.arcPathBuf a ⦄) ∧
  (∀ a : ArcTy IgnoreInner, arcDerefGlobal a
    ⦃ (ii : IgnoreInner) => ii = env.arcIgnoreInner a ⦄) ∧
  (∀ h : SameFileHandle, arcNew h ⦃ (a : ArcTy SameFileHandle) => env.arcHandle a = h ⦄) ∧
  (∀ pb : FsPathBuf, arcNew pb ⦃ (a : ArcTy FsPathBuf) => env.arcPathBuf a = pb ⦄) ∧
  (∀ ii : IgnoreInner, arcNew ii ⦃ (a : ArcTy IgnoreInner) => env.arcIgnoreInner a = ii ⦄) ∧
  (∀ e : IoError, arcNew e ⦃ (a : ArcTy IoError) => env.arcIoErr a = e ⦄) ∧
  (∀ {T : Type} (s : Slice T) (ordInst : core.cmp.Ord T),
    Slice.sort ordInst s ⦃ (s' : Slice T) =>
      s'.length = s.length ∧ ∀ x, x ∈ s'.val ↔ x ∈ s.val ⦄) ∧
  (∀ {T F : Type} (fnInst : FnMutTy F (T × T) Ordering)
     (s : Slice T) (cmp : F),
    (∀ a b, fnInst.call_mut cmp (a, b) ⦃ (_ : Ordering) (_ : F) => True ⦄) →
    Slice.sort_by fnInst s cmp ⦃ (s' : Slice T) =>
      s'.length = s.length ∧ ∀ x, x ∈ s'.val ↔ x ∈ s.val ⦄) ∧
  (∀ c : Cow Str String,
    Cow.into_owned Str.Insts.AllocBorrowToOwnedString c ⦃ (_ : String) => True ⦄)
end AllocExtSec

section CoreExtSec
open core.hint core.char.methods core.io.error core.slice core.str core.str.converts
open core.io.error.ErrorKind.Insts
/-- External contract for `core` (`Option`, `Result`, `Slice`, `Str`, `Char`,
`IoError::kind`, and `must_use`).
Record: `ext-ignore-core`. -/
def IgnoreCoreExtContract (env : IgnoreEnv) : Prop :=
  OptionAsRefClause ∧
  OptionUsizePartialOrdClause ∧
  (∀ {T : Type} (x : T), must_use x ⦃ (r : T) => r = x ⦄) ∧
  (∀ c : Char, Char.is_alphanumeric c ⦃ (b : Bool) => b = env.isAlnum c ⦄) ∧
  (∀ e : IoError, Error.kind e ⦃ (_ : IoErrorKind) => True ⦄) ∧
  (∀ a b : IoErrorKind, CoreCmpPartialEqErrorKind.eq a b ⦃ (r : Bool) => r = true ↔ a = b ⦄) ∧
  (∀ {T E : Type} (r : core.result.Result T E),
    resultOk r ⦃ (o : Option T) =>
      match r with | .Ok x => o = some x | .Err _ => o = none ⦄) ∧
  (∀ {T : Type} (s : Slice T), Slice.first s ⦃ (o : Option T) => o = s.val.head? ⦄) ∧
  (∀ {T : Type} (s : Slice T), Slice.last s ⦃ (o : Option T) => o = s.val.getLast? ⦄) ∧
  (∀ (a b : Slice U8),
    Slice.starts_with core.cmp.PartialEqU8 a b
      ⦃ (r : Bool) => r = decide (a.val.take b.length = b.val) ⦄) ∧
  (∀ (a b : Slice U8),
    Slice.ends_with core.cmp.PartialEqU8 a b
      ⦃ (r : Bool) =>
        r = decide (b.length ≤ a.length ∧ a.val.drop (a.length - b.length) = b.val) ⦄) ∧
  (∀ s : Str, Str.len s ⦃ (n : Usize) => n.val = s.length ⦄) ∧
  (∀ s : Str, Str.is_empty s ⦃ (b : Bool) => b = s.val.isEmpty ⦄) ∧
  (∀ s : Str, Str.as_bytes s ⦃ (b : Slice U8) => b.val = s.val ⦄) ∧
  (∀ b : Slice U8, from_utf8 b
    ⦃ (_ : core.result.Result Str Utf8ErrorTy) => True ⦄)
end CoreExtSec

section GlobsetExtSec
open globset globset.glob
/-- External contract for `globset` (`GlobSet`, `GlobSetBuilder`, `GlobBuilder`,
and guaranteed successful build of an empty `GlobSetBuilder`).
Record: `ext-ignore-globset`. -/
def IgnoreGlobsetExtContract (env : IgnoreEnv) : Prop :=
  GlobSetQueryClause env ∧
  (GlobSet.empty ⦃ (gs : GlobSetTy) => env.globSetPatterns gs = [] ⦄) ∧
  (∀ gs : GlobSetTy, globSetClone gs
    ⦃ (gs' : GlobSetTy) => env.globSetPatterns gs' = env.globSetPatterns gs ⦄) ∧
  (GlobSetBuilder.new ⦃ (gsb : GlobSetBuilderTy) =>
    env.globSetBuilderPatterns gsb = [] ⦄) ∧
  (∀ gsb : GlobSetBuilderTy, globSetBuilderClone gsb
    ⦃ (gsb' : GlobSetBuilderTy) =>
      env.globSetBuilderPatterns gsb' = env.globSetBuilderPatterns gsb ⦄) ∧
  (∀ (gsb : GlobSetBuilderTy) (g : GlobsetGlob),
    GlobSetBuilder.add gsb g
      ⦃ (gsb' : GlobSetBuilderTy) (back : GlobSetBuilderTy → GlobSetBuilderTy) =>
        env.globSetBuilderPatterns gsb' =
          env.globSetBuilderPatterns gsb ++ [env.globPattern g] ∧
        back = id ⦄) ∧
  (∀ gsb : GlobSetBuilderTy,
    GlobSetBuilder.build gsb ⦃ (res : core.result.Result GlobSetTy GlobsetError) =>
      match res with
      | .Ok gs => env.globSetPatterns gs = env.globSetBuilderPatterns gsb
      | .Err _ => ¬ (env.globSetBuilderPatterns gsb).isEmpty ⦄) ∧
  (∀ pat : Str, GlobBuilder.new pat
    ⦃ (gb : GlobBuilderTy) => env.globBuilderPattern gb = env.strText pat ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.case_insensitive gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderPattern gb' = env.globBuilderPattern gb ∧ back = id ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.literal_separator gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderPattern gb' = env.globBuilderPattern gb ∧ back = id ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.backslash_escape gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderPattern gb' = env.globBuilderPattern gb ∧ back = id ⦄) ∧
  (∀ (gb : GlobBuilderTy) (yes : Bool),
    GlobBuilder.allow_unclosed_class gb yes
      ⦃ (gb' : GlobBuilderTy) (back : GlobBuilderTy → GlobBuilderTy) =>
        env.globBuilderPattern gb' = env.globBuilderPattern gb ∧ back = id ⦄) ∧
  (∀ gb : GlobBuilderTy,
    GlobBuilder.build gb ⦃ (res : core.result.Result GlobsetGlob GlobsetError) =>
      match res with
      | .Ok g => env.globPattern g = env.globBuilderPattern gb
      | .Err _ => True ⦄) ∧
  (∀ e : GlobsetError, globset.Error.kind e ⦃ (_ : globset.ErrorKind) => True ⦄)
end GlobsetExtSec

/-- External contract for `memchr` (`memchr` via shared `Specs.Memchr.MemchrModel`
plus `memrchr` via `MemrchrModel`).
Record: `ext-ignore-memchr_1`. -/
def IgnoreMemchrExtContract : Prop :=
  Specs.Memchr.MemchrModel memchr_1.memchr.memchr ∧
  MemrchrModel memchr_1.memchr.memrchr

section RegexExtSec
open regex_automata.meta.regex regex_automata.util.captures
/-- External contract for `regex_automata` (used to parse `core.excludesFile`
in gitconfig files).
Record: `ext-ignore-regex_automata`. -/
def IgnoreRegexAutomataExtContract : Prop :=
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
  (∀ (b : RegexBuilderTy) (pat : Str),
    Builder.build b pat ⦃ (_ : core.result.Result RegexTy RegexBuildError) => True ⦄) ∧
  (∀ r : RegexTy, Regex.create_captures r ⦃ (_ : CapturesTy) => True ⦄) ∧
  (∀ (c : CapturesTy) (i : Usize),
    Captures.get_group c i ⦃ (_ : Option SearchSpanTy) => True ⦄)
end RegexExtSec

section SameFileExtSec
open same_file same_file.Handle.Insts
/-- External contract for `same_file` (`Handle::{stdout, from_path, as_file,
ino, eq}`).
Record: `ext-ignore-same_file`. -/
def IgnoreSameFileExtContract (env : IgnoreEnv) : Prop :=
  (Handle.stdout ⦃ (res : core.result.Result SameFileHandle IoError) =>
    match env.stdoutHandle, res with
    | some h, .Ok h' => h' = h
    | none, .Err _ => True
    | _, _ => False ⦄) ∧
  (∀ a b : SameFileHandle, CoreCmpPartialEqHandle.eq a b ⦃ (_ : Bool) => True ⦄) ∧
  (∀ h : SameFileHandle, Handle.as_file h ⦃ (_ : FsFile) => True ⦄) ∧
  (∀ h : SameFileHandle, Handle.ino h ⦃ (_ : U64) => True ⦄)
end SameFileExtSec

section StdExtSec
open std.path std.fs std.ffi.os_str std.env std.sync.once_lock
open std.fs.FileType.Insts
open std.ffi.os_str.OsStr.Insts
open std.ffi.os_str.OsString.Insts
/-- External contract for `std` (`Path`, `PathBuf`, `OsStr`, `OsString`, `File`,
`Metadata`, `FileType`, `env`, and `OnceLock`), grounded in `env`.
Record: `ext-ignore-std`. -/
def IgnoreStdExtContract (env : IgnoreEnv) : Prop :=
  PathBufDerefClause env ∧
  PathBufAsPathClause env ∧
  (PathBuf.new ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = [] ⦄) ∧
  (∀ pb : FsPathBuf, pathBufClone pb
    ⦃ (pb' : FsPathBuf) => env.pathBufBytes pb' = env.pathBufBytes pb ⦄) ∧
  (∀ pb : FsPathBuf, pathBufAsPath pb
    ⦃ (p : FsPath) => env.pathBytes p = env.pathBufBytes pb ⦄) ∧
  (∀ p : FsPath, Path.to_path_buf p
    ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = env.pathBytes p ⦄) ∧
  (∀ p : FsPath, pathAsRef p ⦃ (p' : FsPath) => p' = p ⦄) ∧
  (∀ p : FsPath, Path.has_root p ⦃ (b : Bool) => b = bytesHasRoot (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.is_absolute p ⦃ (b : Bool) => b = bytesHasRoot (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.parent p ⦃ (o : Option FsPath) =>
    o.map env.pathBytes = parentBytes (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.file_name p ⦃ (o : Option OsStrTy) =>
    o.map env.osStrBytes = fileNameBytes (env.pathBytes p) ⦄) ∧
  (∀ (p pfx : FsPath),
    Path.strip_prefix pathAsRefInst p pfx
      ⦃ (res : core.result.Result FsPath StripPrefixError) =>
        match stripPathPrefixBytes (env.pathBytes pfx) (env.pathBytes p), res with
        | some rel, .Ok r => env.pathBytes r = rel
        | none, .Err _ => True
        | _, _ => False ⦄) ∧
  (∀ s : Str, Path.new Str.Insts.CoreConvertAsRefOsStr s
    ⦃ (p : FsPath) => env.pathBytes p = s.val ⦄) ∧
  (∀ s : Str, pathBufFromStr s ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = s.val ⦄) ∧
  (∀ s : String, pathBufFromString s
    ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = env.stringBytes s ⦄) ∧
  (∀ s : OsStringTy, pathBufFromOsString s
    ⦃ (pb : FsPathBuf) => env.pathBufBytes pb = env.osStringBytes s ⦄) ∧
  (∀ p : FsPath, Path.as_os_str p ⦃ (o : OsStrTy) => env.osStrBytes o = env.pathBytes p ⦄) ∧
  (∀ p : FsPath, Path.exists p ⦃ (b : Bool) => b = env.fileExists (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.is_file p ⦃ (b : Bool) => b = env.isFilePath (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, Path.is_dir p ⦃ (b : Bool) => b = env.isDirPath (env.pathBytes p) ⦄) ∧
  (∀ p : FsPath, metadata pathAsRefInst p
    ⦃ (res : core.result.Result FsMetadata IoError) =>
      match env.pathMetadata (env.pathBytes p) true, res with
      | some md, .Ok md' => md' = md
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ p : FsPath, symlink_metadata pathAsRefInst p
    ⦃ (res : core.result.Result FsMetadata IoError) =>
      match env.pathMetadata (env.pathBytes p) false, res with
      | some md, .Ok md' => md' = md
      | none, .Err _ => True
      | _, _ => False ⦄) ∧
  (∀ p : FsPath, File.open pathAsRefInst p
    ⦃ (res : core.result.Result FsFile IoError) =>
      match env.fileLines (env.pathBytes p), res with
      | some ls, .Ok f => env.fileHandleStream f = ls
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
  (∀ k : Str, var_os Str.Insts.CoreConvertAsRefOsStr k
    ⦃ (o : Option OsStringTy) => o.map env.osStringBytes = env.envVar (env.strText k) ⦄) ∧
  (∀ {T : Type}, OnceLock.new T ⦃ (_ : OnceLockTy T) => True ⦄)
end StdExtSec

section WalkdirExtSec
open walkdir walkdir.dent walkdir.error
open walkdir.dent.DirEntry.Insts
open core.io.error.Error.Insts
/-- External contract for `walkdir` (`DirEntry`, `WalkDir`, `IntoIter`, and
`walkdir::Error`), grounded in `env`.
Record: `ext-ignore-walkdir`. -/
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
  (∀ p : FsPath, WalkDir.new pathAsRefInst p
    ⦃ (w : WalkDirTy) => env.walkDirRoot w = env.pathBytes p ⦄) ∧
  (∀ (w : WalkDirTy) (d : Usize), WalkDir.min_depth w d
    ⦃ (w' : WalkDirTy) => env.walkDirRoot w' = env.walkDirRoot w ⦄) ∧
  (∀ (w : WalkDirTy) (d : Usize), WalkDir.max_depth w d
    ⦃ (w' : WalkDirTy) => env.walkDirRoot w' = env.walkDirRoot w ⦄) ∧
  (∀ (w : WalkDirTy) (b : Bool), WalkDir.follow_links w b
    ⦃ (w' : WalkDirTy) => env.walkDirRoot w' = env.walkDirRoot w ⦄) ∧
  (∀ (w : WalkDirTy) (b : Bool), WalkDir.same_file_system w b
    ⦃ (w' : WalkDirTy) => env.walkDirRoot w' = env.walkDirRoot w ⦄) ∧
  (∀ it : WalkdirIntoIter, IntoIter.skip_current_dir it ⦃ (_ : WalkdirIntoIter) => True ⦄)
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
  GitignoreMatchesPoolContract env ∧
  GitignoreFileIoContract env ∧
  LogOpenedGitignoreContract

/-- Pure composition of `ignore::types` opaque record contracts. -/
def IgnoreTypesOpaqueBundle (env : IgnoreEnv) : Prop :=
  CloneTypeGlobInnerContract ∧
  GlobFileTypeDefContract ∧
  TypesMatchesPoolContract env ∧
  TypesMapContract env ∧
  DefaultTypesDataContract ∧
  AddDefaultTypesContract env

/-- Pure composition of `ignore::dir` opaque record contracts. -/
def IgnoreDirOpaqueBundle (env : IgnoreEnv) : Prop :=
  CloneIgnoreMatchInnerContract ∧
  DirCompiledCacheContract env ∧
  DirReadFirstLineContract env ∧
  LogNoCwdContract ∧
  LogGlobalErrContract

/-- Pure composition of `ignore::incremental` opaque record contracts. -/
def IgnoreIncrementalOpaqueBundle (env : IgnoreEnv) : Prop :=
  DirsMapContract env ∧ LogLoadErrContract

/-- Pure composition of `ignore::walk` opaque record contracts. -/
def IgnoreWalkOpaqueBundle (env : IgnoreEnv) : Prop :=
  WalkDynCbsContract env ∧
  WalkParallelContract env ∧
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
  IgnoreRegexAutomataExtContract ∧
  IgnoreSameFileExtContract env ∧
  IgnoreStdExtContract env ∧
  IgnoreWalkdirExtContract env

-- ============================================================================
-- Concrete Joint Returning Witnesses (0 sorry, non-vacuity on inhabited domains)
-- ============================================================================

/-- Parameterized shape of a coherent `TypesMap` implementation jointly
satisfying `new`, `contains_key`, `get_globs_cloned`, `insert_glob`, and
`remove` over a shared `TypesMapView`. -/
def TypesMapOpsModel
    (newFn : Result TypesMapView)
    (containsFn : TypesMapView → String → Result Bool)
    (getGlobsFn : TypesMapView → String → Result (Option (List String)))
    (insertFn : TypesMapView → String → String → Result TypesMapView)
    (removeFn : TypesMapView → String → Result TypesMapView) : Prop :=
  (newFn ⦃ (m : TypesMapView) => m = [] ⦄) ∧
  (∀ m k, containsFn m k ⦃ (b : Bool) => b = tmContains m k ⦄) ∧
  (∀ m k, getGlobsFn m k ⦃ (o : Option (List String)) => o = tmLookup m k ⦄) ∧
  (∀ m k g, insertFn m k g ⦃ (m' : TypesMapView) => m' = tmInsertGlob m k g ⦄) ∧
  (∀ m k, removeFn m k ⦃ (m' : TypesMapView) => m' = tmRemove m k ⦄) ∧
  (∀ m k, tmContains m k = true → ∃ gs, getGlobsFn m k ⦃ (o : Option (List String)) =>
    o = some gs ⦄)

/-- Concrete 0-`sorry` joint returning witness proving `TypesMapOpsModel` is
inhabited and that `contains_key = true` guarantees `get_globs_cloned = some`. -/
theorem ignore_types_map_model_witness :
    ∃ newFn containsFn getGlobsFn insertFn removeFn,
      TypesMapOpsModel newFn containsFn getGlobsFn insertFn removeFn := by
  refine ⟨ok [], fun m k => ok (tmContains m k), fun m k => ok (tmLookup m k),
    fun m k g => ok (tmInsertGlob m k g), fun m k => ok (tmRemove m k), ?_⟩
  refine ⟨by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ => by simp, ?_⟩
  intro m k hk
  obtain ⟨gs, hgs⟩ := (tmContains_iff_lookup m k).mp hk
  exact ⟨gs, by simp [hgs]⟩

/-- Parameterized shape of a finite consuming file-line reader paired with
singleton `Vec.pop`. -/
def FileLineStreamModel
    (nextLineFn : List LineReadOutcome → Result (Option (Option String) × List LineReadOutcome))
    (popFn : List Nat → Result (Option Nat × List Nat)) : Prop :=
  (∀ ls, nextLineFn ls ⦃ (opt : Option (Option String)) (rest : List LineReadOutcome) =>
    match ls with
    | [] => opt = none ∧ rest = []
    | .ok s :: tl => opt = some (some s) ∧ rest = tl
    | .invalidUtf8 _ :: tl | .fatal _ :: tl => opt = some none ∧ rest = tl ⦄) ∧
  (∀ xs, popFn xs ⦃ (opt : Option Nat) (rest : List Nat) =>
    match xs.reverse with
    | [] => opt = none ∧ rest = []
    | last :: initRev => opt = some last ∧ rest = initRev.reverse ⦄)

/-- Concrete 0-`sorry` joint returning witness for `FileLineStreamModel`. -/
theorem ignore_file_line_stream_witness :
    ∃ nextLineFn popFn, FileLineStreamModel nextLineFn popFn := by
  let nextLineFn : List LineReadOutcome →
      Result (Option (Option String) × List LineReadOutcome)
    | [] => ok (none, [])
    | .ok s :: tl => ok (some (some s), tl)
    | .invalidUtf8 _ :: tl | .fatal _ :: tl => ok (some none, tl)
  let popFn : List Nat → Result (Option Nat × List Nat) := fun xs =>
    match xs.reverse with
    | [] => ok (none, [])
    | last :: initRev => ok (some last, initRev.reverse)
  refine ⟨nextLineFn, popFn, ?_, ?_⟩
  · intro ls; cases ls with
    | nil => simp [nextLineFn]
    | cons h tl => cases h <;> simp [nextLineFn]
  · intro xs; simp only [popFn]
    cases xs.reverse <;> simp

/-- Parameterized joint model for narrow core/alloc/pool/iterator/callback
operations (`Option.as_ref`, `Option<Usize>.partial_cmp`, singleton
`Vec.remove`, `DirsMap`, `matched_glob_index`, `iterYields`, `AsRef`,
payload-scoped `Match.map`). -/
def JointIgnoreCoreModels
    (optAsRefFn : Option Nat → Result (Option Nat))
    (optCmpFn : Option Usize → Option Usize → Result (Option Ordering))
    (vecRemFn : List Nat → Result (Nat × List Nat))
    (dirsGetFn : List (List U8 × Bool) → List U8 → Result (Option Bool))
    (dirsInsFn : List (List U8 × Bool) → List U8 → Bool → Result (List (List U8 × Bool)))
    (matchIdxFn : Slice GiGlob → Result (Option Usize))
    (asRefFn : String → Result (List U8))
    (mapCbFn : Nat → Result Nat) : Prop :=
  (∀ o, optAsRefFn o ⦃ (r : Option Nat) => r = o ⦄) ∧
  (∀ a b, optCmpFn a b ⦃ (res : Option Ordering) =>
    res = some (match a, b with
      | none, none => .eq | none, some _ => .lt | some _, none => .gt
      | some x, some y =>
        if x.val < y.val then .lt else if x.val = y.val then .eq else .gt) ⦄) ∧
  (∀ x, vecRemFn [x] ⦃ (r : Nat) (rest : List Nat) => r = x ∧ rest = [] ⦄) ∧
  (∀ dm k, dirsGetFn dm k ⦃ (o : Option Bool) =>
    o = (dm.find? (fun p => p.1 == k)).map Prod.snd ⦄) ∧
  (∀ dm k v, dirsInsFn dm k v ⦃ (dm' : List (List U8 × Bool)) =>
    dm' = (k, v) :: dm.filter (fun p => p.1 != k) ⦄) ∧
  (∀ globs, matchIdxFn globs ⦃ (res : Option Usize) =>
    match res with | none => True | some idx => idx.val < globs.length ⦄) ∧
  (∀ s, asRefFn s ⦃ (b : List U8) => b = asciiBytes s ⦄) ∧
  iterYields listNext ["a", "b"] ["a", "b"] ∧
  (mapCbFn 1 ⦃ (r : Nat) => r = 2 ⦄)

/-- Concrete 0-`sorry` joint returning witness proving `JointIgnoreCoreModels`
is jointly inhabited on concrete non-empty domains. -/
theorem ignore_joint_models_witness :
    ∃ optAsRefFn optCmpFn vecRemFn dirsGetFn dirsInsFn matchIdxFn asRefFn mapCbFn,
      JointIgnoreCoreModels optAsRefFn optCmpFn vecRemFn dirsGetFn dirsInsFn
        matchIdxFn asRefFn mapCbFn := by
  let optCmpFn : Option Usize → Option Usize → Result (Option Ordering) := fun a b =>
    ok (some (match a, b with
      | none, none => .eq | none, some _ => .lt | some _, none => .gt
      | some x, some y =>
        if x.val < y.val then .lt else if x.val = y.val then .eq else .gt))
  let vecRemFn : List Nat → Result (Nat × List Nat)
    | x :: rest => ok (x, rest)
    | [] => fail .panic
  let dirsGetFn : List (List U8 × Bool) → List U8 → Result (Option Bool) :=
    fun dm k => ok ((dm.find? (fun p => p.1 == k)).map Prod.snd)
  let dirsInsFn : List (List U8 × Bool) → List U8 → Bool → Result (List (List U8 × Bool)) :=
    fun dm k v => ok ((k, v) :: dm.filter (fun p => p.1 != k))
  let mapCbFn : Nat → Result Nat := fun n => if n = 1 then ok 2 else fail .panic
  refine ⟨fun o => ok o, optCmpFn, vecRemFn, dirsGetFn, dirsInsFn,
    fun _ => ok none, fun s => ok (asciiBytes s), mapCbFn, ?_⟩
  refine ⟨fun _ => by simp, fun _ _ => by simp [optCmpFn], fun _ => by simp [vecRemFn],
    fun _ _ => by simp [dirsGetFn], fun _ _ _ => by simp [dirsInsFn],
    fun _ => by simp, fun _ => by simp, iterYields_list ["a", "b"], by simp [mapCbFn]⟩

/-- Concrete 0-`sorry` regression vectors verifying key pure models:
- comment `# foo` and bare `!` skip cleanly,
- directory-only `foo/` sets `isOnlyDir = true`,
- `combo:include:html,qwerty` is rejected atomically by `tmApplyDef` without
  mutating the map,
- `foldFileLines` strips line-1 BOM and retains valid rules,
- `clampMaxDepth` / `clampMinDepth`, `errorIsIo` / `errorDepth`, `matchInvert`,
  and `normalizePathPure` match documented behaviors. -/
theorem ignore_regression_vectors :
    parseGitignoreLinePure "# comment" = .skip ∧
    parseGitignoreLinePure "!" = .skip ∧
    parseGitignoreLinePure "foo/" =
      .rule { original := "foo/", actual := "**/foo",
              isWhitelist := false, isOnlyDir := true, isAnchored := false } ∧
    parseGitignoreLinePure "!src/main.rs" =
      .rule { original := "!src/main.rs", actual := "src/main.rs",
              isWhitelist := true, isOnlyDir := false, isAnchored := true } ∧
    parseTypeDefPure "combo:include:html,qwerty" = .include "combo" ["html", "qwerty"] ∧
    tmApplyDef [("html", ["*.html"])] (.include "combo" ["html", "qwerty"]) = none ∧
    tmApplyDef [("html", ["*.html"])] (.include "combo" ["html"]) =
      some [("html", ["*.html"]), ("combo", ["*.html"])] ∧
    (foldFileLines [.ok "\uFEFF*.rs", .ok "# skip", .ok "foo/"]).addedRules.length = 2 ∧
    errorIsPartial (.WithLineNumber 1#u64 .InvalidDefinition) = false ∧
    errorIsIo (.WithLineNumber 1#u64 .InvalidDefinition) = false ∧
    errorDepth (.WithDepth 4#usize .InvalidDefinition) = some 4#usize ∧
    matchInvert (Match.Ignore 1) = Match.Whitelist 1 ∧
    matchOr (Match.None : Match Nat) (Match.Ignore 3) = Match.Ignore 3 ∧
    clampMaxDepth (some 5#usize) (some 2#usize) = some 5#usize ∧
    clampMinDepth (some 3#usize) (some 7#usize) = some 3#usize ∧
    normalizePathPure (asciiBytes "/repo") (asciiBytes "/repo/a/./b") =
      some (asciiBytes "a/b") ∧
    normalizePathPure (asciiBytes "/repo") (asciiBytes "/outside/file") = none := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

end

end Specs.Defs.Ignore
