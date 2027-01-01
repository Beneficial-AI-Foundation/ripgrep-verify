import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.MemchrModel
import Specs.Defs.Ignore

/-!
# Functional Specifications for `ignore::types` (`Proofs.Ignore.Types`)

18 public API specifications covering `Glob`, `FileTypeDef`, `Types`, and
`TypesBuilder`:
- `Types::matched` includes `GlobSetIsEmptyClause`, dispatches on compiled
  `GlobSet` emptiness, reproduces Unix `pathutil::file_name`, and returns
  `Match::Ignore UnmatchedIgnore` on absent filenames when `has_selected = true`;
- `TypesBuilder::definitions` guarantees sorted inner `globs` (multiset-
  preserving `List.Perm` + `ListSortedBy (· < ·)`) and sorted outer `defs`
  by `name`;
- `TypesBuilder::build` resolves ordered selections via `resolveTypesSelections`,
  preserving selection polarity/name/globs, `(isel, iglob)` provenance, sorted
  definitions, and first-failing-input errors;
- `TypesBuilder::{select, negate}` use `List.Perm` for `"all"` (not imposing
  HashMap iteration order);
- `TypesBuilder::{add, add_def}` match exact Rust split arities, Unicode
  `env.isAlnum`, empty-name distinction, sequential self-inclusion, and
  capacity guards;
- `TypesBuilder::add_defaults` folds `env.defaultTypesView` (tied to
  `DEFAULT_TYPES`) preserving preexisting globs and selections.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.types

-- ============================================================================
-- `Glob` & `FileTypeDef`
-- ============================================================================

/-- `types::Glob::file_type_def`: returns `some ftd` when matched against a
definition, or `none` for `UnmatchedIgnore` (opaque passthrough via
`GlobFileTypeDefContract`). -/
@[step]
theorem Glob.file_type_def_spec (self : TyGlob)
    (hFtd : GlobFileTypeDefContract) :
    Glob.file_type_def self ⦃ (res : Option FileTypeDef) =>
      match self with
      | .UnmatchedIgnore => res = none
      | .Matched ftd => res = some ftd ⦄ := by
  sorry

/-- `types::FileTypeDef::name`: returns the type's name (guarded by
representability `StringFitsUsize self.«name»`). -/
@[step]
theorem FileTypeDef.name_spec (env : IgnoreEnv) (self : FileTypeDef)
    (hFit : StringFitsUsize self.«name»)
    (hStr : StringDerefClause env) :
    FileTypeDef.impl.name self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.«name» ∧
      ValidUtf8 res self.«name» ⦄ := by
  sorry

/-- `types::FileTypeDef::globs`: returns the exact slice of glob strings for
this file type definition. -/
@[step]
theorem FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (res : Slice String) =>
      res.val = self.globs.val ⦄ := by
  sorry

-- ============================================================================
-- `Types`
-- ============================================================================

/-- `types::Types::empty`: builds an empty `Types` matcher with zero
definitions, zero selections, `has_selected = false`, and empty compiled
`GlobSet` satisfying `typesMatcherInvariant`. -/
@[step]
theorem Types.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreTypesOpaqueBundle env) :
    Types.empty ⦃ (ty : Types) =>
      typesMatcherInvariant env ty ∧
      ty.defs.val = [] ∧
      tySelections ty = [] ∧
      ty.has_selected = false ∧
      ty.glob_to_selection.val = [] ∧
      env.globSetSpecs ty.set = [] ⦄ := by
  sorry

/-- `types::Types::is_empty`: returns `true` iff `self.selections` is empty. -/
@[step]
theorem Types.is_empty_spec (self : Types) :
    Types.is_empty self ⦃ (res : Bool) =>
      res = (tySelections self).isEmpty ⦄ := by
  sorry

/-- `types::Types::len`: returns the number of selections (`self.selections.len()`). -/
@[step]
theorem Types.len_spec (self : Types) :
    Types.len self ⦃ (res : Usize) =>
      res.val = (tySelections self).length ⦄ := by
  sorry

/-- `types::Types::definitions`: returns the exact slice of sorted
`FileTypeDef`s captured at build time. -/
@[step]
theorem Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (res : Slice FileTypeDef) =>
      res.val = self.defs.val ⦄ := by
  sorry

/-- `types::Types::matched` on directories: directories ALWAYS return
`Match::None` immediately without invoking path conversion or `GlobSet`. -/
@[step]
theorem Types.matched_dir_spec {P : Type}
    (asRefInst : AsRef P FsPath) (self : Types) (path : P) :
    Types.matched asRefInst self path true ⦃ (res : Match TyGlob) =>
      res = .None ⦄ := by
  sorry

/-- `types::Types::matched`: exact file-type matching decision via
`typesMatchDecision`:
- Directories return `Match::None`.
- Short-circuits via `GlobSet::is_empty` (`GlobSetIsEmptyClause`).
- Computes Unix filename via `pathutilFileNameBytes`; if `none` (e.g. `""`,
  `"."`, `".."`), returns `Ignore UnmatchedIgnore` when `has_selected = true`,
  else `Match::None`.
- Otherwise matches last compiled pattern via `matches_last`, returning
  `Whitelist` for positive selection, `Ignore` for negated selection, or the
  unmatched fallback. -/
@[step]
theorem Types.matched_spec {P : Type}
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
      res = typesMatchDecision env self (env.pathBytes target) is_dir ⦄ := by
  sorry

-- ============================================================================
-- `TypesBuilder`
-- ============================================================================

/-- `types::TypesBuilder::new`: creates an empty builder with empty `defs_map`
and empty `selections`. -/
@[step]
theorem TypesBuilder.new_spec (env : IgnoreEnv)
    (hMap : TypesMapReadContract env) :
    TypesBuilder.new ⦃ (tb : TypesBuilder) =>
      env.typesMapView tb.defs_map = [] ∧ tb.selections.val = [] ⦄ := by
  sorry

/-- `types::TypesBuilder::definitions`: clones all map entries, sorts every
definition's inner `globs` vector (multiset-preserving `List.Perm` +
`ListSortedBy (· < ·)`), and sorts the outer vector by `name`
(`ListSortedBy (fun a b => a.«name» < b.«name»)`). -/
@[step]
theorem TypesBuilder.definitions_spec (env : IgnoreEnv) (self : TypesBuilder)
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
          List.Perm (defs.val[i]'h2).globs.val (raw[i]'h1).2) ⦄ := by
  sorry

/-- `types::TypesBuilder::build`: resolves ordered `self.selections` against
`self.defs_map` via `resolveTypesSelections`, preserving exact selection
polarity, names, definition payloads, compiled `CompiledGlobSpec`s,
`(isel, iglob)` provenance, and sorted `defs`; characterizes `Err` by the exact
first unrecognized name, first invalid glob, or non-empty `GlobSet` build
failure. -/
@[step]
theorem TypesBuilder.build_spec (env : IgnoreEnv) (self : TypesBuilder)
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
            (∃ msg, e = .Glob none msg) ∧ ¬ specs.isEmpty ⦄ := by
  sorry

/-- `types::TypesBuilder::select`: if `name == "all"`, appends a permutation of
all currently defined keys as positive selections (reflecting unordered
`HashMap` iteration); otherwise appends one `Selection.Select name ()`. -/
@[step]
theorem TypesBuilder.select_spec (env : IgnoreEnv)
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
          res back ⦄ := by
  sorry

/-- `types::TypesBuilder::negate`: if `name == "all"`, appends a permutation of
all currently defined keys as negated selections; otherwise appends one
`Selection.Negate name ()`. -/
@[step]
theorem TypesBuilder.negate_spec (env : IgnoreEnv)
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
          res back ⦄ := by
  sorry

/-- `types::TypesBuilder::clear`: removes the exact single key `name` from
`defs_map` (narrow `TypesMapRemoveClause` prerequisite; `"all"` has no special
bulk-clear meaning). -/
@[step]
theorem TypesBuilder.clear_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hRem : TypesMapRemoveClause env) :
    TypesBuilder.clear self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            tmRemove (env.typesMapView self.defs_map) (env.strText «name»))
          res back ⦄ := by
  sorry

/-- `types::TypesBuilder::add`: validates `name` via `directAddNameValid
env.isAlnum` (rejecting `"all"` and non-alphanumeric Unicode chars, while
permitting `""` as Rust's `.all` does), and appends `glob` under `name` in
`defs_map` (guarded by `tmCanInsert`). -/
@[step]
theorem TypesBuilder.add_spec (env : IgnoreEnv)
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
            else env.typesMapView self.defs_map) res b ⦄ := by
  sorry

/-- `types::TypesBuilder::add_def`: parses `def` via `parseTypeDefPure
env.isAlnum` (accepting ONLY 2-field `name:glob` and 3-field
`name:include:t1,t2` with non-empty `name`) and applies it sequentially via
`tmApplyDef` (failing atomically if any include target is missing, and
processing repeated self-inclusion against the updated map). -/
@[step]
theorem TypesBuilder.add_def_spec (env : IgnoreEnv)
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
          res = .Ok () ∧ env.typesMapView b.defs_map = m' ⦄ := by
  sorry

/-- `types::TypesBuilder::add_defaults`: folds `env.defaultTypesView` (tied to
`DEFAULT_TYPES`) into `self.defs_map` in order, preserving preexisting globs
and `self.selections` (guarded by capacity). -/
@[step]
theorem TypesBuilder.add_defaults_spec (env : IgnoreEnv) (self : TypesBuilder)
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
              (env.typesMapView self.defs_map)) res back ⦄ := by
  sorry

end ignore.types
