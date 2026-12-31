import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore
import Proofs.Ignore.Lib

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.Ignore

namespace ignore.types

-- ============================================================================
-- Glob & FileTypeDef (3)
-- ============================================================================

/-- **Spec theorem for `types::Glob::file_type_def`**

Returns `some ftd` when `self = .Matched ftd`, or `none` for `.UnmatchedIgnore`.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `glob_file_type_def`;
assumed contract: `GlobFileTypeDefContract`). -/
@[step]
theorem Glob.file_type_def_spec (self : TyGlob)
    (h_ftd : GlobFileTypeDefContract) :
    Glob.file_type_def self ⦃ (result : Option FileTypeDef) =>
      match self with
      | .UnmatchedIgnore => result = none
      | .Matched ftd => result = some ftd ⦄ := by
  sorry

/-- **Spec theorem for `types::FileTypeDef::name`**

Forwards to `<String as Deref>::deref` on `self.«name»`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`alloc::string::String::deref`; assumed clause: `StringDerefClause`). -/
@[step]
theorem FileTypeDef.name_spec (env : IgnoreEnv) (self : FileTypeDef)
    (h_deref : StringDerefClause env) :
    FileTypeDef.impl.name self ⦃ (result : Str) =>
      env.strText result = self.«name» ⦄ := by
  sorry

/-- **Spec theorem for `types::FileTypeDef::globs`**
Claim: `exact`. -/
@[step]
theorem FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (result : Slice String) =>
      result.val = self.globs.val ⦄ := by
  sorry

-- ============================================================================
-- Types (6 = 5 + exact directory short-circuit)
-- ============================================================================

/-- **Spec theorem for `types::Types::empty`**

Constructs an empty `Types` matcher via `GlobSetBuilder::new` + `build` +
`unwrap` (guaranteed to succeed on an empty builder by `IgnoreGlobsetExtContract`),
establishing `typesMatcherInvariant env result` with empty `defs`, empty
`selections`, empty `glob_to_selection`, empty compiled `set`, and
`has_selected = false`.
Claim: `conditional` on `h_pool` and `h_gs`. -/
@[step]
theorem Types.empty_spec (env : IgnoreEnv)
    (h_pool : TypesMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env) :
    Types.empty ⦃ (result : Types) =>
      typesMatcherInvariant env result ∧
      result.defs.val = [] ∧
      result.selections.val = [] ∧
      result.glob_to_selection.val = [] ∧
      result.has_selected = false ∧
      env.globSetPatterns result.set = [] ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::is_empty`**

Tests whether `self.selections` is empty (note: counts stored selections, not
compiled globs).
Claim: `exact`. -/
@[step]
theorem Types.is_empty_spec (self : Types) :
    Types.is_empty self ⦃ (result : Bool) =>
      result = (tySelections self).isEmpty ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::len`**

Returns the number of stored selections `self.selections.length` (distinct from
compiled glob count).
Claim: `exact`. -/
@[step]
theorem Types.len_spec (self : Types) :
    Types.len self ⦃ (result : Usize) =>
      result.val = self.selections.length ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::definitions`**
Claim: `exact`. -/
@[step]
theorem Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (result : Slice FileTypeDef) =>
      result.val = self.defs.val ⦄ := by
  sorry

/-- **Exact directory short-circuit for `types::Types::matched`**

When `is_dir = true`, `Types::matched` unconditionally returns `Match::None`
without converting `path`, reading any filename, or consulting the compiled
`GlobSet` or pool.
Claim: `exact`. -/
@[step]
theorem Types.matched_dir_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : Types) (path : P) :
    Types.matched asRefInst self path true ⦃ (result : Match TyGlob) =>
      result = .None ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::matched`**

Under `typesMatcherInvariant env self` (which bundles the `matches_last` oracle
and both selection/mapping index bounds), returns `typesMatchDecision env self
(env.pathBytes p) is_dir`: `Match::None` for directories, empty selections, or
paths without a filename; the last matching selection's polarity and
`FileTypeDef`; or `Match::Ignore UnmatchedIgnore` when no glob matches and
`self.has_selected = true`.
Claim: `conditional` on `h_inv`, `h_asref`, `h_mem`, and `h_std`. -/
@[step]
theorem Types.matched_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : Types) (path : P) (p : FsPath)
    (is_dir : Bool)
    (h_inv : typesMatcherInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_mem : IgnoreMemchrExtContract)
    (h_std : IgnoreStdExtContract env) :
    Types.matched asRefInst self path is_dir ⦃ (result : Match TyGlob) =>
      result = typesMatchDecision env self (env.pathBytes p) is_dir ⦄ := by
  sorry

-- ============================================================================
-- TypesBuilder (9)
-- ============================================================================

/-- **Spec theorem for `types::TypesBuilder::new`**

Creates a `TypesBuilder` with an empty definitions map (`typesMapView = []`)
and empty `selections`.
Claim: `conditional` on `h_map`. -/
@[step]
theorem TypesBuilder.new_spec (env : IgnoreEnv) (h_map : TypesMapContract env) :
    TypesBuilder.new ⦃ (result : TypesBuilder) =>
      env.typesMapView result.defs_map = [] ∧
      result.selections.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::definitions`**

Returns all currently registered `FileTypeDef` entries in `self.defs_map`,
sorted in ascending order by `name`.
Claim: `conditional` on `h_map`, `h_alloc`, and `h_core`. -/
@[step]
theorem TypesBuilder.definitions_spec (env : IgnoreEnv) (self : TypesBuilder)
    (h_map : TypesMapContract env) (h_alloc : IgnoreAllocExtContract env)
    (h_core : IgnoreCoreExtContract env) :
    TypesBuilder.definitions self ⦃ (result : alloc.vec.Vec FileTypeDef) =>
      result.length = (env.typesMapView self.defs_map).length ∧
      (∀ ftd, ftd ∈ result.val ↔
        (ftd.«name», ftd.globs.val) ∈ env.typesMapView self.defs_map) ∧
      (∀ (i j : Nat) (hi : i < result.length) (hj : j < result.length),
        i < j → (result.val[i]'hi).«name» ≤ (result.val[j]'hj).«name») ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::build`**

Resolves `self.selections` against the already-populated `self.defs_map` (note:
`include:` directives are expanded eagerly during `add_def`, not at build time),
compiling the matching `GlobSet` and establishing `typesMatcherInvariant env ty`
on `Ok ty`. Returns `Err (UnrecognizedFileType _)` when any selected type name
is absent from `self.defs_map`, or `Err (Glob _ _)` on invalid glob syntax.
Note: capacity premise bounds aggregate expanded glob count in `Usize`.
Claim: `conditional` on `h_cap`, `h_ty`, and `h_ext`. -/
@[step]
theorem TypesBuilder.build_spec (env : IgnoreEnv) (self : TypesBuilder)
    (h_cap : self.selections.length +
      ((env.typesMapView self.defs_map).map (fun p => p.2.length)).sum *
      (self.selections.length + 1) < Usize.max)
    (h_ty : IgnoreTypesOpaqueBundle env) (h_ext : IgnoreExtBundle env) :
    TypesBuilder.build self
      ⦃ (res : core.result.Result Types IgnoreError) =>
        match res with
        | .Ok ty =>
          typesMatcherInvariant env ty ∧
          ty.selections.length = self.selections.length ∧
          (∀ s, s ∈ self.selections.val →
            match s with
            | .Select nm _ | .Negate nm _ => tmContains (env.typesMapView self.defs_map) nm = true)
        | .Err e =>
          match e with
          | .UnrecognizedFileType nm => tmContains (env.typesMapView self.defs_map) nm = false
          | .Glob _ _ => True
          | _ => False ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::select`**

Appends positive selections: when `typeName = "all"`, expands all currently
defined types in `self.defs_map` via `push_select_all`; otherwise appends
`.Select typeName ()`. Preserves `self.defs_map` with identity write-back.
Claim: `conditional` on `h_cap`, `h_map`, `h_str`, and `h_alloc`. -/
@[step]
theorem TypesBuilder.select_spec (env : IgnoreEnv) (self : TypesBuilder)
    (typeName : Str)
    (h_cap : if env.strText typeName = "all" then
        self.selections.length + (env.typesMapView self.defs_map).length ≤ Usize.max
      else self.selections.length < Usize.max)
    (h_map : TypesMapContract env) (h_str : IgnoreStrExtContract env)
    (h_alloc : IgnoreAllocExtContract env) :
    TypesBuilder.select self typeName
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.defs_map = self.defs_map ∧
          if env.strText typeName = "all" then
            b.selections.val =
              self.selections.val ++
                (env.typesMapView self.defs_map).map (fun p => .Select p.1 ())
          else
            b.selections.val = self.selections.val ++ [.Select (env.strText typeName) ()])
          res back ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::negate`**

Appends negated selections: when `typeName = "all"`, expands all currently
defined types in `self.defs_map` via `push_negate_all`; otherwise appends
`.Negate typeName ()`. Preserves `self.defs_map` with identity write-back.
Claim: `conditional` on `h_cap`, `h_map`, `h_str`, and `h_alloc`. -/
@[step]
theorem TypesBuilder.negate_spec (env : IgnoreEnv) (self : TypesBuilder)
    (typeName : Str)
    (h_cap : if env.strText typeName = "all" then
        self.selections.length + (env.typesMapView self.defs_map).length ≤ Usize.max
      else self.selections.length < Usize.max)
    (h_map : TypesMapContract env) (h_str : IgnoreStrExtContract env)
    (h_alloc : IgnoreAllocExtContract env) :
    TypesBuilder.negate self typeName
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.defs_map = self.defs_map ∧
          if env.strText typeName = "all" then
            b.selections.val =
              self.selections.val ++
                (env.typesMapView self.defs_map).map (fun p => .Negate p.1 ())
          else
            b.selections.val = self.selections.val ++ [.Negate (env.strText typeName) ()])
          res back ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::clear`**

Removes exactly the single key `typeName` from `self.defs_map` (note: `"all"`
has no special clear-all behavior). Preserves `self.selections` with identity
write-back.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `types_map::remove`;
assumed contract: `TypesMapContract`). -/
@[step]
theorem TypesBuilder.clear_spec (env : IgnoreEnv) (self : TypesBuilder)
    (typeName : Str) (h_map : TypesMapContract env) :
    TypesBuilder.clear self typeName
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            tmRemove (env.typesMapView self.defs_map) (env.strText typeName))
          res back ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::add`**

Registers `glob` under `typeName` iff `typeName` is non-empty, distinct from
`"all"`, and consists solely of alphanumeric characters (`env.isAlnum`),
updating `self.defs_map` via `tmInsertGlob`; otherwise returns
`Err Error::InvalidDefinition` leaving `self` completely unchanged.
Claim: `conditional` on `h_map`, `h_str`, `h_alloc`, and `h_core`. -/
@[step]
theorem TypesBuilder.add_spec (env : IgnoreEnv) (self : TypesBuilder)
    (typeName glob : Str) (h_map : TypesMapContract env)
    (h_str : IgnoreStrExtContract env) (h_alloc : IgnoreAllocExtContract env)
    (h_core : IgnoreCoreExtContract env) :
    TypesBuilder.add self typeName glob
      ⦃ (res : core.result.Result Unit IgnoreError) (b : TypesBuilder) =>
        let nm := env.strText typeName
        let valid := !nm.isEmpty && nm != "all" && nm.toList.all env.isAlnum
        tbAddResultValid (fun okFlag b' =>
          okFlag = valid ∧
          b'.selections = self.selections ∧
          if okFlag then
            env.typesMapView b'.defs_map =
              tmInsertGlob (env.typesMapView self.defs_map) nm (env.strText glob)
          else
            b' = self) res b ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::add_def`**

Parses a `"name:glob"` or `"name:include:other1,other2"` definition string and
eagerly expands `include:` references against the currently populated
`self.defs_map`. Atomically rejects malformed syntax or any missing referenced
type name with `Err Error::InvalidDefinition` leaving `self` unchanged.
Claim: `conditional` on `h_map`, `h_str`, `h_alloc`, and `h_core`. -/
@[step]
theorem TypesBuilder.add_def_spec (env : IgnoreEnv) (self : TypesBuilder)
    (typeDef : Str) (h_map : TypesMapContract env)
    (h_str : IgnoreStrExtContract env) (h_alloc : IgnoreAllocExtContract env)
    (h_core : IgnoreCoreExtContract env) :
    TypesBuilder.add_def self typeDef
      ⦃ (res : core.result.Result Unit IgnoreError) (b : TypesBuilder) =>
        let parsed := parseTypeDefPure (env.strText typeDef)
        tbAddResultValid (fun okFlag b' =>
          b'.selections = self.selections ∧
          match tmApplyDef (env.typesMapView self.defs_map) parsed with
          | some nextMap => okFlag = true ∧ env.typesMapView b'.defs_map = nextMap
          | none => okFlag = false ∧ b' = self) res b ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::add_defaults`**

Loads the built-in default file-type definitions into `self.defs_map` while
preserving `self.selections` and identity write-back.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `add_default_types`;
assumed contract: `AddDefaultTypesContract`). -/
@[step]
theorem TypesBuilder.add_defaults_spec (env : IgnoreEnv) (self : TypesBuilder)
    (h_def : AddDefaultTypesContract env) :
    TypesBuilder.add_defaults self
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          ∀ k gs, (k, gs) ∈ env.defaultTypesView →
            ∀ g, g ∈ gs →
              ∃ gs', tmLookup (env.typesMapView b.defs_map) k = some gs' ∧ g ∈ gs')
          res back ⦄ := by
  sorry

end ignore.types
