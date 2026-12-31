import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.Ignore

namespace ignore.types

-- ============================================================================
-- Glob & FileTypeDef (3)
-- ============================================================================

/-- **Spec theorem for `types::Glob::file_type_def`**

Returns `some ftd` when the match came from a defined file type, or `none` for
an unmatched ignore.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `glob_file_type_def`;
assumed contract: `IgnoreTypesOpaqueContract`). -/
@[step]
theorem Glob.file_type_def_spec (self : TyGlob)
    (h_ty : IgnoreTypesOpaqueContract) :
    Glob.file_type_def self ⦃ (_ : Option FileTypeDef) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::FileTypeDef::name`**
Claim: `conditional` on `h_ext` (`String::deref`). -/
@[step]
theorem FileTypeDef.name_spec (self : FileTypeDef) (h_ext : IgnoreExtContract) :
    FileTypeDef.impl.name self ⦃ (_ : Str) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::FileTypeDef::globs`**
Claim: `exact`. -/
@[step]
theorem FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (result : Slice String) =>
      result.val = self.globs.val ⦄ := by
  sorry

-- ============================================================================
-- Types (5)
-- ============================================================================

/-- **Spec theorem for `types::Types::empty`**

Constructs an empty `Types` matcher with no definitions, no selections, and
`has_selected = false`.
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem Types.empty_spec
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    Types.empty ⦃ (result : Types) =>
      result.defs.val = [] ∧
      result.selections.val = [] ∧
      result.has_selected = false ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::is_empty`**
Claim: `conditional` on `h_ext` (`GlobSet::is_empty`). -/
@[step]
theorem Types.is_empty_spec (self : Types) (h_ext : IgnoreExtContract) :
    Types.is_empty self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::len`**
Claim: `conditional` on `h_ext` (`GlobSet::len`). -/
@[step]
theorem Types.len_spec (self : Types) (h_ext : IgnoreExtContract) :
    Types.len self ⦃ (_ : Usize) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::definitions`**
Claim: `exact`. -/
@[step]
theorem Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (result : Slice FileTypeDef) =>
      result.val = self.defs.val ⦄ := by
  sorry

/-- **Spec theorem for `types::Types::matched`**

Always returns `Match::None` when `is_dir = true`; for files, returns
`Match::Whitelist` / `Match::Ignore` according to the last matching selection,
or `Match::Ignore UnmatchedIgnore` when nothing matches and `self.has_selected = true`.
Claim: `conditional` on `h_asref`, `h_ty`, `h_ext`, and index consistency
between `matches_last`, `glob_to_selection`, and `selections`. -/
@[step]
theorem Types.matched_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : Types) (path : P) (is_dir : Bool)
    (h_asref : asRefPathOk asRefInst path)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract)
    (h_idx : ∀ (nm : OsStrTy),
      types.matches_pool.matches_last self.matches self.set nm
        ⦃ (res : Option Usize) =>
          match res with
          | none => True
          | some i =>
            ∃ (h1 : i.val < vecLen self.glob_to_selection),
              (self.glob_to_selection.val[i.val]'h1).1.val <
                vecLen self.selections ⦄) :
    Types.matched asRefInst self path is_dir ⦃ (result : Match TyGlob) =>
      if is_dir then result = .None
      else
        match result with
        | .None => True
        | .Ignore .UnmatchedIgnore => self.has_selected = true
        | .Ignore (.Matched _) => True
        | .Whitelist (.Matched _) => True
        | .Whitelist .UnmatchedIgnore => False ⦄ := by
  sorry

-- ============================================================================
-- TypesBuilder (9)
-- ============================================================================

/-- **Spec theorem for `types::TypesBuilder::new`**

Creates a `TypesBuilder` with an empty definitions map and empty selections.
Claim: `conditional` on `h_ty`. -/
@[step]
theorem TypesBuilder.new_spec (h_ty : IgnoreTypesOpaqueContract) :
    TypesBuilder.new ⦃ (result : TypesBuilder) =>
      result.selections.val = [] ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::definitions`**

Returns all currently registered `FileTypeDef` entries sorted by name.
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem TypesBuilder.definitions_spec (self : TypesBuilder)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.definitions self ⦃ (_ : alloc.vec.Vec FileTypeDef) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::build`**

Resolves selections and transitive `include:` directives into a `Types` matcher,
returning `Err (Error::UnrecognizedFileType ...)` or `Err (Error::Glob ...)` on error.
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem TypesBuilder.build_spec (self : TypesBuilder)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.build self
      ⦃ (_ : core.result.Result Types IgnoreError) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::select`**

Adds a positive selection for `typeName` (or all defined types when `"all"`).
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem TypesBuilder.select_spec (self : TypesBuilder) (typeName : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.select self typeName
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::negate`**

Adds a negated selection for `typeName` (or all defined types when `"all"`).
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem TypesBuilder.negate_spec (self : TypesBuilder) (typeName : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.negate self typeName
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::clear`**

Removes all glob definitions for `typeName` (or clears the entire map on `"all"`).
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem TypesBuilder.clear_spec (self : TypesBuilder) (typeName : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.clear self typeName
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::add`**

Registers `glob` under file type `typeName`, rejecting `"all"` or invalid
name characters with `Err Error::InvalidDefinition`.
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem TypesBuilder.add_spec (self : TypesBuilder) (typeName glob : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.add self typeName glob
      ⦃ (res : core.result.Result Unit IgnoreError) (_ : TypesBuilder) =>
        match res with
        | .Ok () => True
        | .Err e => e = .InvalidDefinition ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::add_def`**

Parses a `"name:glob"` or `"name:include:other"` specification string,
returning `Err Error::InvalidDefinition` on malformed input.
Claim: `conditional` on `h_ty` and `h_ext`. -/
@[step]
theorem TypesBuilder.add_def_spec (self : TypesBuilder) (typeDef : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.add_def self typeDef
      ⦃ (res : core.result.Result Unit IgnoreError) (_ : TypesBuilder) =>
        match res with
        | .Ok () => True
        | .Err e => e = .InvalidDefinition ⦄ := by
  sorry

/-- **Spec theorem for `types::TypesBuilder::add_defaults`**

Loads the built-in default file-type definitions into `self`.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `add_default_types`;
assumed contract: `IgnoreTypesOpaqueContract`). -/
@[step]
theorem TypesBuilder.add_defaults_spec (self : TypesBuilder)
    (h_ty : IgnoreTypesOpaqueContract) :
    TypesBuilder.add_defaults self
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄ := by
  sorry

end ignore.types
