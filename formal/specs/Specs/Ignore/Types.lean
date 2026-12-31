import Proofs.Ignore.Types

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.Ignore

namespace ignore.types

recall Glob.file_type_def_spec (self : TyGlob)
    (h_ty : IgnoreTypesOpaqueContract) :
    Glob.file_type_def self ⦃ (_ : Option FileTypeDef) => True ⦄

recall FileTypeDef.name_spec (self : FileTypeDef) (h_ext : IgnoreExtContract) :
    FileTypeDef.impl.name self ⦃ (_ : Str) => True ⦄

recall FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (result : Slice String) =>
      result.val = self.globs.val ⦄

recall Types.empty_spec
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    Types.empty ⦃ (result : Types) =>
      result.defs.val = [] ∧
      result.selections.val = [] ∧
      result.has_selected = false ⦄

recall Types.is_empty_spec (self : Types) (h_ext : IgnoreExtContract) :
    Types.is_empty self ⦃ (_ : Bool) => True ⦄

recall Types.len_spec (self : Types) (h_ext : IgnoreExtContract) :
    Types.len self ⦃ (_ : Usize) => True ⦄

recall Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (result : Slice FileTypeDef) =>
      result.val = self.defs.val ⦄

recall Types.matched_spec {P : Type _} (asRefInst : AsRef P FsPath)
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
        | .Whitelist .UnmatchedIgnore => False ⦄

recall TypesBuilder.new_spec (h_ty : IgnoreTypesOpaqueContract) :
    TypesBuilder.new ⦃ (result : TypesBuilder) =>
      result.selections.val = [] ⦄

recall TypesBuilder.definitions_spec (self : TypesBuilder)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.definitions self ⦃ (_ : alloc.vec.Vec FileTypeDef) => True ⦄

recall TypesBuilder.build_spec (self : TypesBuilder)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.build self
      ⦃ (_ : core.result.Result Types IgnoreError) => True ⦄

recall TypesBuilder.select_spec (self : TypesBuilder) (typeName : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.select self typeName
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄

recall TypesBuilder.negate_spec (self : TypesBuilder) (typeName : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.negate self typeName
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄

recall TypesBuilder.clear_spec (self : TypesBuilder) (typeName : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.clear self typeName
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄

recall TypesBuilder.add_spec (self : TypesBuilder) (typeName glob : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.add self typeName glob
      ⦃ (res : core.result.Result Unit IgnoreError) (_ : TypesBuilder) =>
        match res with
        | .Ok () => True
        | .Err e => e = .InvalidDefinition ⦄

recall TypesBuilder.add_def_spec (self : TypesBuilder) (typeDef : Str)
    (h_ty : IgnoreTypesOpaqueContract) (h_ext : IgnoreExtContract) :
    TypesBuilder.add_def self typeDef
      ⦃ (res : core.result.Result Unit IgnoreError) (_ : TypesBuilder) =>
        match res with
        | .Ok () => True
        | .Err e => e = .InvalidDefinition ⦄

recall TypesBuilder.add_defaults_spec (self : TypesBuilder)
    (h_ty : IgnoreTypesOpaqueContract) :
    TypesBuilder.add_defaults self
      ⦃ (_ : TypesBuilder) (_ : TypesBuilder → TypesBuilder) => True ⦄

end ignore.types
