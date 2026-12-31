import Proofs.Ignore.Types

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.Ignore

namespace ignore.types

recall Glob.file_type_def_spec (self : TyGlob)
    (h_ftd : GlobFileTypeDefContract) :
    Glob.file_type_def self ⦃ (result : Option FileTypeDef) =>
      match self with
      | .UnmatchedIgnore => result = none
      | .Matched ftd => result = some ftd ⦄

recall FileTypeDef.name_spec (env : IgnoreEnv) (self : FileTypeDef)
    (h_deref : StringDerefClause env) :
    FileTypeDef.impl.name self ⦃ (result : Str) =>
      env.strText result = self.«name» ⦄

recall FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (result : Slice String) =>
      result.val = self.globs.val ⦄

recall Types.empty_spec (env : IgnoreEnv)
    (h_pool : TypesMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env) :
    Types.empty ⦃ (result : Types) =>
      typesMatcherInvariant env result ∧
      result.defs.val = [] ∧
      result.selections.val = [] ∧
      result.glob_to_selection.val = [] ∧
      result.has_selected = false ∧
      env.globSetPatterns result.set = [] ⦄

recall Types.is_empty_spec (self : Types) :
    Types.is_empty self ⦃ (result : Bool) =>
      result = (tySelections self).isEmpty ⦄

recall Types.len_spec (self : Types) :
    Types.len self ⦃ (result : Usize) =>
      result.val = self.selections.length ⦄

recall Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (result : Slice FileTypeDef) =>
      result.val = self.defs.val ⦄

recall Types.matched_dir_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : Types) (path : P) :
    Types.matched asRefInst self path true ⦃ (result : Match TyGlob) =>
      result = .None ⦄

recall Types.matched_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : Types) (path : P) (p : FsPath)
    (is_dir : Bool)
    (h_inv : typesMatcherInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_mem : IgnoreMemchrExtContract)
    (h_std : IgnoreStdExtContract env) :
    Types.matched asRefInst self path is_dir ⦃ (result : Match TyGlob) =>
      result = typesMatchDecision env self (env.pathBytes p) is_dir ⦄

recall TypesBuilder.new_spec (env : IgnoreEnv) (h_map : TypesMapContract env) :
    TypesBuilder.new ⦃ (result : TypesBuilder) =>
      env.typesMapView result.defs_map = [] ∧
      result.selections.val = [] ⦄

recall TypesBuilder.definitions_spec (env : IgnoreEnv) (self : TypesBuilder)
    (h_map : TypesMapContract env) (h_alloc : IgnoreAllocExtContract env)
    (h_core : IgnoreCoreExtContract env) :
    TypesBuilder.definitions self ⦃ (result : alloc.vec.Vec FileTypeDef) =>
      result.length = (env.typesMapView self.defs_map).length ∧
      (∀ ftd, ftd ∈ result.val ↔
        (ftd.«name», ftd.globs.val) ∈ env.typesMapView self.defs_map) ∧
      (∀ (i j : Nat) (hi : i < result.length) (hj : j < result.length),
        i < j → (result.val[i]'hi).«name» ≤ (result.val[j]'hj).«name») ⦄

recall TypesBuilder.build_spec (env : IgnoreEnv) (self : TypesBuilder)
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
          | _ => False ⦄

recall TypesBuilder.select_spec (env : IgnoreEnv) (self : TypesBuilder)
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
          res back ⦄

recall TypesBuilder.negate_spec (env : IgnoreEnv) (self : TypesBuilder)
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
          res back ⦄

recall TypesBuilder.clear_spec (env : IgnoreEnv) (self : TypesBuilder)
    (typeName : Str) (h_map : TypesMapContract env) :
    TypesBuilder.clear self typeName
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            tmRemove (env.typesMapView self.defs_map) (env.strText typeName))
          res back ⦄

recall TypesBuilder.add_spec (env : IgnoreEnv) (self : TypesBuilder)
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
            b' = self) res b ⦄

recall TypesBuilder.add_def_spec (env : IgnoreEnv) (self : TypesBuilder)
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
          | none => okFlag = false ∧ b' = self) res b ⦄

recall TypesBuilder.add_defaults_spec (env : IgnoreEnv) (self : TypesBuilder)
    (h_def : AddDefaultTypesContract env) :
    TypesBuilder.add_defaults self
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          ∀ k gs, (k, gs) ∈ env.defaultTypesView →
            ∀ g, g ∈ gs →
              ∃ gs', tmLookup (env.typesMapView b.defs_map) k = some gs' ∧ g ∈ gs')
          res back ⦄

end ignore.types
