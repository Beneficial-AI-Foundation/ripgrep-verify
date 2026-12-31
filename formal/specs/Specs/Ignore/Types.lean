import Proofs.Ignore.Types

open Aeneas Aeneas.Std Result
open ignore ignore.types
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.types

recall Glob.file_type_def_spec (self : TyGlob)
    (hFtd : GlobFileTypeDefContract) :
    Glob.file_type_def self ⦃ (res : Option FileTypeDef) =>
      match self with
      | .UnmatchedIgnore => res = none
      | .Matched ftd => res = some ftd ⦄

recall FileTypeDef.name_spec (env : IgnoreEnv) (self : FileTypeDef)
    (hFit : StringFitsUsize self.«name»)
    (hStr : StringDerefClause env) :
    FileTypeDef.impl.name self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.«name» ∧
      ValidUtf8 res self.«name» ⦄

recall FileTypeDef.globs_spec (self : FileTypeDef) :
    FileTypeDef.impl.globs self ⦃ (res : Slice String) =>
      res.val = self.globs.val ⦄

recall Types.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreTypesOpaqueBundle env) :
    Types.empty ⦃ (ty : Types) =>
      typesMatcherInvariant env ty ∧
      ty.defs.val = [] ∧
      tySelections ty = [] ∧
      ty.has_selected = false ∧
      ty.glob_to_selection.val = [] ∧
      env.globSetSpecs ty.set = [] ⦄

recall Types.is_empty_spec (self : Types) :
    Types.is_empty self ⦃ (res : Bool) =>
      res = (tySelections self).isEmpty ⦄

recall Types.len_spec (self : Types) :
    Types.len self ⦃ (res : Usize) =>
      res.val = (tySelections self).length ⦄

recall Types.definitions_spec (self : Types) :
    Types.definitions self ⦃ (res : Slice FileTypeDef) =>
      res.val = self.defs.val ⦄

recall Types.matched_dir_spec {P : Type}
    (asRefInst : AsRef P FsPath) (self : Types) (path : P) :
    Types.matched asRefInst self path true ⦃ (res : Match TyGlob) =>
      res = .None ⦄

recall Types.matched_spec {P : Type}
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
      res = typesMatchDecision env self (env.pathBytes target) is_dir ⦄

recall TypesBuilder.new_spec (env : IgnoreEnv)
    (hMap : TypesMapReadContract env) :
    TypesBuilder.new ⦃ (tb : TypesBuilder) =>
      env.typesMapView tb.defs_map = [] ∧ tb.selections.val = [] ⦄

recall TypesBuilder.definitions_spec (env : IgnoreEnv) (self : TypesBuilder)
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
          List.Perm (defs.val[i]'h2).globs.val (raw[i]'h1).2) ⦄

recall TypesBuilder.build_spec (env : IgnoreEnv) (self : TypesBuilder)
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
            (∃ msg, e = .Glob none msg) ∧ ¬ specs.isEmpty ⦄

recall TypesBuilder.select_spec (env : IgnoreEnv)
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
          res back ⦄

recall TypesBuilder.negate_spec (env : IgnoreEnv)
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
          res back ⦄

recall TypesBuilder.clear_spec (env : IgnoreEnv)
    (self : TypesBuilder) («name» : Str)
    (hUtf8 : env.strIsValidUtf8 «name»)
    (hRem : TypesMapRemoveClause env) :
    TypesBuilder.clear self «name»
      ⦃ (res : TypesBuilder) (back : TypesBuilder → TypesBuilder) =>
        tbSetterPost (fun b =>
          b.selections = self.selections ∧
          env.typesMapView b.defs_map =
            tmRemove (env.typesMapView self.defs_map) (env.strText «name»))
          res back ⦄

recall TypesBuilder.add_spec (env : IgnoreEnv)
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
            else env.typesMapView self.defs_map) res b ⦄

recall TypesBuilder.add_def_spec (env : IgnoreEnv)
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
          res = .Ok () ∧ env.typesMapView b.defs_map = m' ⦄

recall TypesBuilder.add_defaults_spec (env : IgnoreEnv) (self : TypesBuilder)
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
              (env.typesMapView self.defs_map)) res back ⦄

end ignore.types
