import Proofs.Ignore.Incremental

open Aeneas Aeneas.Std Result
open ignore ignore.incremental
open core.convert
open Specs.Defs.Ignore

namespace ignore.incremental

recall IncrementalIgnore.root_spec (env : IgnoreEnv) (self : IncrementalIgnore)
    (h_deref : PathBufDerefClause env) :
    IncrementalIgnore.impl.root self ⦃ (result : FsPath) =>
      env.pathBytes result = env.pathBufBytes self.root ⦄

recall IncrementalIgnore.normalize_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_ext : IgnoreExtBundle env) :
    IncrementalIgnore.normalize asRefInst self path
      ⦃ (result : Option FsPathBuf) =>
        result.map env.pathBufBytes =
          normalizePathPure (env.pathBufBytes self.root) (env.pathBytes p) ⦄

recall IncrementalIgnore.matched_with_errors_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (p : FsPath) (is_dir : Bool)
    (h_inv : incrementalInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_inc : IgnoreIncrementalOpaqueBundle env)
    (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env)
    (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    IncrementalIgnore.matched_with_errors asRefInst self path is_dir
      ⦃ (pair : IncrementalMatch × Option IgnoreError)
        (inc' : IncrementalIgnore) =>
        incrementalMatchRel env self (env.pathBytes p) is_dir pair.1 pair.2 inc' ⦄

recall IncrementalIgnore.matched_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (p : FsPath) (is_dir : Bool)
    (h_inv : incrementalInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_inc : IgnoreIncrementalOpaqueBundle env)
    (h_dir : IgnoreDirOpaqueBundle env)
    (h_gi : IgnoreGitignoreOpaqueBundle env)
    (h_ty : IgnoreTypesOpaqueBundle env)
    (h_ext : IgnoreExtBundle env) :
    IncrementalIgnore.matched asRefInst self path is_dir
      ⦃ (m : IncrementalMatch) (inc' : IncrementalIgnore) =>
        ∃ err : Option IgnoreError,
          incrementalMatchRel env self (env.pathBytes p) is_dir m err inc' ⦄

recall IncrementalMatch.is_none_spec (self : IncrementalMatch) :
    IncrementalMatch.is_none self ⦃ (result : Bool) =>
      result = matchIsNone self.mat ⦄

recall IncrementalMatch.is_ignore_spec (self : IncrementalMatch) :
    IncrementalMatch.is_ignore self ⦃ (result : Bool) =>
      result = matchIsIgnore self.mat ⦄

recall IncrementalMatch.is_whitelist_spec (self : IncrementalMatch) :
    IncrementalMatch.is_whitelist self ⦃ (result : Bool) =>
      result = matchIsWhitelist self.mat ⦄

recall IncrementalMatch.should_descend_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.should_descend self ⦃ (result : Bool) =>
      result = self.should_descend ⦄

recall IncrementalMatch.is_within_depth_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.is_within_depth self ⦃ (result : Bool) =>
      result = self.is_within_depth ⦄

recall IncrementalMatch.invert_spec (self : IncrementalMatch) :
    IncrementalMatch.invert self ⦃ (result : IncrementalMatch) =>
      result = { self with mat := matchInvert self.mat } ⦄

end ignore.incremental
