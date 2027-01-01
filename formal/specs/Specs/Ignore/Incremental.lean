import Proofs.Ignore.Incremental

open Aeneas Aeneas.Std Result
open ignore ignore.incremental
open core.convert
open Specs.Defs.AeneasCommon Specs.Defs.Ignore

namespace ignore.incremental

recall IncrementalIgnore.root_spec (env : IgnoreEnv) (self : IncrementalIgnore)
    (hDeref : PathBufDerefClause env) :
    IncrementalIgnore.impl.root self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄

recall IncrementalIgnore.normalize_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : IncrementalIgnore) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env) :
    IncrementalIgnore.normalize asRefInst self path
      ⦃ (res : Option FsPathBuf) =>
        let isStdin := match self.ignore with | .Stdin => true | _ => false
        let cached := (env.onceLockVal self.normalized_root).map
          (fun o => o.map env.pathBufBytes)
        res.map env.pathBufBytes =
          normalizeIncrementalPath isStdin env.currentDir cached
            (env.pathBufBytes self.root) (env.pathBytes target) ⦄

recall IncrementalIgnore.matched_with_errors_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : IncrementalIgnore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : incrementalInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hInc : IgnoreIncrementalOpaqueBundle env) :
    IncrementalIgnore.matched_with_errors asRefInst self path is_dir
      ⦃ (res : IncrementalMatch × Option IgnoreError) (inc' : IncrementalIgnore) =>
        incrementalMatchRel env self (env.pathBytes target) is_dir
          res.1 res.2 inc' ⦄

recall IncrementalIgnore.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : IncrementalIgnore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : incrementalInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hInc : IgnoreIncrementalOpaqueBundle env) :
    IncrementalIgnore.matched asRefInst self path is_dir
      ⦃ (m : IncrementalMatch) (inc' : IncrementalIgnore) =>
        ∃ err, incrementalMatchRel env self (env.pathBytes target) is_dir
          m err inc' ⦄

recall IncrementalMatch.is_none_spec (self : IncrementalMatch) :
    IncrementalMatch.is_none self ⦃ (res : Bool) =>
      res = matchIsNone self.mat ⦄

recall IncrementalMatch.is_ignore_spec (self : IncrementalMatch) :
    IncrementalMatch.is_ignore self ⦃ (res : Bool) =>
      res = matchIsIgnore self.mat ⦄

recall IncrementalMatch.is_whitelist_spec (self : IncrementalMatch) :
    IncrementalMatch.is_whitelist self ⦃ (res : Bool) =>
      res = matchIsWhitelist self.mat ⦄

recall IncrementalMatch.should_descend_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.should_descend self ⦃ (res : Bool) =>
      res = self.should_descend ⦄

recall IncrementalMatch.is_within_depth_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.is_within_depth self ⦃ (res : Bool) =>
      res = self.is_within_depth ⦄

recall IncrementalMatch.invert_spec (self : IncrementalMatch) :
    IncrementalMatch.invert self ⦃ (res : IncrementalMatch) =>
      res = { self with mat := matchInvert self.mat } ⦄

end ignore.incremental
