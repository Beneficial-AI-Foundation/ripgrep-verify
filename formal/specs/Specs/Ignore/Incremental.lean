import Proofs.Ignore.Incremental

open Aeneas Aeneas.Std Result
open ignore ignore.incremental
open core.convert
open Specs.Defs.Ignore

namespace ignore.incremental

recall IncrementalIgnore.root_spec (self : IncrementalIgnore)
    (h_ext : IgnoreExtContract) :
    IncrementalIgnore.impl.root self ⦃ (_ : FsPath) => True ⦄

recall IncrementalIgnore.normalize_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (h_asref : asRefPathOk asRefInst path) (h_ext : IgnoreExtContract) :
    IncrementalIgnore.normalize asRefInst self path
      ⦃ (_ : Option FsPathBuf) => True ⦄

recall IncrementalIgnore.matched_with_errors_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (is_dir : Bool) (h_asref : asRefPathOk asRefInst path)
    (h_inc : IgnoreIncrementalOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    IncrementalIgnore.matched_with_errors asRefInst self path is_dir
      ⦃ (_ : IncrementalMatch × Option IgnoreError) (_ : IncrementalIgnore) =>
        True ⦄

recall IncrementalIgnore.matched_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (is_dir : Bool) (h_asref : asRefPathOk asRefInst path)
    (h_inc : IgnoreIncrementalOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    IncrementalIgnore.matched asRefInst self path is_dir
      ⦃ (_ : IncrementalMatch) (_ : IncrementalIgnore) => True ⦄

recall IncrementalMatch.is_none_spec (self : IncrementalMatch) :
    IncrementalMatch.is_none self ⦃ (result : Bool) =>
      match self.mat with
      | .None => result = true
      | .Ignore _ | .Whitelist _ => result = false ⦄

recall IncrementalMatch.is_ignore_spec (self : IncrementalMatch) :
    IncrementalMatch.is_ignore self ⦃ (result : Bool) =>
      match self.mat with
      | .Ignore _ => result = true
      | .None | .Whitelist _ => result = false ⦄

recall IncrementalMatch.is_whitelist_spec (self : IncrementalMatch) :
    IncrementalMatch.is_whitelist self ⦃ (result : Bool) =>
      match self.mat with
      | .Whitelist _ => result = true
      | .None | .Ignore _ => result = false ⦄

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
