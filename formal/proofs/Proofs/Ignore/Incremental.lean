import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore

open Aeneas Aeneas.Std Result
open ignore ignore.incremental
open core.convert
open Specs.Defs.Ignore

namespace ignore.incremental

-- ============================================================================
-- IncrementalIgnore (4)
-- ============================================================================

/-- **Spec theorem for `IncrementalIgnore::root`**
Claim: `conditional` on `h_ext` (`PathBuf::deref`). -/
@[step]
theorem IncrementalIgnore.root_spec (self : IncrementalIgnore)
    (h_ext : IgnoreExtContract) :
    IncrementalIgnore.impl.root self ⦃ (_ : FsPath) => True ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalIgnore::normalize`**

Normalizes `path` relative to `self.root` (lexical component cleanup and
prefix check), returning `none` if `path` lies outside `self.root`.
Claim: `conditional` on `h_asref` and `h_ext`. -/
@[step]
theorem IncrementalIgnore.normalize_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (h_asref : asRefPathOk asRefInst path) (h_ext : IgnoreExtContract) :
    IncrementalIgnore.normalize asRefInst self path
      ⦃ (_ : Option FsPathBuf) => True ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalIgnore::matched_with_errors`**

Evaluates incremental directory-cached ignore, override, type, hidden, depth,
and filesize rules for `path`, returning both the `IncrementalMatch` and any
partial error encountered while loading ignore files.
Claim: `conditional` on `h_asref`, `h_inc`, `h_dir`, `h_gi`, `h_ty`, and `h_ext`. -/
@[step]
theorem IncrementalIgnore.matched_with_errors_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (is_dir : Bool) (h_asref : asRefPathOk asRefInst path)
    (h_inc : IgnoreIncrementalOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    IncrementalIgnore.matched_with_errors asRefInst self path is_dir
      ⦃ (_ : IncrementalMatch × Option IgnoreError) (_ : IncrementalIgnore) =>
        True ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalIgnore::matched`**

Convenience wrapper over `matched_with_errors` that logs any partial load error
and returns the `IncrementalMatch`.
Claim: `conditional` on `h_asref`, `h_inc`, `h_dir`, `h_gi`, `h_ty`, and `h_ext`. -/
@[step]
theorem IncrementalIgnore.matched_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (is_dir : Bool) (h_asref : asRefPathOk asRefInst path)
    (h_inc : IgnoreIncrementalOpaqueContract) (h_dir : IgnoreDirOpaqueContract)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ty : IgnoreTypesOpaqueContract)
    (h_ext : IgnoreExtContract) :
    IncrementalIgnore.matched asRefInst self path is_dir
      ⦃ (_ : IncrementalMatch) (_ : IncrementalIgnore) => True ⦄ := by
  sorry

-- ============================================================================
-- IncrementalMatch (6)
-- ============================================================================

/-- **Spec theorem for `IncrementalMatch::is_none`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.is_none_spec (self : IncrementalMatch) :
    IncrementalMatch.is_none self ⦃ (result : Bool) =>
      match self.mat with
      | .None => result = true
      | .Ignore _ | .Whitelist _ => result = false ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalMatch::is_ignore`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.is_ignore_spec (self : IncrementalMatch) :
    IncrementalMatch.is_ignore self ⦃ (result : Bool) =>
      match self.mat with
      | .Ignore _ => result = true
      | .None | .Whitelist _ => result = false ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalMatch::is_whitelist`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.is_whitelist_spec (self : IncrementalMatch) :
    IncrementalMatch.is_whitelist self ⦃ (result : Bool) =>
      match self.mat with
      | .Whitelist _ => result = true
      | .None | .Ignore _ => result = false ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalMatch::should_descend`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.should_descend_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.should_descend self ⦃ (result : Bool) =>
      result = self.should_descend ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalMatch::is_within_depth`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.is_within_depth_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.is_within_depth self ⦃ (result : Bool) =>
      result = self.is_within_depth ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalMatch::invert`**

Inverts `self.mat` while preserving `should_descend` and `is_within_depth`.
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.invert_spec (self : IncrementalMatch) :
    IncrementalMatch.invert self ⦃ (result : IncrementalMatch) =>
      result = { self with mat := matchInvert self.mat } ⦄ := by
  sorry

end ignore.incremental
