import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore
import Proofs.Ignore.Lib
import Proofs.Ignore.Gitignore
import Proofs.Ignore.Overrides
import Proofs.Ignore.Types

open Aeneas Aeneas.Std Result
open ignore ignore.incremental
open core.convert
open Specs.Defs.Ignore

namespace ignore.incremental

-- ============================================================================
-- IncrementalIgnore (4)
-- ============================================================================

/-- **Spec theorem for `IncrementalIgnore::root`**

Forwards to `<PathBuf as Deref>::deref` on `self.root`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`std::path::PathBuf::deref`; assumed clause: `PathBufDerefClause`). -/
@[step]
theorem IncrementalIgnore.root_spec (env : IgnoreEnv) (self : IncrementalIgnore)
    (h_deref : PathBufDerefClause env) :
    IncrementalIgnore.impl.root self ⦃ (result : FsPath) =>
      env.pathBytes result = env.pathBufBytes self.root ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalIgnore::normalize`**

Lexically normalizes `path` relative to `self.root` (resolving `.` and `..`,
handling `"-"` stdin sentinel, and stripping `self.root`), returning `none` if
the normalized path lies outside `self.root`.
Note: the extracted `OnceLock::get_or_init` for `self.normalized_root` does not
thread an updated cache state back out of `self` (Aeneas interior-mutability
erasure), so cache-population persistence across calls is not observable in the
extracted signature.
Claim: `conditional` on `h_asref` and `h_ext`. -/
@[step]
theorem IncrementalIgnore.normalize_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : IncrementalIgnore) (path : P)
    (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_ext : IgnoreExtBundle env) :
    IncrementalIgnore.normalize asRefInst self path
      ⦃ (result : Option FsPathBuf) =>
        result.map env.pathBufBytes =
          normalizePathPure (env.pathBufBytes self.root) (env.pathBytes p) ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalIgnore::matched_with_errors`**

Evaluates incremental directory-cached ignore, override, type, hidden, depth,
and filesize rules for a root-relative path without `..` components, returning
`(IncrementalMatch, Option IgnoreError)` and updated cache `inc'`. Preserves
`incrementalInvariant`, reuses already-cached directories in `self.dirs`,
retains valid rules when partial ignore-file errors are reported, and sets
`should_descend = false` on ignored entries or non-directories.
Note: faithful to upstream code, out-of-depth files (below `min_depth` or
above `max_depth`) produce `is_within_depth = false` despite rustdoc stating
`true` for non-directories.
Claim: `conditional` on `h_inv`, `h_asref`, `h_inc`, `h_dir`, `h_gi`, `h_ty`,
and `h_ext`. -/
@[step]
theorem IncrementalIgnore.matched_with_errors_spec {P : Type} (env : IgnoreEnv)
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
        incrementalMatchRel env self (env.pathBytes p) is_dir pair.1 pair.2 inc' ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalIgnore::matched`**

Convenience wrapper over `matched_with_errors` that logs any partial load error
via `log_load_err` and returns the same `IncrementalMatch` and updated cache
state `inc'`.
Claim: `conditional` on `h_inv`, `h_asref`, `h_inc`, `h_dir`, `h_gi`, `h_ty`,
and `h_ext`. -/
@[step]
theorem IncrementalIgnore.matched_spec {P : Type} (env : IgnoreEnv)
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
          incrementalMatchRel env self (env.pathBytes p) is_dir m err inc' ⦄ := by
  sorry

-- ============================================================================
-- IncrementalMatch (6)
-- ============================================================================

/-- **Spec theorem for `IncrementalMatch::is_none`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.is_none_spec (self : IncrementalMatch) :
    IncrementalMatch.is_none self ⦃ (result : Bool) =>
      result = matchIsNone self.mat ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalMatch::is_ignore`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.is_ignore_spec (self : IncrementalMatch) :
    IncrementalMatch.is_ignore self ⦃ (result : Bool) =>
      result = matchIsIgnore self.mat ⦄ := by
  sorry

/-- **Spec theorem for `IncrementalMatch::is_whitelist`**
Claim: `exact`. -/
@[step]
theorem IncrementalMatch.is_whitelist_spec (self : IncrementalMatch) :
    IncrementalMatch.is_whitelist self ⦃ (result : Bool) =>
      result = matchIsWhitelist self.mat ⦄ := by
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
