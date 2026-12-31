import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.Ignore
import Proofs.Ignore.Lib
import Proofs.Ignore.Gitignore
import Proofs.Ignore.Overrides
import Proofs.Ignore.Types

/-!
# Functional Specifications for `ignore::incremental` (`Proofs.Ignore.Incremental`)

10 public API specifications covering `IncrementalIgnore` and
`IncrementalMatch`:
- `IncrementalIgnore::normalize` branches on `RootIgnore` (always returning
  `none` on `Stdin`, even for `"-"`), models `std::path::absolute` + cached
  `normalized_root` (`OnceLock::get_or_init`) + lexical cleanup + prefix strip;
- `IncrementalIgnore::{matched_with_errors, matched}` preserve
  `incrementalInvariant` over ALL embedded matchers and follow source-grounded
  `incrementalMatchRel` (`Stdin` returns `should_descend = is_dir`,
  `CurDir`-excluded `relPathDepth`, absolute-path depth bypass, invalid-path
  bailout, cached ancestors, filesize check, and partial error retention);
- Exact `IncrementalMatch` accessors and `invert`.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.incremental
open core.convert
open Specs.Defs.AeneasCommon Specs.Defs.Ignore

namespace ignore.incremental

-- ============================================================================
-- `IncrementalIgnore`
-- ============================================================================

/-- `incremental::IncrementalIgnore::root`: returns the matcher's root path. -/
@[step]
theorem IncrementalIgnore.root_spec (env : IgnoreEnv) (self : IncrementalIgnore)
    (hDeref : PathBufDerefClause env) :
    IncrementalIgnore.impl.root self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄ := by
  unfold IncrementalIgnore.impl.root
  exact hDeref self.root

/-- `incremental::IncrementalIgnore::normalize`: returns `none` for every query
on `RootIgnore.Stdin` (including `"-"`), and otherwise resolves `path` via
`std::path::absolute` + cached `normalized_root` (`OnceLock::get_or_init`) +
lexical cleanup + `strip_prefix` (`normalizeIncrementalPath`). -/
@[step]
theorem IncrementalIgnore.normalize_spec {P : Type}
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
            (env.pathBufBytes self.root) (env.pathBytes target) ⦄ := by
  -- Unprovable under frozen Stage 2 contracts: normalize_absolute calls unconstrained
  -- axioms Path.components, Components.next, Component.as_os_str, PathBuf.{push,pop},
  -- and OsStr.CoreConvertAsRefPath.as_ref absent from IgnoreStdExtContract.
  sorry

/-- `incremental::IncrementalIgnore::matched_with_errors`: incrementally matches
root-relative `path` (with `is_dir`), populating `dirs` cache monotonically,
preserving `incrementalInvariant` over all embedded matchers, and returning
`(m, err)` satisfying `incrementalMatchRel` (exact `Stdin` with
`should_descend = is_dir`, `CurDir`-excluded depth limits on non-absolute paths,
out-of-depth files returning `Ignore ()` with `is_within_depth = false`,
invalid-path bailout, cached `.Ignored` ancestors, and `max_filesize` checks). -/
@[step]
theorem IncrementalIgnore.matched_with_errors_spec {P : Type}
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
          res.1 res.2 inc' ⦄ := by
  -- Unprovable under frozen Stage 2 contracts: matched_with_errors_impl calls unconstrained
  -- axioms Path.{components,join,metadata,symlink_metadata}, Components.next, PathBuf.push,
  -- and Option.is_some_and absent from IgnoreStdExtContract / IgnoreExtBundle.
  sorry

/-- `incremental::IncrementalIgnore::matched`: matches `path` (with `is_dir`),
logging any partial load errors via `log_load_err` and returning the same
`IncrementalMatch` and updated cache state as `matched_with_errors`. -/
@[step]
theorem IncrementalIgnore.matched_spec {P : Type}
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
          m err inc' ⦄ := by
  unfold IncrementalIgnore.matched
  step with IncrementalIgnore.matched_with_errors_spec asRefInst env self path is_dir
    target hInv hAsRef hExt hDir hGi hInc as ⟨matched, err, self1, hrel⟩
  cases err with
  | none =>
    simp only [WP.spec_ok]
    exact ⟨none, hrel⟩
  | some err1 =>
    step with hInc.2.2 244#u32 err1
    exact ⟨some err1, hrel⟩

-- ============================================================================
-- `IncrementalMatch`
-- ============================================================================

/-- `incremental::IncrementalMatch::is_none`: true iff `self.mat = .None`. -/
@[step]
theorem IncrementalMatch.is_none_spec (self : IncrementalMatch) :
    IncrementalMatch.is_none self ⦃ (res : Bool) =>
      res = matchIsNone self.mat ⦄ := by
  unfold IncrementalMatch.is_none
  exact Match.is_none_spec self.mat

/-- `incremental::IncrementalMatch::is_ignore`: true iff `self.mat = .Ignore ()`. -/
@[step]
theorem IncrementalMatch.is_ignore_spec (self : IncrementalMatch) :
    IncrementalMatch.is_ignore self ⦃ (res : Bool) =>
      res = matchIsIgnore self.mat ⦄ := by
  unfold IncrementalMatch.is_ignore
  exact Match.is_ignore_spec self.mat

/-- `incremental::IncrementalMatch::is_whitelist`: true iff `self.mat = .Whitelist ()`. -/
@[step]
theorem IncrementalMatch.is_whitelist_spec (self : IncrementalMatch) :
    IncrementalMatch.is_whitelist self ⦃ (res : Bool) =>
      res = matchIsWhitelist self.mat ⦄ := by
  unfold IncrementalMatch.is_whitelist
  exact Match.is_whitelist_spec self.mat

/-- `incremental::IncrementalMatch::should_descend`: exact boolean field accessor. -/
@[step]
theorem IncrementalMatch.should_descend_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.should_descend self ⦃ (res : Bool) =>
      res = self.should_descend ⦄ := by
  unfold IncrementalMatch.impl.should_descend
  simp

/-- `incremental::IncrementalMatch::is_within_depth`: exact boolean field accessor. -/
@[step]
theorem IncrementalMatch.is_within_depth_spec (self : IncrementalMatch) :
    IncrementalMatch.impl.is_within_depth self ⦃ (res : Bool) =>
      res = self.is_within_depth ⦄ := by
  unfold IncrementalMatch.impl.is_within_depth
  simp

/-- `incremental::IncrementalMatch::invert`: inverts `self.mat` while
preserving `should_descend` and `is_within_depth`. -/
@[step]
theorem IncrementalMatch.invert_spec (self : IncrementalMatch) :
    IncrementalMatch.invert self ⦃ (res : IncrementalMatch) =>
      res = { self with mat := matchInvert self.mat } ⦄ := by
  unfold IncrementalMatch.invert
  step with Match.invert_spec self.mat as ⟨m, hm⟩
  subst hm
  rfl

end ignore.incremental
