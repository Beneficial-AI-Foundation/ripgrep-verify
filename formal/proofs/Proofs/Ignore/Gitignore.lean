import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.MemchrModel
import Specs.Defs.Ignore

/-!
# Functional Specifications for `ignore::gitignore` (`Proofs.Ignore.Gitignore`)

24 public API specifications covering `Glob`, `Gitignore`, `GitignoreBuilder`,
and `gitconfig_excludes_path`:
- Exact Unix `pathutil::strip_prefix` + `Gitignore::strip` separation (original-
  candidate fallback ONLY in direct `matched`, never in `matched_path_or_any_parents`);
- Rooted-path companion using exact `fail .assertionFailure` (`massert`);
- Per-pattern `CompiledGlobSpec` preservation across builder/matcher invariants;
- Exact `Gitignore::empty` fallback on `build_global` and `Gitignore::global`;
- Exact branch-specific write-back laws in `GitignoreBuilder::add_line`;
- Exact line-1 repeated BOM stripping, `IoErrorKind::InvalidData` vs fatal I/O,
  per-line compilation, and ordered rule/error aggregation in `add`/`new`;
- Full `gitconfig_excludes_path` fallback chain (`GIT_CONFIG_GLOBAL`, `HOME`,
  `XDG_CONFIG_HOME`, `GIT_CONFIG_SYSTEM`, default XDG) grounded in file bytes
  and `regex_automata`.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.gitignore

-- ============================================================================
-- `Glob` Accessors
-- ============================================================================

/-- `gitignore::Glob::from`: returns `some p` preserving `from` path bytes when
the glob originated from a file, or `none` when added inline. -/
@[step]
theorem Glob.from_spec (env : IgnoreEnv) (self : GiGlob)
    (hPath : PathBufAsPathClause env) :
    Glob.impl.from self ⦃ (res : Option FsPath) =>
      res.map env.pathBytes = self.«from».map env.pathBufBytes ⦄ := by
  unfold Glob.impl.from
  cases h : self.«from» with
  | none => exact (WP.spec_ok _).mpr rfl
  | some pb =>
    apply WP.spec_bind (hPath pb)
    intro p hp
    exact (WP.spec_ok _).mpr (by simp [hp])

/-- `gitignore::Glob::original`: returns the trimmed original gitignore line
(guarded by representability `StringFitsUsize self.original`). -/
@[step]
theorem Glob.original_spec (env : IgnoreEnv) (self : GiGlob)
    (hFit : StringFitsUsize self.original)
    (hStr : StringDerefClause env) :
    Glob.impl.original self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.original ∧
      ValidUtf8 res self.original ⦄ := by
  unfold Glob.impl.original
  exact hStr self.original hFit

/-- `gitignore::Glob::actual`: returns the rewritten compiled glob string
(guarded by representability `StringFitsUsize self.actual`). -/
@[step]
theorem Glob.actual_spec (env : IgnoreEnv) (self : GiGlob)
    (hFit : StringFitsUsize self.actual)
    (hStr : StringDerefClause env) :
    Glob.impl.actual self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.actual ∧
      ValidUtf8 res self.actual ⦄ := by
  unfold Glob.impl.actual
  exact hStr self.actual hFit

/-- `gitignore::Glob::is_whitelist`: exact boolean field accessor. -/
@[step]
theorem Glob.is_whitelist_spec (self : GiGlob) :
    Glob.impl.is_whitelist self ⦃ (res : Bool) => res = self.is_whitelist ⦄ := by
  unfold Glob.impl.is_whitelist
  exact (WP.spec_ok _).mpr rfl

/-- `gitignore::Glob::is_only_dir`: exact boolean field accessor. -/
@[step]
theorem Glob.is_only_dir_spec (self : GiGlob) :
    Glob.impl.is_only_dir self ⦃ (res : Bool) => res = self.is_only_dir ⦄ := by
  unfold Glob.impl.is_only_dir
  exact (WP.spec_ok _).mpr rfl

-- ============================================================================
-- `Gitignore` Constructors, Accessors, and Matchers
-- ============================================================================

/-- `gitignore::Gitignore::empty`: constructs a valid empty matcher with empty
root path, empty `GlobSet` (`CompiledGlobSpec` list `[]`), zero globs, and zero
ignore/whitelist counts. -/
@[step]
theorem Gitignore.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    Gitignore.empty ⦃ (gi : Gitignore) =>
      gitignoreInvariant env gi ∧
      env.pathBufBytes gi.root = [] ∧
      env.globSetSpecs gi.set = [] ∧
      giGlobs gi = [] ∧
      giNumIgnores gi = 0#u64 ∧
      giNumWhitelists gi = 0#u64 ⦄ := by
  unfold Gitignore.empty Gitignore.empty_with_root
  have hStd := hExt.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGs := hExt.2.2.2.2.2.2.2.2.1
  apply WP.spec_bind (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (toStr ""))
  intro pb hpb
  apply WP.spec_bind hGs.2.2.1
  intro gs hgs
  apply WP.spec_bind hPool.1
  intro mp _
  have hempty_val : (toStr "").val = [] := by
    unfold toStr
    rw [Slice.from_val]
    simp [ByteArray.toList, ByteArray.toList.loop]
  rw [hempty_val] at hpb
  apply (WP.spec_ok _).mpr
  refine ⟨?_, hpb, hgs, rfl, rfl, rfl⟩
  unfold gitignoreInvariant globsAlignedWithSpecs
  refine ⟨⟨?_, ?_⟩, rfl, rfl, ?_⟩
  · rw [hgs]; rfl
  · intro i h1; rw [hgs] at h1; cases h1
  · intro hlen; simp [alloc.vec.Vec.length, alloc.vec.Vec.new] at hlen

/-- `gitignore::Gitignore::new`: opens `gitignore_path`, roots the matcher at
its parent directory (or `""` if none), parses and compiles all lines via
`foldFileLines` (retaining valid rules in order even when partial errors occur),
and builds the resulting `Gitignore` (falling back to `Gitignore::empty` if
`GlobSetBuilder::build` fails). -/
@[step]
theorem Gitignore.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (gitignore_path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst gitignore_path target)
    (hCap : ∀ ls, env.fileLines (env.pathBytes target) = some ls →
      (foldFileLines env.globCompiles false true ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    Gitignore.new asRefInst gitignore_path
      ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
        gitignoreInvariant env gi ∧
        match env.fileLines (env.pathBytes target) with
        | none =>
          giGlobs gi = [] ∧ env.globSetSpecs gi.set = [] ∧
          ∃ e, err = some e ∧ errorIsIo e = true
        | some ls =>
          let summary := foldFileLines env.globCompiles false true ls
          (giGlobs gi = [] ∧ env.globSetSpecs gi.set = [] ∧
            env.pathBufBytes gi.root = [] ∧ err.isSome = true ∧
            ¬ summary.addedRules.isEmpty) ∨
          (env.pathBufBytes gi.root =
              (stdParentBytes (env.pathBytes target)).getD [] ∧
            env.globSetSpecs gi.set = summary.addedRules.map Prod.snd ∧
            (giGlobs gi).length = summary.addedRules.length ∧
            (∀ (i : Nat) (h1 : i < (giGlobs gi).length)
               (h2 : i < summary.addedRules.length),
              let g := (giGlobs gi)[i]'h1
              let r := (summary.addedRules[i]'h2).1
              g.original = r.original ∧ g.actual = r.actual ∧
              g.is_whitelist = r.isWhitelist ∧ g.is_only_dir = r.isOnlyDir) ∧
            err.isSome = !summary.taggedErrors.isEmpty) ⦄ := by
  sorry

/-- `gitignore::Gitignore::global`: discovers the global gitignore path via
`gitconfig_excludes_path` and roots compilation at `current_dir` (or `""`).
When no global file is configured, the path is not a regular file, or
compilation fails, returns `Gitignore::empty` (empty root `""`, empty globs);
otherwise returns the compiled global matcher rooted at CWD (with I/O-only load
errors ignored per `maybe_push_ignore_io`). -/
@[step]
theorem Gitignore.global_spec (env : IgnoreEnv)
    (hCap : ∀ p ls, resolveGitconfigExcludesPure env = some p →
      env.isFilePath p = true → env.fileLines p = some ls →
      (foldFileLines env.globCompiles false true ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    Gitignore.global ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
      gitignoreInvariant env gi ∧
      match resolveGitconfigExcludesPure env with
      | none =>
        env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
        env.globSetSpecs gi.set = [] ∧ err = none
      | some cfgPath =>
        if !env.isFilePath cfgPath then
          env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
          env.globSetSpecs gi.set = [] ∧ err = none
        else
          match env.fileLines cfgPath with
          | none =>
            env.pathBufBytes gi.root = env.currentDir.getD [] ∧
            giGlobs gi = [] ∧ env.globSetSpecs gi.set = [] ∧ err = none
          | some ls =>
            let summary := foldFileLines env.globCompiles false true ls
            (env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
              env.globSetSpecs gi.set = [] ∧ err.isSome = true ∧
              ¬ summary.addedRules.isEmpty) ∨
            (env.pathBufBytes gi.root = env.currentDir.getD [] ∧
              env.globSetSpecs gi.set = summary.addedRules.map Prod.snd ∧
              (giGlobs gi).length = summary.addedRules.length) ⦄ := by
  sorry

/-- `gitignore::Gitignore::path`: returns the matcher's root directory path. -/
@[step]
theorem Gitignore.path_spec (env : IgnoreEnv) (self : Gitignore)
    (hDeref : PathBufDerefClause env) :
    Gitignore.path self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄ := by
  unfold Gitignore.path
  exact hDeref self.root

/-- `gitignore::Gitignore::is_empty`: returns `true` iff the compiled `GlobSet`
contains zero patterns (narrow `GlobSetIsEmptyClause` prerequisite). -/
@[step]
theorem Gitignore.is_empty_spec (env : IgnoreEnv) (self : Gitignore)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetIsEmptyClause env) :
    Gitignore.is_empty self ⦃ (res : Bool) =>
      res = (giGlobs self).isEmpty ⦄ := by
  unfold Gitignore.is_empty giGlobs
  apply WP.spec_mono (hGs self.set)
  intro b hb
  rw [hb]
  have hlen := hInv.1.1
  cases hs : env.globSetSpecs self.set <;> cases hg : self.globs.val <;>
    simp [hs, hg] at hlen ⊢

/-- `gitignore::Gitignore::len`: returns the number of compiled globs (narrow
`GlobSetLenClause` prerequisite). -/
@[step]
theorem Gitignore.len_spec (env : IgnoreEnv) (self : Gitignore)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetLenClause env) :
    Gitignore.len self ⦃ (res : Usize) =>
      res.val = (giGlobs self).length ⦄ := by
  unfold Gitignore.len giGlobs
  apply WP.spec_mono (hGs self.set)
  intro n hn
  rw [hn, hInv.1.1]

/-- `gitignore::Gitignore::num_ignores`: exact count of ignore (non-whitelist)
globs in the matcher. -/
@[step]
theorem Gitignore.num_ignores_spec (self : Gitignore) :
    Gitignore.impl.num_ignores self ⦃ (res : U64) => res = giNumIgnores self ⦄ := by
  unfold Gitignore.impl.num_ignores giNumIgnores
  exact (WP.spec_ok _).mpr rfl

/-- `gitignore::Gitignore::num_whitelists`: exact count of whitelist globs in
the matcher. -/
@[step]
theorem Gitignore.num_whitelists_spec (self : Gitignore) :
    Gitignore.impl.num_whitelists self ⦃ (res : U64) =>
      res = giNumWhitelists self ⦄ := by
  unfold Gitignore.impl.num_whitelists giNumWhitelists
  exact (WP.spec_ok _).mpr rfl

/-- `gitignore::Gitignore::matched`: exact direct matching semantics via
`giDirectMatch` (empty short-circuit, Unix `Gitignore::strip` with original-
candidate fallback ONLY when stripped path is empty, per-pattern
`CompiledGlobSpec` matching, last-match-wins, directory-only guard). -/
@[step]
theorem Gitignore.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Gitignore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Gitignore.matched asRefInst self path is_dir
      ⦃ (res : Match GiGlob) =>
        res = giDirectMatch env self (env.pathBytes target) is_dir ∧
        matchPolarityValid res ⦄ := by
  sorry

/-- `gitignore::Gitignore::matched_path_or_any_parents`: exact direct-plus-
ancestor matching semantics via `giMatchOrParents` (WITHOUT original-candidate
fallback), requiring that non-empty matchers yield an unrooted path after
`Gitignore::strip` (otherwise triggering `massert` -> `assertionFailure`). -/
@[step]
theorem Gitignore.matched_path_or_any_parents_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Gitignore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hUnrooted : ¬ (giGlobs self).isEmpty →
      bytesHasRoot (giStrippedBytes env self (env.pathBytes target)) = false)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir
      ⦃ (res : Match GiGlob) =>
        res = giMatchOrParents env self (env.pathBytes target) is_dir ∧
        matchPolarityValid res ⦄ := by
  sorry

/-- Failure-mode companion for `Gitignore::matched_path_or_any_parents`: when
the matcher is non-empty and `Gitignore::strip` leaves a rooted path (e.g.
root `"/repo"` with candidate `".//outside"` stripping `"./"` to `"/outside"`),
the extracted `massert (¬ b1)` fails with `Aeneas.Std.Error.assertionFailure`. -/
theorem Gitignore.matched_path_or_any_parents_rooted_panic {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Gitignore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hNonEmpty : ¬ (giGlobs self).isEmpty)
    (hAsRef : asRefReturns asRefInst path target)
    (hRooted : bytesHasRoot (giStrippedBytes env self (env.pathBytes target)) = true)
    (hExt : IgnoreExtBundle env) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir =
      fail .assertionFailure := by
  sorry

-- ============================================================================
-- `GitignoreBuilder`
-- ============================================================================

/-- `gitignore::GitignoreBuilder::new`: initializes a valid empty builder
rooted at `root`, with `case_insensitive = false` and
`allow_unclosed_class = true`. -/
@[step]
theorem GitignoreBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env) :
    GitignoreBuilder.new asRefInst root ⦃ (b : GitignoreBuilder) =>
      gitignoreBuilderInvariant env b ∧
      env.pathBufBytes b.root = env.pathBytes target ∧
      gbGlobs b = [] ∧
      b.case_insensitive = false ∧
      b.allow_unclosed_class = true ⦄ := by
  sorry

/-- `gitignore::GitignoreBuilder::build`: compiles accumulated rules into a
`Gitignore` preserving exact `CompiledGlobSpec`s, ordered `globs` metadata,
`root` bytes, and ignore/whitelist counts; an empty builder always succeeds. -/
@[step]
theorem GitignoreBuilder.build_spec (env : IgnoreEnv) (self : GitignoreBuilder)
    (hInv : gitignoreBuilderInvariant env self)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    GitignoreBuilder.build self
      ⦃ (res : core.result.Result Gitignore IgnoreError) =>
        match res with
        | .Ok gi =>
          gitignoreInvariant env gi ∧
          env.globSetSpecs gi.set = env.globSetBuilderSpecs self.builder ∧
          env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
          giGlobs gi = gbGlobs self
        | .Err _ => ¬ (gbGlobs self).isEmpty ⦄ := by
  sorry

/-- `gitignore::GitignoreBuilder::build_global`: resolves the global gitignore
path via `gitconfig_excludes_path`. When absent, not a regular file, or
compilation fails, returns **`Gitignore::empty`** (empty root `""`, empty globs
— NOT the preexisting builder rules or root); when present and compiled,
returns the matcher built from preexisting builder rules plus the global file's
valid rules. -/
@[step]
theorem GitignoreBuilder.build_global_spec (env : IgnoreEnv)
    (self : GitignoreBuilder)
    (hInv : gitignoreBuilderInvariant env self)
    (hCap : ∀ p ls, resolveGitconfigExcludesPure env = some p →
      env.isFilePath p = true → env.fileLines p = some ls →
      self.globs.length +
        (foldFileLines env.globCompiles self.case_insensitive
          self.allow_unclosed_class ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    GitignoreBuilder.build_global self
      ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
        gitignoreInvariant env gi ∧
        match resolveGitconfigExcludesPure env with
        | none =>
          env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
          env.globSetSpecs gi.set = [] ∧ giNumIgnores gi = 0#u64 ∧
          giNumWhitelists gi = 0#u64 ∧ err = none
        | some cfgPath =>
          if !env.isFilePath cfgPath then
            env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
            env.globSetSpecs gi.set = [] ∧ giNumIgnores gi = 0#u64 ∧
            giNumWhitelists gi = 0#u64 ∧ err = none
          else
            match env.fileLines cfgPath with
            | none =>
              (env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
                env.globSetSpecs gi.set = [] ∧ err.isSome = true ∧
                ¬ (gbGlobs self).isEmpty) ∨
              (env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
                giGlobs gi = gbGlobs self ∧
                env.globSetSpecs gi.set = env.globSetBuilderSpecs self.builder ∧
                err = none)
            | some ls =>
              let summary := foldFileLines env.globCompiles self.case_insensitive
                self.allow_unclosed_class ls
              (env.pathBufBytes gi.root = [] ∧ giGlobs gi = [] ∧
                env.globSetSpecs gi.set = [] ∧ err.isSome = true ∧
                ¬ (gbGlobs self).isEmpty ∨ ¬ summary.addedRules.isEmpty) ∨
              (env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
                env.globSetSpecs gi.set =
                  env.globSetBuilderSpecs self.builder ++ summary.addedRules.map Prod.snd ∧
                (giGlobs gi).length = (gbGlobs self).length + summary.addedRules.length) ⦄ := by
  sorry

/-- `gitignore::GitignoreBuilder::add`: reads `path` line by line with line-1
repeated BOM stripping, `InvalidData` continuation, fatal read break, and
per-line compilation via `foldFileLines`, appending the exact ordered valid
rules and returning `some err` iff opening failed or any line errored. -/
@[step]
theorem GitignoreBuilder.add_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : GitignoreBuilder) (path : P) (target : FsPath)
    (hInv : gitignoreBuilderInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hCap : ∀ ls, env.fileLines (env.pathBytes target) = some ls →
      self.globs.length +
        (foldFileLines env.globCompiles self.case_insensitive
          self.allow_unclosed_class ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hOpq : IgnoreGitignoreOpaqueBundle env) :
    GitignoreBuilder.add asRefInst self path
      ⦃ (err : Option IgnoreError) (b : GitignoreBuilder) =>
        gitignoreBuilderInvariant env b ∧
        b.root = self.root ∧
        b.case_insensitive = self.case_insensitive ∧
        b.allow_unclosed_class = self.allow_unclosed_class ∧
        match env.fileLines (env.pathBytes target) with
        | none =>
          gbGlobs b = gbGlobs self ∧
          env.globSetBuilderSpecs b.builder = env.globSetBuilderSpecs self.builder ∧
          ∃ e, err = some e ∧ errorIsIo e = true
        | some ls =>
          let summary := foldFileLines env.globCompiles self.case_insensitive
            self.allow_unclosed_class ls
          env.globSetBuilderSpecs b.builder =
            env.globSetBuilderSpecs self.builder ++ summary.addedRules.map Prod.snd ∧
          (gbGlobs b).take (gbGlobs self).length = gbGlobs self ∧
          (gbGlobs b).length = (gbGlobs self).length + summary.addedRules.length ∧
          (∀ (i : Nat) (h1 : i < summary.addedRules.length)
             (h2 : (gbGlobs self).length + i < (gbGlobs b).length),
            let g := (gbGlobs b)[(gbGlobs self).length + i]'h2
            let r := (summary.addedRules[i]'h1).1
            g.original = r.original ∧ g.actual = r.actual ∧
            g.is_whitelist = r.isWhitelist ∧ g.is_only_dir = r.isOnlyDir) ∧
          err.isSome = !summary.taggedErrors.isEmpty ⦄ := by
  sorry

/-- `gitignore::GitignoreBuilder::add_line`: parses and compiles one line under
active builder options `(case_insensitive, allow_unclosed_class)`, preserving
exact rule identity (`original`, `actual`, `from`, `is_whitelist`,
`is_only_dir`), exact `CompiledGlobSpec`, ordered prefix, and exact
branch-specific write-back continuations (`Ok b` uses `b` as `Err` fallback;
`Err e` ignores its argument and always restores `self`). -/
@[step]
theorem GitignoreBuilder.add_line_spec (env : IgnoreEnv)
    (self : GitignoreBuilder) («from» : Option FsPathBuf) (line : Str)
    (hInv : gitignoreBuilderInvariant env self)
    (hUtf8 : env.strIsValidUtf8 line)
    (hCap : self.globs.length < Usize.max)
    (hExt : IgnoreExtBundle env) :
    GitignoreBuilder.add_line self «from» line
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        match compileGiLinePure env.globCompiles self.case_insensitive
                self.allow_unclosed_class (env.strText line) with
        | .skip =>
          res = .Ok self ∧
          (∀ gb, back (.Ok gb) = gb) ∧
          (∀ e, back (.Err e) = self)
        | .added r spec =>
          ∃ b, res = .Ok b ∧
            gitignoreBuilderInvariant env b ∧
            b.root = self.root ∧
            b.case_insensitive = self.case_insensitive ∧
            b.allow_unclosed_class = self.allow_unclosed_class ∧
            env.globSetBuilderSpecs b.builder =
              env.globSetBuilderSpecs self.builder ++ [spec] ∧
            (∃ g, gbGlobs b = gbGlobs self ++ [g] ∧
              g.original = r.original ∧
              g.actual = r.actual ∧
              g.«from» = «from» ∧
              g.is_whitelist = r.isWhitelist ∧
              g.is_only_dir = r.isOnlyDir) ∧
            (∀ gb, back (.Ok gb) = gb) ∧
            (∀ e, back (.Err e) = b)
        | .globErr orig =>
          (∃ msg, res = .Err (.Glob (some orig) msg)) ∧
          (∀ r, back r = self) ⦄ := by
  sorry

/-- `gitignore::GitignoreBuilder::case_insensitive`: updates `case_insensitive`
for subsequently added rules, leaving all other fields unchanged. Always
succeeds with `Ok` (write-back returns updated `self` on `Err` fallback). -/
@[step]
theorem GitignoreBuilder.case_insensitive_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.case_insensitive self yes
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        let expected := { self with case_insensitive := yes }
        res = .Ok expected ∧
        (∀ gb, back (.Ok gb) = gb) ∧
        (∀ e, back (.Err e) = expected) ⦄ := by
  unfold GitignoreBuilder.impl.case_insensitive
  exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- `gitignore::GitignoreBuilder::allow_unclosed_class`: pure `&mut self`
setter updating `allow_unclosed_class` with identity write-back. -/
@[step]
theorem GitignoreBuilder.allow_unclosed_class_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.allow_unclosed_class self yes
      ⦃ (res : GitignoreBuilder) (back : GitignoreBuilder → GitignoreBuilder) =>
        res = { self with allow_unclosed_class := yes } ∧ back = id ⦄ := by
  unfold GitignoreBuilder.impl.allow_unclosed_class
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

-- ============================================================================
-- Global Gitconfig Excludes Discovery
-- ============================================================================

/-- `gitignore::gitconfig_excludes_path`: resolves git's global excludes path
using the exact environment and file-parsing fallback chain
`resolveGitconfigExcludesPure env` (`GIT_CONFIG_GLOBAL`, `$HOME/.gitconfig`,
`$XDG_CONFIG_HOME`/`$HOME/.config` `git/config`, `GIT_CONFIG_SYSTEM`/
`/etc/gitconfig`, default XDG `git/ignore`). -/
@[step]
theorem gitconfig_excludes_path_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hRead : GitignoreFileReadContract env) :
    gitconfig_excludes_path ⦃ (res : Option FsPathBuf) =>
      res.map env.pathBufBytes = resolveGitconfigExcludesPure env ⦄ := by
  sorry

end ignore.gitignore
