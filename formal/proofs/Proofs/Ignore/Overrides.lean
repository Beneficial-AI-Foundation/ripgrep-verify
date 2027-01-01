import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.MemchrModel
import Specs.Defs.Ignore
import Proofs.Ignore.Gitignore

/-!
# Functional Specifications for `ignore::overrides` (`Proofs.Ignore.Overrides`)

11 public API specifications covering `Override` and `OverrideBuilder`:
- Exact polarity inversion over `Gitignore` (`num_ignores` / `num_whitelists`
  swapped, `Override::matched` inverting `giDirectMatch`);
- Mandatory `Match::Ignore UnmatchedIgnore` for unmatched non-directories
  whenever at least one whitelist override exists, and `Match::None` for
  unmatched directories;
- Exact ordered rule + `CompiledGlobSpec` construction and branch-specific
  write-back laws in `OverrideBuilder::add`;
- `OverrideBuilder::new` initializes `allow_unclosed_class = false`.
-/

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.overrides

-- ============================================================================
-- `Override`
-- ============================================================================

/-- `overrides::Override::empty`: returns a valid empty override matcher with
empty root, empty `GlobSet`, and zero globs. -/
@[step]
theorem Override.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    Override.empty ⦃ (ov : Override) =>
      gitignoreInvariant env ov ∧
      env.pathBufBytes ov.root = [] ∧
      env.globSetSpecs ov.set = [] ∧
      giGlobs ov = [] ∧
      giNumIgnores ov = 0#u64 ∧
      giNumWhitelists ov = 0#u64 ⦄ := by
  sorry

/-- `overrides::Override::path`: returns the override matcher's root path. -/
@[step]
theorem Override.path_spec (env : IgnoreEnv) (self : Override)
    (hDeref : PathBufDerefClause env) :
    Override.path self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄ := by
  sorry

/-- `overrides::Override::is_empty`: returns `true` iff the underlying compiled
`GlobSet` has zero patterns (narrow `GlobSetIsEmptyClause` prerequisite). -/
@[step]
theorem Override.is_empty_spec (env : IgnoreEnv) (self : Override)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetIsEmptyClause env) :
    Override.is_empty self ⦃ (res : Bool) =>
      res = (giGlobs self).isEmpty ⦄ := by
  sorry

/-- `overrides::Override::num_ignores`: returns the count of ignore overrides
(the underlying `Gitignore::num_whitelists`, inverted). -/
@[step]
theorem Override.num_ignores_spec (self : Override) :
    Override.num_ignores self ⦃ (res : U64) =>
      res = giNumWhitelists self ⦄ := by
  sorry

/-- `overrides::Override::num_whitelists`: returns the count of whitelist
overrides (the underlying `Gitignore::num_ignores`, inverted). -/
@[step]
theorem Override.num_whitelists_spec (self : Override) :
    Override.num_whitelists self ⦃ (res : U64) =>
      res = giNumIgnores self ⦄ := by
  sorry

/-- `overrides::Override::matched`: exact decision via `overrideMatchDecision`:
- Empty override set always returns `Match::None`.
- Otherwise inverts `giDirectMatch` (ignoring `!`-prefixed rules, whitelisting
  positive rules).
- Unmatched non-directories return `Match::Ignore UnmatchedIgnore` iff at least
  one whitelist override (`(giNumIgnores self).val > 0`) exists; unmatched
  directories always return `Match::None`. -/
@[step]
theorem Override.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Override) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Override.matched asRefInst self path is_dir
      ⦃ (res : Match OvGlob) =>
        res = overrideMatchDecision env self (env.pathBytes target) is_dir ⦄ := by
  sorry

-- ============================================================================
-- `OverrideBuilder`
-- ============================================================================

/-- `overrides::OverrideBuilder::new`: creates a valid empty override builder
rooted at `path` with `case_insensitive = false` and
`allow_unclosed_class = false` (stricter than `GitignoreBuilder::new`). -/
@[step]
theorem OverrideBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env) :
    OverrideBuilder.new asRefInst path ⦃ (ob : OverrideBuilder) =>
      gitignoreBuilderInvariant env ob.builder ∧
      env.pathBufBytes ob.builder.root = env.pathBytes target ∧
      obGlobs ob = [] ∧
      ob.builder.case_insensitive = false ∧
      ob.builder.allow_unclosed_class = false ⦄ := by
  sorry

/-- `overrides::OverrideBuilder::build`: compiles accumulated overrides into a
valid `Override` preserving exact `CompiledGlobSpec`s, ordered globs, and root
path; an empty builder always succeeds. -/
@[step]
theorem OverrideBuilder.build_spec (env : IgnoreEnv) (self : OverrideBuilder)
    (hInv : gitignoreBuilderInvariant env self.builder)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    OverrideBuilder.build self
      ⦃ (res : core.result.Result Override IgnoreError) =>
        match res with
        | .Ok ov =>
          gitignoreInvariant env ov ∧
          env.globSetSpecs ov.set = env.globSetBuilderSpecs self.builder.builder ∧
          env.pathBufBytes ov.root = env.pathBufBytes self.builder.root ∧
          giGlobs ov = obGlobs self
        | .Err _ => ¬ (obGlobs self).isEmpty ⦄ := by
  sorry

/-- `overrides::OverrideBuilder::add`: adds one override glob via
`GitignoreBuilder::add_line(None, glob)`:
- Comments and blank lines succeed with `self` unchanged;
- Valid rules append exact `(original, actual, is_whitelist, is_only_dir)` with
  `from = none` and exact `CompiledGlobSpec`;
- Invalid globs return `Err (Error.Glob (some orig) msg)`;
- Write-back is branch-specific: on `Ok b`, `back (.Ok ob) = ob` and
  `back (.Err _) = b`; on `Err _`, `∀ r, back r = self`. -/
@[step]
theorem OverrideBuilder.add_spec (env : IgnoreEnv)
    (self : OverrideBuilder) (glob : Str)
    (hInv : gitignoreBuilderInvariant env self.builder)
    (hUtf8 : env.strIsValidUtf8 glob)
    (hCap : (obGlobs self).length < Usize.max)
    (hExt : IgnoreExtBundle env) :
    OverrideBuilder.add self glob
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        match compileGiLinePure env.globCompiles self.builder.case_insensitive
                self.builder.allow_unclosed_class (env.strText glob) with
        | .skip =>
          res = .Ok self ∧
          (∀ ob, back (.Ok ob) = ob) ∧
          (∀ e, back (.Err e) = self)
        | .added r spec =>
          ∃ b, res = .Ok b ∧
            gitignoreBuilderInvariant env b.builder ∧
            b.builder.root = self.builder.root ∧
            b.builder.case_insensitive = self.builder.case_insensitive ∧
            b.builder.allow_unclosed_class = self.builder.allow_unclosed_class ∧
            env.globSetBuilderSpecs b.builder.builder =
              env.globSetBuilderSpecs self.builder.builder ++ [spec] ∧
            (∃ g, obGlobs b = obGlobs self ++ [g] ∧
              g.original = r.original ∧
              g.actual = r.actual ∧
              g.«from» = none ∧
              g.is_whitelist = r.isWhitelist ∧
              g.is_only_dir = r.isOnlyDir) ∧
            (∀ ob, back (.Ok ob) = ob) ∧
            (∀ e, back (.Err e) = b)
        | .globErr orig =>
          (∃ msg, res = .Err (.Glob (some orig) msg)) ∧
          (∀ r, back r = self) ⦄ := by
  sorry

/-- `overrides::OverrideBuilder::case_insensitive`: updates `case_insensitive`
for subsequent overrides; always returns `Ok` with branch-specific write-back. -/
@[step]
theorem OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        let expected : OverrideBuilder :=
          { builder := { self.builder with case_insensitive := yes } }
        res = .Ok expected ∧
        (∀ ob, back (.Ok ob) = ob) ∧
        (∀ e, back (.Err e) = expected) ⦄ := by
  sorry

/-- `overrides::OverrideBuilder::allow_unclosed_class`: pure `&mut self`
setter updating `allow_unclosed_class` with identity write-back. -/
@[step]
theorem OverrideBuilder.allow_unclosed_class_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.allow_unclosed_class self yes
      ⦃ (res : OverrideBuilder) (back : OverrideBuilder → OverrideBuilder) =>
        res = { builder := { self.builder with allow_unclosed_class := yes } } ∧
        back = id ⦄ := by
  sorry

end ignore.overrides
