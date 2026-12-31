import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore
import Proofs.Ignore.Lib
import Proofs.Ignore.Gitignore

open Aeneas Aeneas.Std Result
open ignore ignore.overrides
open core.convert
open Specs.Defs.Ignore

namespace ignore.overrides

/-- **Spec theorem for `overrides::Override::empty`**

Constructs an empty override matcher rooted at `""` satisfying
`gitignoreInvariant`, with 0 globs, 0 ignores, and 0 whitelists.
Claim: `conditional` on `h_pool`, `h_gs`, and `h_std`. -/
@[step]
theorem Override.empty_spec (env : IgnoreEnv)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env) :
    Override.empty ⦃ (result : Override) =>
      gitignoreInvariant env result ∧
      env.pathBufBytes result.root = [] ∧
      result.globs.val = [] ∧
      giNumIgnores result = 0#u64 ∧
      giNumWhitelists result = 0#u64 ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::path`**

Forwards to `Gitignore::path` (`<PathBuf as Deref>::deref` on `self.root`).
Claim: `conditional`, `opaque-passthrough` (delegates to `Gitignore::path`;
assumed clause: `PathBufDerefClause`). -/
@[step]
theorem Override.path_spec (env : IgnoreEnv) (self : Override)
    (h_deref : PathBufDerefClause env) :
    Override.path self ⦃ (result : FsPath) =>
      env.pathBytes result = env.pathBufBytes self.root ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::is_empty`**

Forwards to `Gitignore::is_empty` (`globset::GlobSet::is_empty` on `self.set`).
Claim: `conditional`, `opaque-passthrough` (delegates to `Gitignore::is_empty`;
assumed clause: `GlobSetQueryClause`). -/
@[step]
theorem Override.is_empty_spec (env : IgnoreEnv) (self : Override)
    (h_gs : GlobSetQueryClause env) :
    Override.is_empty self ⦃ (result : Bool) =>
      result = (env.globSetPatterns self.set).isEmpty ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::num_ignores`**

Because `Override` inverts `Gitignore` semantics, `Override::num_ignores`
returns the underlying `Gitignore::num_whitelists`.
Claim: `exact`. -/
@[step]
theorem Override.num_ignores_spec (self : Override) :
    Override.num_ignores self ⦃ (result : U64) =>
      result = giNumWhitelists self ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::num_whitelists`**

Because `Override` inverts `Gitignore` semantics, `Override::num_whitelists`
returns the underlying `Gitignore::num_ignores`.
Claim: `exact`. -/
@[step]
theorem Override.num_whitelists_spec (self : Override) :
    Override.num_whitelists self ⦃ (result : U64) =>
      result = giNumIgnores self ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::matched`**

Under `gitignoreInvariant env self`, inverts `giDirectMatch`: a matching ignore
glob becomes `Match::Whitelist (Matched g)`, a matching whitelist glob becomes
`Match::Ignore (Matched g)`, and when no rule matches, returns
`Match::Ignore UnmatchedIgnore` iff `is_dir = false` and at least one whitelist
override exists (`giNumIgnores self > 0`), else `Match::None` (unmatched
directories always return `Match::None`).
Claim: `conditional` on `h_inv`, `h_asref`, `h_pool`, `h_gs`, `h_std`, and `h_sh0`. -/
@[step]
theorem Override.matched_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : Override) (path : P) (p : FsPath)
    (is_dir : Bool)
    (h_inv : gitignoreInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_sh0 : IgnoreShared0TExtContract) :
    Override.matched asRefInst self path is_dir ⦃ (result : Match OvGlob) =>
      result = overrideMatchDecision env self (env.pathBytes p) is_dir ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::new`**

Creates a builder rooted at normalized `path` with `gitignoreBuilderInvariant`,
empty `globs`, `allow_unclosed_class = false`, and `case_insensitive = false`.
Claim: `conditional` on `h_asref`, `h_gs`, `h_std`, and `h_str`. -/
@[step]
theorem OverrideBuilder.new_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (path : P) (p : FsPath)
    (h_asref : asRefReturns asRefInst path p)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_str : IgnoreStrExtContract env) :
    OverrideBuilder.new asRefInst path ⦃ (result : OverrideBuilder) =>
      gitignoreBuilderInvariant env result.builder ∧
      env.pathBufBytes result.builder.root =
        (stripPathPrefixBytes (asciiBytes "./") (env.pathBytes p)).getD (env.pathBytes p) ∧
      obGlobs result = [] ∧
      result.builder.allow_unclosed_class = false ∧
      result.builder.case_insensitive = false ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::build`**

Builds the compiled `Override` matcher from the underlying `GitignoreBuilder`.
Always succeeds on an empty builder; on `Ok ov`, establishes
`gitignoreInvariant env ov` and preserves `self.builder.root` and ordered
`self.builder.globs`.
Claim: `conditional` on `h_inv`, `h_pool`, `h_gs`, `h_std`, `h_vec`, and `h_core`. -/
@[step]
theorem OverrideBuilder.build_spec (env : IgnoreEnv) (self : OverrideBuilder)
    (h_inv : gitignoreBuilderInvariant env self.builder)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_vec : IgnoreSharedAVecExtContract)
    (h_core : IgnoreCoreExtContract env) :
    OverrideBuilder.build self
      ⦃ (res : core.result.Result Override IgnoreError) =>
        match res with
        | .Ok ov =>
          gitignoreInvariant env ov ∧
          env.pathBufBytes ov.root = env.pathBufBytes self.builder.root ∧
          ov.globs.val = obGlobs self
        | .Err _ => ¬ (obGlobs self).isEmpty ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::add`**

Delegates to `GitignoreBuilder::add_line`: leading `#` comments, blank lines,
and bare `!` are successful no-ops returning `Ok self` unchanged; valid rules
append one glob to `self.builder.globs` preserving prefix order; malformed glob
syntax returns `Err (Error::Glob ...)` leaving `self` unchanged. Backward
write-back returns `ob` on `Ok ob` and restores `self` on `Err _`.
Note: capacity premise bounds the extracted `Usize` element count.
Claim: `conditional` on `h_inv`, `h_cap`, and `h_ext`. -/
@[step]
theorem OverrideBuilder.add_spec (env : IgnoreEnv)
    (self : OverrideBuilder) (glob : Str)
    (h_inv : gitignoreBuilderInvariant env self.builder)
    (h_cap : (obGlobs self).length < Usize.max)
    (h_ext : IgnoreExtBundle env) :
    OverrideBuilder.add self glob
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        (∀ ob, back (.Ok ob) = ob) ∧
        (∀ e, back (.Err e) = self) ∧
        match parseGitignoreLinePure (env.strText glob), res with
        | .skip, .Ok ob =>
          ob = self ∧ gitignoreBuilderInvariant env ob.builder
        | .skip, .Err _ => False
        | .rule r, .Ok ob =>
          gitignoreBuilderInvariant env ob.builder ∧
          ob.builder.root = self.builder.root ∧
          (obGlobs ob).take (obGlobs self).length = obGlobs self ∧
          (obGlobs ob).length = (obGlobs self).length + 1 ∧
          ∃ g, (obGlobs ob).getLast? = some g ∧
            g.is_whitelist = r.isWhitelist ∧ g.is_only_dir = r.isOnlyDir
        | .rule _, .Err e =>
          match e with | .Glob _ _ => True | _ => False
        | .invalid, .Ok _ => False
        | .invalid, .Err e =>
          match e with | .Glob _ _ => True | _ => False ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::case_insensitive`**

Always succeeds (`Ok { builder := { self.builder with case_insensitive := yes } }`),
never returning `Err`, with backward write-back returning `ob` on `Ok ob` and
the updated builder on `Err _`.
Claim: `exact`. -/
@[step]
theorem OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        let expected : OverrideBuilder :=
          { builder := { self.builder with case_insensitive := yes } }
        (match res with | .Ok b => b = expected | .Err _ => False) ∧
        (∀ ob, back (.Ok ob) = ob) ∧
        (∀ e, back (.Err e) = expected) ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::allow_unclosed_class`**

Sets `allow_unclosed_class := yes` on the underlying builder with identity
write-back.
Claim: `exact`. -/
@[step]
theorem OverrideBuilder.allow_unclosed_class_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.allow_unclosed_class self yes
      ⦃ (res : OverrideBuilder) (back : OverrideBuilder → OverrideBuilder) =>
        res = { builder := { self.builder with allow_unclosed_class := yes } } ∧
        back = id ⦄ := by
  sorry

end ignore.overrides
