import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore

open Aeneas Aeneas.Std Result
open ignore ignore.overrides
open core.convert
open Specs.Defs.Ignore

namespace ignore.overrides

/-- **Spec theorem for `overrides::Glob::unmatched`**
Claim: `exact`. -/
@[step]
theorem Glob.unmatched_spec :
    Glob.unmatched ⦃ (result : OvGlob) => result = .UnmatchedIgnore ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::empty`**

Constructs an empty override matcher with 0 ignores and 0 whitelists.
Claim: `conditional` on `h_gi` and `h_ext`. -/
@[step]
theorem Override.empty_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Override.empty ⦃ (result : Override) =>
      giNumIgnores result = 0#u64 ∧ giNumWhitelists result = 0#u64 ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::path`**
Claim: `conditional` on `h_ext`. -/
@[step]
theorem Override.path_spec (self : Override) (h_ext : IgnoreExtContract) :
    Override.path self ⦃ (_ : FsPath) => True ⦄ := by
  sorry

/-- **Spec theorem for `overrides::Override::is_empty`**
Claim: `conditional` on `h_ext`. -/
@[step]
theorem Override.is_empty_spec (self : Override) (h_ext : IgnoreExtContract) :
    Override.is_empty self ⦃ (_ : Bool) => True ⦄ := by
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

Inverts the inner `Gitignore::matched` result; if no override matched, at least
one whitelist exists (`self.num_ignores > 0`), and `is_dir = false`, returns
`Match::Ignore UnmatchedIgnore`; unmatched directories return `Match::None`.
Claim: `conditional` on `h_asref`, `h_gi`, and `h_ext`. -/
@[step]
theorem Override.matched_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : Override) (path : P) (is_dir : Bool)
    (h_asref : asRefPathOk asRefInst path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Override.matched asRefInst self path is_dir ⦃ (result : Match OvGlob) =>
      match result with
      | .None => True
      | .Ignore .UnmatchedIgnore =>
        is_dir = false ∧ (giNumIgnores self).val > 0
      | .Ignore (.Matched g) => g.is_whitelist = true
      | .Whitelist (.Matched g) => g.is_whitelist = false
      | .Whitelist .UnmatchedIgnore => False ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::new`**

Creates a builder with `allow_unclosed_class = false` and `case_insensitive = false`.
Claim: `conditional` on `h_asref` and `h_ext`. -/
@[step]
theorem OverrideBuilder.new_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (path : P) (h_asref : asRefPathOk asRefInst path)
    (h_ext : IgnoreExtContract) :
    OverrideBuilder.new asRefInst path ⦃ (result : OverrideBuilder) =>
      result.builder.allow_unclosed_class = false ∧
      result.builder.case_insensitive = false ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::build`**

Builds the compiled `Override` matcher from the underlying `GitignoreBuilder`.
Claim: `conditional` on `h_gi` and `h_ext`. -/
@[step]
theorem OverrideBuilder.build_spec (self : OverrideBuilder)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    OverrideBuilder.build self
      ⦃ (_ : core.result.Result Override IgnoreError) => True ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::add`**

Adds a glob rule to the override builder (rejecting leading `#` comments or
malformed glob syntax via `Err`).
Claim: `conditional` on `h_ext`. -/
@[step]
theorem OverrideBuilder.add_spec (self : OverrideBuilder) (glob : Str)
    (h_ext : IgnoreExtContract) :
    OverrideBuilder.add self glob
      ⦃ (_ : core.result.Result OverrideBuilder IgnoreError)
        (_ : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        True ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::case_insensitive`**

Always succeeds (`Ok b`) with `b.builder.case_insensitive = yes`.
Claim: `exact`. -/
@[step]
theorem OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (_ : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        res = .Ok { builder := { self.builder with case_insensitive := yes } } ⦄ := by
  sorry

/-- **Spec theorem for `overrides::OverrideBuilder::allow_unclosed_class`**

Sets `allow_unclosed_class := yes` on the underlying builder.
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
