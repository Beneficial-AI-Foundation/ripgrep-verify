import Proofs.Ignore.Overrides

open Aeneas Aeneas.Std Result
open ignore ignore.overrides
open core.convert
open Specs.Defs.Ignore

namespace ignore.overrides

recall Glob.unmatched_spec :
    Glob.unmatched ⦃ (result : OvGlob) => result = .UnmatchedIgnore ⦄

recall Override.empty_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Override.empty ⦃ (result : Override) =>
      giNumIgnores result = 0#u64 ∧ giNumWhitelists result = 0#u64 ⦄

recall Override.path_spec (self : Override) (h_ext : IgnoreExtContract) :
    Override.path self ⦃ (_ : FsPath) => True ⦄

recall Override.is_empty_spec (self : Override) (h_ext : IgnoreExtContract) :
    Override.is_empty self ⦃ (_ : Bool) => True ⦄

recall Override.num_ignores_spec (self : Override) :
    Override.num_ignores self ⦃ (result : U64) =>
      result = giNumWhitelists self ⦄

recall Override.num_whitelists_spec (self : Override) :
    Override.num_whitelists self ⦃ (result : U64) =>
      result = giNumIgnores self ⦄

recall Override.matched_spec {P : Type _} (asRefInst : AsRef P FsPath)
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
      | .Whitelist .UnmatchedIgnore => False ⦄

recall OverrideBuilder.new_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (path : P) (h_asref : asRefPathOk asRefInst path)
    (h_ext : IgnoreExtContract) :
    OverrideBuilder.new asRefInst path ⦃ (result : OverrideBuilder) =>
      result.builder.allow_unclosed_class = false ∧
      result.builder.case_insensitive = false ⦄

recall OverrideBuilder.build_spec (self : OverrideBuilder)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    OverrideBuilder.build self
      ⦃ (_ : core.result.Result Override IgnoreError) => True ⦄

recall OverrideBuilder.add_spec (self : OverrideBuilder) (glob : Str)
    (h_ext : IgnoreExtContract) :
    OverrideBuilder.add self glob
      ⦃ (_ : core.result.Result OverrideBuilder IgnoreError)
        (_ : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        True ⦄

recall OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (_ : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        res = .Ok { builder := { self.builder with case_insensitive := yes } } ⦄

recall OverrideBuilder.allow_unclosed_class_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.allow_unclosed_class self yes
      ⦃ (res : OverrideBuilder) (back : OverrideBuilder → OverrideBuilder) =>
        res = { builder := { self.builder with allow_unclosed_class := yes } } ∧
        back = id ⦄

end ignore.overrides
