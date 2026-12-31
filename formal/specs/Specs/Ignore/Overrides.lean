import Proofs.Ignore.Overrides

open Aeneas Aeneas.Std Result
open ignore ignore.overrides
open core.convert
open Specs.Defs.Ignore

namespace ignore.overrides

recall Override.empty_spec (env : IgnoreEnv)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env) :
    Override.empty ⦃ (result : Override) =>
      gitignoreInvariant env result ∧
      env.pathBufBytes result.root = [] ∧
      result.globs.val = [] ∧
      giNumIgnores result = 0#u64 ∧
      giNumWhitelists result = 0#u64 ⦄

recall Override.path_spec (env : IgnoreEnv) (self : Override)
    (h_deref : PathBufDerefClause env) :
    Override.path self ⦃ (result : FsPath) =>
      env.pathBytes result = env.pathBufBytes self.root ⦄

recall Override.is_empty_spec (env : IgnoreEnv) (self : Override)
    (h_gs : GlobSetQueryClause env) :
    Override.is_empty self ⦃ (result : Bool) =>
      result = (env.globSetPatterns self.set).isEmpty ⦄

recall Override.num_ignores_spec (self : Override) :
    Override.num_ignores self ⦃ (result : U64) =>
      result = giNumWhitelists self ⦄

recall Override.num_whitelists_spec (self : Override) :
    Override.num_whitelists self ⦃ (result : U64) =>
      result = giNumIgnores self ⦄

recall Override.matched_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : Override) (path : P) (p : FsPath)
    (is_dir : Bool)
    (h_inv : gitignoreInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_sh0 : IgnoreShared0TExtContract) :
    Override.matched asRefInst self path is_dir ⦃ (result : Match OvGlob) =>
      result = overrideMatchDecision env self (env.pathBytes p) is_dir ⦄

recall OverrideBuilder.new_spec {P : Type} (env : IgnoreEnv)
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
      result.builder.case_insensitive = false ⦄

recall OverrideBuilder.build_spec (env : IgnoreEnv) (self : OverrideBuilder)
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
        | .Err _ => ¬ (obGlobs self).isEmpty ⦄

recall OverrideBuilder.add_spec (env : IgnoreEnv)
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
          match e with | .Glob _ _ => True | _ => False ⦄

recall OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        let expected : OverrideBuilder :=
          { builder := { self.builder with case_insensitive := yes } }
        (match res with | .Ok b => b = expected | .Err _ => False) ∧
        (∀ ob, back (.Ok ob) = ob) ∧
        (∀ e, back (.Err e) = expected) ⦄

recall OverrideBuilder.allow_unclosed_class_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.allow_unclosed_class self yes
      ⦃ (res : OverrideBuilder) (back : OverrideBuilder → OverrideBuilder) =>
        res = { builder := { self.builder with allow_unclosed_class := yes } } ∧
        back = id ⦄

end ignore.overrides
