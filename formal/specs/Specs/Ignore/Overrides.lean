import Proofs.Ignore.Overrides

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.overrides

recall Override.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    Override.empty ⦃ (ov : Override) =>
      gitignoreInvariant env ov ∧
      env.pathBufBytes ov.root = [] ∧
      env.globSetSpecs ov.set = [] ∧
      giGlobs ov = [] ∧
      giNumIgnores ov = 0#u64 ∧
      giNumWhitelists ov = 0#u64 ⦄

recall Override.path_spec (env : IgnoreEnv) (self : Override)
    (hDeref : PathBufDerefClause env) :
    Override.path self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄

recall Override.is_empty_spec (env : IgnoreEnv) (self : Override)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetIsEmptyClause env) :
    Override.is_empty self ⦃ (res : Bool) =>
      res = (giGlobs self).isEmpty ⦄

recall Override.num_ignores_spec (self : Override) :
    Override.num_ignores self ⦃ (res : U64) =>
      res = giNumWhitelists self ⦄

recall Override.num_whitelists_spec (self : Override) :
    Override.num_whitelists self ⦃ (res : U64) =>
      res = giNumIgnores self ⦄

recall Override.matched_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Override) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolQueryContract env) :
    Override.matched asRefInst self path is_dir
      ⦃ (res : Match OvGlob) =>
        res = overrideMatchDecision env self (env.pathBytes target) is_dir ⦄

recall OverrideBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hExt : IgnoreExtBundle env) :
    OverrideBuilder.new asRefInst path ⦃ (ob : OverrideBuilder) =>
      gitignoreBuilderInvariant env ob.builder ∧
      env.pathBufBytes ob.builder.root = env.pathBytes target ∧
      obGlobs ob = [] ∧
      ob.builder.case_insensitive = false ∧
      ob.builder.allow_unclosed_class = false ⦄

recall OverrideBuilder.build_spec (env : IgnoreEnv) (self : OverrideBuilder)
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
        | .Err _ => ¬ (obGlobs self).isEmpty ⦄

recall OverrideBuilder.add_spec (env : IgnoreEnv)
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
          (∀ r, back r = self) ⦄

recall OverrideBuilder.case_insensitive_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.case_insensitive self yes
      ⦃ (res : core.result.Result OverrideBuilder IgnoreError)
        (back : core.result.Result OverrideBuilder IgnoreError → OverrideBuilder) =>
        let expected : OverrideBuilder :=
          { builder := { self.builder with case_insensitive := yes } }
        res = .Ok expected ∧
        (∀ ob, back (.Ok ob) = ob) ∧
        (∀ e, back (.Err e) = expected) ⦄

recall OverrideBuilder.allow_unclosed_class_spec
    (self : OverrideBuilder) (yes : Bool) :
    OverrideBuilder.allow_unclosed_class self yes
      ⦃ (res : OverrideBuilder) (back : OverrideBuilder → OverrideBuilder) =>
        res = { builder := { self.builder with allow_unclosed_class := yes } } ∧
        back = id ⦄

end ignore.overrides
