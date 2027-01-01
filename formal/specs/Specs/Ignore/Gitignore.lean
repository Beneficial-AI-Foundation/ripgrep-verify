import Proofs.Ignore.Gitignore

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore
open core.convert
open Specs.Defs.AeneasCommon Specs.Memchr Specs.Defs.Ignore

namespace ignore.gitignore

recall Glob.from_spec (env : IgnoreEnv) (self : GiGlob)
    (hPath : PathBufAsPathClause env) :
    Glob.impl.from self ⦃ (res : Option FsPath) =>
      res.map env.pathBytes = self.«from».map env.pathBufBytes ⦄

recall Glob.original_spec (env : IgnoreEnv) (self : GiGlob)
    (hFit : StringFitsUsize self.original)
    (hStr : StringDerefClause env) :
    Glob.impl.original self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.original ∧
      ValidUtf8 res self.original ⦄

recall Glob.actual_spec (env : IgnoreEnv) (self : GiGlob)
    (hFit : StringFitsUsize self.actual)
    (hStr : StringDerefClause env) :
    Glob.impl.actual self ⦃ (res : Str) =>
      env.strIsValidUtf8 res ∧ env.strText res = self.actual ∧
      ValidUtf8 res self.actual ⦄

recall Glob.is_whitelist_spec (self : GiGlob) :
    Glob.impl.is_whitelist self ⦃ (res : Bool) => res = self.is_whitelist ⦄

recall Glob.is_only_dir_spec (self : GiGlob) :
    Glob.impl.is_only_dir self ⦃ (res : Bool) => res = self.is_only_dir ⦄

recall Gitignore.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hPool : GitignoreMatchesPoolInitContract env) :
    Gitignore.empty ⦃ (gi : Gitignore) =>
      gitignoreInvariant env gi ∧
      env.pathBufBytes gi.root = [] ∧
      env.globSetSpecs gi.set = [] ∧
      giGlobs gi = [] ∧
      giNumIgnores gi = 0#u64 ∧
      giNumWhitelists gi = 0#u64 ⦄

recall Gitignore.new_spec {P : Type}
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
            err.isSome = !summary.taggedErrors.isEmpty) ⦄

recall Gitignore.global_spec (env : IgnoreEnv)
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
              (giGlobs gi).length = summary.addedRules.length) ⦄

recall Gitignore.path_spec (env : IgnoreEnv) (self : Gitignore)
    (hDeref : PathBufDerefClause env) :
    Gitignore.path self ⦃ (p : FsPath) =>
      env.pathBytes p = env.pathBufBytes self.root ⦄

recall Gitignore.is_empty_spec (env : IgnoreEnv) (self : Gitignore)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetIsEmptyClause env) :
    Gitignore.is_empty self ⦃ (res : Bool) =>
      res = (giGlobs self).isEmpty ⦄

recall Gitignore.len_spec (env : IgnoreEnv) (self : Gitignore)
    (hInv : gitignoreInvariant env self)
    (hGs : GlobSetLenClause env) :
    Gitignore.len self ⦃ (res : Usize) =>
      res.val = (giGlobs self).length ⦄

recall Gitignore.num_ignores_spec (self : Gitignore) :
    Gitignore.impl.num_ignores self ⦃ (res : U64) => res = giNumIgnores self ⦄

recall Gitignore.num_whitelists_spec (self : Gitignore) :
    Gitignore.impl.num_whitelists self ⦃ (res : U64) =>
      res = giNumWhitelists self ⦄

recall Gitignore.matched_spec {P : Type}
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
        matchPolarityValid res ⦄

recall Gitignore.matched_path_or_any_parents_spec {P : Type}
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
        matchPolarityValid res ⦄

recall Gitignore.matched_path_or_any_parents_rooted_panic {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : Gitignore) (path : P) (is_dir : Bool)
    (target : FsPath)
    (hInv : gitignoreInvariant env self)
    (hNonEmpty : ¬ (giGlobs self).isEmpty)
    (hAsRef : asRefReturns asRefInst path target)
    (hRooted : bytesHasRoot (giStrippedBytes env self (env.pathBytes target)) = true)
    (hExt : IgnoreExtBundle env) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir =
      fail .assertionFailure

recall GitignoreBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env) :
    GitignoreBuilder.new asRefInst root ⦃ (b : GitignoreBuilder) =>
      gitignoreBuilderInvariant env b ∧
      env.pathBufBytes b.root = env.pathBytes target ∧
      gbGlobs b = [] ∧
      b.case_insensitive = false ∧
      b.allow_unclosed_class = true ⦄

recall GitignoreBuilder.build_spec (env : IgnoreEnv) (self : GitignoreBuilder)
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
        | .Err _ => ¬ (gbGlobs self).isEmpty ⦄

recall GitignoreBuilder.build_global_spec (env : IgnoreEnv)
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
                (giGlobs gi).length = (gbGlobs self).length + summary.addedRules.length) ⦄

recall GitignoreBuilder.add_spec {P : Type}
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
          err.isSome = !summary.taggedErrors.isEmpty ⦄

recall GitignoreBuilder.add_line_spec (env : IgnoreEnv)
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
          (∀ r, back r = self) ⦄

recall GitignoreBuilder.case_insensitive_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.case_insensitive self yes
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        let expected := { self with case_insensitive := yes }
        res = .Ok expected ∧
        (∀ gb, back (.Ok gb) = gb) ∧
        (∀ e, back (.Err e) = expected) ⦄

recall GitignoreBuilder.allow_unclosed_class_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.allow_unclosed_class self yes
      ⦃ (res : GitignoreBuilder) (back : GitignoreBuilder → GitignoreBuilder) =>
        res = { self with allow_unclosed_class := yes } ∧ back = id ⦄

recall gitconfig_excludes_path_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hRead : GitignoreFileReadContract env) :
    gitconfig_excludes_path ⦃ (res : Option FsPathBuf) =>
      res.map env.pathBufBytes = resolveGitconfigExcludesPure env ⦄

end ignore.gitignore
