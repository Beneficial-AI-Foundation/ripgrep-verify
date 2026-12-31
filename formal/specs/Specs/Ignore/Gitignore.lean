import Proofs.Ignore.Gitignore

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore
open core.convert
open Specs.Defs.Ignore

namespace ignore.gitignore

recall Glob.from_spec (env : IgnoreEnv) (self : GiGlob)
    (h_aspath : PathBufAsPathClause env) :
    Glob.impl.from self ⦃ (result : Option FsPath) =>
      result.map env.pathBytes = self.«from».map env.pathBufBytes ⦄

recall Glob.original_spec (env : IgnoreEnv) (self : GiGlob)
    (h_deref : StringDerefClause env) :
    Glob.impl.original self ⦃ (result : Str) =>
      env.strText result = self.original ⦄

recall Glob.actual_spec (env : IgnoreEnv) (self : GiGlob)
    (h_deref : StringDerefClause env) :
    Glob.impl.actual self ⦃ (result : Str) =>
      env.strText result = self.actual ⦄

recall Glob.is_whitelist_spec (self : GiGlob) :
    Glob.impl.is_whitelist self ⦃ (result : Bool) =>
      result = self.is_whitelist ⦄

recall Glob.is_only_dir_spec (self : GiGlob) :
    Glob.impl.is_only_dir self ⦃ (result : Bool) =>
      result = self.is_only_dir ⦄

recall Gitignore.empty_spec (env : IgnoreEnv)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env) :
    Gitignore.empty ⦃ (result : Gitignore) =>
      gitignoreInvariant env result ∧
      env.pathBufBytes result.root = [] ∧
      result.globs.val = [] ∧
      result.num_ignores = 0#u64 ∧
      result.num_whitelists = 0#u64 ⦄

recall Gitignore.new_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (gitignore_path : P) (gp : FsPath)
    (h_asref : asRefReturns asRefInst gitignore_path gp)
    (h_cap : match env.fileLines (env.pathBytes gp) with
      | none => True
      | some ls => ls.length < Usize.max)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ext : IgnoreExtBundle env) :
    Gitignore.new asRefInst gitignore_path
      ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
        gitignoreInvariant env gi ∧
        (∀ e, err = some e → errorIsIo e = false) ∧
        (match env.fileLines (env.pathBytes gp) with
         | none => gi.globs.val = [] ∧ err = none
         | some ls =>
           let summary := foldFileLines ls
           gi.globs.length ≤ summary.addedRules.length ∧
           (gi.globs.length > 0 →
             env.pathBufBytes gi.root =
               (parentBytes (env.pathBytes gp)).getD (asciiBytes "/"))) ⦄

recall Gitignore.global_spec (env : IgnoreEnv)
    (h_cap : match resolveGitconfigExcludesPure env with
      | none => True
      | some gp =>
        match env.fileLines gp with
        | none => True
        | some ls => ls.length < Usize.max)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ext : IgnoreExtBundle env) :
    Gitignore.global ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
      gitignoreInvariant env gi ∧
      (match env.currentDir with
       | none => gi.globs.val = [] ∧ ∃ e, err = some e ∧ errorIsIo e = true
       | some cwd =>
         env.pathBufBytes gi.root = cwd ∧
         (match resolveGitconfigExcludesPure env with
          | none => gi.globs.val = [] ∧ err = none
          | some gp =>
            if !env.isFilePath gp then gi.globs.val = [] ∧ err = none
            else True)) ⦄

recall Gitignore.path_spec (env : IgnoreEnv) (self : Gitignore)
    (h_deref : PathBufDerefClause env) :
    Gitignore.path self ⦃ (result : FsPath) =>
      env.pathBytes result = env.pathBufBytes self.root ⦄

recall Gitignore.is_empty_spec (env : IgnoreEnv) (self : Gitignore)
    (h_gs : GlobSetQueryClause env) :
    Gitignore.is_empty self ⦃ (result : Bool) =>
      result = (env.globSetPatterns self.set).isEmpty ⦄

recall Gitignore.len_spec (env : IgnoreEnv) (self : Gitignore)
    (h_gs : GlobSetQueryClause env) :
    Gitignore.len self ⦃ (result : Usize) =>
      result.val = (env.globSetPatterns self.set).length ⦄

recall Gitignore.num_ignores_spec (self : Gitignore) :
    Gitignore.impl.num_ignores self ⦃ (result : U64) =>
      result = self.num_ignores ⦄

recall Gitignore.num_whitelists_spec (self : Gitignore) :
    Gitignore.impl.num_whitelists self ⦃ (result : U64) =>
      result = self.num_whitelists ⦄

recall Gitignore.matched_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : Gitignore) (path : P) (p : FsPath)
    (is_dir : Bool)
    (h_inv : gitignoreInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_sh0 : IgnoreShared0TExtContract) :
    Gitignore.matched asRefInst self path is_dir ⦃ (result : Match GiGlob) =>
      result = giDirectMatch env self (env.pathBytes p) is_dir ∧
      matchPolarityValid result ⦄

recall Gitignore.matched_path_or_any_parents_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : Gitignore) (path : P) (p : FsPath)
    (is_dir : Bool)
    (h_inv : gitignoreInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_unrooted : (giGlobs self).isEmpty ∨
      bytesHasRoot (giStrippedBytes env self (env.pathBytes p)) = false)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_sh0 : IgnoreShared0TExtContract) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir
      ⦃ (result : Match GiGlob) =>
        result = giMatchOrParents env self (env.pathBytes p) is_dir ∧
        matchPolarityValid result ⦄

recall Gitignore.matched_path_or_any_parents_rooted_panic {P : Type}
    (env : IgnoreEnv) (asRefInst : AsRef P FsPath) (self : Gitignore)
    (path : P) (p : FsPath) (is_dir : Bool)
    (h_inv : gitignoreInvariant env self)
    (h_nonempty : ¬ (giGlobs self).isEmpty)
    (h_rooted : bytesHasRoot (giStrippedBytes env self (env.pathBytes p)) = true)
    (h_asref : asRefReturns asRefInst path p)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_sh0 : IgnoreShared0TExtContract) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir =
      fail .panic

recall GitignoreBuilder.new_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (root : P) (rp : FsPath)
    (h_asref : asRefReturns asRefInst root rp)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_str : IgnoreStrExtContract env) :
    GitignoreBuilder.new asRefInst root ⦃ (result : GitignoreBuilder) =>
      gitignoreBuilderInvariant env result ∧
      env.pathBufBytes result.root =
        (stripPathPrefixBytes (asciiBytes "./") (env.pathBytes rp)).getD (env.pathBytes rp) ∧
      result.globs.val = [] ∧
      result.case_insensitive = false ∧
      result.allow_unclosed_class = true ⦄

recall GitignoreBuilder.build_spec (env : IgnoreEnv) (self : GitignoreBuilder)
    (h_inv : gitignoreBuilderInvariant env self)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env)
    (h_vec : IgnoreSharedAVecExtContract)
    (h_core : IgnoreCoreExtContract env) :
    GitignoreBuilder.build self
      ⦃ (res : core.result.Result Gitignore IgnoreError) =>
        match res with
        | .Ok gi =>
          gitignoreInvariant env gi ∧
          env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
          gi.globs.val = self.globs.val
        | .Err _ => ¬ (gbGlobs self).isEmpty ⦄

recall GitignoreBuilder.build_global_spec (env : IgnoreEnv)
    (self : GitignoreBuilder) (h_inv : gitignoreBuilderInvariant env self)
    (h_cap : match resolveGitconfigExcludesPure env with
      | none => True
      | some gp =>
        match env.fileLines gp with
        | none => True
        | some ls => self.globs.length + ls.length < Usize.max)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ext : IgnoreExtBundle env) :
    GitignoreBuilder.build_global self
      ⦃ (gi : Gitignore) (err : Option IgnoreError) =>
        gitignoreInvariant env gi ∧
        env.pathBufBytes gi.root = env.pathBufBytes self.root ∧
        (match resolveGitconfigExcludesPure env with
         | none => gi.globs.val = self.globs.val ∧ err = none
         | some gp =>
           if !env.isFilePath gp then gi.globs.val = self.globs.val ∧ err = none
           else True) ⦄

recall GitignoreBuilder.add_spec {P : Type} (env : IgnoreEnv)
    (asRefInst : AsRef P FsPath) (self : GitignoreBuilder) (path : P) (p : FsPath)
    (h_inv : gitignoreBuilderInvariant env self)
    (h_asref : asRefReturns asRefInst path p)
    (h_cap : match env.fileLines (env.pathBytes p) with
      | none => True
      | some ls => self.globs.length + ls.length < Usize.max)
    (h_gi : IgnoreGitignoreOpaqueBundle env) (h_ext : IgnoreExtBundle env) :
    GitignoreBuilder.add asRefInst self path
      ⦃ (err : Option IgnoreError) (b : GitignoreBuilder) =>
        gitignoreBuilderInvariant env b ∧
        env.pathBufBytes b.root = env.pathBufBytes self.root ∧
        (gbGlobs b).take self.globs.length = gbGlobs self ∧
        (match env.fileLines (env.pathBytes p) with
         | none => b = self ∧ ∃ e, err = some e ∧ errorIsIo e = true
         | some ls =>
           let summary := foldFileLines ls
           b.globs.length ≤ self.globs.length + summary.addedRules.length ∧
           (summary.errorCount > 0 → err.isSome = true)) ⦄

recall GitignoreBuilder.add_line_spec (env : IgnoreEnv)
    (self : GitignoreBuilder) (srcPath : Option FsPathBuf) (line : Str)
    (h_inv : gitignoreBuilderInvariant env self)
    (h_cap : self.globs.length < Usize.max)
    (h_ext : IgnoreExtBundle env) :
    GitignoreBuilder.add_line self srcPath line
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        (∀ gb, back (.Ok gb) = gb) ∧
        (∀ e, back (.Err e) = self) ∧
        match parseGitignoreLinePure (env.strText line), res with
        | .skip, .Ok b =>
          b = self ∧ gitignoreBuilderInvariant env b
        | .skip, .Err _ => False
        | .rule r, .Ok b =>
          gitignoreBuilderInvariant env b ∧
          b.root = self.root ∧
          (gbGlobs b).take self.globs.length = gbGlobs self ∧
          b.globs.length = self.globs.length + 1 ∧
          ∃ g, (gbGlobs b).getLast? = some g ∧
            g.is_whitelist = r.isWhitelist ∧ g.is_only_dir = r.isOnlyDir
        | .rule _, .Err e =>
          match e with | .Glob _ _ => True | _ => False
        | .invalid, .Ok _ => False
        | .invalid, .Err e =>
          match e with | .Glob _ _ => True | _ => False ⦄

recall GitignoreBuilder.case_insensitive_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.case_insensitive self yes
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        (match res with
         | .Ok b => b = { self with case_insensitive := yes }
         | .Err _ => False) ∧
        (∀ gb, back (.Ok gb) = gb) ∧
        (∀ e, back (.Err e) = { self with case_insensitive := yes }) ⦄

recall GitignoreBuilder.allow_unclosed_class_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.allow_unclosed_class self yes
      ⦃ (res : GitignoreBuilder) (back : GitignoreBuilder → GitignoreBuilder) =>
        res = { self with allow_unclosed_class := yes } ∧ back = id ⦄

recall gitconfig_excludes_path_spec (env : IgnoreEnv)
    (h_fio : GitignoreFileIoContract env) (h_ext : IgnoreExtBundle env) :
    gitconfig_excludes_path ⦃ (result : Option FsPathBuf) =>
      result.map env.pathBufBytes = resolveGitconfigExcludesPure env ⦄

end ignore.gitignore
