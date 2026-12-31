import Proofs.Ignore.Gitignore

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore
open core.convert
open Specs.Defs.Ignore

namespace ignore.gitignore

recall Glob.from_spec (self : GiGlob) (h_ext : IgnoreExtContract) :
    Glob.impl.from self ⦃ (result : Option FsPath) =>
      result.isSome = self.«from».isSome ⦄

recall Glob.original_spec (self : GiGlob) (h_ext : IgnoreExtContract) :
    Glob.impl.original self ⦃ (_ : Str) => True ⦄

recall Glob.actual_spec (self : GiGlob) (h_ext : IgnoreExtContract) :
    Glob.impl.actual self ⦃ (_ : Str) => True ⦄

recall Glob.is_whitelist_spec (self : GiGlob) :
    Glob.impl.is_whitelist self ⦃ (result : Bool) =>
      result = self.is_whitelist ⦄

recall Glob.is_only_dir_spec (self : GiGlob) :
    Glob.impl.is_only_dir self ⦃ (result : Bool) =>
      result = self.is_only_dir ⦄

recall Gitignore.empty_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.empty ⦃ (result : Gitignore) =>
      result.globs.val = [] ∧
      result.num_ignores = 0#u64 ∧
      result.num_whitelists = 0#u64 ⦄

recall Gitignore.new_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (gitignore_path : P) (h_asref : asRefPathOk asRefInst gitignore_path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.new asRefInst gitignore_path
      ⦃ (_ : Gitignore) (_ : Option IgnoreError) => True ⦄

recall Gitignore.global_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.global ⦃ (_ : Gitignore) (_ : Option IgnoreError) => True ⦄

recall Gitignore.path_spec (self : Gitignore) (h_ext : IgnoreExtContract) :
    Gitignore.path self ⦃ (_ : FsPath) => True ⦄

recall Gitignore.is_empty_spec (self : Gitignore) (h_ext : IgnoreExtContract) :
    Gitignore.is_empty self ⦃ (_ : Bool) => True ⦄

recall Gitignore.len_spec (self : Gitignore) (h_ext : IgnoreExtContract) :
    Gitignore.len self ⦃ (_ : Usize) => True ⦄

recall Gitignore.num_ignores_spec (self : Gitignore) :
    Gitignore.impl.num_ignores self ⦃ (result : U64) =>
      result = self.num_ignores ⦄

recall Gitignore.num_whitelists_spec (self : Gitignore) :
    Gitignore.impl.num_whitelists self ⦃ (result : U64) =>
      result = self.num_whitelists ⦄

recall Gitignore.matched_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : Gitignore) (path : P) (is_dir : Bool)
    (h_asref : asRefPathOk asRefInst path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.matched asRefInst self path is_dir ⦃ (result : Match GiGlob) =>
      match result with
      | .None => True
      | .Whitelist g => g.is_whitelist = true
      | .Ignore g => g.is_whitelist = false ⦄

recall Gitignore.matched_path_or_any_parents_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : Gitignore) (path : P) (is_dir : Bool)
    (h_asref : asRefPathOk asRefInst path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir
      ⦃ (result : Match GiGlob) =>
        match result with
        | .None => True
        | .Whitelist g => g.is_whitelist = true
        | .Ignore g => g.is_whitelist = false ⦄

recall GitignoreBuilder.new_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (root : P) (h_asref : asRefPathOk asRefInst root)
    (h_ext : IgnoreExtContract) :
    GitignoreBuilder.new asRefInst root ⦃ (result : GitignoreBuilder) =>
      result.globs.val = [] ∧
      result.case_insensitive = false ∧
      result.allow_unclosed_class = true ⦄

recall GitignoreBuilder.build_spec (self : GitignoreBuilder)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.build self
      ⦃ (res : core.result.Result Gitignore IgnoreError) =>
        match res with
        | .Ok gi =>
          gi.num_ignores.val + gi.num_whitelists.val = vecLen self.globs
        | .Err _ => True ⦄

recall GitignoreBuilder.build_global_spec (self : GitignoreBuilder)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.build_global self
      ⦃ (_ : Gitignore) (_ : Option IgnoreError) => True ⦄

recall GitignoreBuilder.add_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : GitignoreBuilder) (path : P)
    (h_asref : asRefPathOk asRefInst path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.add asRefInst self path
      ⦃ (_ : Option IgnoreError) (_ : GitignoreBuilder) => True ⦄

recall GitignoreBuilder.add_line_spec (self : GitignoreBuilder)
    (srcPath : Option FsPathBuf) (line : Str) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.add_line self srcPath line
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (_ : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        match res with
        | .Ok b =>
          vecLen b.globs = vecLen self.globs ∨
          vecLen b.globs = vecLen self.globs + 1
        | .Err _ => True ⦄

recall GitignoreBuilder.case_insensitive_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.case_insensitive self yes
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (_ : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        res = .Ok { self with case_insensitive := yes } ⦄

recall GitignoreBuilder.allow_unclosed_class_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.allow_unclosed_class self yes
      ⦃ (res : GitignoreBuilder) (back : GitignoreBuilder → GitignoreBuilder) =>
        res = { self with allow_unclosed_class := yes } ∧ back = id ⦄

recall gitconfig_excludes_path_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    gitconfig_excludes_path ⦃ (_ : Option FsPathBuf) => True ⦄

end ignore.gitignore
