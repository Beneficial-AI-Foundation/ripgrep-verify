import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore
open core.convert
open Specs.Defs.Ignore

namespace ignore.gitignore

-- ============================================================================
-- gitignore::Glob accessors (5)
-- ============================================================================

/-- **Spec theorem for `gitignore::Glob::from`**
Claim: `conditional` on `h_ext` (`PathBuf::deref`). -/
@[step]
theorem Glob.from_spec (self : GiGlob) (h_ext : IgnoreExtContract) :
    Glob.impl.from self ⦃ (result : Option FsPath) =>
      result.isSome = self.«from».isSome ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Glob::original`**
Claim: `conditional` on `h_ext` (`String::deref`). -/
@[step]
theorem Glob.original_spec (self : GiGlob) (h_ext : IgnoreExtContract) :
    Glob.impl.original self ⦃ (_ : Str) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Glob::actual`**
Claim: `conditional` on `h_ext` (`String::deref`). -/
@[step]
theorem Glob.actual_spec (self : GiGlob) (h_ext : IgnoreExtContract) :
    Glob.impl.actual self ⦃ (_ : Str) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Glob::is_whitelist`**
Claim: `exact`. -/
@[step]
theorem Glob.is_whitelist_spec (self : GiGlob) :
    Glob.impl.is_whitelist self ⦃ (result : Bool) =>
      result = self.is_whitelist ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Glob::is_only_dir`**
Claim: `exact`. -/
@[step]
theorem Glob.is_only_dir_spec (self : GiGlob) :
    Glob.impl.is_only_dir self ⦃ (result : Bool) =>
      result = self.is_only_dir ⦄ := by
  sorry

-- ============================================================================
-- gitignore::Gitignore (10)
-- ============================================================================

/-- **Spec theorem for `gitignore::Gitignore::empty`**

Constructs an empty `Gitignore` with 0 globs, 0 ignores, and 0 whitelists.
Claim: `conditional` on `h_gi` and `h_ext`. -/
@[step]
theorem Gitignore.empty_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.empty ⦃ (result : Gitignore) =>
      result.globs.val = [] ∧
      result.num_ignores = 0#u64 ∧
      result.num_whitelists = 0#u64 ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::new`**

Builds a `Gitignore` rooted at `gitignore_path.parent()` (or `""`) and adds
the rules from `gitignore_path`, returning the matcher alongside any partial
parse/I/O error.
Claim: `conditional` on `h_asref`, `h_gi`, and `h_ext`. -/
@[step]
theorem Gitignore.new_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (gitignore_path : P) (h_asref : asRefPathOk asRefInst gitignore_path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.new asRefInst gitignore_path
      ⦃ (_ : Gitignore) (_ : Option IgnoreError) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::global`**

Loads global gitignore rules from git config `core.excludesFile` or XDG default.
Claim: `conditional` on `h_gi` and `h_ext`. -/
@[step]
theorem Gitignore.global_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.global ⦃ (_ : Gitignore) (_ : Option IgnoreError) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::path`**
Claim: `conditional` on `h_ext` (`PathBuf::deref`). -/
@[step]
theorem Gitignore.path_spec (self : Gitignore) (h_ext : IgnoreExtContract) :
    Gitignore.path self ⦃ (_ : FsPath) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::is_empty`**
Claim: `conditional` on `h_ext` (`GlobSet::is_empty`). -/
@[step]
theorem Gitignore.is_empty_spec (self : Gitignore) (h_ext : IgnoreExtContract) :
    Gitignore.is_empty self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::len`**
Claim: `conditional` on `h_ext` (`GlobSet::len`). -/
@[step]
theorem Gitignore.len_spec (self : Gitignore) (h_ext : IgnoreExtContract) :
    Gitignore.len self ⦃ (_ : Usize) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::num_ignores`**
Claim: `exact`. -/
@[step]
theorem Gitignore.num_ignores_spec (self : Gitignore) :
    Gitignore.impl.num_ignores self ⦃ (result : U64) =>
      result = self.num_ignores ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::num_whitelists`**
Claim: `exact`. -/
@[step]
theorem Gitignore.num_whitelists_spec (self : Gitignore) :
    Gitignore.impl.num_whitelists self ⦃ (result : U64) =>
      result = self.num_whitelists ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::matched`**

Matches `path` (stripping `self.root` if present) against the compiled glob set;
returns `Match::None` if empty or no glob matches, `Match::Whitelist g` if the
last matching glob is a whitelist, and `Match::Ignore g` otherwise.
Claim: `conditional` on `h_asref`, `h_gi`, and `h_ext`. -/
@[step]
theorem Gitignore.matched_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : Gitignore) (path : P) (is_dir : Bool)
    (h_asref : asRefPathOk asRefInst path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.matched asRefInst self path is_dir ⦃ (result : Match GiGlob) =>
      match result with
      | .None => True
      | .Whitelist g => g.is_whitelist = true
      | .Ignore g => g.is_whitelist = false ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::matched_path_or_any_parents`**

Checks `path` (with `is_dir`) and, if `Match::None`, walks upward through parent
directories (with `is_dir = true`) stopping at the first non-`None` match or root.
Claim: `conditional` on `h_asref`, `h_gi`, and `h_ext`. -/
@[step]
theorem Gitignore.matched_path_or_any_parents_spec {P : Type _}
    (asRefInst : AsRef P FsPath) (self : Gitignore) (path : P) (is_dir : Bool)
    (h_asref : asRefPathOk asRefInst path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    Gitignore.matched_path_or_any_parents asRefInst self path is_dir
      ⦃ (result : Match GiGlob) =>
        match result with
        | .None => True
        | .Whitelist g => g.is_whitelist = true
        | .Ignore g => g.is_whitelist = false ⦄ := by
  sorry

-- ============================================================================
-- gitignore::GitignoreBuilder (7) & gitconfig_excludes_path (1)
-- ============================================================================

/-- **Spec theorem for `gitignore::GitignoreBuilder::new`**

Creates a builder rooted at `root` with `case_insensitive = false`,
`allow_unclosed_class = true`, and an empty glob list.
Claim: `conditional` on `h_asref` and `h_ext`. -/
@[step]
theorem GitignoreBuilder.new_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (root : P) (h_asref : asRefPathOk asRefInst root)
    (h_ext : IgnoreExtContract) :
    GitignoreBuilder.new asRefInst root ⦃ (result : GitignoreBuilder) =>
      result.globs.val = [] ∧
      result.case_insensitive = false ∧
      result.allow_unclosed_class = true ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::build`**

Compiles all added globs into a `Gitignore`, counting ignore vs whitelist rules
so `num_ignores + num_whitelists = self.globs.val.length`.
Claim: `conditional` on `h_gi` and `h_ext`. -/
@[step]
theorem GitignoreBuilder.build_spec (self : GitignoreBuilder)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.build self
      ⦃ (res : core.result.Result Gitignore IgnoreError) =>
        match res with
        | .Ok gi =>
          gi.num_ignores.val + gi.num_whitelists.val = vecLen self.globs
        | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::build_global`**

Reads the user's global gitignore file (if configured/present) and builds a
`Gitignore` plus any non-fatal error.
Claim: `conditional` on `h_gi` and `h_ext`. -/
@[step]
theorem GitignoreBuilder.build_global_spec (self : GitignoreBuilder)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.build_global self
      ⦃ (_ : Gitignore) (_ : Option IgnoreError) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::add`**

Opens and parses every line of the gitignore file at `path`, collecting any
parse or I/O errors into `Option IgnoreError`.
Claim: `conditional` on `h_asref`, `h_gi`, and `h_ext`. -/
@[step]
theorem GitignoreBuilder.add_spec {P : Type _} (asRefInst : AsRef P FsPath)
    (self : GitignoreBuilder) (path : P)
    (h_asref : asRefPathOk asRefInst path)
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.add asRefInst self path
      ⦃ (_ : Option IgnoreError) (_ : GitignoreBuilder) => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::add_line`**

Translates a single gitignore(5) rule line (handling comments, escapes,
leading `!`/`/`, trailing `/`, and `**/` auto-prefix) and appends at most one
glob on `Ok`, or returns `Err (Error::Glob ...)` on invalid syntax.
Claim: `conditional` on `h_ext`. -/
@[step]
theorem GitignoreBuilder.add_line_spec (self : GitignoreBuilder)
    (srcPath : Option FsPathBuf) (line : Str) (h_ext : IgnoreExtContract) :
    GitignoreBuilder.add_line self srcPath line
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (_ : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        match res with
        | .Ok b =>
          vecLen b.globs = vecLen self.globs ∨
          vecLen b.globs = vecLen self.globs + 1
        | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::case_insensitive`**

Always succeeds (`Ok b`) with `b.case_insensitive = yes`.
Claim: `exact`. -/
@[step]
theorem GitignoreBuilder.case_insensitive_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.case_insensitive self yes
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (_ : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        res = .Ok { self with case_insensitive := yes } ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::allow_unclosed_class`**

Sets `allow_unclosed_class := yes` with identity backward closure.
Claim: `exact`. -/
@[step]
theorem GitignoreBuilder.allow_unclosed_class_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.allow_unclosed_class self yes
      ⦃ (res : GitignoreBuilder) (back : GitignoreBuilder → GitignoreBuilder) =>
        res = { self with allow_unclosed_class := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::gitconfig_excludes_path`**

Resolves the global gitignore path from `$GIT_CONFIG_GLOBAL` / `~/.gitconfig`
(`core.excludesFile`) or the XDG default location.
Claim: `conditional` on `h_gi` and `h_ext`. -/
@[step]
theorem gitconfig_excludes_path_spec
    (h_gi : IgnoreGitignoreOpaqueContract) (h_ext : IgnoreExtContract) :
    gitconfig_excludes_path ⦃ (_ : Option FsPathBuf) => True ⦄ := by
  sorry

end ignore.gitignore
