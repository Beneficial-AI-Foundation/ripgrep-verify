import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore
import Proofs.Ignore.Lib

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore
open core.convert
open Specs.Defs.Ignore

namespace ignore.gitignore

-- ============================================================================
-- gitignore::Glob accessors (5)
-- ============================================================================

/-- **Spec theorem for `gitignore::Glob::from`**

Returns `some p` with the same path bytes as `self.«from»` when present, or
`none` when the glob was added without a source file path.
Claim: `conditional` on `h_aspath` (`PathBufAsPathClause`). -/
@[step]
theorem Glob.from_spec (env : IgnoreEnv) (self : GiGlob)
    (h_aspath : PathBufAsPathClause env) :
    Glob.impl.from self ⦃ (result : Option FsPath) =>
      result.map env.pathBytes = self.«from».map env.pathBufBytes ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Glob::original`**

Forwards to `<String as Deref>::deref` on `self.original`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`alloc::string::String::deref`; assumed clause: `StringDerefClause`). -/
@[step]
theorem Glob.original_spec (env : IgnoreEnv) (self : GiGlob)
    (h_deref : StringDerefClause env) :
    Glob.impl.original self ⦃ (result : Str) =>
      env.strText result = self.original ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Glob::actual`**

Forwards to `<String as Deref>::deref` on `self.actual`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`alloc::string::String::deref`; assumed clause: `StringDerefClause`). -/
@[step]
theorem Glob.actual_spec (env : IgnoreEnv) (self : GiGlob)
    (h_deref : StringDerefClause env) :
    Glob.impl.actual self ⦃ (result : Str) =>
      env.strText result = self.actual ⦄ := by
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
-- gitignore::Gitignore (11 = 10 + rooted-path assertion panic companion)
-- ============================================================================

/-- **Spec theorem for `gitignore::Gitignore::empty`**

Constructs an empty `Gitignore` rooted at `""` satisfying `gitignoreInvariant`,
with 0 globs, 0 ignores, 0 whitelists, and an empty compiled `GlobSet`.
Claim: `conditional` on `h_pool`, `h_gs`, and `h_std`. -/
@[step]
theorem Gitignore.empty_spec (env : IgnoreEnv)
    (h_pool : GitignoreMatchesPoolContract env)
    (h_gs : IgnoreGlobsetExtContract env)
    (h_std : IgnoreStdExtContract env) :
    Gitignore.empty ⦃ (result : Gitignore) =>
      gitignoreInvariant env result ∧
      env.pathBufBytes result.root = [] ∧
      result.globs.val = [] ∧
      result.num_ignores = 0#u64 ∧
      result.num_whitelists = 0#u64 ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::new`**

Builds a `Gitignore` rooted at `gitignore_path.parent()` (falling back to `"/"`
when `parent()` is `none`), loads rules from `gitignore_path` via
`GitignoreBuilder::add` (stopping early on non-`InvalidData` I/O errors),
compiles the matcher (falling back to `Gitignore::empty` if compilation fails),
and suppresses exclusively I/O errors (`!errorIsIo`) in the returned
`Option IgnoreError`.
Claim: `conditional` on `h_asref`, `h_cap`, `h_gi`, and `h_ext`. -/
@[step]
theorem Gitignore.new_spec {P : Type} (env : IgnoreEnv)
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
               (parentBytes (env.pathBytes gp)).getD (asciiBytes "/"))) ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::global`**

Resolves the process current working directory (`std::env::current_dir`) and
delegates to `GitignoreBuilder::build_global`. When `current_dir` fails,
returns an empty `Gitignore` and `some (Error::Io ...)`.
Claim: `conditional` on `h_cap`, `h_gi`, and `h_ext`. -/
@[step]
theorem Gitignore.global_spec (env : IgnoreEnv)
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
            else True)) ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::path`**

Forwards to `<PathBuf as Deref>::deref` on `self.root`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`std::path::PathBuf::deref`; assumed clause: `PathBufDerefClause`). -/
@[step]
theorem Gitignore.path_spec (env : IgnoreEnv) (self : Gitignore)
    (h_deref : PathBufDerefClause env) :
    Gitignore.path self ⦃ (result : FsPath) =>
      env.pathBytes result = env.pathBufBytes self.root ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::is_empty`**

Forwards to `globset::GlobSet::is_empty` on `self.set`. Under
`gitignoreInvariant env self`, agrees with `self.globs.val.isEmpty`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`globset::GlobSet::is_empty`; assumed clause: `GlobSetQueryClause`). -/
@[step]
theorem Gitignore.is_empty_spec (env : IgnoreEnv) (self : Gitignore)
    (h_gs : GlobSetQueryClause env) :
    Gitignore.is_empty self ⦃ (result : Bool) =>
      result = (env.globSetPatterns self.set).isEmpty ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::len`**

Forwards to `globset::GlobSet::len` on `self.set`. Under
`gitignoreInvariant env self`, agrees with `self.globs.length`.
Claim: `conditional`, `opaque-passthrough` (external callee:
`globset::GlobSet::len`; assumed clause: `GlobSetQueryClause`). -/
@[step]
theorem Gitignore.len_spec (env : IgnoreEnv) (self : Gitignore)
    (h_gs : GlobSetQueryClause env) :
    Gitignore.len self ⦃ (result : Usize) =>
      result.val = (env.globSetPatterns self.set).length ⦄ := by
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

Under `gitignoreInvariant env self`, short-circuits to `Match::None` when empty,
strips `self.root` if present, and returns the last eligible matching rule
(`giDirectMatch`, respecting `is_only_dir`, precedence, and polarity).
Claim: `conditional` on `h_inv`, `h_asref`, `h_pool`, `h_gs`, `h_std`, and `h_sh0`. -/
@[step]
theorem Gitignore.matched_spec {P : Type} (env : IgnoreEnv)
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
      matchPolarityValid result ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::Gitignore::matched_path_or_any_parents`**

On valid inputs (either `self` is empty, which short-circuits before the root
assertion, or stripping `self.root` produces a relative path without a leading
`/`), checks `path` directly (returning any immediate direct ignore or
whitelist) and, on `Match::None`, ascends terminating `parentChainBytes` with
`is_dir = true` to the nearest matching ancestor.
Claim: `conditional` on `h_inv`, `h_asref`, `h_unrooted`, `h_pool`, `h_gs`,
`h_std`, and `h_sh0`. -/
@[step]
theorem Gitignore.matched_path_or_any_parents_spec {P : Type} (env : IgnoreEnv)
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
        matchPolarityValid result ⦄ := by
  sorry

/-- **Assertion-panic companion for `gitignore::Gitignore::matched_path_or_any_parents`**

When `self` is non-empty and stripping `self.root` still leaves a rooted path
(e.g. matcher rooted at `/repo` queried with `/outside/file`), Rust asserts
`!path.has_root()` and the extracted `massert` fails with `fail .panic`.
Claim: `conditional` on `h_inv`, `h_nonempty`, `h_rooted`, `h_asref`, `h_gs`,
`h_std`, and `h_sh0`. -/
theorem Gitignore.matched_path_or_any_parents_rooted_panic {P : Type}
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
      fail .panic := by
  sorry

-- ============================================================================
-- gitignore::GitignoreBuilder (7) & gitconfig_excludes_path (1)
-- ============================================================================

/-- **Spec theorem for `gitignore::GitignoreBuilder::new`**

Creates a builder rooted at normalized `root` (stripping any leading `"./"`)
with an empty `GlobSetBuilder`, empty `globs`, `case_insensitive = false`, and
`allow_unclosed_class = true`.
Claim: `conditional` on `h_asref`, `h_gs`, `h_std`, and `h_str`. -/
@[step]
theorem GitignoreBuilder.new_spec {P : Type} (env : IgnoreEnv)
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
      result.allow_unclosed_class = true ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::build`**

Compiles all added globs into a `Gitignore`. Always succeeds for an empty
builder (preserving `self.root` and producing 0 globs); on any `Ok gi`,
establishes `gitignoreInvariant env gi`, preserves `self.root` and exact
ordered `self.globs`, and counts ignore vs whitelist rules individually.
Claim: `conditional` on `h_inv`, `h_pool`, `h_gs`, `h_std`, `h_vec`, and `h_core`. -/
@[step]
theorem GitignoreBuilder.build_spec (env : IgnoreEnv) (self : GitignoreBuilder)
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
        | .Err _ => ¬ (gbGlobs self).isEmpty ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::build_global`**

Resolves the global gitignore path via `gitconfig_excludes_path` (using the
upstream `or_else` fallback chain across `$GIT_CONFIG_GLOBAL`, `~/.gitconfig`,
XDG config, `/etc/gitconfig`, and XDG default ignore). If no path is resolved
or the path is not an existing file, builds `self` with no error; otherwise
loads rules from that file via `add` and builds.
Claim: `conditional` on `h_inv`, `h_cap`, `h_gi`, and `h_ext`. -/
@[step]
theorem GitignoreBuilder.build_global_spec (env : IgnoreEnv)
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
           else True) ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::add`**

Opens `path` and reads lines sequentially via finite `file_io::next_line`,
stripping UTF-8 BOM on line 1, continuing after `InvalidData` read errors,
stopping early on fatal non-`InvalidData` I/O errors, retaining all valid
rules parsed before any fatal error, and collecting tagged errors in
`Option IgnoreError`. When opening fails, leaves `self` unchanged and returns
`some (Error::WithPath _ (Error::Io _))`.
Note: capacity premise bounds the extracted `Usize` element count; Rust
allocations additionally enforce `isize::MAX` byte size.
Claim: `conditional` on `h_inv`, `h_asref`, `h_cap`, `h_gi`, and `h_ext`. -/
@[step]
theorem GitignoreBuilder.add_spec {P : Type} (env : IgnoreEnv)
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
           (summary.errorCount > 0 → err.isSome = true)) ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::add_line`**

Parses a single gitignore(5) line according to `parseGitignoreLinePure`:
- Comments (`#`), blank/whitespace-only lines, and bare `!` skip cleanly,
  returning `Ok self` unchanged.
- Non-skipped rules compile via `GlobBuilder` and append exactly one glob
  preserving the prefix `self.globs` (or return `Err (Error::Glob ...)` on
  invalid glob syntax, leaving `self` unchanged).
- Backward write-back returns `gb` on `Ok gb` and restores `self` on `Err _`.
Note: capacity premise bounds the extracted `Usize` element count; Rust
allocations additionally enforce `isize::MAX` byte size.
Claim: `conditional` on `h_inv`, `h_cap`, and `h_ext`. -/
@[step]
theorem GitignoreBuilder.add_line_spec (env : IgnoreEnv)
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
          match e with | .Glob _ _ => True | _ => False ⦄ := by
  sorry

/-- **Spec theorem for `gitignore::GitignoreBuilder::case_insensitive`**

Always succeeds (`Ok { self with case_insensitive := yes }`), never returning
`Err`, with backward write-back returning `gb` on `Ok gb` and
`{ self with case_insensitive := yes }` on `Err _`.
Claim: `exact`. -/
@[step]
theorem GitignoreBuilder.case_insensitive_spec
    (self : GitignoreBuilder) (yes : Bool) :
    GitignoreBuilder.impl.case_insensitive self yes
      ⦃ (res : core.result.Result GitignoreBuilder IgnoreError)
        (back : core.result.Result GitignoreBuilder IgnoreError → GitignoreBuilder) =>
        (match res with
         | .Ok b => b = { self with case_insensitive := yes }
         | .Err _ => False) ∧
        (∀ gb, back (.Ok gb) = gb) ∧
        (∀ e, back (.Err e) = { self with case_insensitive := yes }) ⦄ := by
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

Resolves the global gitignore path via `resolveGitconfigExcludesPure`:
`$GIT_CONFIG_GLOBAL`, `$HOME/.gitconfig`, `$XDG_CONFIG_HOME/git/config`
(or `$HOME/.config/git/config`), `/etc/gitconfig`, and finally the XDG default
`git/ignore`. Note: upstream uses `Option::or_else` fallback rather than
replacement, so an existing `$GIT_CONFIG_GLOBAL` file lacking `excludesFile`
falls through to user/XDG/system configs.
Claim: `conditional` on `h_fio` and `h_ext`. -/
@[step]
theorem gitconfig_excludes_path_spec (env : IgnoreEnv)
    (h_fio : GitignoreFileIoContract env) (h_ext : IgnoreExtBundle env) :
    gitconfig_excludes_path ⦃ (result : Option FsPathBuf) =>
      result.map env.pathBufBytes = resolveGitconfigExcludesPure env ⦄ := by
  sorry

end ignore.gitignore
