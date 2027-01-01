import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Decompress

/-!
# Specifications for `grep_cli::decompress` (`Proofs.GrepCli.Decompress`)

Covers all public items of `crates/cli/src/decompress.rs`:
- `resolve_binary`
- `DecompressionMatcherBuilder`: `new`, `default`, `defaults`, `try_associate`,
  `associate`, `build`
- `DecompressionMatcher`: `new`, `default`, `command`, `has_command`
- `DecompressionReaderBuilder`: `new`, `default`, `matcher`, `get_matcher`,
  `async_stderr`, `build`, `build_by_magic` (no-magic and magic-enabled)
- `DecompressionReader`: `new`, `close`, `<DecompressionReader as io::Read>::read`
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.Utf8 Specs.GrepCli

namespace grep_cli

open decompress.DecompressionMatcherBuilder decompress.DecompressionMatcherBuilder.Insts
open decompress.DecompressionMatcher decompress.DecompressionMatcher.Insts
open decompress.DecompressionReaderBuilder decompress.DecompressionReaderBuilder.Insts
open decompress.DecompressionReader.Insts
open core.slice std.path std.ffi.os_str std.process std.fs globset

/-! ## `resolve_binary` -/

/-- **Spec theorem for `grep_cli::resolve_binary` (Unix target)**

On non-Windows (Unix) extraction targets, `resolve_binary` is a no-op that
returns `Ok (prog.as_ref().to_path_buf())` without searching `PATH`.
Claim: `conditional` on `h_as_ref` and `h_to_buf`. -/
recall decompress.resolve_binary_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path) (prog : P) (p : Path) (pb : PathBuf)
    (h_as_ref : asRefInst.as_ref prog ⦃ (r : Path) => r = p ⦄)
    (h_to_buf : Path.to_path_buf p ⦃ (r : PathBuf) => r = pb ⦄) :
    decompress.resolve_binary asRefInst prog ⦃
      (res : core.result.Result PathBuf process.CommandError) =>
      match res with
      | .Ok out => out = pb
      | .Err _ => False ⦄

/-! ## `DecompressionMatcherBuilder` -/

/-- **Spec theorem for `DecompressionMatcherBuilder::new`**

Constructs an empty builder with `defaults = true`.
Claim: `exact`. -/
recall decompress.DecompressionMatcherBuilder.new_spec :
    decompress.DecompressionMatcherBuilder.new ⦃
      (b : decompress.DecompressionMatcherBuilder) =>
      b.commands.val = [] ∧ b.defaults = true ⦄

/-- **Spec theorem for `<DecompressionMatcherBuilder as Default>::default`**

Defaults to `DecompressionMatcherBuilder::new` (`commands = []`, `defaults = true`).
Claim: `exact`. -/
recall decompress.DecompressionMatcherBuilder.default_spec :
    decompMatcherBuilderDefault ⦃
      (b : decompress.DecompressionMatcherBuilder) =>
      b.commands.val = [] ∧ b.defaults = true ⦄

/-- **Spec theorem for `DecompressionMatcherBuilder::defaults`**

Updates only `defaults` to `yes`, preserving `commands`, with identity
write-back.
Claim: `exact`. -/
recall decompress.DecompressionMatcherBuilder.defaults_spec
    (self : decompress.DecompressionMatcherBuilder) (yes : Bool) :
    impl.defaults self yes ⦃
      ((b', back) : decompress.DecompressionMatcherBuilder ×
        (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
      b' = { self with defaults := yes } ∧ ∀ b, back b = b ⦄

/-- **Spec theorem for `DecompressionMatcherBuilder::try_associate`**

Resolves `program` against the independent PATH/filesystem environment `env`
via `ResolveBinaryBoundaryModel env stdv iv` (deriving `try_resolve_binary`
from `resolveBinaryPure env stdv pVal` without assuming the transparent helper).
On `some resolvedBin`, collects the supplied finite `args` iterator in exact
source order preserving argument byte values under `stdv.osBytes` via
`CollectOsArgsModel`, and appends the exact rule `{ glob := globStr,
magic := none, bin := resolvedBin, args := collectedArgs }` to `self.commands`
(with identity write-back on `Ok`); on `none`, returns `Err { kind := .Io ioe }`
(`iv.kind ioe = .other`) without invoking `args` collection and leaves `self`
completely unchanged.
Claim: `conditional` on `h_utf8`, `h_as_ref`, `h_path_new`, `h_shared_as_ref`,
`h_std`, `h_resolve_env`, `h_hint`, `h_collect`, `h_args_cap`,
`GrepCliAllocContract`, and `h_cap`. -/
recall decompress.DecompressionMatcherBuilder.try_associate_spec
    {P I A It : Type}
    (asRefP : core.convert.AsRef P OsStr)
    (iterInst : IntoIterT I A It)
    (asRefA : core.convert.AsRef A OsStr)
    (env : ResolveBinaryEnv) (stdv : GrepCliStdViews) (iv : IoErrView)
    (self : decompress.DecompressionMatcherBuilder)
    (glob : Str) (program : P) (args : I)
    (osVal : OsStr) (pVal : Path)
    (elemsOf : I → List A) (argBytes : A → List U8)
    (h_utf8 : ValidUtf8Bytes glob.val)
    (h_as_ref : asRefP.as_ref program ⦃ (o : OsStr) => o = osVal ⦄)
    (h_path_new : Path.new osStrAsRefOsStrInst osVal ⦃ (p : Path) => p = pVal ⦄)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_std : GrepCliStdModel stdv)
    (h_resolve_env : ResolveBinaryBoundaryModel env stdv iv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_arg_as_ref : ∀ a : A, asRefA.as_ref a ⦃ (os : OsStr) => stdv.osBytes os = argBytes a ⦄)
    (h_collect : CollectOsArgsModel stdv iterInst asRefA elemsOf argBytes
      (decompress.collect_os_args iterInst asRefA))
    (h_args_cap : (elemsOf args).length ≤ Usize.max)
    (h_alloc : GrepCliAllocContract)
    (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
    try_associate asRefP iterInst asRefA self glob program args ⦃
      ((res, back) :
        core.result.Result decompress.DecompressionMatcherBuilder process.CommandError ×
        (core.result.Result decompress.DecompressionMatcherBuilder process.CommandError →
          decompress.DecompressionMatcherBuilder)) =>
      match resolveBinaryPure env stdv pVal, res with
      | some bin, .Ok b =>
        b.defaults = self.defaults ∧
        (∃ cmd : decompress.DecompressionCommand,
          stringUtf8Bytes cmd.glob = glob.val ∧
          cmd.magic = none ∧
          cmd.bin = bin ∧
          (cmd.args.val).map stdv.osStringBytes = (elemsOf args).map argBytes ∧
          builderCmds b = builderCmds self ++ [cmd]) ∧
        (∀ b', back (.Ok b') = b') ∧
        (∀ e', back (.Err e') = b)
      | none, .Err err =>
        (∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other) ∧
        ∀ r, back r = self
      | _, _ => False ⦄

/-- **Spec theorem for `DecompressionMatcherBuilder::associate`**

Delegates to `try_associate`, appending the exact custom rule with ordered
argument byte values on `resolveBinaryPure env stdv pVal = some bin` and
leaving `self` completely unchanged on resolution failure, with identity
write-back.
Claim: `conditional` on the same independent environment hypotheses as
`try_associate_spec`. -/
recall decompress.DecompressionMatcherBuilder.associate_spec
    {P I A It : Type}
    (asRefP : core.convert.AsRef P OsStr)
    (iterInst : IntoIterT I A It)
    (asRefA : core.convert.AsRef A OsStr)
    (env : ResolveBinaryEnv) (stdv : GrepCliStdViews) (iv : IoErrView)
    (self : decompress.DecompressionMatcherBuilder)
    (glob : Str) (program : P) (args : I)
    (osVal : OsStr) (pVal : Path)
    (elemsOf : I → List A) (argBytes : A → List U8)
    (h_utf8 : ValidUtf8Bytes glob.val)
    (h_as_ref : asRefP.as_ref program ⦃ (o : OsStr) => o = osVal ⦄)
    (h_path_new : Path.new osStrAsRefOsStrInst osVal ⦃ (p : Path) => p = pVal ⦄)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_std : GrepCliStdModel stdv)
    (h_resolve_env : ResolveBinaryBoundaryModel env stdv iv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_arg_as_ref : ∀ a : A, asRefA.as_ref a ⦃ (os : OsStr) => stdv.osBytes os = argBytes a ⦄)
    (h_collect : CollectOsArgsModel stdv iterInst asRefA elemsOf argBytes
      (decompress.collect_os_args iterInst asRefA))
    (h_args_cap : (elemsOf args).length ≤ Usize.max)
    (h_alloc : GrepCliAllocContract)
    (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
    associate asRefP iterInst asRefA self glob program args ⦃
      ((b', back) : decompress.DecompressionMatcherBuilder ×
        (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
      (∀ b, back b = b) ∧
      b'.defaults = self.defaults ∧
      match resolveBinaryPure env stdv pVal with
      | some bin =>
        ∃ cmd : decompress.DecompressionCommand,
          stringUtf8Bytes cmd.glob = glob.val ∧
          cmd.magic = none ∧
          cmd.bin = bin ∧
          (cmd.args.val).map stdv.osStringBytes = (elemsOf args).map argBytes ∧
          builderCmds b' = builderCmds self ++ [cmd]
      | none => b' = self ⦄

/-- **Spec theorem for `DecompressionMatcherBuilder::build`**

Covers BOTH `self.defaults = false` (empty prefix) and `self.defaults = true`
(prepends the exact 12-entry Unix built-in rule list `MatchesUnixDefaultDecompTable`
constructed directly by `default_decompression_commands` from `GrepCliStdModel`,
`GrepCliSharedAsRefContract`, and `GrepCliAllocContract`, without any opaque
default-list assumption). Clones each rule via `GrepCliCoreContract`
(`Option::clone`), `GrepCliAllocContract` (`String::clone`), and
`GrepCliStdModel` (`PathBuf::clone`, `OsString::clone`), compiles every glob in
order into `GlobSetBuilder`, and returns:
- `Ok m` with `matcherCmds m = prefixCmds ++ builderCmds self` and
  `gv.gsGlobs m.globs = (matcherCmds m).map (fun c => stringUtf8Bytes c.glob)`
  iff every glob satisfies `gv.globValid` and `gv.buildOk` holds;
- `Err { kind := .Io ioe }` (`iv.kind ioe = .other`) otherwise.
Note: `ext-grep_cli-globset` is an open unstitched cross-crate boundary.
Claim: `conditional` on `h_cap`, `h_fits`, `GrepCliCoreContract`,
`GrepCliSharedAsRefContract`, `GrepCliSharedVecIterContract`,
`GrepCliAllocContract`, `GrepCliStdModel`, `GrepCliGlobsetModel`, and
`IoErrOtherModel`. -/
recall decompress.DecompressionMatcherBuilder.build_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (self : decompress.DecompressionMatcherBuilder)
    (h_cap : (if self.defaults then unixDefaultDecompTable.length else 0) +
      (builderCmds self).length ≤ Usize.max)
    (h_fits : ∀ c ∈ builderCmds self, StringFitsUsize c.glob)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionMatcherBuilder.build self ⦃
      (res : core.result.Result decompress.DecompressionMatcher process.CommandError) =>
      ∃ prefixCmds : List decompress.DecompressionCommand,
        (if self.defaults then MatchesUnixDefaultDecompTable stdv prefixCmds
         else prefixCmds = []) ∧
        let allCmds := prefixCmds ++ builderCmds self
        let allGlobs := allCmds.map (fun c => stringUtf8Bytes c.glob)
        let allValid := allGlobs.all gv.globValid && gv.buildOk allGlobs
        match res with
        | .Ok m =>
          allValid = true ∧
          matcherCmds m = allCmds ∧
          gv.gsGlobs m.globs = allGlobs
        | .Err err =>
          allValid = false ∧
          ∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄

/-! ## `DecompressionMatcher` -/

/-- **Spec theorem for `DecompressionMatcher::new`**

Builds the default `DecompressionMatcher` from the exact 12-entry Unix built-in
table (`MatchesUnixDefaultDecompTable stdv (matcherCmds out)`) when built-in
globs compile cleanly under `gv`.
Claim: `conditional` on `h_valid`, `GrepCliCoreContract`,
`GrepCliSharedAsRefContract`, `GrepCliSharedVecIterContract`,
`GrepCliAllocContract`, `GrepCliStdModel`, `GrepCliGlobsetModel`, and
`IoErrOtherModel`. -/
recall decompress.DecompressionMatcher.new_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionMatcher.new ⦃
      (out : decompress.DecompressionMatcher) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds out) ∧
      gv.gsGlobs out.globs = unixDefaultDecompTable.map (·.globBytes) ⦄

/-- **Spec theorem for `<DecompressionMatcher as Default>::default`**

Delegates to `DecompressionMatcher::new`, producing the exact 12-entry compiled
Unix built-in decompression rules.
Claim: `conditional` on the same hypotheses as `DecompressionMatcher.new_spec`. -/
recall decompress.DecompressionMatcher.default_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompMatcherDefault ⦃
      (out : decompress.DecompressionMatcher) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds out) ∧
      gv.gsGlobs out.globs = unixDefaultDecompTable.map (·.globBytes) ⦄

/-- **Spec theorem for `DecompressionMatcher::has_command`**

`opaque-passthrough`: forwards directly to `GlobSet::is_match`
(`ext-grep_cli-globset`), returning `!(globsetMatchIndices gv self.globs pVal).isEmpty`,
matching `DecompressionMatcher.command_spec` for every generic `AsRef P Path`.
Claim: `conditional` on `h_as_ref` and `GrepCliGlobsetModel`. -/
recall decompress.DecompressionMatcher.has_command_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (self : decompress.DecompressionMatcher)
    (path : P) (pVal : Path)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_globset : GrepCliGlobsetModel gv) :
    has_command asRefInst self path ⦃ (b : Bool) =>
      b = !(globsetMatchIndices gv self.globs pVal).isEmpty ⦄

/-- **Spec theorem for `DecompressionMatcher::command`**

Looks up `idxs := globsetMatchIndices gv self.globs pVal` under the same
`GrepCliGlobsetModel` as `has_command_spec`: returns `none` iff `idxs = []`,
and on non-empty `idxs` constructs a `Command` using non-blocking
`CommandConfigModel cv chv` whose program and arguments equal the LAST matching
rule `(matcherCmds self)[lastIdx]` (establishing last-rule-wins precedence and
`has_command = true ↔ (command).isSome`).
Claim: `conditional` on `h_as_ref`, `h_aligned`, `GrepCliGlobsetModel`, and
`CommandConfigModel`. -/
recall decompress.DecompressionMatcher.command_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionMatcher) (path : P) (pVal : Path)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_aligned : (gv.gsGlobs self.globs).length = (matcherCmds self).length)
    (h_globset : GrepCliGlobsetModel gv)
    (h_cfg : CommandConfigModel cv chv) :
    command asRefInst self path ⦃ (res : Option Command) =>
      let idxs := globsetMatchIndices gv self.globs pVal
      match idxs.getLast?, res with
      | none, none => True
      | some lastIdx, some cmd =>
        ∃ rule : decompress.DecompressionCommand,
          (matcherCmds self)[lastIdx]? = some rule ∧
          cv.prog cmd = rule.bin ∧
          cv.args cmd = rule.args.val ∧
          cv.stdoutPiped cmd = false ∧
          cv.stderrPiped cmd = false
      | _, _ => False ⦄

/-! ## `DecompressionReaderBuilder` -/

/-- **Spec theorem for `DecompressionReaderBuilder::matcher`**

Replaces the builder's `matcher` while preserving `command_builder`, with
identity write-back.
Claim: `exact`. -/
recall decompress.DecompressionReaderBuilder.matcher_spec
    (self : decompress.DecompressionReaderBuilder)
    (m : decompress.DecompressionMatcher) :
    impl.matcher self m ⦃
      ((b', back) : decompress.DecompressionReaderBuilder ×
        (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
      b' = { self with matcher := m } ∧ ∀ b, back b = b ⦄

/-- **Spec theorem for `DecompressionReaderBuilder::get_matcher`**

Returns the builder's current `DecompressionMatcher`.
Claim: `exact`. -/
recall decompress.DecompressionReaderBuilder.get_matcher_spec
    (self : decompress.DecompressionReaderBuilder) :
    get_matcher self ⦃ (m : decompress.DecompressionMatcher) => m = self.matcher ⦄

/-- **Spec theorem for `DecompressionReaderBuilder::async_stderr`**

Updates `self.command_builder.async_stderr` to `yes`, preserving `self.matcher`,
with identity write-back.
Claim: `exact`. -/
recall decompress.DecompressionReaderBuilder.async_stderr_spec
    (self : decompress.DecompressionReaderBuilder) (yes : Bool) :
    decompress.DecompressionReaderBuilder.async_stderr self yes ⦃
      ((b', back) : decompress.DecompressionReaderBuilder ×
        (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
      b' = { self with command_builder := { async_stderr := yes } } ∧
      ∀ b, back b = b ⦄

/-- **Spec theorem for `<DecompressionReaderBuilder as Default>::default`**

Constructs a default reader builder with the exact 12-entry compiled Unix
built-in matcher (`MatchesUnixDefaultDecompTable`) and
`command_builder.async_stderr = false`.
Claim: `conditional` on the default matcher compilation hypotheses. -/
recall decompress.DecompressionReaderBuilder.default_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompReaderBuilderDefault ⦃
      (b : decompress.DecompressionReaderBuilder) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds b.matcher) ∧
      gv.gsGlobs b.matcher.globs = unixDefaultDecompTable.map (·.globBytes) ∧
      b.command_builder.async_stderr = false ⦄

/-- **Spec theorem for `DecompressionReaderBuilder::new`**

Delegates to `DecompressionReaderBuilder::default` (`async_stderr = false`).
Claim: `conditional` on the same hypotheses as `DecompressionReaderBuilder.default_spec`. -/
recall decompress.DecompressionReaderBuilder.new_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionReaderBuilder.new ⦃
      (b : decompress.DecompressionReaderBuilder) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds b.matcher) ∧
      gv.gsGlobs b.matcher.globs = unixDefaultDecompTable.map (·.globBytes) ∧
      b.command_builder.async_stderr = false ⦄

/-- **Spec theorem for `DecompressionReaderBuilder::build`**

Supplies BOTH the outer `asRefInst` conversion AND the shared `Path`-to-`Path`
conversion (`GrepCliSharedAsRefContract` + `h_path_as_ref`) required by
`matcher.command` / `GlobSet::matches`, using only non-blocking
`CommandConfigModel cv chv`. Exposes the exact selected last-matching rule,
configured command (`prog = rule.bin`, `args = rule.args ++ [pathToOsArg pVal]`,
piped stdout/stderr), and exact `cv.spawnRes cmd` branch:
- when a rule matches AND `cv.spawnRes cmd = .Ok child`, returns
  `.Ok { rdr := .Ok cr }` carrying `child`'s stdout/stderr/wait state;
- when no rule matches OR `cv.spawnRes cmd = .Err _` (logged via
  `log_spawn_err`), opens `pVal` directly and returns either
  `.Ok { rdr := .Err pr }` (`openRes = .Ok pr.file`, `header_len = 0`,
  `header_pos = 0`) or `.Err { kind := .Io ioe }` (`openRes = .Err ioe`).
Claim: `conditional` on `h_as_ref`, `h_shared_as_ref`, `h_path_as_ref`,
`h_aligned`, `GrepCliGlobsetModel`, `CommandConfigModel`, `h_thread` (async
only), `h_open`, and `DecompressLogSpawnErrContract`. -/
recall decompress.DecompressionReaderBuilder.build_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionReaderBuilder) (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_path_as_ref : ∀ p : Path, pathAsRefPathInst.as_ref p ⦃ (r : Path) => r = p ⦄)
    (h_aligned : (gv.gsGlobs self.matcher.globs).length = (matcherCmds self.matcher).length)
    (h_globset : GrepCliGlobsetModel gv)
    (h_cfg : CommandConfigModel cv chv)
    (h_thread : self.command_builder.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
          chv.asyncStderr h = chv.syncStderr se ∧
          (chv.stderrTerminates se → chv.joinTerminates h) ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    decompress.DecompressionReaderBuilder.build asRefInst self path ⦃
      (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
      let fallbackPost : Prop :=
        match openRes, res with
        | .Ok f, .Ok dr =>
          match dr.rdr with
          | .Err pr => pr.file = f ∧ pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
          | .Ok _ => False
        | .Err ioe, .Err err => err = { kind := .Io ioe }
        | _, _ => False
      match (globsetMatchIndices gv self.matcher.globs pVal).getLast? with
      | none => fallbackPost
      | some lastIdx =>
        ∃ (rule : decompress.DecompressionCommand) (cmd : Command),
          (matcherCmds self.matcher)[lastIdx]? = some rule ∧
          cv.prog cmd = rule.bin ∧
          cv.args cmd = rule.args.val ++ [cv.pathToOsArg pVal] ∧
          cv.stdoutPiped cmd = true ∧
          cv.stderrPiped cmd = true ∧
          match cv.spawnRes cmd with
          | .Ok child =>
            match res with
            | .Ok dr =>
              match dr.rdr with
              | .Ok cr =>
                cr.eof = false ∧
                chv.hasStdout cr.child = true ∧
                chv.stderrHandle cr.child = none ∧
                chv.stdoutBytes cr.child = chv.stdoutBytes child ∧
                chv.waitRes cr.child = chv.waitRes child ∧
                CommandReaderValid chv cr
              | .Err _ => False
            | .Err _ => False
          | .Err _ => fallbackPost ⦄

/-- **Spec theorem for `DecompressionReaderBuilder::build_by_magic` (no magic rules)**

When no rule in `self.matcher.commands` carries a magic header, `has_magic_rules`
iterates `self.matcher.commands` via `SharedAVec.into_iter` and returns `false`,
so `build_by_magic` returns `Ok none` without opening any file.
Claim: `conditional` on `h_no_magic` and `GrepCliSharedVecIterContract`. -/
recall decompress.DecompressionReaderBuilder.build_by_magic_none_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (self : decompress.DecompressionReaderBuilder) (path : P)
    (h_no_magic :
      hasAnyMagicRule (fun c => c.magic.map (·.val)) (matcherCmds self.matcher) = false)
    (h_iter : GrepCliSharedVecIterContract) :
    build_by_magic asRefInst self path ⦃
      (res : core.result.Result (Option decompress.DecompressionReader) process.CommandError) =>
      match res with
      | .Ok none => True
      | .Ok (some _) => False
      | .Err _ => False ⦄

/-- **Spec theorem for `DecompressionReaderBuilder::build_by_magic` (magic rules present)**

When at least one rule carries a magic header (`hasAnyMagicRule = true`):
- opens `pVal` (propagating exact `openRes` error as `CommandErrorKind.Io`);
- performs a single bounded short read (`FileReadModel svFile`) into `[0u8; 8]`,
  propagating any read error and obtaining exact read count `n ≤ min |rem| 8`
  (with `1 ≤ n` when `rem ≠ []`) and post-sniff file handle `f'`;
- matches magic rules using **exactly** the `n` bytes `hdrPrefix := rem.take n`
  returned by that first read (`findMagicMatch`);
- when a rule matches AND its configured command (`prog = rule.bin`,
  `args = rule.args ++ [pathToOsArg pVal]`, piped stdout/stderr) spawns
  `Ok child`, returns `Ok (some { rdr := .Ok cr })` transporting `child`;
- otherwise (no magic match on `hdrPrefix` or spawn failure logged via
  `log_spawn_err`), returns `Ok (some { rdr := .Err pr })` carrying the exact
  post-sniff file `pr.file = f'` (retaining unread suffix `rem.drop n` and any
  later file error), `pr.header_pos = 0`, `pr.header_len.val = n`, and
  `(passthruHdrBytes pr).take n = hdrPrefix`.
Claim: `conditional` on `h_has_magic`, `h_as_ref`, `h_open`, `FileReadModel`,
`GrepCliSharedVecIterContract`, `GrepCliAllocContract`, `SliceStartsWithU8Model`,
`CommandConfigModel`, `h_thread` (async only), and `DecompressLogSpawnErrContract`. -/
recall decompress.DecompressionReaderBuilder.build_by_magic_enabled_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionReaderBuilder) (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (svFile : ByteStreamView File)
    (h_has_magic :
      hasAnyMagicRule (fun c => c.magic.map (·.val)) (matcherCmds self.matcher) = true)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_file_read : FileReadModel svFile)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_starts : SliceStartsWithU8Model (Slice.starts_with core.cmp.PartialEqU8))
    (h_cfg : CommandConfigModel cv chv)
    (h_thread : self.command_builder.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
          chv.asyncStderr h = chv.syncStderr se ∧
          (chv.stderrTerminates se → chv.joinTerminates h) ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    build_by_magic asRefInst self path ⦃
      (res : core.result.Result (Option decompress.DecompressionReader) process.CommandError) =>
      match openRes with
      | .Err ioe => res = .Err { kind := .Io ioe }
      | .Ok f =>
        match svFile.pendingErr f with
        | some ioe => res = .Err { kind := .Io ioe }
        | none =>
          ∃ (n : Nat) (f' : File),
            n ≤ Nat.min (svFile.remaining f).length 8 ∧
            (svFile.remaining f ≠ [] → 1 ≤ n) ∧
            svFile.remaining f' = (svFile.remaining f).drop n ∧
            let hdrPrefix := (svFile.remaining f).take n
            let passthruPost : Prop :=
              match res with
              | .Ok (some dr) =>
                match dr.rdr with
                | .Err pr =>
                  pr.file = f' ∧
                  pr.header_pos = 0#usize ∧
                  pr.header_len.val = n ∧
                  (passthruHdrBytes pr).take n = hdrPrefix
                | .Ok _ => False
              | _ => False
            match findMagicMatch (fun c => c.magic.map (·.val)) hdrPrefix
                (matcherCmds self.matcher) with
            | none => passthruPost
            | some rule =>
              ∃ cmd : Command,
                cv.prog cmd = rule.bin ∧
                cv.args cmd = rule.args.val ++ [cv.pathToOsArg pVal] ∧
                cv.stdoutPiped cmd = true ∧
                cv.stderrPiped cmd = true ∧
                match cv.spawnRes cmd with
                | .Ok child =>
                  match res with
                  | .Ok (some dr) =>
                    match dr.rdr with
                    | .Ok cr =>
                      cr.eof = false ∧
                      chv.hasStdout cr.child = true ∧
                      chv.stderrHandle cr.child = none ∧
                      chv.stdoutBytes cr.child = chv.stdoutBytes child ∧
                      chv.waitRes cr.child = chv.waitRes child ∧
                      CommandReaderValid chv cr
                    | .Err _ => False
                  | _ => False
                | .Err _ => passthruPost ⦄

/-! ## `DecompressionReader` -/

/-- **Spec theorem for `DecompressionReader::new`**

Constructs a `DecompressionReader` using the exact 12-entry Unix built-in
decompression matcher (`async_stderr = false`) and `build` (supplying
`GrepCliSharedAsRefContract` and `GrepCliStdModel`, which provides
`pathAsRefPathInst`): selects the last-matching built-in rule for `pVal`,
configures `prog` + `args ++ [pathToOsArg pVal]` with piped stdout/stderr,
spawns it via `CommandConfigModel`, or falls back to opening `pVal` directly.
Claim: `conditional` on `h_as_ref`, `h_valid`, `GrepCliCoreContract`,
`GrepCliSharedAsRefContract`, `GrepCliSharedVecIterContract`,
`GrepCliAllocContract`, `GrepCliStdModel`, `GrepCliGlobsetModel`,
`IoErrOtherModel`, `CommandConfigModel`, `h_open`, and
`DecompressLogSpawnErrContract`. -/
recall decompress.DecompressionReader.new_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (cv : CommandView) (chv : ChildView)
    (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_cfg : CommandConfigModel cv chv)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    decompress.DecompressionReader.new asRefInst path ⦃
      (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
      let defaultGlobs := unixDefaultDecompTable.map (·.globBytes)
      let idxs := (List.range defaultGlobs.length).filter fun i =>
        match defaultGlobs[i]? with
        | some g => gv.globMatches g (gv.pathBytes pVal)
        | none => false
      let fallbackPost : Prop :=
        match openRes, res with
        | .Ok f, .Ok dr =>
          match dr.rdr with
          | .Err pr => pr.file = f ∧ pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
          | .Ok _ => False
        | .Err ioe, .Err err => err = { kind := .Io ioe }
        | _, _ => False
      match idxs.getLast? with
      | none => fallbackPost
      | some lastIdx =>
        ∃ (entry : DefaultDecompEntry) (cmd : Command),
          unixDefaultDecompTable[lastIdx]? = some entry ∧
          stdv.pathBufBytes (cv.prog cmd) = entry.progBytes ∧
          (cv.args cmd).map stdv.osStringBytes =
            entry.argBytes ++ [stdv.osStringBytes (cv.pathToOsArg pVal)] ∧
          cv.stdoutPiped cmd = true ∧
          cv.stderrPiped cmd = true ∧
          match cv.spawnRes cmd with
          | .Ok child =>
            match res with
            | .Ok dr =>
              match dr.rdr with
              | .Ok cr =>
                cr.eof = false ∧
                chv.hasStdout cr.child = true ∧
                chv.stderrHandle cr.child = none ∧
                chv.stdoutBytes cr.child = chv.stdoutBytes child ∧
                chv.waitRes cr.child = chv.waitRes child ∧
                CommandReaderValid chv cr
              | .Err _ => False
            | .Err _ => False
          | .Err _ => fallbackPost ⦄

/-- **Spec theorem for `DecompressionReader::close` (passthru case)**

For a passthru reader (`self.rdr = .Err pr`), `close` is a pure no-op returning
`Ok ()` without changing `self`.
Claim: `conditional` on `h_passthru`. -/
recall decompress.DecompressionReader.close_passthru_spec
    (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
    (h_passthru : self.rdr = .Err pr) :
    decompress.DecompressionReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
      match res with
      | .Ok () => self' = self
      | .Err _ => False ⦄

/-- **Spec theorem for `DecompressionReader::close` (command-backed case)**

For a valid, close-admissible command-backed reader (`self.rdr = .Ok cr`,
`CommandReaderValid chv cr`, `CommandCloseAdmissible chv cr`), delegates to
`CommandReader::close` using only `ChildCloseModel chv`, preserving the `.Ok`
variant and satisfying the exact shared `CommandClosePost chv iv cr res cr'`.
Claim: `conditional` on `h_cmd`, `h_valid`, `h_adm`, `ChildCloseModel`,
`HintDropCoreModel`, and `IoErrOtherModel`. -/
recall decompress.DecompressionReader.close_command_spec
    (chv : ChildView) (iv : IoErrView)
    (self : decompress.DecompressionReader) (cr : process.CommandReader)
    (h_cmd : self.rdr = .Ok cr)
    (h_valid : CommandReaderValid chv cr)
    (h_adm : CommandCloseAdmissible chv cr)
    (h_close : ChildCloseModel chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
      match self'.rdr with
      | .Err _ => False
      | .Ok cr' => CommandClosePost chv iv cr res cr' ⦄

/-- **Spec theorem for `<DecompressionReader as io::Read>::read` (buffered header drain)**

For a passthru reader with unconsumed header bytes (`pr.header_pos < pr.header_len ≤ 8`),
copies `n = min (header_len - header_pos) buf.length` bytes from `pr.header`
into `buf[0..n]`, preserves untouched buffer tail `buf'.val.drop n = buf.val.drop n`,
preserves exact underlying file identity `pr'.file = pr.file`, header bytes
`pr'.header = pr.header`, and `pr'.header_len = pr.header_len`, and advances
`pr.header_pos` by `n` without touching `pr.file`.
Claim: `conditional` on `h_passthru`, `h_pos_lt`, and `h_len_le`. -/
recall decompress.DecompressionReader.read_passthru_header_spec
    (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
    (buf : Slice U8)
    (h_passthru : self.rdr = .Err pr)
    (h_pos_lt : pr.header_pos.val < pr.header_len.val)
    (h_len_le : pr.header_len.val ≤ 8) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × decompress.DecompressionReader × Slice U8) =>
      let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
      buf'.val.length = buf.val.length ∧
      match res, self'.rdr with
      | .Ok k, .Err pr' =>
        k.val = n ∧
        n ≤ buf.val.length ∧
        pr'.file = pr.file ∧
        pr'.header_pos.val = pr.header_pos.val + n ∧
        pr'.header_len = pr.header_len ∧
        pr'.header = pr.header ∧
        buf'.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n ∧
        buf'.val.drop n = buf.val.drop n
      | _, _ => False ⦄

/-- **Spec theorem for `<DecompressionReader as io::Read>::read` (general stream dispatch)**

Dispatches to `CommandReader::read` on `.Ok cr` (scoped to `ChildReadModel chv`
and `ChildCloseModel chv`, preserving full stream/wait/stderr/active/EOF frame
and delegating zero-byte reads to exact `CommandClosePost`) or
`PassthruReader::read` on `.Err pr` (draining any remaining sniffed header
preserving `pr.header`/`pr.header_len`/`pr.file`, and once drained performing a
bounded short read via `FileReadModel svFile` preserving complete header bounds
and post-read file state including later file-error observations).
Claim: `conditional` on `h_hdr`, `h_valid`, `h_read_adm`, `h_close_adm`,
`FileReadModel`, `ChildReadModel`, `ChildCloseModel`, `HintDropCoreModel`, and
`IoErrOtherModel`. -/
recall decompress.DecompressionReader.read_spec
    (chv : ChildView) (iv : IoErrView)
    (svFile : ByteStreamView File)
    (self : decompress.DecompressionReader) (buf : Slice U8)
    (h_hdr : match self.rdr with
      | .Ok _ => True
      | .Err pr => pr.header_pos.val ≤ pr.header_len.val ∧ pr.header_len.val ≤ 8)
    (h_valid : match self.rdr with
      | .Ok cr => CommandReaderValid chv cr
      | .Err _ => True)
    (h_read_adm : match self.rdr with
      | .Ok cr => chv.hasStdout cr.child = true → chv.canReadStdout cr.child
      | .Err _ => True)
    (h_close_adm : match self.rdr with
      | .Ok cr => ∀ c, chv.hasStdout c = true →
          chv.waitRes c = chv.waitRes cr.child →
          chv.waitTerminates c = chv.waitTerminates cr.child →
          CommandCloseAdmissible chv { cr with child := c, eof := true }
      | .Err _ => True)
    (h_file_read : FileReadModel svFile)
    (h_read : ChildReadModel chv)
    (h_close : ChildCloseModel chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × decompress.DecompressionReader × Slice U8) =>
      buf'.val.length = buf.val.length ∧
      match self.rdr, self'.rdr with
      | .Ok cr, .Ok cr' =>
        CommandReaderValid chv cr' ∧
        if chv.hasStdout cr.child = false then
          res = .Ok 0#usize ∧ cr' = cr ∧ buf' = buf
        else
          match chv.stdoutErr cr.child with
          | some ioe => res = .Err ioe ∧ cr'.eof = cr.eof ∧ buf' = buf
          | none =>
            ∃ (rRaw : core.result.Result Usize IoErr) (cMid : Child),
              ShortReadStep (chv.stdoutBytes cr.child) none buf rRaw
                (chv.stdoutBytes cMid) buf' ∧
              chv.hasStdout cMid = true ∧
              chv.stderrHandle cMid = chv.stderrHandle cr.child ∧
              chv.waitTerminates cMid = chv.waitTerminates cr.child ∧
              chv.waitRes cMid = chv.waitRes cr.child ∧
              match rRaw with
              | .Err _ => False
              | .Ok n =>
                if n.val = 0 then
                  ∃ resClose : core.result.Result Unit IoErr,
                    CommandClosePost chv iv { cr with child := cMid, eof := true }
                      resClose cr' ∧
                    match resClose with
                    | .Ok () => res = .Ok 0#usize
                    | .Err e => res = .Err e
                else
                  res = .Ok n ∧ cr' = { cr with child := cMid }
      | .Err pr, .Err pr' =>
        pr'.header = pr.header ∧ pr'.header_len = pr.header_len ∧
        if pr.header_pos.val < pr.header_len.val then
          let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
          pr'.file = pr.file ∧
          pr'.header_pos.val = pr.header_pos.val + n ∧
          buf'.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n ∧
          buf'.val.drop n = buf.val.drop n ∧
          match res with | .Ok k => k.val = n | .Err _ => False
        else
          pr'.header_pos = pr.header_pos ∧
          ShortReadStep (svFile.remaining pr.file) (svFile.pendingErr pr.file) buf res
            (svFile.remaining pr'.file) buf' ∧
          (svFile.pendingErr pr.file ≠ none → pr'.file = pr.file)
      | _, _ => False ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_cli.decompress.resolve_binary_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Path,
 PathBuf,
 core.io.error.Error,
 Path.to_path_buf]
-/
#guard_msgs in
#print axioms decompress.resolve_binary_spec

/--
info: 'grep_cli.decompress.DecompressionMatcherBuilder.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PathBuf,
 OsString]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcherBuilder.new_spec

/--
info: 'grep_cli.decompress.DecompressionMatcherBuilder.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PathBuf,
 OsString]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcherBuilder.default_spec

/--
info: 'grep_cli.decompress.DecompressionMatcherBuilder.defaults_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PathBuf,
 OsString]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcherBuilder.defaults_spec

/--
info: 'grep_cli.decompress.DecompressionMatcherBuilder.try_associate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_msg,
 io_err_str,
 decompress.collect_os_args,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 std.env.SplitPaths,
 std.env.split_paths,
 std.env.var_os,
 Metadata,
 Display,
 Path,
 PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.error.ParseIntError,
 OsStr,
 OsString,
 Metadata.is_dir,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.as_os_str,
 Path.display,
 Path.extension,
 Path.is_absolute,
 Path.join,
 Path.metadata,
 Path.new,
 Path.to_path_buf,
 Path.with_extension,
 alloc.string.ToString.Blanket.to_string,
 OsStr.is_empty,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 std.env.SplitPaths.Insts.CoreIterTraitsIteratorIteratorPathBuf.next,
 Display.Insts.CoreFmtDisplay.fmt,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 OsString.Insts.CoreConvertAsRefOsStr.as_ref,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcherBuilder.try_associate_spec

/--
info: 'grep_cli.decompress.DecompressionMatcherBuilder.associate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_msg,
 io_err_str,
 decompress.collect_os_args,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 std.env.SplitPaths,
 std.env.split_paths,
 std.env.var_os,
 Metadata,
 Display,
 Path,
 PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.error.ParseIntError,
 OsStr,
 OsString,
 Metadata.is_dir,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.as_os_str,
 Path.display,
 Path.extension,
 Path.is_absolute,
 Path.join,
 Path.metadata,
 Path.new,
 Path.to_path_buf,
 Path.with_extension,
 alloc.string.ToString.Blanket.to_string,
 OsStr.is_empty,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 std.env.SplitPaths.Insts.CoreIterTraitsIteratorIteratorPathBuf.next,
 Display.Insts.CoreFmtDisplay.fmt,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 OsString.Insts.CoreConvertAsRefOsStr.as_ref,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcherBuilder.associate_spec

/--
info: 'grep_cli.decompress.DecompressionMatcherBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 decompress.log_resolve_err,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 Path,
 PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.U8.is_ascii_digit,
 core.num.error.ParseIntError,
 core.option.Option.ok_or_else,
 Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.is_empty,
 core.str.Str.parse,
 core.str.Str.split_at,
 core.str.Str.trim,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 glob.Glob.new,
 OsStr,
 OsString,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.new,
 Path.to_path_buf,
 alloc.string.ToString.Blanket.to_string,
 core.str.error.Utf8Error.valid_up_to,
 Error.Insts.CoreFmtDebug.fmt,
 Error.Insts.CoreFmtDisplay.fmt,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreCloneClone.clone,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcherBuilder.build_spec

/--
info: 'grep_cli.decompress.DecompressionMatcher.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 decompress.log_resolve_err,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 Path,
 PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.U8.is_ascii_digit,
 core.num.error.ParseIntError,
 core.option.Option.ok_or_else,
 Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.is_empty,
 core.str.Str.parse,
 core.str.Str.split_at,
 core.str.Str.trim,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 glob.Glob.new,
 OsStr,
 OsString,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.new,
 Path.to_path_buf,
 alloc.string.ToString.Blanket.to_string,
 core.str.error.Utf8Error.valid_up_to,
 Error.Insts.CoreFmtDebug.fmt,
 Error.Insts.CoreFmtDisplay.fmt,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreCloneClone.clone,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcher.new_spec

/--
info: 'grep_cli.decompress.DecompressionMatcher.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 decompress.log_resolve_err,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 Path,
 PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.U8.is_ascii_digit,
 core.num.error.ParseIntError,
 core.option.Option.ok_or_else,
 Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.is_empty,
 core.str.Str.parse,
 core.str.Str.split_at,
 core.str.Str.trim,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 glob.Glob.new,
 OsStr,
 OsString,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.new,
 Path.to_path_buf,
 alloc.string.ToString.Blanket.to_string,
 core.str.error.Utf8Error.valid_up_to,
 Error.Insts.CoreFmtDebug.fmt,
 Error.Insts.CoreFmtDisplay.fmt,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreCloneClone.clone,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcher.default_spec

/--
info: 'grep_cli.decompress.DecompressionMatcher.has_command_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 Path,
 PathBuf,
 glob.Glob.new,
 OsString]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcher.has_command_spec

/--
info: 'grep_cli.decompress.DecompressionMatcher.command_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 process.child_take_stderr,
 process.child_take_stdout,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 Path,
 PathBuf,
 Child,
 ChildStderr,
 ChildStdout,
 Command,
 Stdio,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 core.io.error.Error,
 glob.Glob.new,
 OsStr,
 OsString,
 Command.arg,
 Command.args,
 Command.new,
 Command.spawn,
 Command.stderr,
 Command.stdout,
 Stdio.piped,
 std.thread.join_handle.JoinHandle,
 Path.Insts.CoreConvertAsRefOsStr.as_ref,
 PathBuf.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreConvertAsRefOsStr.as_ref]
-/
#guard_msgs in
#print axioms decompress.DecompressionMatcher.command_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.matcher_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 GlobSet,
 PathBuf,
 OsString]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.matcher_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.get_matcher_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 GlobSet,
 PathBuf,
 OsString]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.get_matcher_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.async_stderr_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 GlobSet,
 PathBuf,
 OsString]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.async_stderr_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 decompress.log_resolve_err,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 Path,
 PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.U8.is_ascii_digit,
 core.num.error.ParseIntError,
 core.option.Option.ok_or_else,
 Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.is_empty,
 core.str.Str.parse,
 core.str.Str.split_at,
 core.str.Str.trim,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 glob.Glob.new,
 OsStr,
 OsString,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.new,
 Path.to_path_buf,
 alloc.string.ToString.Blanket.to_string,
 core.str.error.Utf8Error.valid_up_to,
 Error.Insts.CoreFmtDebug.fmt,
 Error.Insts.CoreFmtDisplay.fmt,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreCloneClone.clone,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.default_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 decompress.log_resolve_err,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 Path,
 PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.U8.is_ascii_digit,
 core.num.error.ParseIntError,
 core.option.Option.ok_or_else,
 Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.is_empty,
 core.str.Str.parse,
 core.str.Str.split_at,
 core.str.Str.trim,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 glob.Glob.new,
 OsStr,
 OsString,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.new,
 Path.to_path_buf,
 alloc.string.ToString.Blanket.to_string,
 core.str.error.Utf8Error.valid_up_to,
 Error.Insts.CoreFmtDebug.fmt,
 Error.Insts.CoreFmtDisplay.fmt,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreCloneClone.clone,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.new_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 decompress.log_spawn_err,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 process.child_take_stderr,
 process.child_take_stdout,
 process.stderr_to_command_error,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 File,
 Path,
 PathBuf,
 Child,
 ChildStderr,
 ChildStdout,
 Command,
 Stdio,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 core.io.error.Error,
 glob.Glob.new,
 OsStr,
 OsString,
 File.open,
 Command.arg,
 Command.args,
 Command.new,
 Command.spawn,
 Command.stderr,
 Command.stdout,
 Stdio.piped,
 std.thread.functions.spawn,
 std.thread.join_handle.JoinHandle,
 Path.Insts.CoreConvertAsRefOsStr.as_ref,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreConvertAsRefOsStr.as_ref]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.build_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.build_by_magic_none_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 decompress.log_spawn_err,
 GlobSet,
 process.child_take_stderr,
 process.stderr_to_command_error,
 File,
 Path,
 PathBuf,
 Child,
 ChildStderr,
 Command,
 Stdio,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 Slice.starts_with,
 OsStr,
 OsString,
 File.open,
 Command.arg,
 Command.args,
 Command.new,
 Command.spawn,
 Command.stderr,
 Command.stdout,
 Stdio.piped,
 std.thread.functions.spawn,
 std.thread.join_handle.JoinHandle,
 File.Insts.AllocIoReadRead.read,
 Path.Insts.CoreConvertAsRefOsStr.as_ref,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreConvertAsRefOsStr.as_ref]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.build_by_magic_none_spec

/--
info: 'grep_cli.decompress.DecompressionReaderBuilder.build_by_magic_enabled_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 decompress.log_spawn_err,
 GlobSet,
 process.child_take_stderr,
 process.child_take_stdout,
 process.stderr_to_command_error,
 alloc.fmt.format,
 File,
 Path,
 PathBuf,
 Child,
 ChildStderr,
 ChildStdout,
 Command,
 Stdio,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 Slice.starts_with,
 OsStr,
 OsString,
 File.open,
 Command.arg,
 Command.args,
 Command.new,
 Command.spawn,
 Command.stderr,
 Command.stdout,
 Stdio.piped,
 std.thread.functions.spawn,
 std.thread.join_handle.JoinHandle,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 File.Insts.AllocIoReadRead.read,
 Path.Insts.CoreConvertAsRefOsStr.as_ref,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreConvertAsRefOsStr.as_ref]
-/
#guard_msgs in
#print axioms decompress.DecompressionReaderBuilder.build_by_magic_enabled_spec

/--
info: 'grep_cli.decompress.DecompressionReader.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 decompress.log_resolve_err,
 decompress.log_spawn_err,
 globset.Error,
 GlobSet,
 GlobSetBuilder,
 process.child_take_stderr,
 process.child_take_stdout,
 process.stderr_to_command_error,
 alloc.fmt.format,
 core.hint.must_use,
 core.mem.drop,
 GlobSet.is_match,
 GlobSet.matches,
 GlobSetBuilder.add,
 GlobSetBuilder.build,
 GlobSetBuilder.new,
 glob.Glob,
 File,
 Path,
 PathBuf,
 Child,
 ChildStderr,
 ChildStdout,
 Command,
 Stdio,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefOsStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 alloc.vec.Vec.as_slice,
 core.io.error.Error,
 core.num.U8.is_ascii_digit,
 core.num.error.ParseIntError,
 core.option.Option.ok_or_else,
 Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.is_empty,
 core.str.Str.parse,
 core.str.Str.split_at,
 core.str.Str.trim,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 glob.Glob.new,
 OsStr,
 OsString,
 File.open,
 std.io.stdio.Stderr,
 std.io.stdio.Stdin,
 std.io.stdio.Stdout,
 std.io.stdio.stderr,
 std.io.stdio.stdin,
 std.io.stdio.stdout,
 Path.new,
 Path.to_path_buf,
 Command.arg,
 Command.args,
 Command.new,
 Command.spawn,
 Command.stderr,
 Command.stdout,
 Stdio.piped,
 std.thread.functions.spawn,
 std.thread.join_handle.JoinHandle,
 alloc.string.ToString.Blanket.to_string,
 core.str.error.Utf8Error.valid_up_to,
 Error.Insts.CoreFmtDebug.fmt,
 Error.Insts.CoreFmtDisplay.fmt,
 OsStr.new,
 OsStr.to_os_string,
 OsStr.to_str,
 OsStr.to_string_lossy,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreCloneClone.clone,
 Path.Insts.CoreConvertAsRefOsStr.as_ref,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 PathBuf.Insts.CoreCloneClone.clone,
 PathBuf.Insts.CoreConvertAsRefOsStr.as_ref,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt,
 OsStr.Insts.CoreConvertAsRefOsStr.as_ref,
 OsString.Insts.CoreCloneClone.clone,
 OsString.Insts.CoreConvertAsRefOsStr.as_ref,
 std.io.stdio.Stderr.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 std.io.stdio.Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms decompress.DecompressionReader.new_spec

/--
info: 'grep_cli.decompress.DecompressionReader.close_passthru_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.stderr_to_command_error,
 core.mem.drop,
 File,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms decompress.DecompressionReader.close_passthru_spec

/--
info: 'grep_cli.decompress.DecompressionReader.close_command_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.stderr_to_command_error,
 core.hint.must_use,
 core.mem.drop,
 File,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms decompress.DecompressionReader.close_command_spec

/--
info: 'grep_cli.decompress.DecompressionReader.read_passthru_header_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_read_stdout,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.stderr_to_command_error,
 core.mem.drop,
 File,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 File.Insts.AllocIoReadRead.read,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms decompress.DecompressionReader.read_passthru_header_spec

/--
info: 'grep_cli.decompress.DecompressionReader.read_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 io_err_other,
 process.child_read_stdout,
 process.child_take_stdout,
 process.join_stderr_handle,
 process.stderr_to_command_error,
 core.hint.must_use,
 core.mem.drop,
 File,
 Child,
 ChildStderr,
 ChildStdout,
 ExitStatus,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.repeat,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.num.error.ParseIntError,
 core.str.Str.is_empty,
 core.str.Str.trim,
 Child.wait,
 ExitStatus.success,
 std.thread.join_handle.JoinHandle,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 File.Insts.AllocIoReadRead.read,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.ParseIntError.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms decompress.DecompressionReader.read_spec

-- === End axiom guards ===

end grep_cli
