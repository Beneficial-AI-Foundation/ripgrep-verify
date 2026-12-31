import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Process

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
open Specs.GrepCli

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
@[step]
theorem decompress.resolve_binary_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path) (prog : P) (p : Path) (pb : PathBuf)
    (h_as_ref : asRefInst.as_ref prog ⦃ (r : Path) => r = p ⦄)
    (h_to_buf : Path.to_path_buf p ⦃ (r : PathBuf) => r = pb ⦄) :
    decompress.resolve_binary asRefInst prog ⦃
      (res : core.result.Result PathBuf process.CommandError) =>
      match res with
      | .Ok out => out = pb
      | .Err _ => False ⦄ := by
  sorry

/-! ## `DecompressionMatcherBuilder` -/

/-- **Spec theorem for `DecompressionMatcherBuilder::new`**

Constructs an empty builder with `defaults = true`.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.new_spec :
    decompress.DecompressionMatcherBuilder.new ⦃
      (b : decompress.DecompressionMatcherBuilder) =>
      b.commands.val = [] ∧ b.defaults = true ⦄ := by
  sorry

/-- **Spec theorem for `<DecompressionMatcherBuilder as Default>::default`**

Defaults to `DecompressionMatcherBuilder::new` (`commands = []`, `defaults = true`).
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.default_spec :
    decompMatcherBuilderDefault ⦃
      (b : decompress.DecompressionMatcherBuilder) =>
      b.commands.val = [] ∧ b.defaults = true ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionMatcherBuilder::defaults`**

Updates only `defaults` to `yes`, preserving `commands`, with identity
write-back.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.defaults_spec
    (self : decompress.DecompressionMatcherBuilder) (yes : Bool) :
    impl.defaults self yes ⦃
      ((b', back) : decompress.DecompressionMatcherBuilder ×
        (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
      b' = { self with defaults := yes } ∧ ∀ b, back b = b ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionMatcherBuilder::try_associate`**

Resolves the actual `program` path via a per-path resolver `resolvePath`
(allowing absolute-path successes and missing-relative failures to coexist in
one environment). On `Ok resolvedBin`, collects the supplied finite `args`
iterator and appends the exact rule `{ glob := globStr, magic := none,
bin := resolvedBin, args := collectedArgs }` to `self.commands` (with identity
write-back on `Ok`); on `Err e`, returns `Err e` without invoking `args`
collection and leaves `self` completely unchanged.
Claim: `conditional` on `h_utf8`, `h_as_ref`, `h_path_new`, `h_resolve`,
`h_collect` (success branch only), `GrepCliAllocContract`, and `h_cap`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.try_associate_spec
    {P I A It : Type}
    (asRefP : core.convert.AsRef P OsStr)
    (iterInst : IntoIterT I A It)
    (asRefA : core.convert.AsRef A OsStr)
    (self : decompress.DecompressionMatcherBuilder)
    (glob : Str) (program : P) (args : I)
    (osVal : OsStr) (pVal : Path)
    (resolvePath : Path → core.result.Result PathBuf process.CommandError)
    (collectedArgs : List OsString)
    (h_utf8 : ValidUtf8Bytes glob.val)
    (h_as_ref : asRefP.as_ref program ⦃ (o : OsStr) => o = osVal ⦄)
    (h_path_new : Path.new osStrAsRefOsStrInst osVal ⦃ (p : Path) => p = pVal ⦄)
    (h_resolve : decompress.try_resolve_binary
      (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
        (r : core.result.Result PathBuf process.CommandError) => r = resolvePath pVal ⦄)
    (h_collect : ∀ bin, resolvePath pVal = .Ok bin →
      decompress.collect_os_args iterInst asRefA args ⦃
        (v : Vec OsString) => v.val = collectedArgs ⦄)
    (h_alloc : GrepCliAllocContract)
    (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
    try_associate asRefP iterInst asRefA self glob program args ⦃
      ((res, back) :
        core.result.Result decompress.DecompressionMatcherBuilder process.CommandError ×
        (core.result.Result decompress.DecompressionMatcherBuilder process.CommandError →
          decompress.DecompressionMatcherBuilder)) =>
      match resolvePath pVal, res with
      | .Ok bin, .Ok b =>
        b.defaults = self.defaults ∧
        (∃ cmd : decompress.DecompressionCommand,
          stringUtf8Bytes cmd.glob = glob.val ∧
          cmd.magic = none ∧
          cmd.bin = bin ∧
          cmd.args.val = collectedArgs ∧
          builderCmds b = builderCmds self ++ [cmd]) ∧
        (∀ b', back (.Ok b') = b') ∧
        (∀ e', back (.Err e') = b)
      | .Err e, .Err e' =>
        e' = e ∧ ∀ r, back r = self
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionMatcherBuilder::associate`**

Delegates to `try_associate`, appending the exact custom rule on successful
resolution and leaving `self` completely unchanged on resolution failure, with
identity write-back.
Claim: `conditional` on the same per-path hypotheses as `try_associate_spec`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.associate_spec
    {P I A It : Type}
    (asRefP : core.convert.AsRef P OsStr)
    (iterInst : IntoIterT I A It)
    (asRefA : core.convert.AsRef A OsStr)
    (self : decompress.DecompressionMatcherBuilder)
    (glob : Str) (program : P) (args : I)
    (osVal : OsStr) (pVal : Path)
    (resolvePath : Path → core.result.Result PathBuf process.CommandError)
    (collectedArgs : List OsString)
    (h_utf8 : ValidUtf8Bytes glob.val)
    (h_as_ref : asRefP.as_ref program ⦃ (o : OsStr) => o = osVal ⦄)
    (h_path_new : Path.new osStrAsRefOsStrInst osVal ⦃ (p : Path) => p = pVal ⦄)
    (h_resolve : decompress.try_resolve_binary
      (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
        (r : core.result.Result PathBuf process.CommandError) => r = resolvePath pVal ⦄)
    (h_collect : ∀ bin, resolvePath pVal = .Ok bin →
      decompress.collect_os_args iterInst asRefA args ⦃
        (v : Vec OsString) => v.val = collectedArgs ⦄)
    (h_alloc : GrepCliAllocContract)
    (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
    associate asRefP iterInst asRefA self glob program args ⦃
      ((b', back) : decompress.DecompressionMatcherBuilder ×
        (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
      (∀ b, back b = b) ∧
      b'.defaults = self.defaults ∧
      match resolvePath pVal with
      | .Ok bin =>
        ∃ cmd : decompress.DecompressionCommand,
          stringUtf8Bytes cmd.glob = glob.val ∧
          cmd.magic = none ∧
          cmd.bin = bin ∧
          cmd.args.val = collectedArgs ∧
          builderCmds b' = builderCmds self ++ [cmd]
      | .Err _ => b' = self ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionMatcherBuilder::build`**

Covers BOTH `self.defaults = false` (empty prefix) and `self.defaults = true`
(prepends the built-in default rules returned by
`default_decompression_commands` before `self.commands`). Iterates via
`SharedAVec.into_iter`, dereferences each rule's `glob` via `String.deref`,
compiles each glob in order into `GlobSetBuilder`, and returns:
- `Ok m` with `matcherCmds m = allCmds` and
  `gv.gsGlobs m.globs = allCmds.map (fun c => stringUtf8Bytes c.glob)` iff
  every glob satisfies `gv.globValid` and `gv.buildOk` holds;
- `Err { kind := .Io ioe }` (with `iv.kind ioe = .other`) otherwise.
Note: `ext-grep_cli-globset` is an open unstitched cross-crate boundary.
Claim: `conditional` on `h_defaults`, `h_cap`, `h_fits`, `GrepCliSharedVecIterContract`,
`GrepCliAllocContract`, `GrepCliGlobsetModel`, `IoErrOtherModel`, and `h_clone`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.build_spec
    (gv : GlobsetView) (iv : IoErrView)
    (self : decompress.DecompressionMatcherBuilder)
    (defaultCmds : List decompress.DecompressionCommand)
    (h_defaults : self.defaults = true →
      decompress.default_decompression_commands ⦃
        (v : Vec decompress.DecompressionCommand) => v.val = defaultCmds ⦄)
    (h_cap : (if self.defaults then defaultCmds.length else 0) +
      (builderCmds self).length ≤ Usize.max)
    (h_fits : ∀ c ∈ (if self.defaults then defaultCmds else []) ++ builderCmds self,
      StringFitsUsize c.glob)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_clone : ∀ c : decompress.DecompressionCommand,
      decompCmdClone c ⦃ (c' : decompress.DecompressionCommand) => c' = c ⦄) :
    decompress.DecompressionMatcherBuilder.build self ⦃
      (res : core.result.Result decompress.DecompressionMatcher process.CommandError) =>
      let allCmds := (if self.defaults then defaultCmds else []) ++ builderCmds self
      let allGlobs := allCmds.map (fun c => stringUtf8Bytes c.glob)
      let allValid := allGlobs.all gv.globValid && gv.buildOk allGlobs
      match res with
      | .Ok m =>
        allValid = true ∧
        matcherCmds m = allCmds ∧
        gv.gsGlobs m.globs = allGlobs
      | .Err err =>
        allValid = false ∧
        ∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
  sorry

/-! ## `DecompressionMatcher` -/

/-- **Spec theorem for `DecompressionMatcher::new`**

Builds the default `DecompressionMatcher` from `default_decompression_commands`
(panics via `expect` only if built-in glob compilation fails; succeeds with
exact `matcherCmds out = defaultCmds` and `gv.gsGlobs out.globs` when built-in
globs compile cleanly).
Claim: `conditional` on `h_defaults`, `h_fits`, `h_valid`,
`GrepCliSharedVecIterContract`, `GrepCliAllocContract`, `GrepCliGlobsetModel`,
`IoErrOtherModel`, and `h_clone`. -/
@[step]
theorem decompress.DecompressionMatcher.new_spec
    (gv : GlobsetView) (iv : IoErrView)
    (defaultCmds : List decompress.DecompressionCommand)
    (h_defaults : decompress.default_decompression_commands ⦃
      (v : Vec decompress.DecompressionCommand) => v.val = defaultCmds ⦄)
    (h_fits : ∀ c ∈ defaultCmds, StringFitsUsize c.glob)
    (h_valid : (defaultCmds.map (fun c => stringUtf8Bytes c.glob)).all gv.globValid = true ∧
      gv.buildOk (defaultCmds.map (fun c => stringUtf8Bytes c.glob)) = true)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_clone : ∀ c : decompress.DecompressionCommand,
      decompCmdClone c ⦃ (c' : decompress.DecompressionCommand) => c' = c ⦄) :
    decompress.DecompressionMatcher.new ⦃
      (out : decompress.DecompressionMatcher) =>
      matcherCmds out = defaultCmds ∧
      gv.gsGlobs out.globs = defaultCmds.map (fun c => stringUtf8Bytes c.glob) ⦄ := by
  sorry

/-- **Spec theorem for `<DecompressionMatcher as Default>::default`**

Delegates to `DecompressionMatcher::new`, producing the same compiled built-in
decompression rules.
Claim: `conditional` on the same hypotheses as `DecompressionMatcher.new_spec`. -/
@[step]
theorem decompress.DecompressionMatcher.default_spec
    (gv : GlobsetView) (iv : IoErrView)
    (defaultCmds : List decompress.DecompressionCommand)
    (h_defaults : decompress.default_decompression_commands ⦃
      (v : Vec decompress.DecompressionCommand) => v.val = defaultCmds ⦄)
    (h_fits : ∀ c ∈ defaultCmds, StringFitsUsize c.glob)
    (h_valid : (defaultCmds.map (fun c => stringUtf8Bytes c.glob)).all gv.globValid = true ∧
      gv.buildOk (defaultCmds.map (fun c => stringUtf8Bytes c.glob)) = true)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_clone : ∀ c : decompress.DecompressionCommand,
      decompCmdClone c ⦃ (c' : decompress.DecompressionCommand) => c' = c ⦄) :
    decompMatcherDefault ⦃
      (out : decompress.DecompressionMatcher) =>
      matcherCmds out = defaultCmds ∧
      gv.gsGlobs out.globs = defaultCmds.map (fun c => stringUtf8Bytes c.glob) ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionMatcher::has_command`**

`opaque-passthrough`: forwards directly to `GlobSet::is_match`
(`ext-grep_cli-globset`), returning `!(globsetMatchIndices gv self.globs pVal).isEmpty`,
matching `DecompressionMatcher.command_spec` for every generic `AsRef P Path`.
Claim: `conditional` on `h_as_ref` and `GrepCliGlobsetModel`. -/
@[step]
theorem decompress.DecompressionMatcher.has_command_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (self : decompress.DecompressionMatcher)
    (path : P) (pVal : Path)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_globset : GrepCliGlobsetModel gv) :
    has_command asRefInst self path ⦃ (b : Bool) =>
      b = !(globsetMatchIndices gv self.globs pVal).isEmpty ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionMatcher::command`**

Looks up `idxs := globsetMatchIndices gv self.globs pVal` under the same
`GrepCliGlobsetModel` as `has_command_spec`: returns `none` iff `idxs = []`,
and on non-empty `idxs` constructs a `Command` whose program and arguments
equal the LAST matching rule `(matcherCmds self)[lastIdx]` (establishing
last-rule-wins precedence and `has_command = true ↔ (command).isSome`).
Claim: `conditional` on `h_as_ref`, `h_aligned`, `GrepCliGlobsetModel`, and
`ProcessBoundaryModel`. -/
@[step]
theorem decompress.DecompressionMatcher.command_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionMatcher) (path : P) (pVal : Path)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_aligned : (gv.gsGlobs self.globs).length = (matcherCmds self).length)
    (h_globset : GrepCliGlobsetModel gv)
    (h_proc : ProcessBoundaryModel cv chv) :
    command asRefInst self path ⦃ (res : Option Command) =>
      let idxs := globsetMatchIndices gv self.globs pVal
      match idxs.getLast?, res with
      | none, none => True
      | some lastIdx, some cmd =>
        ∃ rule : decompress.DecompressionCommand,
          (matcherCmds self)[lastIdx]? = some rule ∧
          cv.prog cmd = rule.bin ∧
          cv.args cmd = rule.args.val
      | _, _ => False ⦄ := by
  sorry

/-! ## `DecompressionReaderBuilder` -/

/-- **Spec theorem for `DecompressionReaderBuilder::matcher`**

Replaces the builder's `matcher` while preserving `command_builder`, with
identity write-back.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.matcher_spec
    (self : decompress.DecompressionReaderBuilder)
    (m : decompress.DecompressionMatcher) :
    impl.matcher self m ⦃
      ((b', back) : decompress.DecompressionReaderBuilder ×
        (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
      b' = { self with matcher := m } ∧ ∀ b, back b = b ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReaderBuilder::get_matcher`**

Returns the builder's current `DecompressionMatcher`.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.get_matcher_spec
    (self : decompress.DecompressionReaderBuilder) :
    get_matcher self ⦃ (m : decompress.DecompressionMatcher) => m = self.matcher ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReaderBuilder::async_stderr`**

Updates `self.command_builder.async_stderr` to `yes`, preserving `self.matcher`,
with identity write-back.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.async_stderr_spec
    (self : decompress.DecompressionReaderBuilder) (yes : Bool) :
    decompress.DecompressionReaderBuilder.async_stderr self yes ⦃
      ((b', back) : decompress.DecompressionReaderBuilder ×
        (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
      b' = { self with command_builder := { async_stderr := yes } } ∧
      ∀ b, back b = b ⦄ := by
  sorry

/-- **Spec theorem for `<DecompressionReaderBuilder as Default>::default`**

Constructs a default reader builder with built-in compiled `defaultCmds`
matcher and `command_builder.async_stderr = false`.
Claim: `conditional` on the default matcher compilation hypotheses. -/
@[step]
theorem decompress.DecompressionReaderBuilder.default_spec
    (gv : GlobsetView) (iv : IoErrView)
    (defaultCmds : List decompress.DecompressionCommand)
    (h_defaults : decompress.default_decompression_commands ⦃
      (v : Vec decompress.DecompressionCommand) => v.val = defaultCmds ⦄)
    (h_fits : ∀ c ∈ defaultCmds, StringFitsUsize c.glob)
    (h_valid : (defaultCmds.map (fun c => stringUtf8Bytes c.glob)).all gv.globValid = true ∧
      gv.buildOk (defaultCmds.map (fun c => stringUtf8Bytes c.glob)) = true)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_clone : ∀ c : decompress.DecompressionCommand,
      decompCmdClone c ⦃ (c' : decompress.DecompressionCommand) => c' = c ⦄) :
    decompReaderBuilderDefault ⦃
      (b : decompress.DecompressionReaderBuilder) =>
      matcherCmds b.matcher = defaultCmds ∧
      gv.gsGlobs b.matcher.globs = defaultCmds.map (fun c => stringUtf8Bytes c.glob) ∧
      b.command_builder.async_stderr = false ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReaderBuilder::new`**

Delegates to `DecompressionReaderBuilder::default` (`async_stderr = false`).
Claim: `conditional` on the same hypotheses as `DecompressionReaderBuilder.default_spec`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.new_spec
    (gv : GlobsetView) (iv : IoErrView)
    (defaultCmds : List decompress.DecompressionCommand)
    (h_defaults : decompress.default_decompression_commands ⦃
      (v : Vec decompress.DecompressionCommand) => v.val = defaultCmds ⦄)
    (h_fits : ∀ c ∈ defaultCmds, StringFitsUsize c.glob)
    (h_valid : (defaultCmds.map (fun c => stringUtf8Bytes c.glob)).all gv.globValid = true ∧
      gv.buildOk (defaultCmds.map (fun c => stringUtf8Bytes c.glob)) = true)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_clone : ∀ c : decompress.DecompressionCommand,
      decompCmdClone c ⦃ (c' : decompress.DecompressionCommand) => c' = c ⦄) :
    decompress.DecompressionReaderBuilder.new ⦃
      (b : decompress.DecompressionReaderBuilder) =>
      matcherCmds b.matcher = defaultCmds ∧
      gv.gsGlobs b.matcher.globs = defaultCmds.map (fun c => stringUtf8Bytes c.glob) ∧
      b.command_builder.async_stderr = false ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReaderBuilder::build`**

Uses `GrepCliGlobsetModel` and `ProcessBoundaryModel` directly (without
assuming transparent siblings or a global `spawnOk`):
- if `self.matcher` matches `path` and the selected last-matching command
  (with `path` appended as argument) spawns cleanly, returns `.Ok { rdr := .Ok cr }`
  with `CommandReaderValid chv cr` and `cr.eof = false`;
- otherwise (no matching glob, or command spawn fails and is logged via
  `log_spawn_err`), opens `path` directly and returns either
  `.Ok { rdr := .Err pr }` with `pr.file = openedFile`, `pr.header_len = 0`,
  `pr.header_pos = 0`, or `.Err { kind := .Io ioe }` matching `openRes`.
Claim: `conditional` on `h_as_ref`, `h_aligned`, `GrepCliGlobsetModel`,
`ProcessBoundaryModel`, `h_thread` (async only), `h_open`, and
`DecompressLogSpawnErrContract`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.build_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionReaderBuilder) (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_aligned : (gv.gsGlobs self.matcher.globs).length = (matcherCmds self.matcher).length)
    (h_globset : GrepCliGlobsetModel gv)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_thread : self.command_builder.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
            chv.asyncStderr h = chv.syncStderr se ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    decompress.DecompressionReaderBuilder.build asRefInst self path ⦃
      (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
      let idxs := globsetMatchIndices gv self.matcher.globs pVal
      match res with
      | .Ok dr =>
        match dr.rdr with
        | .Ok cr =>
          idxs ≠ [] ∧ cr.eof = false ∧ CommandReaderValid chv cr
        | .Err pr =>
          openRes = .Ok pr.file ∧
          pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
      | .Err err =>
        ∃ ioe, openRes = .Err ioe ∧ err = { kind := .Io ioe } ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReaderBuilder::build_by_magic` (no magic rules)**

When no rule in `self.matcher.commands` carries a magic header, `has_magic_rules`
iterates `self.matcher.commands` via `SharedAVec.into_iter` and returns `false`,
so `build_by_magic` returns `Ok none` without opening any file.
Claim: `conditional` on `h_no_magic` and `GrepCliSharedVecIterContract`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.build_by_magic_none_spec {P : Type}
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
      | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReaderBuilder::build_by_magic` (magic rules present)**

When at least one rule carries a magic header (`hasAnyMagicRule = true`):
- opens `path` (propagating exact `openRes` error as `CommandErrorKind.Io`),
- reads up to `8` header bytes via `File.read` (propagating exact read error),
- selects the first matching rule via `findMagicMatch` on the read header prefix,
- if a rule matches and its spawned command succeeds, returns
  `Ok (some { rdr := .Ok cr })` (`CommandReaderValid chv cr`, `cr.eof = false`),
- otherwise (no magic match or spawn failure logged via `log_spawn_err`),
  returns `Ok (some { rdr := .Err pr })` carrying the EXACT advanced `file`,
  buffered `header` bytes (`pr.header_len = n ≤ 8`, `pr.header_pos = 0`,
  `(passthruHdrBytes pr).take n = readPrefix`) for seamless replay.
Claim: `conditional` on `h_has_magic`, `h_as_ref`, `h_open`, `h_file_read`,
`GrepCliSharedVecIterContract`, `GrepCliAllocContract`, `SliceStartsWithU8Model`,
`ProcessBoundaryModel`, `h_thread` (async only), and `DecompressLogSpawnErrContract`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.build_by_magic_enabled_spec {P : Type}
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
    (h_file_read : ∀ (f : File) (buf : Slice U8),
      fileRead f buf ⦃ ((r, f', buf') : core.result.Result Usize IoErr × File × Slice U8) =>
        buf'.val.length = buf.val.length ∧
        match svFile.pendingErr f with
        | some ioe => r = .Err ioe ∧ f' = f
        | none =>
          let k := Nat.min (svFile.remaining f).length buf.val.length
          r = .Ok (UScalar.ofNatCore k (by have := buf.property; scalar_tac)) ∧
          buf'.val.take k = (svFile.remaining f).take k ∧
          buf'.val.drop k = buf.val.drop k ∧
          svFile.remaining f' = (svFile.remaining f).drop k ∧
          svFile.pendingErr f' = none ⦄)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_starts : SliceStartsWithU8Model (Slice.starts_with core.cmp.PartialEqU8))
    (h_proc : ProcessBoundaryModel cv chv)
    (h_thread : self.command_builder.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
            chv.asyncStderr h = chv.syncStderr se ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    build_by_magic asRefInst self path ⦃
      (res : core.result.Result (Option decompress.DecompressionReader) process.CommandError) =>
      match openRes with
      | .Err ioe => res = .Err { kind := .Io ioe }
      | .Ok f =>
        match svFile.pendingErr f with
        | some ioe => res = .Err { kind := .Io ioe }
        | none =>
          let hdrPrefix := (svFile.remaining f).take 8
          let matchedRule :=
            findMagicMatch (fun c => c.magic.map (·.val)) hdrPrefix (matcherCmds self.matcher)
          match res with
          | .Ok (some dr) =>
            match dr.rdr with
            | .Ok cr =>
              matchedRule.isSome = true ∧ cr.eof = false ∧ CommandReaderValid chv cr
            | .Err pr =>
              pr.header_pos = 0#usize ∧
              pr.header_len.val = hdrPrefix.length ∧
              (passthruHdrBytes pr).take hdrPrefix.length = hdrPrefix ∧
              svFile.remaining pr.file = (svFile.remaining f).drop hdrPrefix.length
          | _ => False ⦄ := by
  sorry

/-! ## `DecompressionReader` -/

/-- **Spec theorem for `DecompressionReader::new`**

Constructs a `DecompressionReader` using the default built-in decompression
matcher (`async_stderr = false`) and `build`: returns a valid command-backed
reader on matching glob + successful spawn, a passthrough reader wrapping the
exact opened file on no-match or spawn fallback, or exact open error.
Claim: `conditional` on the default matcher compilation, globset, process,
file-open, and spawn-log hypotheses. -/
@[step]
theorem decompress.DecompressionReader.new_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (iv : IoErrView) (cv : CommandView) (chv : ChildView)
    (path : P) (pVal : Path)
    (defaultCmds : List decompress.DecompressionCommand)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_defaults : decompress.default_decompression_commands ⦃
      (v : Vec decompress.DecompressionCommand) => v.val = defaultCmds ⦄)
    (h_fits : ∀ c ∈ defaultCmds, StringFitsUsize c.glob)
    (h_valid : (defaultCmds.map (fun c => stringUtf8Bytes c.glob)).all gv.globValid = true ∧
      gv.buildOk (defaultCmds.map (fun c => stringUtf8Bytes c.glob)) = true)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_clone : ∀ c : decompress.DecompressionCommand,
      decompCmdClone c ⦃ (c' : decompress.DecompressionCommand) => c' = c ⦄)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    decompress.DecompressionReader.new asRefInst path ⦃
      (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
      match res with
      | .Ok dr =>
        match dr.rdr with
        | .Ok cr => cr.eof = false ∧ CommandReaderValid chv cr
        | .Err pr =>
          openRes = .Ok pr.file ∧
          pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
      | .Err err =>
        ∃ ioe, openRes = .Err ioe ∧ err = { kind := .Io ioe } ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReader::close` (passthru case)**

For a passthru reader (`self.rdr = .Err pr`), `close` is a pure no-op returning
`Ok ()` without changing `self`.
Claim: `conditional` on `h_passthru`. -/
@[step]
theorem decompress.DecompressionReader.close_passthru_spec
    (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
    (h_passthru : self.rdr = .Err pr) :
    decompress.DecompressionReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
      match res with
      | .Ok () => self' = self
      | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `DecompressionReader::close` (command-backed case)**

For a valid command-backed reader (`self.rdr = .Ok cr`, `CommandReaderValid chv cr`),
delegates to `CommandReader::close`, preserving the `.Ok` variant, closing
`cr'.child` (`chv.hasStdout cr'.child = false`), acting as an identity no-op if
already closed, and reporting the exact wait/stderr exit classification when
active.
Claim: `conditional` on `h_cmd`, `h_valid`, `ProcessBoundaryModel`,
`HintDropCoreModel`, and `IoErrOtherModel`. -/
@[step]
theorem decompress.DecompressionReader.close_command_spec
    (cv : CommandView) (chv : ChildView) (iv : IoErrView)
    (self : decompress.DecompressionReader) (cr : process.CommandReader)
    (h_cmd : self.rdr = .Ok cr)
    (h_valid : CommandReaderValid chv cr)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
      match self'.rdr with
      | .Err _ => False
      | .Ok cr' =>
        chv.hasStdout cr'.child = false ∧
        CommandReaderValid chv cr' ∧
        if chv.hasStdout cr.child = false then
          res = .Ok () ∧ cr' = cr
        else
          match chv.waitRes cr.child with
          | .Err ioe => res = .Err ioe
          | .Ok true => res = .Ok ()
          | .Ok false =>
            match res with
            | .Ok () => cr.eof = false
            | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `<DecompressionReader as io::Read>::read` (buffered header drain)**

For a passthru reader with unconsumed header bytes (`pr.header_pos < pr.header_len ≤ 8`),
copies `n = min (header_len - header_pos) buf.length` bytes from `pr.header`
into `buf[0..n]`, preserves the untouched buffer tail `buf'.val.drop n = buf.val.drop n`,
preserves exact underlying file identity `pr'.file = pr.file`, and advances
`pr.header_pos` by `n` without touching `pr.file`.
Claim: `conditional` on `h_passthru`, `h_pos_lt`, and `h_len_le`. -/
@[step]
theorem decompress.DecompressionReader.read_passthru_header_spec
    (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
    (buf : Slice U8)
    (h_passthru : self.rdr = .Err pr)
    (h_pos_lt : pr.header_pos.val < pr.header_len.val)
    (h_len_le : pr.header_len.val ≤ 8) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × decompress.DecompressionReader × Slice U8) =>
      let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
      ReadResultPost buf res buf' ∧
      match res, self'.rdr with
      | .Ok k, .Err pr' =>
        k.val = n ∧
        pr'.file = pr.file ∧
        pr'.header_pos.val = pr.header_pos.val + n ∧
        pr'.header_len = pr.header_len ∧
        pr'.header = pr.header ∧
        buf'.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n ∧
        buf'.val.drop n = buf.val.drop n
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<DecompressionReader as io::Read>::read` (general stream dispatch)**

Dispatches to `CommandReader::read` on `.Ok cr` (under `CommandReaderValid chv cr`)
or `PassthruReader::read` on `.Err pr` (draining any remaining sniffed header
first and then streaming directly from `pr.file` via `svFile`), preserving
buffer length, untouched tail bytes, reader variant, and exact stream content
or error propagation.
Claim: `conditional` on `h_hdr`, `h_valid`, `h_file_read`,
`ProcessBoundaryModel`, `HintDropCoreModel`, and `IoErrOtherModel`. -/
@[step]
theorem decompress.DecompressionReader.read_spec
    (cv : CommandView) (chv : ChildView) (iv : IoErrView)
    (svFile : ByteStreamView File)
    (self : decompress.DecompressionReader) (buf : Slice U8)
    (h_hdr : match self.rdr with
      | .Ok _ => True
      | .Err pr => pr.header_pos.val ≤ pr.header_len.val ∧ pr.header_len.val ≤ 8)
    (h_valid : match self.rdr with
      | .Ok cr => CommandReaderValid chv cr
      | .Err _ => True)
    (h_file_read : ∀ (f : File) (b : Slice U8),
      fileRead f b ⦃ ((r, f', b') : core.result.Result Usize IoErr × File × Slice U8) =>
        b'.val.length = b.val.length ∧
        match svFile.pendingErr f with
        | some ioe => r = .Err ioe ∧ f' = f
        | none =>
          let k := Nat.min (svFile.remaining f).length b.val.length
          r = .Ok (UScalar.ofNatCore k (by have := b.property; scalar_tac)) ∧
          b'.val.take k = (svFile.remaining f).take k ∧
          b'.val.drop k = b.val.drop k ∧
          svFile.remaining f' = (svFile.remaining f).drop k ∧
          svFile.pendingErr f' = none ⦄)
    (h_proc : ProcessBoundaryModel cv chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × decompress.DecompressionReader × Slice U8) =>
      ReadResultPost buf res buf' ∧
      match self.rdr, self'.rdr with
      | .Ok cr, .Ok cr' =>
        CommandReaderValid chv cr' ∧
        if chv.hasStdout cr.child = false then
          res = .Ok 0#usize ∧ cr' = cr ∧ buf' = buf
        else
          match chv.stdoutErr cr.child with
          | some ioe => res = .Err ioe
          | none =>
            let k := Nat.min (chv.stdoutBytes cr.child).length buf.val.length
            if k = 0 then
              chv.hasStdout cr'.child = false ∧ cr'.eof = true ∧ buf' = buf
            else
              buf'.val.take k = (chv.stdoutBytes cr.child).take k ∧
              buf'.val.drop k = buf.val.drop k ∧
              res = .Ok (UScalar.ofNatCore k (by have := buf.property; scalar_tac))
      | .Err pr, .Err pr' =>
        if pr.header_pos.val < pr.header_len.val then
          let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
          pr'.file = pr.file ∧
          pr'.header_pos.val = pr.header_pos.val + n ∧
          buf'.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n ∧
          buf'.val.drop n = buf.val.drop n ∧
          match res with | .Ok k => k.val = n | .Err _ => False
        else
          pr'.header_pos = pr.header_pos ∧ pr'.header_len = pr.header_len ∧
          match svFile.pendingErr pr.file with
          | some ioe => res = .Err ioe ∧ pr'.file = pr.file
          | none =>
            let k := Nat.min (svFile.remaining pr.file).length buf.val.length
            buf'.val.take k = (svFile.remaining pr.file).take k ∧
            buf'.val.drop k = buf.val.drop k ∧
            svFile.remaining pr'.file = (svFile.remaining pr.file).drop k ∧
            match res with | .Ok n => n.val = k | .Err _ => False
      | _, _ => False ⦄ := by
  sorry

end grep_cli
