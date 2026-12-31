import Proofs.GrepCli.Decompress

/-!
# Public API Specification Restatements for `grep_cli::decompress` (`Specs.GrepCli.Decompress`)

Restates every theorem declared in `Proofs.GrepCli.Decompress` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.GrepCli

namespace grep_cli

open decompress.DecompressionMatcherBuilder decompress.DecompressionMatcherBuilder.Insts
open decompress.DecompressionMatcher decompress.DecompressionMatcher.Insts
open decompress.DecompressionReaderBuilder decompress.DecompressionReaderBuilder.Insts
open decompress.DecompressionReader.Insts
open std.path std.ffi.os_str std.process std.fs globset

recall decompress.resolve_binary_spec {P : Type}
  (asRefInst : core.convert.AsRef P Path) (prog : P) (p : Path) (pb : PathBuf)
  (h_as_ref : asRefInst.as_ref prog ⦃ r => r = p ⦄)
  (h_to_buf : Path.to_path_buf p ⦃ r => r = pb ⦄) :
  decompress.resolve_binary asRefInst prog ⦃
    (res : core.result.Result PathBuf process.CommandError) =>
    match res with
    | .Ok out => out = pb
    | .Err _ => False ⦄

recall decompress.DecompressionMatcherBuilder.new_spec :
  decompress.DecompressionMatcherBuilder.new ⦃
    (b : decompress.DecompressionMatcherBuilder) =>
    b.commands.val = [] ∧ b.defaults = true ⦄

recall decompress.DecompressionMatcherBuilder.default_spec :
  decompMatcherBuilderDefault ⦃
    (b : decompress.DecompressionMatcherBuilder) =>
    b.commands.val = [] ∧ b.defaults = true ⦄

recall decompress.DecompressionMatcherBuilder.defaults_spec
  (self : decompress.DecompressionMatcherBuilder) (yes : Bool) :
  impl.defaults self yes ⦃
    (res : decompress.DecompressionMatcherBuilder ×
      (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
    res.1 = { self with defaults := yes } ∧ ∀ b, res.2 b = b ⦄

recall decompress.DecompressionMatcherBuilder.try_associate_spec
  {P I A It : Type}
  (asRefP : core.convert.AsRef P OsStr)
  (iterInst : IntoIterT I A It)
  (asRefA : core.convert.AsRef A OsStr)
  (self : decompress.DecompressionMatcherBuilder) (glob : Str) (program : P) (args : I)
  (resolveOk : Bool)
  (h_as_ref : asRefP.as_ref program ⦃ _ => True ⦄)
  (h_path_new : ∀ s : OsStr, Path.new osStrAsRefOsStrInst s ⦃ _ => True ⦄)
  (h_resolve : ∀ p : Path, decompress.try_resolve_binary
    (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) p ⦃
      r => match r with | .Ok _ => resolveOk = true | .Err _ => resolveOk = false ⦄)
  (h_collect : CollectOsArgsContract)
  (h_alloc : GrepCliAllocContract)
  (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
  try_associate asRefP iterInst asRefA self glob program args ⦃
    (res : core.result.Result decompress.DecompressionMatcherBuilder process.CommandError ×
      (core.result.Result decompress.DecompressionMatcherBuilder process.CommandError →
        decompress.DecompressionMatcherBuilder)) =>
    match res.1 with
    | .Ok b =>
      resolveOk = true ∧
      b.defaults = self.defaults ∧
      (builderCmds b).length = (builderCmds self).length + 1 ∧
      (builderCmds b).getLast?.map (·.magic) = some none
    | .Err _ =>
      resolveOk = false ∧ (res.2 res.1).commands = self.commands ⦄

recall decompress.DecompressionMatcherBuilder.associate_spec
  {P I A It : Type}
  (asRefP : core.convert.AsRef P OsStr)
  (iterInst : IntoIterT I A It)
  (asRefA : core.convert.AsRef A OsStr)
  (self : decompress.DecompressionMatcherBuilder) (glob : Str) (program : P) (args : I)
  (resolveOk : Bool)
  (h_as_ref : asRefP.as_ref program ⦃ _ => True ⦄)
  (h_path_new : ∀ s : OsStr, Path.new osStrAsRefOsStrInst s ⦃ _ => True ⦄)
  (h_resolve : ∀ p : Path, decompress.try_resolve_binary
    (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) p ⦃
      r => match r with | .Ok _ => resolveOk = true | .Err _ => resolveOk = false ⦄)
  (h_collect : CollectOsArgsContract)
  (h_alloc : GrepCliAllocContract)
  (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
  associate asRefP iterInst asRefA self glob program args ⦃
    (res : decompress.DecompressionMatcherBuilder ×
      (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
    res.1.defaults = self.defaults ∧
    res.1.commands.val.length =
      if resolveOk then (builderCmds self).length + 1 else (builderCmds self).length ⦄

recall decompress.DecompressionMatcherBuilder.build_custom_spec
  (self : decompress.DecompressionMatcherBuilder)
  (h_no_def : self.defaults = false)
  (h_globset : GrepCliGlobsetContract)
  (h_io : IoErrOtherContract)
  (h_clone : ∀ c : decompress.DecompressionCommand,
    decompCmdClone c ⦃ c' => c' = c ⦄) :
  decompress.DecompressionMatcherBuilder.build self ⦃
    (res : core.result.Result decompress.DecompressionMatcher process.CommandError) =>
    match res with
    | .Ok m => m.commands.val = self.commands.val
    | .Err err => ∃ ioe, err = { kind := .Io ioe } ⦄

recall decompress.DecompressionMatcher.new_spec (m : decompress.DecompressionMatcher)
  (h_build_ok : decompress.DecompressionMatcherBuilder.new ⦃ b =>
    decompress.DecompressionMatcherBuilder.build b ⦃ r => r = .Ok m ⦄ ⦄) :
  decompress.DecompressionMatcher.new ⦃
    (out : decompress.DecompressionMatcher) => out = m ⦄

recall decompress.DecompressionMatcher.default_spec (m : decompress.DecompressionMatcher)
  (h_build_ok : decompress.DecompressionMatcherBuilder.new ⦃ b =>
    decompress.DecompressionMatcherBuilder.build b ⦃ r => r = .Ok m ⦄ ⦄) :
  decompMatcherDefault ⦃
    (out : decompress.DecompressionMatcher) => out = m ⦄

recall decompress.DecompressionMatcher.has_command_spec {P : Type}
  (asRefInst : core.convert.AsRef P Path)
  (self : decompress.DecompressionMatcher) (path : P) (matched : Bool)
  (h_is_match : GlobSet.is_match asRefInst self.globs path ⦃ b => b = matched ⦄) :
  has_command asRefInst self path ⦃ (b : Bool) => b = matched ⦄

recall decompress.DecompressionMatcher.command_spec {P : Type}
  (asRefInst : core.convert.AsRef P Path)
  (self : decompress.DecompressionMatcher) (path : P) (idxs : List Usize)
  (h_matches : GlobSet.matches asRefInst self.globs path ⦃ v => v.val = idxs ⦄)
  (h_bounds : ∀ i ∈ idxs, i.val < (matcherCmds self).length)
  (h_cmd_new : ∀ pb : PathBuf,
    Command.new (Shared0T.Insts.CoreConvertAsRef pathBufAsRefOsStrInst) pb ⦃
      _ => True ⦄)
  (h_cmd_args : ∀ (c : Command) (args : Vec OsString),
    Command.args
      (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter OsString alloc.alloc.Global)
      (Shared0T.Insts.CoreConvertAsRef osStringAsRefOsStrInst) c args ⦃ _ => True ⦄) :
  command asRefInst self path ⦃ (res : Option Command) =>
    match res with
    | none => idxs = []
    | some _ => idxs ≠ [] ⦄

recall decompress.DecompressionReaderBuilder.matcher_spec
  (self : decompress.DecompressionReaderBuilder)
  (m : decompress.DecompressionMatcher) :
  impl.matcher self m ⦃
    (res : decompress.DecompressionReaderBuilder ×
      (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
    res.1 = { self with matcher := m } ∧ ∀ b, res.2 b = b ⦄

recall decompress.DecompressionReaderBuilder.get_matcher_spec
  (self : decompress.DecompressionReaderBuilder) :
  get_matcher self ⦃ (m : decompress.DecompressionMatcher) => m = self.matcher ⦄

recall decompress.DecompressionReaderBuilder.async_stderr_spec
  (self : decompress.DecompressionReaderBuilder) (yes : Bool) :
  decompress.DecompressionReaderBuilder.async_stderr self yes ⦃
    (res : decompress.DecompressionReaderBuilder ×
      (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
    res.1 = { self with command_builder := { async_stderr := yes } } ∧
    ∀ b, res.2 b = b ⦄

recall decompress.DecompressionReaderBuilder.default_spec
  (m : decompress.DecompressionMatcher)
  (h_m : decompMatcherDefault ⦃ r => r = m ⦄) :
  decompReaderBuilderDefault ⦃
    (b : decompress.DecompressionReaderBuilder) =>
    b.matcher = m ∧ b.command_builder.async_stderr = false ⦄

recall decompress.DecompressionReaderBuilder.new_spec
  (m : decompress.DecompressionMatcher)
  (h_m : decompMatcherDefault ⦃ r => r = m ⦄) :
  decompress.DecompressionReaderBuilder.new ⦃
    (b : decompress.DecompressionReaderBuilder) =>
    b.matcher = m ∧ b.command_builder.async_stderr = false ⦄

recall decompress.DecompressionReaderBuilder.build_spec {P : Type}
  (asRefInst : core.convert.AsRef P Path)
  (self : decompress.DecompressionReaderBuilder) (path : P) (pVal : Path)
  (hasCmd spawnOk openOk : Bool)
  (h_as_ref : asRefInst.as_ref path ⦃ r => r = pVal ⦄)
  (h_cmd : command (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst)
    self.matcher pVal ⦃ o => o.isSome = hasCmd ⦄)
  (h_arg : ∀ c, Command.arg (Shared0T.Insts.CoreConvertAsRef pathAsRefOsStrInst)
    c pVal ⦃ _ => True ⦄)
  (h_spawn : ∀ c, process.CommandReaderBuilder.build self.command_builder c ⦃ res =>
    match res.1 with | .Ok _ => spawnOk = true | .Err _ => spawnOk = false ⦄)
  (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
    r => match r with | .Ok _ => openOk = true | .Err _ => openOk = false ⦄)
  (h_log : DecompressLogSpawnErrContract) :
  decompress.DecompressionReaderBuilder.build asRefInst self path ⦃
    (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
    match res with
    | .Ok dr =>
      match dr.rdr with
      | .Ok _ => hasCmd = true ∧ spawnOk = true
      | .Err pr => (hasCmd = false ∨ spawnOk = false) ∧ openOk = true ∧
          pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
    | .Err _ => (hasCmd = false ∨ spawnOk = false) ∧ openOk = false ⦄

recall decompress.DecompressionReaderBuilder.build_by_magic_none_spec {P : Type}
  (asRefInst : core.convert.AsRef P Path)
  (self : decompress.DecompressionReaderBuilder) (path : P)
  (h_no_magic :
    hasAnyMagicRule (fun c => c.magic.map (·.val)) (matcherCmds self.matcher) = false) :
  build_by_magic asRefInst self path ⦃
    (res : core.result.Result (Option decompress.DecompressionReader) process.CommandError) =>
    match res with
    | .Ok none => True
    | _ => False ⦄

recall decompress.DecompressionReader.new_spec {P : Type}
  (asRefInst : core.convert.AsRef P Path) (path : P)
  (Ppost : core.result.Result decompress.DecompressionReader process.CommandError → Prop)
  (h_build : decompress.DecompressionReaderBuilder.new ⦃ b =>
    decompress.DecompressionReaderBuilder.build asRefInst b path ⦃ r => Ppost r ⦄ ⦄) :
  decompress.DecompressionReader.new asRefInst path ⦃ r => Ppost r ⦄

recall decompress.DecompressionReader.close_passthru_spec
  (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
  (h_passthru : self.rdr = .Err pr) :
  decompress.DecompressionReader.close self ⦃
    (res : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
    match res.1 with
    | .Ok () => res.2 = self
    | .Err _ => False ⦄

recall decompress.DecompressionReader.close_command_spec
  (self : decompress.DecompressionReader) (cr : process.CommandReader)
  (Ppost : core.result.Result Unit IoErr → process.CommandReader → Prop)
  (h_cmd : self.rdr = .Ok cr)
  (h_close : process.CommandReader.close cr ⦃ p => Ppost p.1 p.2 ⦄) :
  decompress.DecompressionReader.close self ⦃
    (res : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
    match res.2.rdr with
    | .Ok cr' => Ppost res.1 cr'
    | .Err _ => False ⦄

recall decompress.DecompressionReader.read_passthru_header_spec
  (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
  (buf : Slice U8)
  (h_passthru : self.rdr = .Err pr)
  (h_pos_lt : pr.header_pos.val < pr.header_len.val)
  (h_len_le : pr.header_len.val ≤ 8) :
  AllocIoReadRead.read self buf ⦃
    (res : core.result.Result Usize IoErr ×
      decompress.DecompressionReader × Slice U8) =>
    let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
    res.2.2.val.length = buf.val.length ∧
    match res.1, res.2.1.rdr with
    | .Ok k, .Err pr' =>
      k.val = n ∧
      pr'.header_pos.val = pr.header_pos.val + n ∧
      pr'.header_len = pr.header_len ∧
      pr'.header = pr.header ∧
      res.2.2.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n
    | _, _ => False ⦄

recall decompress.DecompressionReader.read_spec
  (self : decompress.DecompressionReader) (buf : Slice U8)
  (h_cmd_read : ∀ cr : process.CommandReader,
    cmdReaderRead cr buf ⦃ p =>
      p.2.2.val.length = buf.val.length ∧
      match p.1 with | .Ok n => n.val ≤ buf.val.length | .Err _ => True ⦄)
  (h_file_read : ∀ f : File,
    fileRead f buf ⦃ p =>
      p.2.2.val.length = buf.val.length ∧
      match p.1 with | .Ok n => n.val ≤ buf.val.length | .Err _ => True ⦄)
  (h_hdr : match self.rdr with | .Ok _ => True | .Err pr => pr.header_len.val ≤ 8) :
  AllocIoReadRead.read self buf ⦃
    (res : core.result.Result Usize IoErr ×
      decompress.DecompressionReader × Slice U8) =>
    res.2.2.val.length = buf.val.length ∧
    (match res.1 with | .Ok n => n.val ≤ buf.val.length | .Err _ => True) ∧
    (match self.rdr, res.2.1.rdr with
     | .Ok _, .Ok _ => True
     | .Err _, .Err _ => True
     | _, _ => False) ⦄

end grep_cli
