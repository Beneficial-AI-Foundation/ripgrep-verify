import Proofs.RgCorePure.Haystack

open Aeneas Aeneas.Std Result
open rg rg.haystack
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Haystack

recall HaystackBuilder.new_spec :
    HaystackBuilder.new ⦃ (result : HaystackBuilder) =>
      result = { strip_dot_prefix := false } ⦄

recall HaystackBuilder.strip_dot_prefix_spec
    (self : HaystackBuilder) (yes : Bool) :
    HaystackBuilder.impl.strip_dot_prefix self yes
      ⦃ (res : HaystackBuilder) (back : HaystackBuilder → HaystackBuilder) =>
        res = { strip_dot_prefix := yes } ∧ back = id ⦄

recall HaystackBuilder.build_spec (env : RgEnv) (self : HaystackBuilder)
    (dent : IgnoreDirEntry)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      haystackBuildPost self dent (env.dirView dent) result ⦄

recall HaystackBuilder.build_from_result_spec (env : RgEnv)
    (self : HaystackBuilder) (result : CoreResult IgnoreDirEntry IgnoreErr)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_err : RgEmitHaystackErrContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent => haystackBuildPost self dent (env.dirView dent) out ⦄

recall Haystack.path_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_path : RgPathModel env) :
    Haystack.path self ⦃ (result : FsPath) =>
      if self.strip_dot_prefix then
        match pathStripDotSlashComps (env.dirView self.dent).pathBytes with
        | some remComps => pathComponents (env.pathBytes result) = remComps
        | none => env.pathBytes result = (env.dirView self.dent).pathBytes
      else
        env.pathBytes result = (env.dirView self.dent).pathBytes ⦄

recall Haystack.is_stdin_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_stdin self ⦃ (result : Bool) =>
      result = (env.dirView self.dent).isStdin ⦄

recall Haystack.is_explicit_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_explicit self ⦃ (result : Bool) =>
      result = entryIsExplicit (env.dirView self.dent) ⦄

recall Haystack.is_dir_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_dir self ⦃ (result : Bool) =>
      result = entryIsDir (env.dirView self.dent) ⦄

recall Haystack.is_file_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_map : OptMapOrModel (@rgOptMapOr)) :
    Haystack.is_file self ⦃ (result : Bool) =>
      result = entryIsFile (env.dirView self.dent) ⦄

end Specs.RgCorePure.Haystack
