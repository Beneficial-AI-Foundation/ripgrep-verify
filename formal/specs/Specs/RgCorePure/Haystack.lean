import Proofs.RgCorePure.Haystack

open Aeneas Aeneas.Std Result
open rg rg.haystack
open Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Haystack

recall HaystackBuilder.new_spec :
    HaystackBuilder.new ⦃ (result : HaystackBuilder) =>
      result = { strip_dot_prefix := false } ⦄

recall HaystackBuilder.strip_dot_prefix_spec
    (self : HaystackBuilder) (yes : Bool) :
    HaystackBuilder.impl.strip_dot_prefix self yes
      ⦃ (res : HaystackBuilder) (back : HaystackBuilder → HaystackBuilder) =>
        res = { strip_dot_prefix := yes } ∧ back = id ⦄

recall HaystackBuilder.build_spec
    (self : HaystackBuilder) (dent : IgnoreDirEntry)
    (h_ign : RgIgnoreContract)
    (h_std : RgStdContract)
    (h_core : RgCoreContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      haystackBuildPost self dent (dirEntryViewOf dent) result ⦄

recall HaystackBuilder.build_from_result_spec
    (self : HaystackBuilder)
    (result : CoreResult IgnoreDirEntry IgnoreErr)
    (h_ign : RgIgnoreContract)
    (h_std : RgStdContract)
    (h_core : RgCoreContract)
    (h_emit_err : RgEmitHaystackErrContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent => haystackBuildPost self dent (dirEntryViewOf dent) out ⦄

recall Haystack.path_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) :
    Haystack.path self ⦃ (result : FsPath) =>
      ∃ p : FsPath, (dirEntryViewOf self.dent).path = some p ∧
        result = if self.strip_dot_prefix then pathStrippedDotSlash p else p ⦄

recall Haystack.is_stdin_spec (self : Haystack)
    (h_ign : RgIgnoreContract) :
    Haystack.is_stdin self ⦃ (result : Bool) =>
      result = (dirEntryViewOf self.dent).isStdin ⦄

recall Haystack.is_explicit_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) :
    Haystack.is_explicit self ⦃ (result : Bool) =>
      result = entryIsExplicit (dirEntryViewOf self.dent) ⦄

recall Haystack.is_dir_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) :
    Haystack.is_dir self ⦃ (result : Bool) =>
      result = entryIsDir (dirEntryViewOf self.dent) ⦄

recall Haystack.is_file_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) (h_core : RgCoreContract) :
    Haystack.is_file self ⦃ (result : Bool) =>
      result = entryIsFile (dirEntryViewOf self.dent) ⦄

end Specs.RgCorePure.Haystack
