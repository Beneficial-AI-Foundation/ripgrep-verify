import Proofs.RgCorePure.Haystack

open Aeneas Aeneas.Std Result
open rg rg.haystack
open Specs.Defs.RgCorePure

namespace rg.haystack

recall HaystackBuilder.new_spec :
    HaystackBuilder.new ⦃ (result : HaystackBuilder) =>
      result = { strip_dot_prefix := false } ⦄

recall HaystackBuilder.strip_dot_prefix_spec (self : HaystackBuilder) (yes : Bool) :
    HaystackBuilder.impl.strip_dot_prefix self yes
      ⦃ (res : HaystackBuilder) (back : HaystackBuilder → HaystackBuilder) =>
        res = { strip_dot_prefix := yes } ∧ back = id ⦄

recall HaystackBuilder.build_spec (self : HaystackBuilder) (dent : IgnoreDirEntry)
    (h_hay : RgHaystackOpaqueContract) (h_std : RgStdExtContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      match result with
      | none => True
      | some h => h = { dent := dent, strip_dot_prefix := self.strip_dot_prefix } ⦄

recall HaystackBuilder.build_from_result_spec (self : HaystackBuilder)
    (result : core.result.Result IgnoreDirEntry IgnoreErr)
    (h_hay : RgHaystackOpaqueContract) (h_std : RgStdExtContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent =>
        match out with
        | none => True
        | some h =>
          h = { dent := dent, strip_dot_prefix := self.strip_dot_prefix } ⦄

recall Haystack.path_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.path self ⦃ (_ : FsPath) => True ⦄

recall Haystack.is_stdin_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_stdin self ⦃ (_ : Bool) => True ⦄

recall Haystack.is_explicit_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_explicit self ⦃ (_ : Bool) => True ⦄

recall Haystack.is_dir_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_dir self ⦃ (_ : Bool) => True ⦄

recall Haystack.is_file_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_file self ⦃ (_ : Bool) => True ⦄

end rg.haystack
