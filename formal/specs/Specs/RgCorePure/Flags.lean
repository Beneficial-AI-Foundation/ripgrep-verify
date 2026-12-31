import Proofs.RgCorePure.Flags

open Aeneas Aeneas.Std Result
open rg rg.flags.config rg.flags.defs.convert rg.flags.hiargs rg.flags.lowargs
open core.convert
open Specs.Defs.RgCorePure

namespace rg.flags

recall config.parse_line_spec (line_number : I32) (line : Slice U8)
    (args : alloc.vec.Vec OsStringTy) (errs : alloc.vec.Vec AnyhowErr)
    (h_cfg : RgConfigOpaqueContract) (h_std : RgStdExtContract)
    (h_args : args.val.length < Usize.max) (h_errs : errs.val.length < Usize.max) :
    config.parse_line line_number line args errs
      ⦃ (args' : alloc.vec.Vec OsStringTy) (errs' : alloc.vec.Vec AnyhowErr) =>
        args'.val.length + errs'.val.length ≤ args.val.length + errs.val.length + 1 ∧
        args.val.length ≤ args'.val.length ∧
        errs.val.length ≤ errs'.val.length ⦄

recall config.parse_reader_spec {R : Type _} (readInst : IoRead R) (rdr : R)
    (h_read : ∀ (br : BufRdr R) (a : alloc.vec.Vec OsStringTy)
      (e : alloc.vec.Vec AnyhowErr),
      config.read_config_lines readInst br a e
        ⦃ (_ : core.result.Result Unit IoError) (_ : BufRdr R)
          (_ : alloc.vec.Vec OsStringTy) (_ : alloc.vec.Vec AnyhowErr) => True ⦄)
    (h_std : RgStdExtContract) :
    config.parse_reader readInst rdr
      ⦃ (_ : core.result.Result
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) => True ⦄

recall config.parse_spec {P : Type _} (asRefInst : AsRef P FsPath) (path : P)
    (h_asref : asRefInst.as_ref path ⦃ (_ : FsPath) => True ⦄)
    (h_cfg : RgConfigOpaqueContract) (h_std : RgStdExtContract)
    (h_read : ∀ (br : BufRdr FsFile) (a : alloc.vec.Vec OsStringTy)
      (e : alloc.vec.Vec AnyhowErr),
      config.read_config_lines fileReadInst br a e
        ⦃ (_ : core.result.Result Unit IoError) (_ : BufRdr FsFile)
          (_ : alloc.vec.Vec OsStringTy) (_ : alloc.vec.Vec AnyhowErr) => True ⦄) :
    config.parse asRefInst path
      ⦃ (_ : core.result.Result
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) => True ⦄

recall config.args_spec
    (h_cfg : RgConfigOpaqueContract) (h_std : RgStdExtContract)
    (h_read : ∀ (br : BufRdr FsFile) (a : alloc.vec.Vec OsStringTy)
      (e : alloc.vec.Vec AnyhowErr),
      config.read_config_lines fileReadInst br a e
        ⦃ (_ : core.result.Result Unit IoError) (_ : BufRdr FsFile)
          (_ : alloc.vec.Vec OsStringTy) (_ : alloc.vec.Vec AnyhowErr) => True ⦄) :
    config.args ⦃ (_ : alloc.vec.Vec OsStringTy) => True ⦄

recall defs.convert.str_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.str v
      ⦃ (res : core.result.Result Str AnyhowErr) =>
        match res with
        | .Ok _ => True
        | .Err _ => True ⦄

recall defs.convert.string_spec (v : OsStringTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.string v
      ⦃ (res : core.result.Result String AnyhowErr) =>
        match res with
        | .Ok _ => True
        | .Err _ => True ⦄

recall defs.convert.usize_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.usize v
      ⦃ (_ : core.result.Result Usize AnyhowErr) => True ⦄

recall defs.convert.u64_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.u64 v
      ⦃ (_ : core.result.Result U64 AnyhowErr) => True ⦄

recall defs.convert.human_readable_u64_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.human_readable_u64 v
      ⦃ (_ : core.result.Result U64 AnyhowErr) => True ⦄

recall defs.convert.human_readable_usize_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.human_readable_usize v
      ⦃ (_ : core.result.Result Usize AnyhowErr) => True ⦄

recall hiargs.stats_spec (low : LowArgs) (h_std : RgStdExtContract) :
    hiargs.stats low ⦃ (result : Option PrinterStats) =>
      result.isSome = wantsStats low ⦄

recall hiargs.format_suggest_pcre2_spec (msg : Str) (h_std : RgStdExtContract) :
    hiargs.format_suggest_pcre2 msg ⦃ (_ : String) => True ⦄

recall hiargs.suggest_pcre2_spec (msg : Str) :
    hiargs.suggest_pcre2 msg ⦃ (result : Option String) => result = none ⦄

recall hiargs.suggest_other_engine_spec (msg : String) (h_std : RgStdExtContract) :
    hiargs.suggest_other_engine msg ⦃ (result : String) => result = msg ⦄

recall hiargs.format_suggest_multiline_spec (msg : Str) (h_std : RgStdExtContract) :
    hiargs.format_suggest_multiline msg ⦃ (_ : String) => True ⦄

recall hiargs.suggest_multiline_spec (msg : String)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    hiargs.suggest_multiline msg ⦃ (_ : String) => True ⦄

recall hiargs.format_suggest_text_spec (msg : Str) (h_std : RgStdExtContract) :
    hiargs.format_suggest_text msg ⦃ (_ : String) => True ⦄

recall hiargs.suggest_text_spec (msg : String)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    hiargs.suggest_text msg ⦃ (_ : String) => True ⦄

recall lowargs.Mode.update_spec (self newMode : Mode) :
    Mode.update self newMode ⦃ (result : Mode) => result = newMode ⦄

recall lowargs.ColorChoice.to_termcolor_spec (self : ColorChoice) :
    ColorChoice.to_termcolor self ⦃ (result : TermColorChoice) =>
      result = colorChoiceToTermcolor self ⦄

recall lowargs.ContextMode.set_before_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_before self lines ⦃ (result : ContextMode) =>
      match self with
      | .Passthru =>
        result = .Limited { before := some lines, after := none, both := none }
      | .Limited cml =>
        result = .Limited { cml with before := some lines } ⦄

recall lowargs.ContextMode.set_after_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_after self lines ⦃ (result : ContextMode) =>
      match self with
      | .Passthru =>
        result = .Limited { before := none, after := some lines, both := none }
      | .Limited cml =>
        result = .Limited { cml with after := some lines } ⦄

recall lowargs.ContextMode.set_both_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_both self lines ⦃ (result : ContextMode) =>
      match self with
      | .Passthru =>
        result = .Limited { before := none, after := none, both := some lines }
      | .Limited cml =>
        result = .Limited { cml with both := some lines } ⦄

recall lowargs.ContextModeLimited.get_spec (self : ContextModeLimited) :
    ContextModeLimited.get self ⦃ (bef : Usize) (aft : Usize) =>
      (bef, aft) = contextModeGet self ⦄

recall lowargs.ContextSeparator.default_spec (h_std : RgStdExtContract) :
    ctxSepDefault ⦃ (result : ContextSeparator) => result.isSome = true ⦄

recall lowargs.ContextSeparator.new_spec (os : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    ContextSeparator.new os
      ⦃ (res : core.result.Result ContextSeparator AnyhowErr) =>
        match res with
        | .Ok cs => cs.isSome = true
        | .Err _ => True ⦄

recall lowargs.ContextSeparator.disabled_spec :
    ContextSeparator.disabled ⦃ (result : ContextSeparator) =>
      result = none ⦄

recall lowargs.ContextSeparator.into_bytes_spec (self : ContextSeparator)
    (h_std : RgStdExtContract) :
    ContextSeparator.into_bytes self ⦃ (result : Option (alloc.vec.Vec U8)) =>
      result.isSome = self.isSome ⦄

recall lowargs.FieldContextSeparator.default_spec (h_std : RgStdExtContract) :
    fieldCtxSepDefault ⦃ (_ : FieldContextSeparator) => True ⦄

recall lowargs.FieldContextSeparator.new_spec (os : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    FieldContextSeparator.new os
      ⦃ (_ : core.result.Result FieldContextSeparator AnyhowErr) => True ⦄

recall lowargs.FieldContextSeparator.into_bytes_spec
    (self : FieldContextSeparator) (h_std : RgStdExtContract) :
    FieldContextSeparator.into_bytes self ⦃ (_ : alloc.vec.Vec U8) => True ⦄

recall lowargs.FieldMatchSeparator.default_spec (h_std : RgStdExtContract) :
    fieldMatchSepDefault ⦃ (_ : FieldMatchSeparator) => True ⦄

recall lowargs.FieldMatchSeparator.new_spec (os : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    FieldMatchSeparator.new os
      ⦃ (_ : core.result.Result FieldMatchSeparator AnyhowErr) => True ⦄

recall lowargs.FieldMatchSeparator.into_bytes_spec
    (self : FieldMatchSeparator) (h_std : RgStdExtContract) :
    FieldMatchSeparator.into_bytes self ⦃ (_ : alloc.vec.Vec U8) => True ⦄

recall lowargs.InputSource.is_stdin_spec (self : InputSource)
    (h_std : RgStdExtContract) :
    InputSource.is_stdin self ⦃ (_ : Bool) => True ⦄

recall lowargs.InputSource.flag_spec (self : InputSource) :
    InputSource.flag self ⦃ (result : Option Str) =>
      match self with
      | .PositionalArgument _ => result = none
      | .LineTerminated _ => result = some (toStr "--in")
      | .NulTerminated _ => result = some (toStr "--in0") ⦄

recall lowargs.InputSource.is_optional_flag_spec (self : InputSource) :
    InputSource.is_optional_flag self ⦃ (result : Bool) =>
      match self with
      | .PositionalArgument _ => result = false
      | .LineTerminated _ | .NulTerminated _ => result = true ⦄

recall lowargs.SortMode.supported_spec (self : SortMode)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    SortMode.supported self
      ⦃ (res : core.result.Result Unit AnyhowErr) =>
        match self.kind with
        | .Path => res = .Ok ()
        | _ => True ⦄

end rg.flags
