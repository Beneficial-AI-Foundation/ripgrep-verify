import Proofs.RgCorePure.Flags

open Aeneas Aeneas.Std Result
open rg rg.flags rg.flags.config rg.flags.defs rg.flags.defs.convert
open rg.flags.hiargs rg.flags.lowargs
open core.convert
open Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Flags

recall config.parse_line_spec (line_number : I32) (line : Slice U8)
    (args : alloc.vec.Vec OsStringTy) (errs : alloc.vec.Vec AnyhowErr)
    (h_args : VecPushFitsIsize args 24)
    (h_errs : VecPushFitsIsize errs 16)
    (h_trim : RgTrimBytesContract)
    (h_b2os : RgBytesToOsStrContract)
    (h_err : RgErrLineContract)
    (h_std : RgStdContract) :
    config.parse_line line_number line args errs
      ⦃ (args' : alloc.vec.Vec OsStringTy) (errs' : alloc.vec.Vec AnyhowErr) =>
        let trimmed := trimAsciiBytes line.val
        if trimmed.isEmpty || trimmed.head? == some 35#u8 then
          args' = args ∧ errs' = errs
        else
          ∃ sl : Slice U8, trimmedSliceView line = some sl ∧ sl.val = trimmed ∧
            match bytesToOsStrView sl with
            | some (.Ok osstr) =>
              ∃ os : OsStringTy, osStrToOsStringView osstr = some os ∧
                args'.val = args.val ++ [os] ∧ errs' = errs
            | some (.Err uerr) =>
              ∃ e : AnyhowErr, errLineView line_number uerr = some e ∧
                args' = args ∧ errs'.val = errs.val ++ [e]
            | none => False ⦄

recall config.parse_reader_spec {R : Type _} (readInst : IoRead R) (rdr : R)
    (h_bounded : readerIsBounded readInst rdr)
    (h_read : RgReadConfigLinesContract)
    (h_alloc : RgAllocContract)
    (h_anyhow : RgAnyhowContract) :
    config.parse_reader readInst rdr
      ⦃ (res : CoreResult
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) =>
        match parseReaderOutcome readInst rdr, res with
        | some (.Ok (), outArgs, outErrs), .Ok (a, e) =>
          a = outArgs ∧ e = outErrs
        | some (.Err _, _, _), .Err _ => True
        | _, _ => False ⦄

recall config.parse_spec {P : Type _} (asRefInst : AsRef P FsPath) (path : P)
    (h_asref : asRefInst.as_ref path ⦃ (_ : FsPath) => True ⦄)
    (h_file : ∀ p : FsPath, asRefInst.as_ref path ⦃ (p' : FsPath) => p' = p ⦄ →
      fileReaderIsBounded p)
    (h_open_err : RgErrOpenFileContract)
    (h_read : RgReadConfigLinesContract)
    (h_alloc : RgAllocContract)
    (h_anyhow : RgAnyhowContract)
    (h_std : RgStdContract) :
    config.parse asRefInst path
      ⦃ (res : CoreResult
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) =>
        ∀ p : FsPath, asRefInst.as_ref path ⦃ (p' : FsPath) => p' = p ⦄ →
          match parseFileOutcome p, res with
          | some (.Ok (a, e)), .Ok (a', e') => a' = a ∧ e' = e
          | some (.Err ()), .Err _ => True
          | _, _ => False ⦄

recall config.args_spec
    (h_env : configEnvFileBounded)
    (h_open_err : RgErrOpenFileContract)
    (h_read : RgReadConfigLinesContract)
    (h_log_none : RgLogNoConfigEnvContract)
    (h_log_loaded : RgLogLoadedArgsContract)
    (h_emit_read : RgEmitReadErrContract)
    (h_emit_parse : RgEmitParseErrContract)
    (h_alloc : RgAllocContract)
    (h_anyhow : RgAnyhowContract)
    (h_shared : RgSharedAsRefContract)
    (h_std : RgStdContract) :
    config.args ⦃ (result : alloc.vec.Vec OsStringTy) =>
      result = configArgsExpected ⦄

recall convert.str_spec (v : OsStrTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract) :
    defs.convert.str v
      ⦃ (res : CoreResult Str AnyhowErr) =>
        match osStrToStrView v, res with
        | some s, .Ok s' => s' = s
        | none, .Err _ => True
        | _, _ => False ⦄

recall convert.string_spec (v : OsStringTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract) :
    defs.convert.string v
      ⦃ (res : CoreResult String AnyhowErr) =>
        match osStringIntoStrView v, res with
        | some s, .Ok s' => s' = s
        | none, .Err _ => True
        | _, _ => False ⦄

recall convert.usize_spec (v : OsStrTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract)
    (h_core : RgCoreContract) (h_anyhow : RgAnyhowContract)
    (h_usize : RgUsizeContract) :
    defs.convert.usize v
      ⦃ (res : CoreResult Usize AnyhowErr) =>
        match osStrToStrView v with
        | none => match res with | .Err _ => True | .Ok _ => False
        | some s =>
          match parseDecimalBytes s.val, res with
          | some n, .Ok u => n ≤ Usize.max ∧ u.val = n
          | some n, .Err _ => n > Usize.max
          | none, .Err _ => True
          | _, _ => False ⦄

recall convert.u64_spec (v : OsStrTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract)
    (h_core : RgCoreContract) (h_anyhow : RgAnyhowContract)
    (h_u64 : RgU64Contract) :
    defs.convert.u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        match osStrToStrView v with
        | none => match res with | .Err _ => True | .Ok _ => False
        | some s =>
          match parseDecimalBytes s.val, res with
          | some n, .Ok u => n ≤ U64.max ∧ u.val = n
          | some n, .Err _ => n > U64.max
          | none, .Err _ => True
          | _, _ => False ⦄

recall convert.human_readable_u64_spec (v : OsStrTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract)
    (h_anyhow : RgAnyhowContract) (h_cli : RgGrepCliContract) :
    defs.convert.human_readable_u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        match osStrToStrView v with
        | none => match res with | .Err _ => True | .Ok _ => False
        | some s =>
          match parseHumanSizePure s.val, res with
          | some n, .Ok u => n ≤ U64.max ∧ u.val = n
          | none, .Err _ => True
          | _, _ => False ⦄

recall convert.human_readable_usize_spec (v : OsStrTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract)
    (h_anyhow : RgAnyhowContract) (h_cli : RgGrepCliContract)
    (h_usize : RgUsizeContract) :
    defs.convert.human_readable_usize v
      ⦃ (res : CoreResult Usize AnyhowErr) =>
        match osStrToStrView v with
        | none => match res with | .Err _ => True | .Ok _ => False
        | some s =>
          match parseHumanSizePure s.val, res with
          | some n, .Ok u => n ≤ Usize.max ∧ u.val = n
          | some n, .Err _ => n > Usize.max
          | none, .Err _ => True
          | _, _ => False ⦄

recall hiargs.stats_spec (low : LowArgs) (h_prn : RgGrepPrinterContract) :
    hiargs.stats low ⦃ (result : Option PrinterStats) =>
      if wantsStats low then
        ∃ s : PrinterStats, freshStatsView = some s ∧ result = some s
      else
        result = none ⦄

recall hiargs.format_suggest_pcre2_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringFitsIsize (str ++ pcre2Banner))
    (h_alloc : RgAllocContract) :
    hiargs.format_suggest_pcre2 msg ⦃ (result : String) =>
      result = str ++ pcre2Banner ⦄

recall hiargs.suggest_pcre2_spec (msg : Str) :
    hiargs.suggest_pcre2 msg ⦃ (result : Option String) => result = none ⦄

recall hiargs.suggest_other_engine_spec (msg : String)
    (h_fit : StringFitsUsize msg) (h_alloc : RgAllocContract) :
    hiargs.suggest_other_engine msg ⦃ (result : String) => result = msg ⦄

recall hiargs.format_suggest_multiline_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringFitsIsize (str ++ multilineBanner))
    (h_alloc : RgAllocContract) :
    hiargs.format_suggest_multiline msg ⦃ (result : String) =>
      result = str ++ multilineBanner ⦄

recall hiargs.suggest_multiline_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : StringFitsIsize (msg ++ multilineBanner))
    (h_cont : RgStrContainsContract)
    (h_alloc : RgAllocContract) :
    hiargs.suggest_multiline msg ⦃ (result : String) =>
      result =
        if strContainsPure msg "the literal" && strContainsPure msg "not allowed"
        then msg ++ multilineBanner
        else msg ⦄

recall hiargs.format_suggest_text_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringFitsIsize (str ++ textBanner))
    (h_alloc : RgAllocContract) :
    hiargs.format_suggest_text msg ⦃ (result : String) =>
      result = str ++ textBanner ⦄

recall hiargs.suggest_text_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : StringFitsIsize (msg ++ textBanner))
    (h_nul : RgContainsBannedNulContract)
    (h_alloc : RgAllocContract) :
    hiargs.suggest_text msg ⦃ (result : String) =>
      ∀ s : Str, rgStrDeref msg ⦃ (s' : Str) => s' = s ⦄ →
        result = if containsBannedNulView s then msg ++ textBanner else msg ⦄

recall lowargs.Mode.update_spec (self newMode : Mode) :
    Mode.update self newMode ⦃ (result : Mode) => result = newMode ⦄

recall lowargs.ColorChoice.to_termcolor_spec (self : ColorChoice) :
    ColorChoice.to_termcolor self ⦃ (result : TermColorChoice) =>
      result = colorChoiceToTermcolor self ⦄

recall lowargs.ContextMode.set_before_spec
    (self : ContextMode) (lines : Usize) :
    ContextMode.set_before self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with before := some lines }) self ⦄

recall lowargs.ContextMode.set_after_spec
    (self : ContextMode) (lines : Usize) :
    ContextMode.set_after self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with after := some lines }) self ⦄

recall lowargs.ContextMode.set_both_spec
    (self : ContextMode) (lines : Usize) :
    ContextMode.set_both self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with both := some lines }) self ⦄

recall lowargs.ContextModeLimited.get_spec (self : ContextModeLimited) :
    ContextModeLimited.get self ⦃ (bef : Usize) (aft : Usize) =>
      (bef, aft) = contextModeGet self ⦄

recall lowargs.ContextSeparator.default_spec (h_bstr : RgBstrContract) :
    ctxSepDefault ⦃ (result : ContextSeparator) =>
      ∃ b : OwnedBString, result = some b ∧
        bstrBytesOf b = some (stringBytes "--") ⦄

recall lowargs.ContextSeparator.new_spec (os : OsStrTy)
    (h_std : RgStdContract)
    (h_bail : RgBailUtf8SepContract)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : RgBstrContract) :
    ContextSeparator.new os
      ⦃ (res : CoreResult ContextSeparator AnyhowErr) =>
        match osStrToStrView os, res with
        | some s, .Ok (some b) => bstrBytesOf b = some (unescapeBytesView s)
        | none, .Err _ => True
        | _, _ => False ⦄

recall lowargs.ContextSeparator.disabled_spec :
    ContextSeparator.disabled ⦃ (result : ContextSeparator) =>
      result = none ⦄

recall lowargs.ContextSeparator.into_bytes_spec (self : ContextSeparator)
    (h_alloc : RgAllocContract) :
    ContextSeparator.into_bytes self ⦃ (result : Option (alloc.vec.Vec U8)) =>
      match self, result with
      | none, none => True
      | some b, some v => bstrBytesOf b = some v.val
      | _, _ => False ⦄

recall lowargs.FieldContextSeparator.default_spec (h_bstr : RgBstrContract) :
    fieldCtxSepDefault ⦃ (result : FieldContextSeparator) =>
      bstrBytesOf result = some (stringBytes "-") ⦄

recall lowargs.FieldContextSeparator.new_spec (os : OsStrTy)
    (h_std : RgStdContract)
    (h_bail : RgBailUtf8SepContract)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : RgBstrContract) :
    FieldContextSeparator.new os
      ⦃ (res : CoreResult FieldContextSeparator AnyhowErr) =>
        sepFromOsStrPost os res ⦄

recall lowargs.FieldContextSeparator.into_bytes_spec
    (self : FieldContextSeparator) (h_alloc : RgAllocContract) :
    FieldContextSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      bstrBytesOf self = some result.val ⦄

recall lowargs.FieldMatchSeparator.default_spec (h_bstr : RgBstrContract) :
    fieldMatchSepDefault ⦃ (result : FieldMatchSeparator) =>
      bstrBytesOf result = some (stringBytes ":") ⦄

recall lowargs.FieldMatchSeparator.new_spec (os : OsStrTy)
    (h_std : RgStdContract)
    (h_bail : RgBailUtf8SepContract)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : RgBstrContract) :
    FieldMatchSeparator.new os
      ⦃ (res : CoreResult FieldMatchSeparator AnyhowErr) =>
        sepFromOsStrPost os res ⦄

recall lowargs.FieldMatchSeparator.into_bytes_spec
    (self : FieldMatchSeparator) (h_alloc : RgAllocContract) :
    FieldMatchSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      bstrBytesOf self = some result.val ⦄

recall lowargs.InputSource.is_stdin_spec (self : InputSource)
    (h_std : RgStdContract) :
    InputSource.is_stdin self ⦃ (result : Bool) =>
      result = inputSourceIsStdin self ⦄

recall lowargs.InputSource.flag_spec (self : InputSource) :
    InputSource.flag self ⦃ (result : Option Str) =>
      result = inputSourceFlag self ⦄

recall lowargs.InputSource.is_optional_flag_spec (self : InputSource) :
    InputSource.is_optional_flag self ⦃ (result : Bool) =>
      result = (inputSourceFlag self).isSome ⦄

recall lowargs.SortMode.supported_spec (self : SortMode)
    (h_bail : RgBailSortErrContract)
    (h_core : RgCoreContract)
    (h_std : RgStdContract) :
    SortMode.supported self
      ⦃ (res : CoreResult Unit AnyhowErr) =>
        if sortProbeSucceeds self.kind then res = .Ok ()
        else match res with | .Err _ => True | .Ok _ => False ⦄

end Specs.RgCorePure.Flags
