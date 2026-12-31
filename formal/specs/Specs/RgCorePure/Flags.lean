import Proofs.RgCorePure.Flags

open Aeneas Aeneas.Std Result
open rg rg.flags rg.flags.config rg.flags.defs rg.flags.defs.convert
open rg.flags.hiargs rg.flags.lowargs
open core.convert
open Specs.Utf8 Specs.PureCodecs Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Flags

recall config.parse_line_spec (env : RgEnv) (line_number : I32) (line : Slice U8)
    (args : alloc.vec.Vec OsStringTy) (errs : alloc.vec.Vec AnyhowErr)
    (h_args : let trimmed := trimUnicodeWsBytes line.val
      ¬ (trimmed.isEmpty || trimmed.head? == some 35#u8) →
      (env.platform = .unix ∨ utf8FirstError trimmed = none) →
      NativeGrowFitsIsize (args.val.length + 1) 24)
    (h_errs : let trimmed := trimUnicodeWsBytes line.val
      ¬ (trimmed.isEmpty || trimmed.head? == some 35#u8) →
      env.platform = .nonUnix → utf8FirstError trimmed ≠ none →
      NativeGrowFitsIsize (errs.val.length + 1) 16)
    (h_trim : RgTrimBytesContract)
    (h_b2os : BytesToOsStrModel env.platform env.osStrBytes env.utf8ErrValidUpTo
      bytes_to_os_str)
    (h_err : ErrLineModel env.utf8ErrValidUpTo env.anyhowTag err_line)
    (h_os : RgOsStrModel env) :
    config.parse_line line_number line args errs
      ⦃ (args' : alloc.vec.Vec OsStringTy) (errs' : alloc.vec.Vec AnyhowErr) =>
        let trimmed := trimUnicodeWsBytes line.val
        if trimmed.isEmpty || trimmed.head? == some 35#u8 then
          args' = args ∧ errs' = errs
        else
          match env.platform with
          | .unix =>
            ∃ os : OsStringTy, env.osStringBytes os = trimmed ∧
              args'.val = args.val ++ [os] ∧ errs' = errs
          | .nonUnix =>
            match utf8FirstError trimmed with
            | none =>
              ∃ os : OsStringTy, env.osStringBytes os = trimmed ∧
                args'.val = args.val ++ [os] ∧ errs' = errs
            | some k =>
              ∃ e : AnyhowErr, env.anyhowTag e = .configLine line_number k ∧
                args' = args ∧ errs'.val = errs.val ++ [e] ⦄

recall config.parse_reader_spec (env : RgEnv) {R : Type} (readInst : IoRead R)
    (rdr : R) (tr : R → ConfigReaderTrace) (btr : BufRdr R → ConfigReaderTrace)
    (h_adm : ConfigReaderAdmissible env.platform (tr rdr))
    (h_buf : BufReaderNewModel tr btr (rgBufReaderNew readInst))
    (h_read : ReadConfigLinesModel env.platform btr env.osStringBytes
      env.anyhowTag env.ioErrDesc (read_config_lines readInst))
    (h_anyhow : AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo) :
    config.parse_reader readInst rdr
      ⦃ (res : CoreResult
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) =>
        parseReaderPost env (tr rdr) res ⦄

recall config.parse_spec (env : RgEnv) {P : Type} (asRefInst : AsRef P FsPath)
    (path : P) (pBytes : List U8) (btr : BufRdr FsFile → ConfigReaderTrace)
    (h_asref : asRefInst.as_ref path ⦃ (p : FsPath) => env.pathBytes p = pBytes ⦄)
    (h_file : fileReaderAdmissible env pBytes)
    (h_open_err : ErrOpenFileModel env.pathBytes env.ioErrDesc env.anyhowTag
      err_open_file)
    (h_buf : BufReaderNewModel env.fileTrace btr (rgBufReaderNew fileReadInst))
    (h_read : ReadConfigLinesModel env.platform btr env.osStringBytes
      env.anyhowTag env.ioErrDesc (read_config_lines fileReadInst))
    (h_anyhow : AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo)
    (h_fs : RgFsEnvSortModel env) :
    config.parse asRefInst path
      ⦃ (res : CoreResult
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) =>
        parseFilePost env pBytes res ⦄

recall config.args_spec (env : RgEnv) (btr : BufRdr FsFile → ConfigReaderTrace)
    (h_env : configEnvFileAdmissible env)
    (h_open_err : ErrOpenFileModel env.pathBytes env.ioErrDesc env.anyhowTag
      err_open_file)
    (h_buf : BufReaderNewModel env.fileTrace btr (rgBufReaderNew fileReadInst))
    (h_read : ReadConfigLinesModel env.platform btr env.osStringBytes
      env.anyhowTag env.ioErrDesc (read_config_lines fileReadInst))
    (h_log_none : RgLogNoConfigEnvContract)
    (h_log_loaded : RgLogLoadedArgsContract)
    (h_emit_read : RgEmitReadErrContract)
    (h_emit_parse : RgEmitParseErrContract)
    (h_anyhow : AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo)
    (h_shared : RgSharedAsRefContract)
    (h_os : RgOsStrModel env)
    (h_path : RgPathModel env)
    (h_fs : RgFsEnvSortModel env) :
    config.args ⦃ (result : alloc.vec.Vec OsStringTy) =>
      result.val.map env.osStringBytes = configArgsExpectedBytes env ⦄

recall convert.str_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env) :
    defs.convert.str v
      ⦃ (res : CoreResult Str AnyhowErr) =>
        if utf8FirstError (env.osStrBytes v) = none then
          ∃ s : Str, res = .Ok s ∧ s.val = env.osStrBytes v
        else
          ∃ a : AnyhowErr, res = .Err a ∧
            env.anyhowTag a = .msg "value is not valid UTF-8" ⦄

recall convert.string_spec (env : RgEnv) (v : OsStringTy)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env) :
    defs.convert.string v
      ⦃ (res : CoreResult String AnyhowErr) =>
        match decodeUtf8Chars (env.osStringBytes v), res with
        | some cs, .Ok s => s = String.ofList cs
        | none, .Err a => env.anyhowTag a = .msg "value is not valid UTF-8"
        | _, _ => False ⦄

recall convert.usize_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_parse : StrParseStepModel (@rgStrParse))
    (h_ctx : RgCoreContextModel env)
    (h_usize : RgUsizeContract) :
    defs.convert.usize v
      ⦃ (res : CoreResult Usize AnyhowErr) =>
        convertNumericPost env v Usize.max (fun u => u.val) parseRustUintBytes
          "value is not a valid number" res ⦄

recall convert.u64_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_parse : StrParseStepModel (@rgStrParse))
    (h_ctx : RgCoreContextModel env)
    (h_u64 : RgU64Contract) :
    defs.convert.u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        convertNumericPost env v U64.max (fun u => u.val) parseRustUintBytes
          "value is not a valid number" res ⦄

recall convert.human_readable_u64_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_ctx : RgCoreContextModel env)
    (h_cli : RgGrepCliContract) :
    defs.convert.human_readable_u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        convertNumericPost env v U64.max (fun u => u.val) parseHumanSizeOpt
          "invalid size" res ⦄

recall convert.human_readable_usize_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_ctx : RgCoreContextModel env)
    (h_cli : RgGrepCliContract)
    (h_usize : RgUsizeContract) :
    defs.convert.human_readable_usize v
      ⦃ (res : CoreResult Usize AnyhowErr) =>
        if utf8FirstError (env.osStrBytes v) = none then
          match parseHumanSizeOpt (env.osStrBytes v), res with
          | some n, .Ok u => n ≤ Usize.max ∧ u.val = n
          | some n, .Err a => n > Usize.max ∧ env.anyhowTag a = .msg "size is too big"
          | none, .Err a => ∃ cause, env.anyhowTag a = .withContext "invalid size" cause
          | _, _ => False
        else
          match res with
          | .Err a => env.anyhowTag a = .msg "value is not valid UTF-8"
          | .Ok _ => False ⦄

recall hiargs.stats_spec (env : RgEnv) (low : LowArgs)
    (h_stats : StatsNewModel env.statsView rgStatsNew) :
    hiargs.stats low ⦃ (result : Option PrinterStats) =>
      if wantsStats low then
        ∃ s : PrinterStats, result = some s ∧ env.statsView s = StatsView.zero
      else
        result = none ⦄

recall hiargs.format_suggest_pcre2_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ pcre2Banner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_pcre2 msg ⦃ (result : String) =>
      formatSuggestPost pcre2Banner str result ⦄

recall hiargs.suggest_pcre2_spec (msg : Str) :
    hiargs.suggest_pcre2 msg ⦃ (result : Option String) => result = none ⦄

recall hiargs.suggest_other_engine_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_other_engine msg ⦃ (result : String) => result = msg ⦄

recall hiargs.format_suggest_multiline_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ multilineBanner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_multiline msg ⦃ (result : String) =>
      formatSuggestPost multilineBanner str result ⦄

recall hiargs.suggest_multiline_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : (strContainsPure msg "the literal" &&
      strContainsPure msg "not allowed") = true →
      StringGrowFitsIsize (msg ++ multilineBanner))
    (h_cont : RgStrContainsContract)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_multiline msg ⦃ (result : String) =>
      result =
        if strContainsPure msg "the literal" && strContainsPure msg "not allowed"
        then msg ++ multilineBanner
        else msg ⦄

recall hiargs.format_suggest_text_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ textBanner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_text msg ⦃ (result : String) =>
      formatSuggestPost textBanner str result ⦄

recall hiargs.suggest_text_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : strContainsPure msg bannedNulNeedle = true →
      StringGrowFitsIsize (msg ++ textBanner))
    (h_nul : RgContainsBannedNulContract)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_text msg ⦃ (result : String) =>
      result =
        if strContainsPure msg bannedNulNeedle then msg ++ textBanner
        else msg ⦄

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

recall lowargs.ContextSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    ctxSepDefault ⦃ (result : ContextSeparator) =>
      ∃ b : OwnedBString, result = some b ∧
        env.bstrBytes b = stringUtf8Bytes "--" ⦄

recall lowargs.ContextSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    ContextSeparator.new os
      ⦃ (res : CoreResult ContextSeparator AnyhowErr) =>
        match res with
        | .Ok (some b) => sepFromOsStrPost env os (.Ok b)
        | .Err a => sepFromOsStrPost env os (.Err a)
        | .Ok none => False ⦄

recall lowargs.ContextSeparator.disabled_spec :
    ContextSeparator.disabled ⦃ (result : ContextSeparator) =>
      result = none ⦄

recall lowargs.ContextSeparator.into_bytes_spec (env : RgEnv)
    (self : ContextSeparator)
    (h_fit : ∀ b, self = some b → (env.bstrBytes b).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    ContextSeparator.into_bytes self ⦃ (result : Option (alloc.vec.Vec U8)) =>
      match self, result with
      | none, none => True
      | some b, some v => v.val = env.bstrBytes b
      | _, _ => False ⦄

recall lowargs.FieldContextSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    fieldCtxSepDefault ⦃ (result : FieldContextSeparator) =>
      env.bstrBytes result = stringUtf8Bytes "-" ⦄

recall lowargs.FieldContextSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    FieldContextSeparator.new os
      ⦃ (res : CoreResult FieldContextSeparator AnyhowErr) =>
        sepFromOsStrPost env os res ⦄

recall lowargs.FieldContextSeparator.into_bytes_spec (env : RgEnv)
    (self : FieldContextSeparator)
    (h_fit : (env.bstrBytes self).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    FieldContextSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      result.val = env.bstrBytes self ⦄

recall lowargs.FieldMatchSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    fieldMatchSepDefault ⦃ (result : FieldMatchSeparator) =>
      env.bstrBytes result = stringUtf8Bytes ":" ⦄

recall lowargs.FieldMatchSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    FieldMatchSeparator.new os
      ⦃ (res : CoreResult FieldMatchSeparator AnyhowErr) =>
        sepFromOsStrPost env os res ⦄

recall lowargs.FieldMatchSeparator.into_bytes_spec (env : RgEnv)
    (self : FieldMatchSeparator)
    (h_fit : (env.bstrBytes self).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    FieldMatchSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      result.val = env.bstrBytes self ⦄

recall lowargs.InputSource.is_stdin_spec (env : RgEnv) (self : InputSource)
    (h_os : RgOsStrModel env) (h_path : RgPathModel env) :
    InputSource.is_stdin self ⦃ (result : Bool) =>
      result = inputSourceIsStdin env self ⦄

recall lowargs.InputSource.flag_spec (self : InputSource) :
    InputSource.flag self ⦃ (result : Option Str) =>
      result = inputSourceFlag self ⦄

recall lowargs.InputSource.is_optional_flag_spec (self : InputSource) :
    InputSource.is_optional_flag self ⦃ (result : Bool) =>
      result = (inputSourceFlag self).isSome ⦄

recall lowargs.SortMode.supported_spec (env : RgEnv) (self : SortMode)
    (h_bail : BailSortErrModel env.ioErrDesc env.anyhowTag bail_sort_err)
    (h_and : ResAndThenModel (@rgResAndThen))
    (h_path : RgPathModel env)
    (h_fs : RgFsEnvSortModel env) :
    SortMode.supported self
      ⦃ (res : CoreResult Unit AnyhowErr) =>
        match sortProbeOutcome env self.kind, res with
        | .Ok (), .Ok () => True
        | .Err ioErr, .Err a =>
          env.anyhowTag a = .sortUnsupported (sortErrPrefix self.kind) ioErr
        | _, _ => False ⦄

end Specs.RgCorePure.Flags
