import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Flag Configuration, Conversion, Suggestion & LowArgs Specifications (`rg::flags`)

Pure return-value specifications for `flags::config`, `flags::defs::convert`,
`flags::hiargs`, and `flags::lowargs`. Diagnostic logging and stderr error
emission hooks (`log_no_config_env`, `log_loaded_args`, `emit_read_err`,
`emit_parse_err`) are scoped to the non-broken-pipe stderr domain; broken-pipe
exits and global `ERRORED` side-effects occur inside those opaque `Result Unit`
hooks and are outside the pure functional return postconditions.
-/

open Aeneas Aeneas.Std Result
open rg rg.flags.config rg.flags.defs.convert rg.flags.hiargs rg.flags.lowargs
open core.convert
open Specs.Defs.RgCorePure

namespace rg.flags

-- ============================================================================
-- flags::config (parse_line, parse_reader, parse, args)
-- ============================================================================

/-- **Spec theorem for `rg::flags::config::parse_line`**

Trims ASCII whitespace from `line`; leaves `(args, errs)` unchanged on empty
or `#`-comment lines (leading byte `35`), and otherwise converts the trimmed
bytes via the platform-dependent `bytes_to_os_str` helper (preserving arbitrary
non-UTF-8 bytes such as `0xFF` verbatim on Unix, and returning a UTF-8 error on
non-Unix platforms), appending the resulting `OsString` to `args` or the
formatted `err_line` diagnostic to `errs` while preserving all prior elements.
Guarded by Rust byte-capacity limits (`VecPushFitsIsize`).
Claim: `conditional` on `h_args`, `h_errs`, `h_trim`, `h_b2os`, `h_err`, and
`h_std`. -/
@[step]
theorem config.parse_line_spec (line_number : I32) (line : Slice U8)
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
            | none => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::parse_reader`**

Wraps a bounded reader `rdr` (`readerIsBounded readInst rdr`) in a `BufReader`
and invokes `read_config_lines` from empty `(args, errs)` vectors, returning
`Ok (outArgs, outErrs)` iff `read_config_lines` ends with `Ok ()` and `Err _`
iff it returns an I/O error.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`rg::flags::config::read_config_lines`; assumed contracts: `h_bounded`,
`h_read`, `h_alloc`, `h_anyhow`). -/
@[step]
theorem config.parse_reader_spec {R : Type _} (readInst : IoRead R) (rdr : R)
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
        | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::parse`**

Resolves `path` via `asRefInst`, opens the file, and delegates to
`parse_reader` on a bounded config file (`fileReaderIsBounded`), exhaustively
returning `Ok (outArgs, outErrs)` on clean open+read or `Err _` on open/read
I/O failure.
Claim: `conditional` on `h_asref`, `h_file`, `h_open_err`, `h_read`, `h_alloc`,
`h_anyhow`, and `h_std`. -/
@[step]
theorem config.parse_spec {P : Type _} (asRefInst : AsRef P FsPath) (path : P)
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
          | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::args`**

Reads `RIPGREP_CONFIG_PATH`; returns an empty `Vec` if unset, empty, or
unreadable, and otherwise parses the bounded config file and returns the exact
accumulated `configArgsExpected` vector. Scoped to non-broken-pipe stderr for
diagnostic/error emission hooks.
Claim: `conditional` on `h_env`, `h_open_err`, `h_read`, `h_log_none`,
`h_log_loaded`, `h_emit_read`, `h_emit_parse`, `h_alloc`, `h_anyhow`,
`h_shared`, and `h_std`. -/
@[step]
theorem config.args_spec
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
      result = configArgsExpected ⦄ := by
  sorry

-- ============================================================================
-- flags::defs::convert (str, string, usize, u64, human_readable_{u64,usize})
-- ============================================================================

/-- **Spec theorem for `rg::flags::defs::convert::str`**

Converts `v : OsStr` to `Str` via `OsStr::to_str`, exhaustively returning
`Ok s` iff `osStrToStrView v = some s` and `Err _` iff `v` is non-UTF-8.
Claim: `conditional` on `h_err` and `h_std`. -/
@[step]
theorem defs.convert.str_spec (v : OsStrTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract) :
    defs.convert.str v
      ⦃ (res : CoreResult Str AnyhowErr) =>
        match osStrToStrView v, res with
        | some s, .Ok s' => s' = s
        | none, .Err _ => True
        | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::string`**

Converts `v : OsString` to `String` via `OsString::into_string`, exhaustively
returning `Ok s` iff `osStringIntoStrView v = some s` and `Err _` iff `v` is
non-UTF-8.
Claim: `conditional` on `h_err` and `h_std`. -/
@[step]
theorem defs.convert.string_spec (v : OsStringTy)
    (h_err : RgErrMsgContract) (h_std : RgStdContract) :
    defs.convert.string v
      ⦃ (res : CoreResult String AnyhowErr) =>
        match osStringIntoStrView v, res with
        | some s, .Ok s' => s' = s
        | none, .Err _ => True
        | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::usize`**

Parses `v` as UTF-8 and unsigned base-10 `Usize`, exhaustively returning
`Ok u` with `u.val = n` iff `v` is valid UTF-8 denoting decimal `n ≤ Usize.max`,
and `Err _` otherwise.
Claim: `conditional` on `h_err`, `h_std`, `h_core`, `h_anyhow`, and `h_usize`. -/
@[step]
theorem defs.convert.usize_spec (v : OsStrTy)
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
          | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::u64`**

Parses `v` as UTF-8 and unsigned base-10 `U64`, exhaustively returning `Ok u`
with `u.val = n` iff `v` is valid UTF-8 denoting decimal `n ≤ U64.max`, and
`Err _` otherwise.
Claim: `conditional` on `h_err`, `h_std`, `h_core`, `h_anyhow`, and `h_u64`. -/
@[step]
theorem defs.convert.u64_spec (v : OsStrTy)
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
          | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_u64`**

Parses `v` as UTF-8 and via `grep_cli::human::parse_human_readable_size`
(`parseHumanSizePure`), exhaustively returning `Ok u` with `u.val = n` iff the
size specification is valid and fits in `U64`, and `Err _` otherwise.
Claim: `conditional` on `h_err`, `h_std`, `h_anyhow`, and `h_cli`. -/
@[step]
theorem defs.convert.human_readable_u64_spec (v : OsStrTy)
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
          | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_usize`**

Parses `v` via `human_readable_u64` and narrows via `usize::try_from`,
exhaustively returning `Ok u` with `u.val = n` iff `parseHumanSizePure`
succeeds with `n ≤ Usize.max`, and `Err _` otherwise (including narrowing
overflow above `usize::MAX`).
Claim: `conditional` on `h_err`, `h_std`, `h_anyhow`, `h_cli`, and `h_usize`. -/
@[step]
theorem defs.convert.human_readable_usize_spec (v : OsStrTy)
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
          | _, _ => False ⦄ := by
  sorry

-- ============================================================================
-- flags::hiargs (stats, format_suggest_*, suggest_*)
-- ============================================================================

/-- **Spec theorem for `rg::flags::hiargs::stats`**

Returns `some fresh` (matching `freshStatsView`, i.e., `Stats::new()`) iff
`wantsStats low = true`, and `none` otherwise.
Claim: `conditional` on `h_prn` (`grep_printer::stats::Stats::new`). -/
@[step]
theorem hiargs.stats_spec (low : LowArgs) (h_prn : RgGrepPrinterContract) :
    hiargs.stats low ⦃ (result : Option PrinterStats) =>
      if wantsStats low then
        ∃ s : PrinterStats, freshStatsView = some s ∧ result = some s
      else
        result = none ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_pcre2`**

Returns `str ++ pcre2Banner` for valid UTF-8 `msg` whose concatenated byte
length fits within `isize::MAX`.
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_alloc`. -/
@[step]
theorem hiargs.format_suggest_pcre2_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringFitsIsize (str ++ pcre2Banner))
    (h_alloc : RgAllocContract) :
    hiargs.format_suggest_pcre2 msg ⦃ (result : String) =>
      result = str ++ pcre2Banner ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_pcre2`**

In this default (non-PCRE2) build, always returns `none`.
Claim: `exact`. -/
@[step]
theorem hiargs.suggest_pcre2_spec (msg : Str) :
    hiargs.suggest_pcre2 msg ⦃ (result : Option String) => result = none ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_other_engine`**

In this default (non-PCRE2) build, dereferences `msg` and returns `msg`
unchanged for representable strings (`StringFitsUsize msg`).
Claim: `conditional` on `h_fit` and `h_alloc` (`String::deref`). -/
@[step]
theorem hiargs.suggest_other_engine_spec (msg : String)
    (h_fit : StringFitsUsize msg) (h_alloc : RgAllocContract) :
    hiargs.suggest_other_engine msg ⦃ (result : String) => result = msg ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_multiline`**

Returns `str ++ multilineBanner` for valid UTF-8 `msg` whose concatenated byte
length fits within `isize::MAX`.
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_alloc`. -/
@[step]
theorem hiargs.format_suggest_multiline_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringFitsIsize (str ++ multilineBanner))
    (h_alloc : RgAllocContract) :
    hiargs.format_suggest_multiline msg ⦃ (result : String) =>
      result = str ++ multilineBanner ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_multiline`**

Appends `multilineBanner` iff `msg` contains both `"the literal"` and
`"not allowed"` (`strContainsPure`); otherwise returns `msg` unchanged.
Claim: `conditional` on `h_fit`, `h_out`, `h_cont`, and `h_alloc`. -/
@[step]
theorem hiargs.suggest_multiline_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : StringFitsIsize (msg ++ multilineBanner))
    (h_cont : RgStrContainsContract)
    (h_alloc : RgAllocContract) :
    hiargs.suggest_multiline msg ⦃ (result : String) =>
      result =
        if strContainsPure msg "the literal" && strContainsPure msg "not allowed"
        then msg ++ multilineBanner
        else msg ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_text`**

Returns `str ++ textBanner` for valid UTF-8 `msg` whose concatenated byte
length fits within `isize::MAX`.
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_alloc`. -/
@[step]
theorem hiargs.format_suggest_text_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringFitsIsize (str ++ textBanner))
    (h_alloc : RgAllocContract) :
    hiargs.format_suggest_text msg ⦃ (result : String) =>
      result = str ++ textBanner ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_text`**

Appends `textBanner` iff `contains_banned_nul_msg` returns `true` on `msg`'s
dereferenced `Str`; otherwise returns `msg` unchanged.
Claim: `conditional` on `h_fit`, `h_out`, `h_nul`, and `h_alloc`. -/
@[step]
theorem hiargs.suggest_text_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : StringFitsIsize (msg ++ textBanner))
    (h_nul : RgContainsBannedNulContract)
    (h_alloc : RgAllocContract) :
    hiargs.suggest_text msg ⦃ (result : String) =>
      ∀ s : Str, rgStrDeref msg ⦃ (s' : Str) => s' = s ⦄ →
        result = if containsBannedNulView s then msg ++ textBanner else msg ⦄ := by
  sorry

-- ============================================================================
-- flags::lowargs (Mode, ColorChoice, ContextMode*, *Separator, InputSource, SortMode)
-- ============================================================================

/-- **Spec theorem for `Mode::update`**

Replaces the current mode with `newMode` across all arms.
Note (upstream doc-vs-code quirk): the upstream Rust doc comment states that a
search mode does not override a non-search mode (`--files -l`), whereas the
upstream Rust implementation re-matches `self` in the non-search arm and
unconditionally returns `newMode`; this theorem specifies the exact upstream
implementation behavior.
Claim: `exact`. -/
@[step]
theorem lowargs.Mode.update_spec (self newMode : Mode) :
    Mode.update self newMode ⦃ (result : Mode) => result = newMode ⦄ := by
  sorry

/-- **Spec theorem for `ColorChoice::to_termcolor`**

Exact bijection to `termcolor::ColorChoice` (`Ansi` maps to `AlwaysAnsi`).
Claim: `exact`. -/
@[step]
theorem lowargs.ColorChoice.to_termcolor_spec (self : ColorChoice) :
    ColorChoice.to_termcolor self ⦃ (result : TermColorChoice) =>
      result = colorChoiceToTermcolor self ⦄ := by
  sorry

/-- **Spec theorem for `ContextMode::set_before`**

Updates `before := some lines` via `contextModeUpdate` (transitioning
`Passthru` into `Limited` with empty remaining fields).
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_before_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_before self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with before := some lines }) self ⦄ := by
  sorry

/-- **Spec theorem for `ContextMode::set_after`**

Updates `after := some lines` via `contextModeUpdate`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_after_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_after self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with after := some lines }) self ⦄ := by
  sorry

/-- **Spec theorem for `ContextMode::set_both`**

Updates `both := some lines` via `contextModeUpdate`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_both_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_both self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with both := some lines }) self ⦄ := by
  sorry

/-- **Spec theorem for `ContextModeLimited::get`**

Computes the effective `(before, after)` pair via `contextModeGet self`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextModeLimited.get_spec (self : ContextModeLimited) :
    ContextModeLimited.get self ⦃ (bef : Usize) (aft : Usize) =>
      (bef, aft) = contextModeGet self ⦄ := by
  sorry

/-- **Spec theorem for `ContextSeparator::default`**

Returns `some b` whose byte content (`bstrBytesOf b`) is exactly `"--"`.
Claim: `conditional` on `h_bstr` (`BString::from<&str>`). -/
@[step]
theorem lowargs.ContextSeparator.default_spec (h_bstr : RgBstrContract) :
    ctxSepDefault ⦃ (result : ContextSeparator) =>
      ∃ b : OwnedBString, result = some b ∧
        bstrBytesOf b = some (stringBytes "--") ⦄ := by
  sorry

/-- **Spec theorem for `ContextSeparator::new`**

Validates UTF-8 on `os`, unescapes bytes, and wraps the decoded `BString` in
`Ok (some b)` matching `sepFromOsStrPost`; returns `Err _` on non-UTF-8 `os`.
Claim: `conditional` on `h_std`, `h_bail`, `h_unesc`, and `h_bstr`. -/
@[step]
theorem lowargs.ContextSeparator.new_spec (os : OsStrTy)
    (h_std : RgStdContract)
    (h_bail : RgBailUtf8SepContract)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : RgBstrContract) :
    ContextSeparator.new os
      ⦃ (res : CoreResult ContextSeparator AnyhowErr) =>
        match osStrToStrView os, res with
        | some s, .Ok (some b) => bstrBytesOf b = some (unescapeBytesView s)
        | none, .Err _ => True
        | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `ContextSeparator::disabled`**

Returns `none` (no context separator).
Claim: `exact`. -/
@[step]
theorem lowargs.ContextSeparator.disabled_spec :
    ContextSeparator.disabled ⦃ (result : ContextSeparator) =>
      result = none ⦄ := by
  sorry

/-- **Spec theorem for `ContextSeparator::into_bytes`**

Returns `none` when disabled (`self = none`), and `some v` with exact
byte-for-byte recovery (`bstrBytesOf b = some v.val`) when `self = some b`
(including empty enabled separators).
Claim: `conditional` on `h_alloc` (`Vec<u8>::from(BString)`). -/
@[step]
theorem lowargs.ContextSeparator.into_bytes_spec (self : ContextSeparator)
    (h_alloc : RgAllocContract) :
    ContextSeparator.into_bytes self ⦃ (result : Option (alloc.vec.Vec U8)) =>
      match self, result with
      | none, none => True
      | some b, some v => bstrBytesOf b = some v.val
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::default`**

Converts `"-"` to a `BString` with exact bytes `stringBytes "-"`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; assumed contract: `RgBstrContract`). -/
@[step]
theorem lowargs.FieldContextSeparator.default_spec (h_bstr : RgBstrContract) :
    fieldCtxSepDefault ⦃ (result : FieldContextSeparator) =>
      bstrBytesOf result = some (stringBytes "-") ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes into a `FieldContextSeparator`
satisfying `sepFromOsStrPost`.
Claim: `conditional` on `h_std`, `h_bail`, `h_unesc`, and `h_bstr`. -/
@[step]
theorem lowargs.FieldContextSeparator.new_spec (os : OsStrTy)
    (h_std : RgStdContract)
    (h_bail : RgBailUtf8SepContract)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : RgBstrContract) :
    FieldContextSeparator.new os
      ⦃ (res : CoreResult FieldContextSeparator AnyhowErr) =>
        sepFromOsStrPost os res ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::into_bytes`**

Recovers the exact byte vector of `self` via `Vec<u8>::from(BString)`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc::vec::Vec<u8>::from<BString>`; assumed contract: `RgAllocContract`). -/
@[step]
theorem lowargs.FieldContextSeparator.into_bytes_spec
    (self : FieldContextSeparator) (h_alloc : RgAllocContract) :
    FieldContextSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      bstrBytesOf self = some result.val ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::default`**

Converts `":"` to a `BString` with exact bytes `stringBytes ":"`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; assumed contract: `RgBstrContract`). -/
@[step]
theorem lowargs.FieldMatchSeparator.default_spec (h_bstr : RgBstrContract) :
    fieldMatchSepDefault ⦃ (result : FieldMatchSeparator) =>
      bstrBytesOf result = some (stringBytes ":") ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes into a `FieldMatchSeparator`
satisfying `sepFromOsStrPost`.
Claim: `conditional` on `h_std`, `h_bail`, `h_unesc`, and `h_bstr`. -/
@[step]
theorem lowargs.FieldMatchSeparator.new_spec (os : OsStrTy)
    (h_std : RgStdContract)
    (h_bail : RgBailUtf8SepContract)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : RgBstrContract) :
    FieldMatchSeparator.new os
      ⦃ (res : CoreResult FieldMatchSeparator AnyhowErr) =>
        sepFromOsStrPost os res ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::into_bytes`**

Recovers the exact byte vector of `self` via `Vec<u8>::from(BString)`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc::vec::Vec<u8>::from<BString>`; assumed contract: `RgAllocContract`). -/
@[step]
theorem lowargs.FieldMatchSeparator.into_bytes_spec
    (self : FieldMatchSeparator) (h_alloc : RgAllocContract) :
    FieldMatchSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      bstrBytesOf self = some result.val ⦄ := by
  sorry

/-- **Spec theorem for `InputSource::is_stdin`**

Returns `inputSourceIsStdin self` (true iff the positional `OsString` or
line/NUL-terminated `PathBuf` equals `"-"`).
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.InputSource.is_stdin_spec (self : InputSource)
    (h_std : RgStdContract) :
    InputSource.is_stdin self ⦃ (result : Bool) =>
      result = inputSourceIsStdin self ⦄ := by
  sorry

/-- **Spec theorem for `InputSource::flag`**

Returns `inputSourceFlag self` (`none`, `some "--in"`, or `some "--in0"`).
Claim: `exact`. -/
@[step]
theorem lowargs.InputSource.flag_spec (self : InputSource) :
    InputSource.flag self ⦃ (result : Option Str) =>
      result = inputSourceFlag self ⦄ := by
  sorry

/-- **Spec theorem for `InputSource::is_optional_flag`**

Returns `(inputSourceFlag self).isSome` (`false` for `PositionalArgument`,
`true` for `--in` and `--in0`).
Claim: `exact`. -/
@[step]
theorem lowargs.InputSource.is_optional_flag_spec (self : InputSource) :
    InputSource.is_optional_flag self ⦃ (result : Bool) =>
      result = (inputSourceFlag self).isSome ⦄ := by
  sorry

/-- **Spec theorem for `SortMode::supported`**

Independent of `self.reverse`: returns `Ok ()` iff `sortProbeSucceeds self.kind`
holds (always true for `SortModeKind::Path`, and true for `LastModified` /
`LastAccessed` / `Created` iff `current_exe`, `Path::metadata`, and the
respective timestamp query all succeed), and `Err _` otherwise.
Claim: `conditional` on `h_bail`, `h_core`, and `h_std`. -/
@[step]
theorem lowargs.SortMode.supported_spec (self : SortMode)
    (h_bail : RgBailSortErrContract)
    (h_core : RgCoreContract)
    (h_std : RgStdContract) :
    SortMode.supported self
      ⦃ (res : CoreResult Unit AnyhowErr) =>
        if sortProbeSucceeds self.kind then res = .Ok ()
        else match res with | .Err _ => True | .Ok _ => False ⦄ := by
  sorry

end rg.flags
