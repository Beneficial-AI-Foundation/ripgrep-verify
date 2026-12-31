import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Flag Configuration, Conversion, Suggestion & LowArgs Specifications (`rg::flags`)

Pure return-value specifications for `flags::config`, `flags::defs::convert`,
`flags::hiargs`, and `flags::lowargs`.

## Stderr Emission & Logging Domain
Pure return-value assumptions for `emit_read_err`, `emit_parse_err`
(`message!`), `log_no_config_env`, and `log_loaded_args` (`log::debug!`) are
scoped strictly to **disabled emission OR successful stderr writes** (excluding
BOTH `BrokenPipe` `std::process::exit(0)` and other write-error
`std::process::exit(2)` exits of `eprintln_locked!`). Both `emit_read_err` and
`emit_parse_err` invoke `message!`, which does NOT set global `ERRORED` (only
`haystack`'s `err_message!` marks `ERRORED`).

## Deferred Trait Entry Points (`AR-0053`)
The `Default` trait implementations for composite/derived types (`Mode::default`,
`ContextMode::default`, `LowArgs::default`, etc.) and `Display` formatting
(`InputSource::fmt`, which depends on erased `core::fmt::Formatter`) are
outside the 55-theorem `RgCorePure` specification surface and remain explicitly
deferred alongside the six `format!`-dependent `version` helpers and six
global `AtomicBool` switches.
-/

open Aeneas Aeneas.Std Result
open rg rg.flags.config rg.flags.defs.convert rg.flags.hiargs rg.flags.lowargs
open core.convert
open Specs.Utf8 Specs.PureCodecs Specs.Defs.RgCorePure

namespace rg.flags

-- ============================================================================
-- flags::config (parse_line, parse_reader, parse, args)
-- ============================================================================

/-- **Spec theorem for `rg::flags::config::parse_line`**

Trims leading and trailing Unicode `White_Space` via `trim_bytes`
(`trimUnicodeWsBytes`, matching pinned `bstr 1.14.0`). Leaves `(args, errs)`
unchanged on empty or `#`-comment lines (leading byte `35`). Otherwise converts
the trimmed bytes via the platform-dependent `bytes_to_os_str` helper
(`BytesToOsStrModel`):
- On `TargetPlatform.unix`: preserves arbitrary trimmed bytes verbatim
  (including non-UTF-8 bytes such as `0xFF`, matching `config.rs::tests::error`
  `#[cfg(unix)]`), appending an `OsString` with `env.osStringBytes os = trimmed`
  to `args`.
- On `TargetPlatform.nonUnix`: accepts valid RFC 3629 UTF-8 into `args` and
  appends an error with provenance `.configLine line_number k` (where
  `utf8FirstError trimmed = some k`) to `errs` on invalid UTF-8 (matching
  `config.rs::tests::error` `#[cfg(not(unix))]`).

Amortized growth bounds (`h_args`, `h_errs`) are guarded strictly on the
pushing branches.
Claim: `conditional` on `h_args`, `h_errs`, `h_trim` (`RgTrimBytesContract`),
`h_b2os` (`BytesToOsStrModel`), `h_err` (`ErrLineModel`), and `h_os`
(`RgOsStrModel env`). -/
@[step]
theorem config.parse_line_spec (env : RgEnv) (line_number : I32) (line : Slice U8)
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
                args' = args ∧ errs'.val = errs.val ++ [e] ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::parse_reader`**

Wraps a reader `rdr : R` (quantified over `R : Type`, matching the universe of
`BufReaderNewModel` and `ReadConfigLinesModel`) whose finite trace `tr rdr`
satisfies `ConfigReaderAdmissible env.platform` in a `BufReader` and invokes
`read_config_lines`, returning `Ok (a, e)` matching ordered `foldConfigLines`
accumulation when `tailErr = none`, or `Err aerr` with provenance
`.fromIo errDesc` when `tailErr = some errDesc`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`rg::flags::config::read_config_lines`; assumed contracts: `h_adm`, `h_buf`,
`h_read`, and `h_anyhow`). -/
@[step]
theorem config.parse_reader_spec (env : RgEnv) {R : Type} (readInst : IoRead R)
    (rdr : R) (tr : R → ConfigReaderTrace) (btr : BufRdr R → ConfigReaderTrace)
    (h_adm : ConfigReaderAdmissible env.platform (tr rdr))
    (h_buf : BufReaderNewModel tr btr (rgBufReaderNew readInst))
    (h_read : ReadConfigLinesModel env.platform btr env.osStringBytes
      env.anyhowTag env.ioErrDesc (read_config_lines readInst))
    (h_anyhow : AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo) :
    config.parse_reader readInst rdr
      ⦃ (res : CoreResult
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) =>
        parseReaderPost env (tr rdr) res ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::parse`**

Resolves `path : P` via `asRefInst`, opens the file on `pBytes`, and delegates
to `parse_reader` when open succeeds (under `fileReaderAdmissible env pBytes`),
or returns `Err aerr` with provenance `.openFile pBytes ioErr` when open fails.
Claim: `conditional` on `h_asref`, `h_file`, `h_open_err` (`ErrOpenFileModel`),
`h_buf` (`BufReaderNewModel`), `h_read` (`ReadConfigLinesModel`), `h_anyhow`
(`AnyhowFromIoModel`), and `h_fs` (`RgFsEnvSortModel env`). -/
@[step]
theorem config.parse_spec (env : RgEnv) {P : Type} (asRefInst : AsRef P FsPath)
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
        parseFilePost env pBytes res ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::args`**

Reads `RIPGREP_CONFIG_PATH`; returns an empty `Vec` if unset, empty, or
unreadable, and otherwise parses the admissible config file (guarded strictly
on non-empty paths via `configEnvFileAdmissible`) and returns arguments whose
byte sequences equal `configArgsExpectedBytes env`. Scoped to disabled emission
or successful stderr writes for `emit_read_err`/`emit_parse_err` (`message!`,
does NOT set `ERRORED`, excluding both `exit(0)` and `exit(2)`).
Claim: `conditional` on `h_env`, `h_open_err`, `h_buf`, `h_read`,
`h_log_none`, `h_log_loaded`, `h_emit_read`, `h_emit_parse`, `h_anyhow`,
`h_shared`, `h_os`, `h_path`, and `h_fs`. -/
@[step]
theorem config.args_spec (env : RgEnv) (btr : BufRdr FsFile → ConfigReaderTrace)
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
      result.val.map env.osStringBytes = configArgsExpectedBytes env ⦄ := by
  sorry

-- ============================================================================
-- flags::defs::convert (str, string, usize, u64, human_readable_{u64,usize})
-- ============================================================================

/-- **Spec theorem for `rg::flags::defs::convert::str`**

Converts `v : OsStr` to `Str` via `OsStr::to_str`, returning `Ok s` with
`s.val = env.osStrBytes v` iff `utf8FirstError (env.osStrBytes v) = none`, and
`Err a` with provenance `.msg "value is not valid UTF-8"` otherwise.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `OsStr::to_str` and
`err_msg`; wraps `none` in `Err (err_msg "value is not valid UTF-8")`; assumed
contracts: `h_fit`, `h_err`, and `h_os`). -/
@[step]
theorem defs.convert.str_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env) :
    defs.convert.str v
      ⦃ (res : CoreResult Str AnyhowErr) =>
        if utf8FirstError (env.osStrBytes v) = none then
          ∃ s : Str, res = .Ok s ∧ s.val = env.osStrBytes v
        else
          ∃ a : AnyhowErr, res = .Err a ∧
            env.anyhowTag a = .msg "value is not valid UTF-8" ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::string`**

Converts `v : OsString` to `String` via `OsString::into_string`, returning
`Ok s` matching `decodeUtf8Chars (env.osStringBytes v)` iff valid RFC 3629
UTF-8, and `Err a` with provenance `.msg "value is not valid UTF-8"` otherwise.
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`OsString::into_string` and `err_msg`; wraps `Err _` in
`Err (err_msg "value is not valid UTF-8")`; assumed contracts: `h_err` and
`h_os`). -/
@[step]
theorem defs.convert.string_spec (env : RgEnv) (v : OsStringTy)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env) :
    defs.convert.string v
      ⦃ (res : CoreResult String AnyhowErr) =>
        match decodeUtf8Chars (env.osStringBytes v), res with
        | some cs, .Ok s => s = String.ofList cs
        | none, .Err a => env.anyhowTag a = .msg "value is not valid UTF-8"
        | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::usize`**

Parses `v` as UTF-8 and unsigned Rust `usize` (`parseRustUintBytes`, accepting
an optional leading `'+'`), returning `Ok u` with `u.val = n` iff valid and
`n ≤ Usize.max`, or `Err a` preserving either `"value is not valid UTF-8"` or
context `"value is not a valid number"` with underlying cause.
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_parse` (`StrParseStepModel` from `ext-rg-core`),
`h_ctx` (`RgCoreContextModel env` from `ext-rg-core`), and `h_usize`
(`RgUsizeContract`). -/
@[step]
theorem defs.convert.usize_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_parse : StrParseStepModel (@rgStrParse))
    (h_ctx : RgCoreContextModel env)
    (h_usize : RgUsizeContract) :
    defs.convert.usize v
      ⦃ (res : CoreResult Usize AnyhowErr) =>
        convertNumericPost env v Usize.max (fun u => u.val) parseRustUintBytes
          "value is not a valid number" res ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::u64`**

Parses `v` as UTF-8 and unsigned Rust `u64` (`parseRustUintBytes`, accepting an
optional leading `'+'`), returning `Ok u` with `u.val = n` iff valid and
`n ≤ U64.max`, or `Err a` preserving either `"value is not valid UTF-8"` or
context `"value is not a valid number"` with underlying cause.
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_parse` (`StrParseStepModel` from `ext-rg-core`),
`h_ctx` (`RgCoreContextModel env` from `ext-rg-core`), and `h_u64`
(`RgU64Contract`). -/
@[step]
theorem defs.convert.u64_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_parse : StrParseStepModel (@rgStrParse))
    (h_ctx : RgCoreContextModel env)
    (h_u64 : RgU64Contract) :
    defs.convert.u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        convertNumericPost env v U64.max (fun u => u.val) parseRustUintBytes
          "value is not a valid number" res ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_u64`**

Parses `v` as UTF-8 and via `grep_cli::human::parse_human_readable_size`
(`Specs.PureCodecs.parseHumanSizeOpt`, digit-only prefix without leading `'+'`),
returning `Ok u` with `u.val = n` iff valid and `n ≤ U64.max`, or `Err a`
preserving either `"value is not valid UTF-8"` or context `"invalid size"` with
underlying cause.
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_ctx` (`RgCoreContextModel env` from `ext-rg-core`),
and `h_cli` (`RgGrepCliContract`). -/
@[step]
theorem defs.convert.human_readable_u64_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_ctx : RgCoreContextModel env)
    (h_cli : RgGrepCliContract) :
    defs.convert.human_readable_u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        convertNumericPost env v U64.max (fun u => u.val) parseHumanSizeOpt
          "invalid size" res ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_usize`**

Parses `v` via `human_readable_u64` (`Specs.PureCodecs.parseHumanSizeOpt`) and
narrows via `usize::try_from`, returning `Ok u` with `u.val = n` iff valid with
`n ≤ Usize.max`, and distinguishing all three rejection causes: non-UTF-8
(`"value is not valid UTF-8"`), invalid/u64-overflowing size (context
`"invalid size"`), and narrowing overflow (`"size is too big"`).
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_ctx` (`RgCoreContextModel env` from `ext-rg-core`),
`h_cli` (`RgGrepCliContract`), and `h_usize` (`RgUsizeContract`). -/
@[step]
theorem defs.convert.human_readable_usize_spec (env : RgEnv) (v : OsStrTy)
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
          | .Ok _ => False ⦄ := by
  sorry

-- ============================================================================
-- flags::hiargs (stats, format_suggest_*, suggest_*)
-- ============================================================================

/-- **Spec theorem for `rg::flags::hiargs::stats`**

Returns `some s` with all-zero counters (`env.statsView s = StatsView.zero`)
iff `wantsStats low = true`, and `none` otherwise.
Claim: `conditional` on `h_stats` (`StatsNewModel` from `ext-rg-grep_printer`). -/
@[step]
theorem hiargs.stats_spec (env : RgEnv) (low : LowArgs)
    (h_stats : StatsNewModel env.statsView rgStatsNew) :
    hiargs.stats low ⦃ (result : Option PrinterStats) =>
      if wantsStats low then
        ∃ s : PrinterStats, result = some s ∧ env.statsView s = StatsView.zero
      else
        result = none ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_pcre2`**

Returns `str ++ pcre2Banner` (`formatSuggestPost pcre2Banner`) for valid UTF-8
`msg` whose concatenated UTF-8 byte length satisfies amortized `String` growth
(`StringGrowFitsIsize`).
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.format_suggest_pcre2_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ pcre2Banner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_pcre2 msg ⦃ (result : String) =>
      formatSuggestPost pcre2Banner str result ⦄ := by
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
Claim: `conditional` on `h_fit` and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.suggest_other_engine_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_other_engine msg ⦃ (result : String) => result = msg ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_multiline`**

Returns `str ++ multilineBanner` (`formatSuggestPost multilineBanner`) for
valid UTF-8 `msg` whose concatenated byte length satisfies amortized `String`
growth (`StringGrowFitsIsize`).
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.format_suggest_multiline_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ multilineBanner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_multiline msg ⦃ (result : String) =>
      formatSuggestPost multilineBanner str result ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_multiline`**

Appends `multilineBanner` iff `msg` contains both `"the literal"` and
`"not allowed"` (`strContainsPure`); otherwise returns `msg` unchanged. Growth
guard `h_out` applies only on the appending branch.
Claim: `conditional` on `h_fit`, `h_out`, `h_cont` (`RgStrContainsContract`),
and `h_str` (`StringOpsModel` from `ext-rg-alloc`). -/
@[step]
theorem hiargs.suggest_multiline_spec (msg : String)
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
        else msg ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_text`**

Returns `str ++ textBanner` (`formatSuggestPost textBanner`) for valid UTF-8
`msg` whose concatenated byte length satisfies amortized `String` growth
(`StringGrowFitsIsize`).
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.format_suggest_text_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ textBanner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_text msg ⦃ (result : String) =>
      formatSuggestPost textBanner str result ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_text`**

Appends `textBanner` iff `msg` contains the exact source literal
`bannedNulNeedle` (`pattern contains "\0"`, `strContainsPure`); otherwise
returns `msg` unchanged. Growth guard `h_out` applies only on the appending
branch.
Claim: `conditional` on `h_fit`, `h_out`, `h_nul`
(`RgContainsBannedNulContract`), and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.suggest_text_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : strContainsPure msg bannedNulNeedle = true →
      StringGrowFitsIsize (msg ++ textBanner))
    (h_nul : RgContainsBannedNulContract)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_text msg ⦃ (result : String) =>
      result =
        if strContainsPure msg bannedNulNeedle then msg ++ textBanner
        else msg ⦄ := by
  sorry

-- ============================================================================
-- flags::lowargs (Mode, ColorChoice, ContextMode*, *Separator, InputSource, SortMode)
-- ============================================================================

/-- **Spec theorem for `Mode::update`**

Replaces the current mode with `newMode` across all arms.
Note (upstream doc-vs-code quirk): the upstream Rust doc comment states that a
search mode does not override a non-search mode (`--files -l`), whereas the
upstream Rust implementation re-matches `self` in the non-search arm and
unconditionally returns `newMode`; this theorem specifies the exact extracted
upstream implementation behavior.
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

Converts `"--"` via `BString::from<&str>` and wraps the result in `some`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; wraps conversion output in `some`;
assumed contract: `h_bstr` from `BstrFromModel` / `ext-rg-bstr`). -/
@[step]
theorem lowargs.ContextSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    ctxSepDefault ⦃ (result : ContextSeparator) =>
      ∃ b : OwnedBString, result = some b ∧
        env.bstrBytes b = stringUtf8Bytes "--" ⦄ := by
  sorry

/-- **Spec theorem for `ContextSeparator::new`**

Validates UTF-8 on `os`, unescapes bytes via pinned `bstr 1.14.0`
`unescapeBytesSpec`, and wraps the decoded `BString` in `Ok (some b)` matching
`sepFromOsStrPost`; returns `Err a` with provenance `.msg sepUtf8ErrMsg` on
non-UTF-8 `os`.
Claim: `conditional` on `h_fit`, `h_os` (`RgOsStrModel env`), `h_bail`
(`ErrMsgModel` for `bail_utf8_sep`), `h_unesc` (`RgUnescapeBytesContract`), and
`h_bstr` (`BstrFromModel` from `ext-rg-bstr`). -/
@[step]
theorem lowargs.ContextSeparator.new_spec (env : RgEnv) (os : OsStrTy)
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
        | .Ok none => False ⦄ := by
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
byte-for-byte recovery (`v.val = env.bstrBytes b`) when `self = some b`
(guarded by representability on the `some` branch only).
Claim: `conditional` on `h_fit` and `h_to_vec` (`BstrToVecModel` from
`ext-rg-alloc`). -/
@[step]
theorem lowargs.ContextSeparator.into_bytes_spec (env : RgEnv)
    (self : ContextSeparator)
    (h_fit : ∀ b, self = some b → (env.bstrBytes b).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    ContextSeparator.into_bytes self ⦃ (result : Option (alloc.vec.Vec U8)) =>
      match self, result with
      | none, none => True
      | some b, some v => v.val = env.bstrBytes b
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::default`**

Converts `"-"` to a `BString` with exact bytes `stringUtf8Bytes "-"`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; assumed contract: `h_bstr` from
`BstrFromModel` / `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldContextSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    fieldCtxSepDefault ⦃ (result : FieldContextSeparator) =>
      env.bstrBytes result = stringUtf8Bytes "-" ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes via `unescapeBytesSpec` into a
`FieldContextSeparator` satisfying `sepFromOsStrPost`.
Claim: `conditional` on `h_fit`, `h_os` (`RgOsStrModel env`), `h_bail`
(`ErrMsgModel` for `bail_utf8_sep`), `h_unesc` (`RgUnescapeBytesContract`), and
`h_bstr` (`BstrFromModel` from `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldContextSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    FieldContextSeparator.new os
      ⦃ (res : CoreResult FieldContextSeparator AnyhowErr) =>
        sepFromOsStrPost env os res ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::into_bytes`**

Recovers the exact byte vector of `self` via `Vec<u8>::from(BString)`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc::vec::Vec<u8>::from<BString>`; assumed contracts: `h_fit` and
`h_to_vec` from `BstrToVecModel` / `ext-rg-alloc`). -/
@[step]
theorem lowargs.FieldContextSeparator.into_bytes_spec (env : RgEnv)
    (self : FieldContextSeparator)
    (h_fit : (env.bstrBytes self).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    FieldContextSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      result.val = env.bstrBytes self ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::default`**

Converts `":"` to a `BString` with exact bytes `stringUtf8Bytes ":"`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; assumed contract: `h_bstr` from
`BstrFromModel` / `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldMatchSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    fieldMatchSepDefault ⦃ (result : FieldMatchSeparator) =>
      env.bstrBytes result = stringUtf8Bytes ":" ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes via `unescapeBytesSpec` into a
`FieldMatchSeparator` satisfying `sepFromOsStrPost`.
Claim: `conditional` on `h_fit`, `h_os` (`RgOsStrModel env`), `h_bail`
(`ErrMsgModel` for `bail_utf8_sep`), `h_unesc` (`RgUnescapeBytesContract`), and
`h_bstr` (`BstrFromModel` from `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldMatchSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    FieldMatchSeparator.new os
      ⦃ (res : CoreResult FieldMatchSeparator AnyhowErr) =>
        sepFromOsStrPost env os res ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::into_bytes`**

Recovers the exact byte vector of `self` via `Vec<u8>::from(BString)`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc::vec::Vec<u8>::from<BString>`; assumed contracts: `h_fit` and
`h_to_vec` from `BstrToVecModel` / `ext-rg-alloc`). -/
@[step]
theorem lowargs.FieldMatchSeparator.into_bytes_spec (env : RgEnv)
    (self : FieldMatchSeparator)
    (h_fit : (env.bstrBytes self).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    FieldMatchSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      result.val = env.bstrBytes self ⦄ := by
  sorry

/-- **Spec theorem for `InputSource::is_stdin`**

Returns `inputSourceIsStdin env self`: exact byte equality with `"-"` on
`PositionalArgument` (covering both valid UTF-8 and invalid encodings) and
component-wise `pathEqByComps` equality with `"-"` on `LineTerminated` and
`NulTerminated`.
Claim: `conditional` on `h_os` (`RgOsStrModel env`) and `h_path`
(`RgPathModel env`). -/
@[step]
theorem lowargs.InputSource.is_stdin_spec (env : RgEnv) (self : InputSource)
    (h_os : RgOsStrModel env) (h_path : RgPathModel env) :
    InputSource.is_stdin self ⦃ (result : Bool) =>
      result = inputSourceIsStdin env self ⦄ := by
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

Independent of `self.reverse`: returns `Ok ()` iff `sortProbeOutcome env
self.kind = .Ok ()` (always true for `Path`, and true for `LastModified` /
`LastAccessed` / `Created` iff `current_exe`, `Path::metadata`, and the
selected timestamp query all succeed); on failure returns `Err a` preserving
both the exact timestamp-kind diagnostic prefix (`sortErrPrefix self.kind`) and
the originating I/O error (`ioErr`).
Claim: `conditional` on `h_bail` (`BailSortErrModel`), `h_and`
(`ResAndThenModel`), `h_path` (`RgPathModel env`), and `h_fs`
(`RgFsEnvSortModel env`). -/
@[step]
theorem lowargs.SortMode.supported_spec (env : RgEnv) (self : SortMode)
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
        | _, _ => False ⦄ := by
  sorry

end rg.flags
