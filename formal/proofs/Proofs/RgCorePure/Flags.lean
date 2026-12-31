import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

open Aeneas Aeneas.Std Result
open rg rg.flags.config rg.flags.defs.convert rg.flags.hiargs rg.flags.lowargs
open core.convert
open Specs.Defs.RgCorePure

namespace rg.flags

-- ============================================================================
-- flags::config (parse_line, parse_reader, parse, args)
-- ============================================================================

/-- **Spec theorem for `rg::flags::config::parse_line`**

Trims whitespace from `line`; ignores empty lines and `#`-comment lines
(byte `35`), otherwise decodes as UTF-8 `OsString` (pushing onto `args`) or
records a line parse error (pushing onto `errs`).
Claim: `conditional` on `h_cfg`, `h_std`, and `args`/`errs` capacity. -/
@[step]
theorem config.parse_line_spec (line_number : I32) (line : Slice U8)
    (args : alloc.vec.Vec OsStringTy) (errs : alloc.vec.Vec AnyhowErr)
    (h_cfg : RgConfigOpaqueContract) (h_std : RgStdExtContract)
    (h_args : args.val.length < Usize.max) (h_errs : errs.val.length < Usize.max) :
    config.parse_line line_number line args errs
      ⦃ (args' : alloc.vec.Vec OsStringTy) (errs' : alloc.vec.Vec AnyhowErr) =>
        args'.val.length + errs'.val.length ≤ args.val.length + errs.val.length + 1 ∧
        args.val.length ≤ args'.val.length ∧
        errs.val.length ≤ errs'.val.length ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::parse_reader`**

Wraps `rdr` in a `BufReader` and invokes `read_config_lines`, returning
`Ok (args, errs)` on clean read or `Err err` on I/O failure.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `read_config_lines`;
assumed contracts: `h_read`, `h_std`). -/
@[step]
theorem config.parse_reader_spec {R : Type _} (readInst : IoRead R) (rdr : R)
    (h_read : ∀ (br : BufRdr R) (a : alloc.vec.Vec OsStringTy)
      (e : alloc.vec.Vec AnyhowErr),
      config.read_config_lines readInst br a e
        ⦃ (_ : core.result.Result Unit IoError) (_ : BufRdr R)
          (_ : alloc.vec.Vec OsStringTy) (_ : alloc.vec.Vec AnyhowErr) => True ⦄)
    (h_std : RgStdExtContract) :
    config.parse_reader readInst rdr
      ⦃ (_ : core.result.Result
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::parse`**

Opens `path` and delegates to `parse_reader`, or wraps the open I/O error via
`err_open_file`.
Claim: `conditional` on `h_asref`, `h_cfg`, `h_std`, and `h_read`. -/
@[step]
theorem config.parse_spec {P : Type _} (asRefInst : AsRef P FsPath) (path : P)
    (h_asref : asRefInst.as_ref path ⦃ (_ : FsPath) => True ⦄)
    (h_cfg : RgConfigOpaqueContract) (h_std : RgStdExtContract)
    (h_read : ∀ (br : BufRdr FsFile) (a : alloc.vec.Vec OsStringTy)
      (e : alloc.vec.Vec AnyhowErr),
      config.read_config_lines fileReadInst br a e
        ⦃ (_ : core.result.Result Unit IoError) (_ : BufRdr FsFile)
          (_ : alloc.vec.Vec OsStringTy) (_ : alloc.vec.Vec AnyhowErr) => True ⦄) :
    config.parse asRefInst path
      ⦃ (_ : core.result.Result
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::config::args`**

Reads `RIPGREP_CONFIG_PATH`; returns an empty `Vec` if unset, empty, or
unreadable (emitting diagnostic via `emit_read_err`), otherwise parses the
config file, emits any line parse errors, and returns the loaded args.
Claim: `conditional` on `h_cfg`, `h_std`, and `h_read`. -/
@[step]
theorem config.args_spec
    (h_cfg : RgConfigOpaqueContract) (h_std : RgStdExtContract)
    (h_read : ∀ (br : BufRdr FsFile) (a : alloc.vec.Vec OsStringTy)
      (e : alloc.vec.Vec AnyhowErr),
      config.read_config_lines fileReadInst br a e
        ⦃ (_ : core.result.Result Unit IoError) (_ : BufRdr FsFile)
          (_ : alloc.vec.Vec OsStringTy) (_ : alloc.vec.Vec AnyhowErr) => True ⦄) :
    config.args ⦃ (_ : alloc.vec.Vec OsStringTy) => True ⦄ := by
  sorry

-- ============================================================================
-- flags::defs::convert (str, string, usize, u64, human_readable_{u64,usize})
-- ============================================================================

/-- **Spec theorem for `rg::flags::defs::convert::str`**

Converts an `OsStr` to `Str` via `OsStr::to_str`, returning `Ok s` if valid
UTF-8 or `Err` otherwise.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem defs.convert.str_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.str v
      ⦃ (res : core.result.Result Str AnyhowErr) =>
        match res with
        | .Ok _ => True
        | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::string`**

Converts an `OsString` to `String` via `OsString::into_string`, returning
`Ok s` if valid UTF-8 or `Err` otherwise.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem defs.convert.string_spec (v : OsStringTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.string v
      ⦃ (res : core.result.Result String AnyhowErr) =>
        match res with
        | .Ok _ => True
        | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::usize`**

Parses an `OsStr` as UTF-8 and then as a base-10 `Usize`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem defs.convert.usize_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.usize v
      ⦃ (_ : core.result.Result Usize AnyhowErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::u64`**

Parses an `OsStr` as UTF-8 and then as a base-10 `U64`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem defs.convert.u64_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.u64 v
      ⦃ (_ : core.result.Result U64 AnyhowErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_u64`**

Parses an `OsStr` as UTF-8 and then via `grep_cli::human::parse_human_readable_size`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem defs.convert.human_readable_u64_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.human_readable_u64 v
      ⦃ (_ : core.result.Result U64 AnyhowErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_usize`**

Parses a human-readable size as `U64` and narrows to `Usize`, returning `Err`
when the value exceeds `usize::MAX`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem defs.convert.human_readable_usize_spec (v : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    defs.convert.human_readable_usize v
      ⦃ (_ : core.result.Result Usize AnyhowErr) => True ⦄ := by
  sorry

-- ============================================================================
-- flags::hiargs (stats, format_suggest_*, suggest_*)
-- ============================================================================

/-- **Spec theorem for `rg::flags::hiargs::stats`**

Returns `some s` iff `wantsStats low = true` (i.e., `Mode::Search` with
`low.stats = true` or `SearchMode::JSON`), and `none` otherwise.
Claim: `conditional` on `h_std` (`Stats::new`). -/
@[step]
theorem hiargs.stats_spec (low : LowArgs) (h_std : RgStdExtContract) :
    hiargs.stats low ⦃ (result : Option PrinterStats) =>
      result.isSome = wantsStats low ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_pcre2`**

Appends the PCRE2 suggestion banner to `msg`.
Claim: `conditional` on `h_std` (`String::from` / `push_str`). -/
@[step]
theorem hiargs.format_suggest_pcre2_spec (msg : Str) (h_std : RgStdExtContract) :
    hiargs.format_suggest_pcre2 msg ⦃ (_ : String) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_pcre2`**

In this default (non-PCRE2) build, always returns `none`.
Claim: `exact`. -/
@[step]
theorem hiargs.suggest_pcre2_spec (msg : Str) :
    hiargs.suggest_pcre2 msg ⦃ (result : Option String) => result = none ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_other_engine`**

In this default (non-PCRE2) build, returns `msg` unchanged.
Claim: `conditional` on `h_std` (`String::deref`). -/
@[step]
theorem hiargs.suggest_other_engine_spec (msg : String) (h_std : RgStdExtContract) :
    hiargs.suggest_other_engine msg ⦃ (result : String) => result = msg ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_multiline`**

Appends the `--multiline` suggestion banner to `msg`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem hiargs.format_suggest_multiline_spec (msg : Str) (h_std : RgStdExtContract) :
    hiargs.format_suggest_multiline msg ⦃ (_ : String) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_multiline`**

Appends the multiline hint when `msg` contains both `"the literal"` and
`"not allowed"`; otherwise returns `msg` unchanged.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem hiargs.suggest_multiline_spec (msg : String)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    hiargs.suggest_multiline msg ⦃ (_ : String) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_text`**

Appends the `--text` suggestion banner to `msg`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem hiargs.format_suggest_text_spec (msg : Str) (h_std : RgStdExtContract) :
    hiargs.format_suggest_text msg ⦃ (_ : String) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::flags::hiargs::suggest_text`**

Appends the `--text` hint when `contains_banned_nul_msg` holds; otherwise
returns `msg` unchanged.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem hiargs.suggest_text_spec (msg : String)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    hiargs.suggest_text msg ⦃ (_ : String) => True ⦄ := by
  sorry

-- ============================================================================
-- flags::lowargs (Mode, ColorChoice, ContextMode*, *Separator, InputSource, SortMode)
-- ============================================================================

/-- **Spec theorem for `Mode::update`**

Replaces the current mode with `newMode`.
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

Sets `before := some lines`, transitioning `Passthru` into `Limited`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_before_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_before self lines ⦃ (result : ContextMode) =>
      match self with
      | .Passthru =>
        result = .Limited { before := some lines, after := none, both := none }
      | .Limited cml =>
        result = .Limited { cml with before := some lines } ⦄ := by
  sorry

/-- **Spec theorem for `ContextMode::set_after`**

Sets `after := some lines`, transitioning `Passthru` into `Limited`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_after_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_after self lines ⦃ (result : ContextMode) =>
      match self with
      | .Passthru =>
        result = .Limited { before := none, after := some lines, both := none }
      | .Limited cml =>
        result = .Limited { cml with after := some lines } ⦄ := by
  sorry

/-- **Spec theorem for `ContextMode::set_both`**

Sets `both := some lines`, transitioning `Passthru` into `Limited`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_both_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_both self lines ⦃ (result : ContextMode) =>
      match self with
      | .Passthru =>
        result = .Limited { before := none, after := none, both := some lines }
      | .Limited cml =>
        result = .Limited { cml with both := some lines } ⦄ := by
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

Returns `some b` where `b` is `BString::from("--")`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.ContextSeparator.default_spec (h_std : RgStdExtContract) :
    ctxSepDefault ⦃ (result : ContextSeparator) => result.isSome = true ⦄ := by
  sorry

/-- **Spec theorem for `ContextSeparator::new`**

Validates UTF-8 on `os`, unescapes bytes, and wraps in `Ok (some b)`; returns
`Err` on non-UTF-8 `os`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem lowargs.ContextSeparator.new_spec (os : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    ContextSeparator.new os
      ⦃ (res : core.result.Result ContextSeparator AnyhowErr) =>
        match res with
        | .Ok cs => cs.isSome = true
        | .Err _ => True ⦄ := by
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

Returns `none` when disabled (`self = none`), and `some bytes` when enabled.
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.ContextSeparator.into_bytes_spec (self : ContextSeparator)
    (h_std : RgStdExtContract) :
    ContextSeparator.into_bytes self ⦃ (result : Option (alloc.vec.Vec U8)) =>
      result.isSome = self.isSome ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::default`**

Returns `BString::from("-")`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.FieldContextSeparator.default_spec (h_std : RgStdExtContract) :
    fieldCtxSepDefault ⦃ (_ : FieldContextSeparator) => True ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes into a `FieldContextSeparator`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem lowargs.FieldContextSeparator.new_spec (os : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    FieldContextSeparator.new os
      ⦃ (_ : core.result.Result FieldContextSeparator AnyhowErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `FieldContextSeparator::into_bytes`**

Converts the inner `BString` into a `Vec U8`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.FieldContextSeparator.into_bytes_spec
    (self : FieldContextSeparator) (h_std : RgStdExtContract) :
    FieldContextSeparator.into_bytes self ⦃ (_ : alloc.vec.Vec U8) => True ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::default`**

Returns `BString::from(":")`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.FieldMatchSeparator.default_spec (h_std : RgStdExtContract) :
    fieldMatchSepDefault ⦃ (_ : FieldMatchSeparator) => True ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes into a `FieldMatchSeparator`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem lowargs.FieldMatchSeparator.new_spec (os : OsStrTy)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    FieldMatchSeparator.new os
      ⦃ (_ : core.result.Result FieldMatchSeparator AnyhowErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `FieldMatchSeparator::into_bytes`**

Converts the inner `BString` into a `Vec U8`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.FieldMatchSeparator.into_bytes_spec
    (self : FieldMatchSeparator) (h_std : RgStdExtContract) :
    FieldMatchSeparator.into_bytes self ⦃ (_ : alloc.vec.Vec U8) => True ⦄ := by
  sorry

/-- **Spec theorem for `InputSource::is_stdin`**

Checks whether the input source denotes `"-"` across all three variants.
Claim: `conditional` on `h_std`. -/
@[step]
theorem lowargs.InputSource.is_stdin_spec (self : InputSource)
    (h_std : RgStdExtContract) :
    InputSource.is_stdin self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `InputSource::flag`**

Returns `none` for `PositionalArgument`, `some "--in"` for `LineTerminated`,
and `some "--in0"` for `NulTerminated`.
Claim: `exact`. -/
@[step]
theorem lowargs.InputSource.flag_spec (self : InputSource) :
    InputSource.flag self ⦃ (result : Option Str) =>
      match self with
      | .PositionalArgument _ => result = none
      | .LineTerminated _ => result = some (toStr "--in")
      | .NulTerminated _ => result = some (toStr "--in0") ⦄ := by
  sorry

/-- **Spec theorem for `InputSource::is_optional_flag`**

Returns `false` for `PositionalArgument` and `true` for `--in` / `--in0`.
Claim: `exact`. -/
@[step]
theorem lowargs.InputSource.is_optional_flag_spec (self : InputSource) :
    InputSource.is_optional_flag self ⦃ (result : Bool) =>
      match self with
      | .PositionalArgument _ => result = false
      | .LineTerminated _ | .NulTerminated _ => result = true ⦄ := by
  sorry

/-- **Spec theorem for `SortMode::supported`**

Always returns `Ok ()` for `SortModeKind::Path`; probes `current_exe` metadata
timestamps for `LastModified`, `LastAccessed`, and `Created`.
Claim: `conditional` on `h_flags` and `h_std`. -/
@[step]
theorem lowargs.SortMode.supported_spec (self : SortMode)
    (h_flags : RgFlagsOpaqueContract) (h_std : RgStdExtContract) :
    SortMode.supported self
      ⦃ (res : core.result.Result Unit AnyhowErr) =>
        match self.kind with
        | .Path => res = .Ok ()
        | _ => True ⦄ := by
  sorry

end rg.flags
