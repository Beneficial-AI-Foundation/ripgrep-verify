import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher
import Proofs.GrepSearcher.Lines

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.searcher
open grep_searcher.grep_matcher
open core.ops.function
open Specs.Defs.GrepSearcher

namespace grep_searcher.sink

-- ============================================================================
-- SinkError defaults and io::Error impl
-- ============================================================================

/-- **Spec theorem for `SinkError::error_io` (default method)**

Delegates `err` to `SinkError::error_message` via `io::Error`'s `Display` impl.
Claim: `conditional` on `h_msg`. -/
@[step]
theorem SinkError.error_io_default_spec {Self : Type _}
    (inst : SinkError Self) (err : IoError) (out : Self)
    (h_msg : inst.error_message ioErrDisplay err
      ⦃ (r : Self) => r = out ⦄) :
    SinkError.error_io.default inst err ⦃ (result : Self) => result = out ⦄ := by
  sorry

/-- **Spec theorem for `SinkError::error_config` (default method)**

Delegates `err` to `SinkError::error_message` via `ConfigError`'s `Display` impl.
Claim: `conditional` on `h_msg`. -/
@[step]
theorem SinkError.error_config_default_spec {Self : Type _}
    (inst : SinkError Self) (err : ConfigError) (out : Self)
    (h_msg : inst.error_message ConfigError.Insts.CoreFmtDisplay err
      ⦃ (r : Self) => r = out ⦄) :
    SinkError.error_config.default inst err ⦃ (result : Self) => result = out ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as SinkError>::error_io`**

Returns `err` directly without re-wrapping.
Claim: `exact`. -/
@[step]
theorem IoError.error_io_spec (err : IoError) :
    ioErrErrorIo err ⦃ (result : IoError) => result = err ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as SinkError>::error_message`**

Formats `message` via `ToString` and wraps it into `io::ErrorKind::Other` via
`sink::io_error_other`.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `sink.io_error_other`;
assumed contract: `IoErrorOtherContract` / `opaque-037-grep_searcher-sink-io_error_other`). -/
@[step]
theorem IoError.error_message_spec {T : Type _}
    (dispInst : core.fmt.Display T) (message : T)
    (h_to_str : toStringBlanket dispInst message ⦃ (_ : String) => True ⦄)
    (h_other : IoErrorOtherContract) :
    ioErrErrorMsg dispInst message ⦃ (_ : IoError) => True ⦄ := by
  sorry

-- ============================================================================
-- Sink default methods
-- ============================================================================

/-- **Spec theorem for `Sink::context` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.context_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (ctx : SinkContext) :
    Sink.context.default E self srch ctx
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄ := by
  sorry

/-- **Spec theorem for `Sink::context_break` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.context_break_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.context_break.default E self srch
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄ := by
  sorry

/-- **Spec theorem for `Sink::binary_data` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.binary_data_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (off : U64) :
    Sink.binary_data.default E self srch off
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄ := by
  sorry

/-- **Spec theorem for `Sink::begin` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.begin_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.begin.default E self srch
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄ := by
  sorry

/-- **Spec theorem for `Sink::finish` (default method)**
Returns `Ok ()` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.finish_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (sf : SinkFinish) :
    Sink.finish.default E self srch sf
      ⦃ (res : core.result.Result Unit E) (self1 : Self) =>
        res = .Ok () ∧ self1 = self ⦄ := by
  sorry

-- ============================================================================
-- SinkFinish, SinkMatch, and SinkContext accessors
-- ============================================================================

/-- **Spec theorem for `SinkFinish::byte_count`**
Claim: `exact`. -/
@[step]
theorem SinkFinish.byte_count_spec (self : SinkFinish) :
    SinkFinish.impl.byte_count self ⦃ (result : U64) =>
      result = self.byte_count ⦄ := by
  sorry

/-- **Spec theorem for `SinkFinish::binary_byte_offset`**
Claim: `exact`. -/
@[step]
theorem SinkFinish.binary_byte_offset_spec (self : SinkFinish) :
    SinkFinish.impl.binary_byte_offset self ⦃ (result : Option U64) =>
      result = self.binary_byte_offset ⦄ := by
  sorry

/-- **Spec theorem for `SinkMatch::bytes`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.bytes_spec (self : SinkMatch) :
    SinkMatch.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄ := by
  sorry

/-- **Spec theorem for `SinkMatch::lines`**

Returns a `LineIter` over `self.bytes` using the byte representation of
`self.line_term`.
Claim: `conditional` on `h_lt` (`LineTerminator::as_byte`). -/
@[step]
theorem SinkMatch.lines_spec (self : SinkMatch) (b : U8)
    (h_lt : LineTerminator.as_byte self.line_term ⦃ (r : U8) => r = b ⦄) :
    SinkMatch.lines self ⦃ (result : LineIter) =>
      result.bytes = self.bytes ∧
      result.stepper.line_term = b ∧
      result.stepper.pos = 0#usize ∧
      iterEnd result = self.bytes.length ⦄ := by
  sorry

/-- **Spec theorem for `SinkMatch::absolute_byte_offset`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.absolute_byte_offset_spec (self : SinkMatch) :
    SinkMatch.impl.absolute_byte_offset self ⦃ (result : U64) =>
      result = self.absolute_byte_offset ⦄ := by
  sorry

/-- **Spec theorem for `SinkMatch::line_number`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.line_number_spec (self : SinkMatch) :
    SinkMatch.impl.line_number self ⦃ (result : Option U64) =>
      result = self.line_number ⦄ := by
  sorry

/-- **Spec theorem for `SinkMatch::buffer`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.buffer_spec (self : SinkMatch) :
    SinkMatch.impl.buffer self ⦃ (result : Slice U8) =>
      result = self.buffer ⦄ := by
  sorry

/-- **Spec theorem for `SinkMatch::bytes_range_in_buffer`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.bytes_range_in_buffer_spec (self : SinkMatch) :
    SinkMatch.impl.bytes_range_in_buffer self ⦃ (result : UsizeRange) =>
      result = self.bytes_range_in_buffer ⦄ := by
  sorry

/-- **Spec theorem for `SinkContext::bytes`**
Claim: `exact`. -/
@[step]
theorem SinkContext.bytes_spec (self : SinkContext) :
    SinkContext.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄ := by
  sorry

/-- **Spec theorem for `SinkContext::kind`**
Claim: `exact`. -/
@[step]
theorem SinkContext.kind_spec (self : SinkContext) :
    SinkContext.impl.kind self ⦃ (result : SinkContextKind) =>
      result = self.kind ⦄ := by
  sorry

/-- **Spec theorem for `SinkContext::absolute_byte_offset`**
Claim: `exact`. -/
@[step]
theorem SinkContext.absolute_byte_offset_spec (self : SinkContext) :
    SinkContext.impl.absolute_byte_offset self ⦃ (result : U64) =>
      result = self.absolute_byte_offset ⦄ := by
  sorry

/-- **Spec theorem for `SinkContext::line_number`**
Claim: `exact`. -/
@[step]
theorem SinkContext.line_number_spec (self : SinkContext) :
    SinkContext.impl.line_number self ⦃ (result : Option U64) =>
      result = self.line_number ⦄ := by
  sorry

-- ============================================================================
-- Convenience sinks (`sinks::UTF8`, `sinks::Lossy`, `sinks::Bytes`)
-- ============================================================================

section SinkUtf8
open sinks.UTF8.Insts

/-- **Spec theorem for `<sinks::UTF8<F> as Sink>::matched`**

Returns `Err` (leaving `self` untouched) when `mat.line_number` is `none` or
when `mat.bytes` is invalid UTF-8; otherwise forwards `(line_number, utf8_str)`
to `F` and propagates its result and updated state.
Claim: `conditional` on `h_utf8`, `h_err`, and `h_cb`. -/
@[step]
theorem sinks.UTF8.matched_spec {F : Type _}
    (fnInst : FnMut F (U64 × Str) (core.result.Result Bool IoError))
    (self : sinks.UTF8 F) (srch : Searcher) (mat : SinkMatch)
    (h_err : IoErrorOtherContract)
    (h_to_str : ∀ s : Str, toStringBlanket
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) s
      ⦃ (_ : String) => True ⦄)
    (h_utf8 : utf8FromBytes mat.bytes
      ⦃ (_ : core.result.Result Str Utf8Err) => True ⦄)
    (h_cb : ∀ (ln : U64) (s : Str),
      fnInst.call_mut self (ln, s)
        ⦃ (_ : core.result.Result Bool IoError × sinks.UTF8 F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : core.result.Result Bool IoError) (self1 : sinks.UTF8 F) =>
        match mat.line_number, res with
        | none, .Err _ => self1 = self
        | none, .Ok _ => False
        | some _, .Ok _ => True
        | some _, .Err _ => True ⦄ := by
  sorry

end SinkUtf8

section SinkLossy
open sinks.Lossy.Insts

/-- **Spec theorem for `<sinks::Lossy<F> as Sink>::matched`**

Returns `Err` (leaving `self` untouched) when `mat.line_number` is `none`;
otherwise converts `mat.bytes` lossily to UTF-8 and invokes `F`.
Claim: `conditional` on `h_err`, `h_to_str`, and `h_cb`. -/
@[step]
theorem sinks.Lossy.matched_spec {F : Type _}
    (fnInst : FnMut F (U64 × Str) (core.result.Result Bool IoError))
    (self : sinks.Lossy F) (srch : Searcher) (mat : SinkMatch)
    (h_err : IoErrorOtherContract)
    (h_to_str : ∀ s : Str, toStringBlanket
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) s
      ⦃ (_ : String) => True ⦄)
    (h_cb : ∀ (ln : U64) (s : Str),
      fnInst.call_mut self (ln, s)
        ⦃ (_ : core.result.Result Bool IoError × sinks.Lossy F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : core.result.Result Bool IoError) (self1 : sinks.Lossy F) =>
        match mat.line_number, res with
        | none, .Err _ => self1 = self
        | none, .Ok _ => False
        | some _, .Ok _ => True
        | some _, .Err _ => True ⦄ := by
  sorry

end SinkLossy

section SinkBytes
open sinks.Bytes.Insts

/-- **Spec theorem for `<sinks::Bytes<F> as Sink>::matched`**

Returns `Err` (leaving `self` untouched) when `mat.line_number` is `none`;
otherwise invokes `F` directly on `(ln, mat.bytes)`.
Claim: `conditional` on `h_err`, `h_to_str`, and `h_cb`. -/
@[step]
theorem sinks.Bytes.matched_spec {F : Type _}
    (fnInst : FnMut F (U64 × Slice U8) (core.result.Result Bool IoError))
    (self : sinks.Bytes F) (srch : Searcher) (mat : SinkMatch)
    (h_err : IoErrorOtherContract)
    (h_to_str : ∀ s : Str, toStringBlanket
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) s
      ⦃ (_ : String) => True ⦄)
    (h_cb : ∀ ln : U64,
      fnInst.call_mut self (ln, mat.bytes)
        ⦃ (_ : core.result.Result Bool IoError × sinks.Bytes F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : core.result.Result Bool IoError) (self1 : sinks.Bytes F) =>
        match mat.line_number, res with
        | none, .Err _ => self1 = self
        | none, .Ok _ => False
        | some ln, _ => fnInst.call_mut self (ln, mat.bytes) = ok (res, self1) ⦄ := by
  sorry

end SinkBytes

end grep_searcher.sink
