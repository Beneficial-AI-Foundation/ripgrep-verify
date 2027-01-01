import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher
import Proofs.GrepSearcher.Lines

/-!
# Sink, SinkError, Forwarding, and Convenience Adapter Specs (`grep_searcher::sink`)

Covers `SinkError` defaults & `io::Error` impl, `Sink` default methods,
`<Box<S> as Sink>` forwarding impls (all 6 methods with tagged returning
triples), `SinkFinish`/`SinkMatch`/`SinkContext` accessors, and path-sensitive
`sinks::{UTF8, Lossy, Bytes}`. Note: the dynamic error impl (`Box<dyn Error>`,
`opaque-038-grep_searcher-sink-dyn_error_impl`) and `&mut S` forwarding impl
(`opaque-039-grep_searcher-sink-mut_sink_impl`) are opaque in the extraction
and deferred accordingly.
-/

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.searcher
open grep_searcher.grep_matcher
open core.ops.function core.str.error
open Specs.Defs.GrepSearcher

namespace grep_searcher.sink

-- ============================================================================
-- SinkError defaults and io::Error impl
-- ============================================================================

/-- **Spec theorem for `SinkError::error_io` (default method)**

Delegates `err` to `SinkError::error_message` with `io::Error`'s `Display`
dictionary, preserving its formatted message observation `errView`.
Claim: `conditional`, `opaque-passthrough` (abstract callee:
`SinkError::error_message`; conditional on `h_txt`, `h_model`). -/
@[step]
theorem SinkError.error_io_default_spec {Self : Type _}
    (inst : SinkError Self) (errView : Self → Option String)
    (err : IoError) (txt : String)
    (h_txt : toStringView ioErrDisplay err = some txt)
    (h_model : sinkErrorMessageModel inst errView) :
    SinkError.error_io.default inst err ⦃ (result : Self) =>
      errView result = some txt ⦄ := by
  sorry

/-- **Spec theorem for `SinkError::error_config` (default method)**

Delegates `err` to `SinkError::error_message` with `ConfigError`'s `Display`
dictionary, preserving its formatted message observation `errView`.
Claim: `conditional`, `opaque-passthrough` (abstract callee:
`SinkError::error_message`; conditional on `h_txt`, `h_model`). -/
@[step]
theorem SinkError.error_config_default_spec {Self : Type _}
    (inst : SinkError Self) (errView : Self → Option String)
    (err : ConfigError) (txt : String)
    (h_txt : toStringView ConfigError.Insts.CoreFmtDisplay err = some txt)
    (h_model : sinkErrorMessageModel inst errView) :
    SinkError.error_config.default inst err ⦃ (result : Self) =>
      errView result = some txt ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as SinkError>::error_io`**

Returns `err` directly without re-wrapping.
Claim: `exact`. -/
@[step]
theorem IoError.error_io_spec (err : IoError) :
    ioErrErrorIo err ⦃ (result : IoError) => result = err ⦄ := by
  sorry

/-- **Spec theorem for `<io::Error as SinkError>::error_message`**

Formats `message` via `ToString` and wraps the formatted string into
`io::ErrorKind::Other` via `sink::io_error_other` (`ioErrIsOther env result msg`).
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`ToString::to_string`, `sink::io_error_other`; conditional on `h_to_str`,
`h_other`). -/
@[step]
theorem IoError.error_message_spec (env : GsEnv) {T : Type _}
    (dispInst : core.fmt.Display T) (message : T) (msg : String)
    (h_to_str : toStringBlanket dispInst message ⦃ (s : String) => s = msg ⦄)
    (h_other : IoErrorOtherContract env) :
    ioErrErrorMsg dispInst message ⦃ (result : IoError) =>
      ioErrIsOther env result msg ⦄ := by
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
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄ := by
  sorry

/-- **Spec theorem for `Sink::context_break` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.context_break_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.context_break.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄ := by
  sorry

/-- **Spec theorem for `Sink::binary_data` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.binary_data_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (off : U64) :
    Sink.binary_data.default E self srch off
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄ := by
  sorry

/-- **Spec theorem for `Sink::begin` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.begin_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.begin.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄ := by
  sorry

/-- **Spec theorem for `Sink::finish` (default method)**
Returns `Ok ()` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.finish_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (sf : SinkFinish) :
    Sink.finish.default E self srch sf
      ⦃ (res : CoreResult Unit E) (self1 : Self) =>
        res = .Ok () ∧ self1 = self ⦄ := by
  sorry

-- ============================================================================
-- `<Box<S> as Sink<E>>` forwarding impl (all 6 methods, tagged triples)
-- ============================================================================

/-- **Spec theorem for `<Box<S> as Sink<E>>::matched`**

Forwards `matched` through the boxed trait object directly to `inst.matched`,
preserving any returning postcondition `P`.
Claim: `conditional`, `opaque-passthrough` (abstract callee: `inst.matched`;
conditional on `h_inner`). -/
@[step]
theorem BoxSink.matched_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (mat : SinkMatch)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.matched self srch mat ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkMatched inst self srch mat ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄ := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::context`**

Forwards `context` through the boxed trait object directly to `inst.context`,
preserving any returning postcondition `P`.
Claim: `conditional`, `opaque-passthrough` (abstract callee: `inst.context`;
conditional on `h_inner`). -/
@[step]
theorem BoxSink.context_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (ctx : SinkContext)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.context self srch ctx ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkContext inst self srch ctx ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄ := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::context_break`**

Forwards `context_break` through the boxed trait object directly to
`inst.context_break`, preserving any returning postcondition `P`.
Claim: `conditional`, `opaque-passthrough` (abstract callee:
`inst.context_break`; conditional on `h_inner`). -/
@[step]
theorem BoxSink.context_break_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.context_break self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkContextBreak inst self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄ := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::binary_data`**

Forwards `binary_data` through the boxed trait object directly to
`inst.binary_data`, preserving any returning postcondition `P`.
Claim: `conditional`, `opaque-passthrough` (abstract callee:
`inst.binary_data`; conditional on `h_inner`). -/
@[step]
theorem BoxSink.binary_data_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (off : U64)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.binary_data self srch off ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkBinaryData inst self srch off ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄ := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::begin`**

Forwards `begin` through the boxed trait object directly to `inst.begin`,
preserving any returning postcondition `P`.
Claim: `conditional`, `opaque-passthrough` (abstract callee: `inst.begin`;
conditional on `h_inner`). -/
@[step]
theorem BoxSink.begin_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.begin self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkBegin inst self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄ := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::finish`**

Forwards `finish` through the boxed trait object directly to `inst.finish`,
preserving any returning postcondition `P`.
Claim: `conditional`, `opaque-passthrough` (abstract callee: `inst.finish`;
conditional on `h_inner`). -/
@[step]
theorem BoxSink.finish_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (sf : SinkFinish)
    (P : CoreResult Unit E → S → Prop)
    (h_inner : inst.finish self srch sf ⦃ (r : CoreResult Unit E) (s1 : S) => P r s1 ⦄) :
    boxSinkFinish inst self srch sf ⦃ (r : CoreResult Unit E) (s1 : S) => P r s1 ⦄ := by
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

Returns a `LineIter` over `self.bytes` using the primary byte
`env.ltByte self.line_term` (byte `10` for default LF or CRLF terminators).
Claim: `conditional` on `h_lt` (`LtMetadataClause env`). -/
@[step]
theorem SinkMatch.lines_spec (env : GsEnv) (self : SinkMatch)
    (h_lt : LtMetadataClause env) :
    SinkMatch.lines self ⦃ (result : LineIter) =>
      result.stepper.line_term = env.ltByte self.line_term ∧
      result.bytes = self.bytes ∧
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

Clones `self.bytes_range_in_buffer` via `Range<usize>::clone`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Range<usize>::clone`; conditional on `h_clone`). -/
@[step]
theorem SinkMatch.bytes_range_in_buffer_spec (self : SinkMatch)
    (h_clone : RangeUsizeCloneClause) :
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

Validates `mat.bytes` against RFC 3629 (`isValidUtf8BytesBool`) first, using
path-sensitive premises only on reached branches:
- on invalid UTF-8 (`isValidUtf8BytesBool mat.bytes.val = false`), formats
  `Utf8Error` and returns `Err e` (`ioErrIsOther env e (env.utf8ErrMsg uerr)`)
  leaving `self` unchanged without invoking `F`;
- on valid UTF-8 with `mat.line_number = none`, returns
  `missingLineNumberErrPost env` leaving `self` unchanged without invoking `F`;
- on valid UTF-8 with `mat.line_number = some ln`, invokes `F` on `(ln, s)`
  (`s.val = mat.bytes.val`) and propagates its exact `(res, self1)`.
Claim: `conditional` on `h_utf8`, `h_err_u8`, `h_err_ln`, and `h_cb`. -/
@[step]
theorem sinks.UTF8.matched_spec (env : GsEnv) {F : Type _}
    (fnInst : FnMut F (U64 × Str) (CoreResult Bool IoError))
    (self : sinks.UTF8 F) (srch : Searcher) (mat : SinkMatch)
    (h_utf8 : Utf8FromBytesClause env)
    (h_err_u8 : isValidUtf8BytesBool mat.bytes.val = false →
      ToStrUtf8ErrClause env ∧ IoErrorOtherContract env)
    (h_err_ln : isValidUtf8BytesBool mat.bytes.val = true → mat.line_number = none →
      ToStrStrClause ∧ IoErrorOtherContract env)
    (h_cb : ∀ (ln : U64) (s : Str),
      isValidUtf8BytesBool mat.bytes.val = true → mat.line_number = some ln →
      s.val = mat.bytes.val →
      fnInst.call_mut self (ln, s)
        ⦃ (_ : CoreResult Bool IoError) (_ : sinks.UTF8 F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : CoreResult Bool IoError) (self1 : sinks.UTF8 F) =>
        if isValidUtf8BytesBool mat.bytes.val then
          match mat.line_number with
          | none => missingLineNumberErrPost env self res self1
          | some ln =>
            ∃ s : Str, s.val = mat.bytes.val ∧ fnInst.call_mut self (ln, s) = ok (res, self1)
        else
          self1 = self ∧
          ∃ (uerr : Utf8Err) (e : IoError),
            utf8FromBytesView mat.bytes = some (.Err uerr) ∧
            res = .Err e ∧ ioErrIsOther env e (env.utf8ErrMsg uerr) ⦄ := by
  sorry

end SinkUtf8

section SinkLossy
open sinks.Lossy.Insts

/-- **Spec theorem for `<sinks::Lossy<F> as Sink>::matched`**

Checks `from_utf8 mat.bytes` first; on invalid UTF-8 decodes via
`String::from_utf8_lossy` + `Cow::into_owned` (under `lossyUtf8FitsIsize`,
producing exact `decodeUtf8LossyBytes mat.bytes.val`) BEFORE inspecting
`mat.line_number` (preserving source evaluation order). Returns
`missingLineNumberErrPost env` leaving `self` unchanged when
`mat.line_number = none` without invoking `F`, and otherwise invokes `F` on
`(ln, s)` (`s.val = decodeUtf8LossyBytes mat.bytes.val`) propagating `(res, self1)`.
Claim: `conditional` on `h_utf8`, `h_lossy`, `h_err_ln`, and `h_cb`. -/
@[step]
theorem sinks.Lossy.matched_spec (env : GsEnv) {F : Type _}
    (fnInst : FnMut F (U64 × Str) (CoreResult Bool IoError))
    (self : sinks.Lossy F) (srch : Searcher) (mat : SinkMatch)
    (h_utf8 : Utf8FromBytesClause env)
    (h_lossy : isValidUtf8BytesBool mat.bytes.val = false →
      lossyUtf8FitsIsize mat.bytes ∧ LossyUtf8DecodeClause)
    (h_err_ln : mat.line_number = none →
      ToStrStrClause ∧ IoErrorOtherContract env)
    (h_cb : ∀ (ln : U64) (s : Str),
      mat.line_number = some ln → s.val = decodeUtf8LossyBytes mat.bytes.val →
      fnInst.call_mut self (ln, s)
        ⦃ (_ : CoreResult Bool IoError) (_ : sinks.Lossy F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : CoreResult Bool IoError) (self1 : sinks.Lossy F) =>
        match mat.line_number with
        | none => missingLineNumberErrPost env self res self1
        | some ln =>
          ∃ s : Str,
            s.val = (if isValidUtf8BytesBool mat.bytes.val then mat.bytes.val
                     else decodeUtf8LossyBytes mat.bytes.val) ∧
            fnInst.call_mut self (ln, s) = ok (res, self1) ⦄ := by
  sorry

end SinkLossy

section SinkBytes
open sinks.Bytes.Insts

/-- **Spec theorem for `<sinks::Bytes<F> as Sink>::matched`**

Returns `missingLineNumberErrPost env` leaving `self` unchanged when
`mat.line_number = none` without invoking `F`; otherwise invokes `F` directly
on `(ln, mat.bytes)` propagating `(res, self1)` without touching string
conversion or formatting.
Claim: `conditional` on branch-scoped `h_err` and `h_cb`. -/
@[step]
theorem sinks.Bytes.matched_spec (env : GsEnv) {F : Type _}
    (fnInst : FnMut F (U64 × Slice U8) (CoreResult Bool IoError))
    (self : sinks.Bytes F) (srch : Searcher) (mat : SinkMatch)
    (h_err : mat.line_number = none →
      ToStrStrClause ∧ IoErrorOtherContract env)
    (h_cb : ∀ ln : U64, mat.line_number = some ln →
      fnInst.call_mut self (ln, mat.bytes)
        ⦃ (_ : CoreResult Bool IoError) (_ : sinks.Bytes F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : CoreResult Bool IoError) (self1 : sinks.Bytes F) =>
        match mat.line_number with
        | none => missingLineNumberErrPost env self res self1
        | some ln => fnInst.call_mut self (ln, mat.bytes) = ok (res, self1) ⦄ := by
  sorry

end SinkBytes

end grep_searcher.sink
