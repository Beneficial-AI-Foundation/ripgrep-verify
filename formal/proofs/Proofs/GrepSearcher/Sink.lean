import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher
import Proofs.GrepSearcher.Lines

/-!
# Sink, SinkError, Forwarding, and Convenience Adapter Specs (`grep_searcher::sink`)

Covers `SinkError` defaults & `io::Error` impl, `Sink` default methods,
`<Box<S> as Sink>` forwarding impls (all 6 methods), `SinkFinish`/`SinkMatch`/
`SinkContext` accessors, and `sinks::{UTF8, Lossy, Bytes}`. Note: the dynamic
error impl (`Box<dyn Error>`, `opaque-038-grep_searcher-sink-dyn_error_impl`)
and `&mut S` forwarding impl (`opaque-039-grep_searcher-sink-mut_sink_impl`)
are opaque in the extraction and deferred accordingly.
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
`SinkError::error_message`; assumed model: `sinkErrorMessageModel`). -/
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
`SinkError::error_message`; assumed model: `sinkErrorMessageModel`). -/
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
`io::ErrorKind::Other` via `sink::io_error_other` (`ioErrIsOther result msg`).
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`ToString::to_string`, `sink::io_error_other`; assumed contracts: `h_to_str`,
`IoErrorOtherContract`). -/
@[step]
theorem IoError.error_message_spec {T : Type _}
    (dispInst : core.fmt.Display T) (message : T) (msg : String)
    (h_to_str : toStringBlanket dispInst message ⦃ (s : String) => s = msg ⦄)
    (h_other : IoErrorOtherContract) :
    ioErrErrorMsg dispInst message ⦃ (result : IoError) =>
      ioErrIsOther result msg ⦄ := by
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
        res = .Ok true ∧ self1 = self ⦄ := by
  sorry

/-- **Spec theorem for `Sink::context_break` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.context_break_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.context_break.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄ := by
  sorry

/-- **Spec theorem for `Sink::binary_data` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.binary_data_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (off : U64) :
    Sink.binary_data.default E self srch off
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄ := by
  sorry

/-- **Spec theorem for `Sink::begin` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.begin_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.begin.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄ := by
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
-- `<Box<S> as Sink<E>>` forwarding impl (all 6 methods)
-- ============================================================================

/-- **Spec theorem for `<Box<S> as Sink<E>>::matched`**
Forwards identically to `inst.matched`. Claim: `exact`. -/
theorem BoxSink.matched_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (mat : SinkMatch) :
    boxSinkMatched inst self srch mat = inst.matched self srch mat := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::context`**
Forwards identically to `inst.context`. Claim: `exact`. -/
theorem BoxSink.context_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (ctx : SinkContext) :
    boxSinkContext inst self srch ctx = inst.context self srch ctx := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::context_break`**
Forwards identically to `inst.context_break`. Claim: `exact`. -/
theorem BoxSink.context_break_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) :
    boxSinkContextBreak inst self srch = inst.context_break self srch := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::binary_data`**
Forwards identically to `inst.binary_data`. Claim: `exact`. -/
theorem BoxSink.binary_data_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (off : U64) :
    boxSinkBinaryData inst self srch off = inst.binary_data self srch off := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::begin`**
Forwards identically to `inst.begin`. Claim: `exact`. -/
theorem BoxSink.begin_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) :
    boxSinkBegin inst self srch = inst.begin self srch := by
  sorry

/-- **Spec theorem for `<Box<S> as Sink<E>>::finish`**
Forwards identically to `inst.finish`. Claim: `exact`. -/
theorem BoxSink.finish_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (sf : SinkFinish) :
    boxSinkFinish inst self srch sf = inst.finish self srch sf := by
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

Returns a `LineIter` over `self.bytes` using the byte representation
`ltByteView self.line_term` (byte `10` for default LF or CRLF terminators).
Claim: `conditional` on `h_lt` (`LtMetadataClause`). -/
@[step]
theorem SinkMatch.lines_spec (self : SinkMatch) (h_lt : LtMetadataClause) :
    SinkMatch.lines self ⦃ (result : LineIter) =>
      ltByteView self.line_term = some result.stepper.line_term ∧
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
`Range<usize>::clone`; assumed clause: `RangeUsizeCloneClause` from
`SearcherCoreContract`). -/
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

Validates `mat.bytes` via `from_utf8` first:
- on invalid UTF-8 (`Err uerr`), returns `Err e` (`ioErrIsOther`) leaving `self`
  unchanged without invoking `F`;
- on valid UTF-8 (`Ok s`) with `mat.line_number = none`, returns `Err e`
  (`ioErrIsOther`) leaving `self` unchanged without invoking `F`;
- on valid UTF-8 (`Ok s`) with `mat.line_number = some ln`, invokes `F` on
  `(ln, s)` and propagates its exact `(res, self1)`.
Claim: `conditional` on `h_core`, `h_alloc`, `h_other`, and branch-scoped `h_cb`. -/
@[step]
theorem sinks.UTF8.matched_spec {F : Type _}
    (fnInst : FnMut F (U64 × Str) (CoreResult Bool IoError))
    (self : sinks.UTF8 F) (srch : Searcher) (mat : SinkMatch)
    (h_core : SearcherCoreContract)
    (h_alloc : SearcherAllocContract)
    (h_other : IoErrorOtherContract)
    (h_cb : ∀ (ln : U64) (s : Str),
      mat.line_number = some ln → utf8FromBytesView mat.bytes = some (.Ok s) →
      fnInst.call_mut self (ln, s)
        ⦃ (_ : CoreResult Bool IoError) (_ : sinks.UTF8 F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : CoreResult Bool IoError) (self1 : sinks.UTF8 F) =>
        match utf8FromBytesView mat.bytes with
        | some (.Err uerr) =>
          self1 = self ∧
          ∃ e msg, res = .Err e ∧
            toStringView Utf8Error.Insts.CoreFmtDisplay uerr = some msg ∧
            ioErrIsOther e msg
        | some (.Ok s) =>
          match mat.line_number with
          | none =>
            self1 = self ∧
            ∃ e msg, res = .Err e ∧
              toStringView (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay)
                (toStr "line numbers not enabled") = some msg ∧
              ioErrIsOther e msg
          | some ln => fnInst.call_mut self (ln, s) = ok (res, self1)
        | none => False ⦄ := by
  sorry

end SinkUtf8

section SinkLossy
open sinks.Lossy.Insts

/-- **Spec theorem for `<sinks::Lossy<F> as Sink>::matched`**

Checks `from_utf8 mat.bytes` first; on invalid UTF-8 converts via
`String::from_utf8_lossy` + `Cow::into_owned` (under `lossyUtf8FitsIsize`)
before inspecting `mat.line_number`. Returns `Err e` (`ioErrIsOther`) leaving
`self` unchanged when `mat.line_number = none` without invoking `F`, and
otherwise invokes `F` on `(ln, decodedStr)` (exact UTF-8 or U+FFFD-replaced
lossy text) propagating its exact `(res, self1)`.
Claim: `conditional` on `h_fit`, `h_core`, `h_alloc`, `h_other`, and
branch-scoped `h_cb`. -/
@[step]
theorem sinks.Lossy.matched_spec {F : Type _}
    (fnInst : FnMut F (U64 × Str) (CoreResult Bool IoError))
    (self : sinks.Lossy F) (srch : Searcher) (mat : SinkMatch)
    (h_fit : lossyUtf8FitsIsize mat.bytes)
    (h_core : SearcherCoreContract)
    (h_alloc : SearcherAllocContract)
    (h_other : IoErrorOtherContract)
    (h_cb : ∀ (ln : U64) (s : Str),
      mat.line_number = some ln → lossyUtf8StrView mat.bytes = some s →
      fnInst.call_mut self (ln, s)
        ⦃ (_ : CoreResult Bool IoError) (_ : sinks.Lossy F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : CoreResult Bool IoError) (self1 : sinks.Lossy F) =>
        match mat.line_number with
        | none =>
          self1 = self ∧
          ∃ e msg, res = .Err e ∧
            toStringView (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay)
              (toStr "line numbers not enabled") = some msg ∧
            ioErrIsOther e msg
        | some ln =>
          ∃ s : Str, lossyUtf8StrView mat.bytes = some s ∧
            fnInst.call_mut self (ln, s) = ok (res, self1) ⦄ := by
  sorry

end SinkLossy

section SinkBytes
open sinks.Bytes.Insts

/-- **Spec theorem for `<sinks::Bytes<F> as Sink>::matched`**

Returns `Err e` (`ioErrIsOther`) leaving `self` unchanged when
`mat.line_number = none` without invoking `F`; otherwise invokes `F` directly
on `(ln, mat.bytes)` propagating its exact `(res, self1)` without touching
string formatting.
Claim: `conditional` on branch-scoped `h_err` / `h_cb`. -/
@[step]
theorem sinks.Bytes.matched_spec {F : Type _}
    (fnInst : FnMut F (U64 × Slice U8) (CoreResult Bool IoError))
    (self : sinks.Bytes F) (srch : Searcher) (mat : SinkMatch)
    (h_err : mat.line_number = none →
      SearcherAllocContract ∧ IoErrorOtherContract)
    (h_cb : ∀ ln : U64, mat.line_number = some ln →
      fnInst.call_mut self (ln, mat.bytes)
        ⦃ (_ : CoreResult Bool IoError) (_ : sinks.Bytes F) => True ⦄) :
    Grep_searcherSinkSinkError.matched fnInst self srch mat
      ⦃ (res : CoreResult Bool IoError) (self1 : sinks.Bytes F) =>
        match mat.line_number with
        | none =>
          self1 = self ∧
          ∃ e msg, res = .Err e ∧
            toStringView (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay)
              (toStr "line numbers not enabled") = some msg ∧
            ioErrIsOther e msg
        | some ln => fnInst.call_mut self (ln, mat.bytes) = ok (res, self1) ⦄ := by
  sorry

end SinkBytes

end grep_searcher.sink
