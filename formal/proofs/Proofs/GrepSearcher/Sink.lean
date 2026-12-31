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

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h
private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  unfold ByteArray.toList.loop
  by_cases hlt : i < bs.size
  · simp only [hlt, ↓reduceIte]
    have hstep := byteArray_toList_loop_eq bs (i + 1) (bs.get! i :: r)
    rw [hstep, List.reverse_cons, List.append_assoc]
    have hget : bs.get! i = bs.data[i] := by
      show bs.data[i]! = bs.data[i]
      exact getElem!_pos bs.data i hlt
    have hdrop : bs.data.toList.drop i = bs.data[i] :: bs.data.toList.drop (i + 1) := by
      have hlen : i < bs.data.toList.length := hlt
      rw [List.drop_eq_getElem_cons hlen]
      rfl
    rw [hget, hdrop]
    simp
  · simp only [hlt, ↓reduceIte]
    have hge : bs.data.toList.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by bs.size - i
private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  change ByteArray.toList.loop bs 0 [] = bs.data.toList
  rw [byteArray_toList_loop_eq]
  simp
private theorem line_numbers_not_enabled_len :
    "line numbers not enabled".toByteArray.size ≤ U32.max := by
  have h : "line numbers not enabled".toByteArray.size = 24 := by decide
  scalar_tac
private theorem validUtf8_line_numbers_not_enabled (h) :
    Specs.Defs.AeneasCommon.ValidUtf8 (toStr "line numbers not enabled" h)
      "line numbers not enabled" := by
  unfold Specs.Defs.AeneasCommon.ValidUtf8 Specs.Defs.AeneasCommon.stringUtf8Bytes
  unfold toStr
  simp only [Slice.from_val]
  rw [byteArray_toList_eq_data_toList]
  have hbytes : ("line numbers not enabled").toByteArray.data.toList =
      "line numbers not enabled".toList.map (fun c => UInt8.ofNat c.toNat) := by
    decide
  rw [hbytes]
  decide
private theorem decodeUtf8LossyBytes_of_valid :
    ∀ bs : List U8, isValidUtf8BytesBool bs = true → decodeUtf8LossyBytes bs = bs
  | [], _ => rfl
  | b0 :: rest, h => by
    unfold isValidUtf8BytesBool at h
    unfold decodeUtf8LossyBytes
    split at h
    · rename_i h1
      simp only [h1, ↓reduceIte]
      rw [decodeUtf8LossyBytes_of_valid rest h]
    · rename_i h1
      split at h
      · rename_i h2
        simp only [h1, h2, ↓reduceIte]
        cases rest with
        | nil => simp at h
        | cons b1 r1 =>
          simp only [Bool.and_eq_true] at h
          simp only [h.1, ↓reduceIte]
          rw [decodeUtf8LossyBytes_of_valid r1 h.2]
      · rename_i h2
        split at h
        · rename_i h3
          simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          cases rest with
          | nil => simp at h
          | cons b1 rest1 =>
            cases rest1 with
            | nil => simp at h
            | cons b2 r2 =>
              simp only [Bool.and_eq_true] at h
              simp only [h.1.1, h.1.2, Bool.and_self, ↓reduceIte]
              rw [decodeUtf8LossyBytes_of_valid r2 h.2]
        · rename_i h3
          split at h
          · rename_i h4
            simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
            cases rest with
            | nil => simp at h
            | cons b1 rest1 =>
              cases rest1 with
              | nil => simp at h
              | cons b2 rest2 =>
                cases rest2 with
                | nil => simp at h
                | cons b3 r3 =>
                  simp only [Bool.and_eq_true] at h
                  simp only [h.1.1, h.1.2, Bool.and_self, ↓reduceIte]
                  rw [decodeUtf8LossyBytes_of_valid r3 h.2]
          · simp at h

-- ============================================================================
-- SinkError defaults and io::Error impl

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
  unfold SinkError.error_io.default
  exact h_model ioErrDisplay err txt h_txt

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
  unfold SinkError.error_config.default
  exact h_model ConfigError.Insts.CoreFmtDisplay err txt h_txt

/-- **Spec theorem for `<io::Error as SinkError>::error_io`**

Returns `err` directly without re-wrapping.
Claim: `exact`. -/
@[step]
theorem IoError.error_io_spec (err : IoError) :
    ioErrErrorIo err ⦃ (result : IoError) => result = err ⦄ := by
  unfold ioErrErrorIo core.io.error.Error.Insts.Grep_searcherSinkSinkError.error_io
  simp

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
  unfold ioErrErrorMsg core.io.error.Error.Insts.Grep_searcherSinkSinkError.error_message
  apply WP.spec_bind h_to_str
  intro s hs
  rw [hs]
  exact h_other msg

-- ============================================================================
-- Sink default methods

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
  unfold Sink.context.default defaultSinkOkPost
  simp

/-- **Spec theorem for `Sink::context_break` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.context_break_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.context_break.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄ := by
  unfold Sink.context_break.default defaultSinkOkPost
  simp

/-- **Spec theorem for `Sink::binary_data` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.binary_data_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (off : U64) :
    Sink.binary_data.default E self srch off
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄ := by
  unfold Sink.binary_data.default defaultSinkOkPost
  simp

/-- **Spec theorem for `Sink::begin` (default method)**
Returns `Ok true` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.begin_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.begin.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄ := by
  unfold Sink.begin.default defaultSinkOkPost
  simp

/-- **Spec theorem for `Sink::finish` (default method)**
Returns `Ok ()` and leaves `self` unchanged. Claim: `exact`. -/
@[step]
theorem Sink.finish_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (sf : SinkFinish) :
    Sink.finish.default E self srch sf
      ⦃ (res : CoreResult Unit E) (self1 : Self) =>
        res = .Ok () ∧ self1 = self ⦄ := by
  unfold Sink.finish.default
  simp

-- ============================================================================
-- `<Box<S> as Sink<E>>` forwarding impl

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
  unfold boxSinkMatched Box.Insts.Grep_searcherSinkSink.matched
  exact h_inner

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
  unfold boxSinkContext Box.Insts.Grep_searcherSinkSink.context
  exact h_inner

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
  unfold boxSinkContextBreak Box.Insts.Grep_searcherSinkSink.context_break
  exact h_inner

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
  unfold boxSinkBinaryData Box.Insts.Grep_searcherSinkSink.binary_data
  exact h_inner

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
  unfold boxSinkBegin Box.Insts.Grep_searcherSinkSink.begin
  exact h_inner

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
  unfold boxSinkFinish Box.Insts.Grep_searcherSinkSink.finish
  exact h_inner

-- ============================================================================
-- SinkFinish, SinkMatch, and SinkContext accessors

-- ============================================================================
-- SinkFinish, SinkMatch, and SinkContext accessors
-- ============================================================================

/-- **Spec theorem for `SinkFinish::byte_count`**
Claim: `exact`. -/
@[step]
theorem SinkFinish.byte_count_spec (self : SinkFinish) :
    SinkFinish.impl.byte_count self ⦃ (result : U64) =>
      result = self.byte_count ⦄ := by
  unfold SinkFinish.impl.byte_count; simp

/-- **Spec theorem for `SinkFinish::binary_byte_offset`**
Claim: `exact`. -/
@[step]
theorem SinkFinish.binary_byte_offset_spec (self : SinkFinish) :
    SinkFinish.impl.binary_byte_offset self ⦃ (result : Option U64) =>
      result = self.binary_byte_offset ⦄ := by
  unfold SinkFinish.impl.binary_byte_offset; simp

/-- **Spec theorem for `SinkMatch::bytes`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.bytes_spec (self : SinkMatch) :
    SinkMatch.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄ := by
  unfold SinkMatch.impl.bytes; simp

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
  unfold SinkMatch.lines
  apply WP.spec_bind (h_lt.1 self.line_term).1
  intro b hb
  rw [hb]
  unfold LineIter.new LineStep.new iterEnd
  simp [Slice.len]

/-- **Spec theorem for `SinkMatch::absolute_byte_offset`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.absolute_byte_offset_spec (self : SinkMatch) :
    SinkMatch.impl.absolute_byte_offset self ⦃ (result : U64) =>
      result = self.absolute_byte_offset ⦄ := by
  unfold SinkMatch.impl.absolute_byte_offset; simp

/-- **Spec theorem for `SinkMatch::line_number`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.line_number_spec (self : SinkMatch) :
    SinkMatch.impl.line_number self ⦃ (result : Option U64) =>
      result = self.line_number ⦄ := by
  unfold SinkMatch.impl.line_number; simp

/-- **Spec theorem for `SinkMatch::buffer`**
Claim: `exact`. -/
@[step]
theorem SinkMatch.buffer_spec (self : SinkMatch) :
    SinkMatch.impl.buffer self ⦃ (result : Slice U8) =>
      result = self.buffer ⦄ := by
  unfold SinkMatch.impl.buffer; simp

/-- **Spec theorem for `SinkMatch::bytes_range_in_buffer`**

Clones `self.bytes_range_in_buffer` via `Range<usize>::clone`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Range<usize>::clone`; conditional on `h_clone`). -/
@[step]
theorem SinkMatch.bytes_range_in_buffer_spec (self : SinkMatch)
    (h_clone : RangeUsizeCloneClause) :
    SinkMatch.impl.bytes_range_in_buffer self ⦃ (result : UsizeRange) =>
      result = self.bytes_range_in_buffer ⦄ := by
  unfold SinkMatch.impl.bytes_range_in_buffer
  exact h_clone self.bytes_range_in_buffer

/-- **Spec theorem for `SinkContext::bytes`**
Claim: `exact`. -/
@[step]
theorem SinkContext.bytes_spec (self : SinkContext) :
    SinkContext.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄ := by
  unfold SinkContext.impl.bytes; simp

/-- **Spec theorem for `SinkContext::kind`**
Claim: `exact`. -/
@[step]
theorem SinkContext.kind_spec (self : SinkContext) :
    SinkContext.impl.kind self ⦃ (result : SinkContextKind) =>
      result = self.kind ⦄ := by
  unfold SinkContext.impl.kind; simp

/-- **Spec theorem for `SinkContext::absolute_byte_offset`**
Claim: `exact`. -/
@[step]
theorem SinkContext.absolute_byte_offset_spec (self : SinkContext) :
    SinkContext.impl.absolute_byte_offset self ⦃ (result : U64) =>
      result = self.absolute_byte_offset ⦄ := by
  unfold SinkContext.impl.absolute_byte_offset; simp

/-- **Spec theorem for `SinkContext::line_number`**
Claim: `exact`. -/
@[step]
theorem SinkContext.line_number_spec (self : SinkContext) :
    SinkContext.impl.line_number self ⦃ (result : Option U64) =>
      result = self.line_number ⦄ := by
  unfold SinkContext.impl.line_number; simp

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
  unfold Grep_searcherSinkSinkError.matched SinkMatch.impl.bytes SinkMatch.impl.line_number
  simp only [bind_ok]
  obtain ⟨r, hr_eq, hr_prop⟩ := exists_ok_of_spec (h_utf8 mat.bytes)
  unfold utf8FromBytes at hr_eq
  rw [hr_eq, bind_ok]
  cases r with
  | Ok matched =>
    rcases hr_prop with ⟨hvalid, hs_val⟩
    simp only [hvalid, ↓reduceIte]
    cases hln : mat.line_number with
    | none =>
      dsimp only
      rcases h_err_ln hvalid hln with ⟨h_tostr, h_other⟩
      have hmsg := IoError.error_message_spec env gsStrDisp
        (toStr "line numbers not enabled" line_numbers_not_enabled_len)
        "line numbers not enabled"
        (h_tostr _ _ (validUtf8_line_numbers_not_enabled _))
        h_other
      apply WP.spec_bind hmsg
      intro e he
      simp only [WP.spec_ok, missingLineNumberErrPost]
      exact ⟨rfl, e, rfl, he⟩
    | some ln =>
      dsimp only
      obtain ⟨⟨r1, t⟩, hcb_eq, _⟩ := exists_ok_of_spec (h_cb ln matched hvalid hln hs_val)
      rw [hcb_eq, bind_ok]
      exact (WP.spec_ok _).mpr ⟨matched, hs_val, hcb_eq⟩
  | Err uerr =>
    rcases hr_prop with ⟨hinvalid, _⟩
    simp only [hinvalid, Bool.false_eq_true, ↓reduceIte]
    rcases h_err_u8 hinvalid with ⟨h_tostr, h_other⟩
    have hmsg := IoError.error_message_spec env Utf8Error.Insts.CoreFmtDisplay uerr
      (env.utf8ErrMsg uerr) (h_tostr uerr) h_other
    apply WP.spec_bind hmsg
    intro e he
    simp only [WP.spec_ok]
    refine ⟨rfl, uerr, e, ?_, rfl, he⟩
    unfold utf8FromBytesView utf8FromBytes
    rw [hr_eq]
    rfl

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
  unfold Grep_searcherSinkSinkError.matched SinkMatch.impl.bytes SinkMatch.impl.line_number
    sinks.call_lossy
  simp only [bind_ok]
  apply WP.spec_bind (h_utf8 mat.bytes)
  intro r hr
  cases r with
  | Ok matched =>
    rcases hr with ⟨hvalid, hs_val⟩
    cases hln : mat.line_number with
    | none =>
      dsimp only
      rcases h_err_ln hln with ⟨h_tostr, h_other⟩
      have hmsg := IoError.error_message_spec env gsStrDisp
        (toStr "line numbers not enabled" line_numbers_not_enabled_len)
        "line numbers not enabled"
        (h_tostr _ _ (validUtf8_line_numbers_not_enabled _))
        h_other
      apply WP.spec_bind hmsg
      intro e he
      simp only [WP.spec_ok, missingLineNumberErrPost]
      exact ⟨rfl, e, rfl, he⟩
    | some ln =>
      dsimp only
      have hs_dec : matched.val = decodeUtf8LossyBytes mat.bytes.val := by
        rw [hs_val, decodeUtf8LossyBytes_of_valid _ hvalid]
      obtain ⟨⟨r1, t⟩, hcb_eq, _⟩ := exists_ok_of_spec (h_cb ln matched hln hs_dec)
      rw [hcb_eq, bind_ok]
      exact (WP.spec_ok _).mpr ⟨matched, by simp [hvalid, hs_val], hcb_eq⟩
  | Err _ =>
    rcases hr with ⟨hinvalid, _⟩
    rcases h_lossy hinvalid with ⟨hfits, h_dec⟩
    apply WP.spec_bind (h_dec mat.bytes hfits)
    intro c hc
    apply WP.spec_bind hc
    intro owned ⟨_, _, hderef⟩
    cases hln : mat.line_number with
    | none =>
      dsimp only
      rcases h_err_ln hln with ⟨h_tostr, h_other⟩
      have hmsg := IoError.error_message_spec env gsStrDisp
        (toStr "line numbers not enabled" line_numbers_not_enabled_len)
        "line numbers not enabled"
        (h_tostr _ _ (validUtf8_line_numbers_not_enabled _))
        h_other
      apply WP.spec_bind hmsg
      intro e he
      simp only [WP.spec_ok, missingLineNumberErrPost]
      exact ⟨rfl, e, rfl, he⟩
    | some ln =>
      dsimp only
      apply WP.spec_bind hderef
      intro s1 hs1
      obtain ⟨⟨r1, t⟩, hcb_eq, _⟩ := exists_ok_of_spec (h_cb ln s1 hln hs1)
      rw [hcb_eq, bind_ok]
      exact (WP.spec_ok _).mpr ⟨s1, by simp [hinvalid, hs1], hcb_eq⟩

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
  unfold Grep_searcherSinkSinkError.matched SinkMatch.impl.bytes SinkMatch.impl.line_number
  simp only [bind_ok]
  cases hln : mat.line_number with
  | none =>
    dsimp only
    rcases h_err hln with ⟨h_tostr, h_other⟩
    have hmsg := IoError.error_message_spec env gsStrDisp
      (toStr "line numbers not enabled" line_numbers_not_enabled_len)
      "line numbers not enabled"
      (h_tostr _ _ (validUtf8_line_numbers_not_enabled _))
      h_other
    apply WP.spec_bind hmsg
    intro e he
    simp only [WP.spec_ok, missingLineNumberErrPost]
    exact ⟨rfl, e, rfl, he⟩
  | some ln =>
    dsimp only
    obtain ⟨⟨r1, t⟩, hcb_eq, _⟩ := exists_ok_of_spec (h_cb ln hln)
    rw [hcb_eq, bind_ok]
    exact (WP.spec_ok _).mpr rfl

end SinkBytes

end grep_searcher.sink
