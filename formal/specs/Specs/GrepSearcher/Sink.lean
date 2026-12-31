import Proofs.GrepSearcher.Sink

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.searcher
open grep_searcher.grep_matcher
open core.ops.function
open Specs.Defs.GrepSearcher

namespace grep_searcher.sink

recall SinkError.error_io_default_spec {Self : Type _}
    (inst : SinkError Self) (err : IoError) (out : Self)
    (h_msg : inst.error_message ioErrDisplay err
      ⦃ (r : Self) => r = out ⦄) :
    SinkError.error_io.default inst err ⦃ (result : Self) => result = out ⦄

recall SinkError.error_config_default_spec {Self : Type _}
    (inst : SinkError Self) (err : ConfigError) (out : Self)
    (h_msg : inst.error_message ConfigError.Insts.CoreFmtDisplay err
      ⦃ (r : Self) => r = out ⦄) :
    SinkError.error_config.default inst err ⦃ (result : Self) => result = out ⦄

recall IoError.error_io_spec (err : IoError) :
    ioErrErrorIo err ⦃ (result : IoError) => result = err ⦄

recall IoError.error_message_spec {T : Type _}
    (dispInst : core.fmt.Display T) (message : T)
    (h_to_str : toStringBlanket dispInst message ⦃ (_ : String) => True ⦄)
    (h_other : IoErrorOtherContract) :
    ioErrErrorMsg dispInst message ⦃ (_ : IoError) => True ⦄

recall Sink.context_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (ctx : SinkContext) :
    Sink.context.default E self srch ctx
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.context_break_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.context_break.default E self srch
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.binary_data_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (off : U64) :
    Sink.binary_data.default E self srch off
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.begin_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.begin.default E self srch
      ⦃ (res : core.result.Result Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.finish_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (sf : SinkFinish) :
    Sink.finish.default E self srch sf
      ⦃ (res : core.result.Result Unit E) (self1 : Self) =>
        res = .Ok () ∧ self1 = self ⦄

recall SinkFinish.byte_count_spec (self : SinkFinish) :
    SinkFinish.impl.byte_count self ⦃ (result : U64) =>
      result = self.byte_count ⦄

recall SinkFinish.binary_byte_offset_spec (self : SinkFinish) :
    SinkFinish.impl.binary_byte_offset self ⦃ (result : Option U64) =>
      result = self.binary_byte_offset ⦄

recall SinkMatch.bytes_spec (self : SinkMatch) :
    SinkMatch.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄

recall SinkMatch.lines_spec (self : SinkMatch) (b : U8)
    (h_lt : LineTerminator.as_byte self.line_term ⦃ (r : U8) => r = b ⦄) :
    SinkMatch.lines self ⦃ (result : LineIter) =>
      result.bytes = self.bytes ∧
      result.stepper.line_term = b ∧
      result.stepper.pos = 0#usize ∧
      iterEnd result = self.bytes.length ⦄

recall SinkMatch.absolute_byte_offset_spec (self : SinkMatch) :
    SinkMatch.impl.absolute_byte_offset self ⦃ (result : U64) =>
      result = self.absolute_byte_offset ⦄

recall SinkMatch.line_number_spec (self : SinkMatch) :
    SinkMatch.impl.line_number self ⦃ (result : Option U64) =>
      result = self.line_number ⦄

recall SinkMatch.buffer_spec (self : SinkMatch) :
    SinkMatch.impl.buffer self ⦃ (result : Slice U8) =>
      result = self.buffer ⦄

recall SinkMatch.bytes_range_in_buffer_spec (self : SinkMatch) :
    SinkMatch.impl.bytes_range_in_buffer self ⦃ (result : UsizeRange) =>
      result = self.bytes_range_in_buffer ⦄

recall SinkContext.bytes_spec (self : SinkContext) :
    SinkContext.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄

recall SinkContext.kind_spec (self : SinkContext) :
    SinkContext.impl.kind self ⦃ (result : SinkContextKind) =>
      result = self.kind ⦄

recall SinkContext.absolute_byte_offset_spec (self : SinkContext) :
    SinkContext.impl.absolute_byte_offset self ⦃ (result : U64) =>
      result = self.absolute_byte_offset ⦄

recall SinkContext.line_number_spec (self : SinkContext) :
    SinkContext.impl.line_number self ⦃ (result : Option U64) =>
      result = self.line_number ⦄

section SinkUtf8
open sinks.UTF8.Insts

recall sinks.UTF8.matched_spec {F : Type _}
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
        | some _, .Err _ => True ⦄

end SinkUtf8

section SinkLossy
open sinks.Lossy.Insts

recall sinks.Lossy.matched_spec {F : Type _}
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
        | some _, .Err _ => True ⦄

end SinkLossy

section SinkBytes
open sinks.Bytes.Insts

recall sinks.Bytes.matched_spec {F : Type _}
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
        | some ln, _ => fnInst.call_mut self (ln, mat.bytes) = ok (res, self1) ⦄

end SinkBytes

end grep_searcher.sink
