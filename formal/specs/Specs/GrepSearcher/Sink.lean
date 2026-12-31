import Proofs.GrepSearcher.Sink

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink grep_searcher.searcher
open grep_searcher.grep_matcher
open core.ops.function core.str.error
open Specs.Defs.GrepSearcher

namespace Specs.GrepSearcher.Sink

recall SinkError.error_io_default_spec {Self : Type _}
    (inst : SinkError Self) (errView : Self → Option String)
    (err : IoError) (txt : String)
    (h_txt : toStringView ioErrDisplay err = some txt)
    (h_model : sinkErrorMessageModel inst errView) :
    SinkError.error_io.default inst err ⦃ (result : Self) =>
      errView result = some txt ⦄

recall SinkError.error_config_default_spec {Self : Type _}
    (inst : SinkError Self) (errView : Self → Option String)
    (err : ConfigError) (txt : String)
    (h_txt : toStringView ConfigError.Insts.CoreFmtDisplay err = some txt)
    (h_model : sinkErrorMessageModel inst errView) :
    SinkError.error_config.default inst err ⦃ (result : Self) =>
      errView result = some txt ⦄

recall IoError.error_io_spec (err : IoError) :
    ioErrErrorIo err ⦃ (result : IoError) => result = err ⦄

recall IoError.error_message_spec {T : Type _}
    (dispInst : core.fmt.Display T) (message : T) (msg : String)
    (h_to_str : toStringBlanket dispInst message ⦃ (s : String) => s = msg ⦄)
    (h_other : IoErrorOtherContract) :
    ioErrErrorMsg dispInst message ⦃ (result : IoError) =>
      ioErrIsOther result msg ⦄

recall Sink.context_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (ctx : SinkContext) :
    Sink.context.default E self srch ctx
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.context_break_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.context_break.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.binary_data_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (off : U64) :
    Sink.binary_data.default E self srch off
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.begin_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.begin.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        res = .Ok true ∧ self1 = self ⦄

recall Sink.finish_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (sf : SinkFinish) :
    Sink.finish.default E self srch sf
      ⦃ (res : CoreResult Unit E) (self1 : Self) =>
        res = .Ok () ∧ self1 = self ⦄

recall BoxSink.matched_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (mat : SinkMatch) :
    boxSinkMatched inst self srch mat = inst.matched self srch mat

recall BoxSink.context_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (ctx : SinkContext) :
    boxSinkContext inst self srch ctx = inst.context self srch ctx

recall BoxSink.context_break_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) :
    boxSinkContextBreak inst self srch = inst.context_break self srch

recall BoxSink.binary_data_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (off : U64) :
    boxSinkBinaryData inst self srch off = inst.binary_data self srch off

recall BoxSink.begin_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) :
    boxSinkBegin inst self srch = inst.begin self srch

recall BoxSink.finish_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (sf : SinkFinish) :
    boxSinkFinish inst self srch sf = inst.finish self srch sf

recall SinkFinish.byte_count_spec (self : SinkFinish) :
    SinkFinish.impl.byte_count self ⦃ (result : U64) =>
      result = self.byte_count ⦄

recall SinkFinish.binary_byte_offset_spec (self : SinkFinish) :
    SinkFinish.impl.binary_byte_offset self ⦃ (result : Option U64) =>
      result = self.binary_byte_offset ⦄

recall SinkMatch.bytes_spec (self : SinkMatch) :
    SinkMatch.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄

recall SinkMatch.lines_spec (self : SinkMatch) (h_lt : LtMetadataClause) :
    SinkMatch.lines self ⦃ (result : LineIter) =>
      ltByteView self.line_term = some result.stepper.line_term ∧
      result.bytes = self.bytes ∧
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

recall SinkMatch.bytes_range_in_buffer_spec (self : SinkMatch)
    (h_clone : RangeUsizeCloneClause) :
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

section RecallsUtf8
open sinks.UTF8.Insts
recall sinks.UTF8.matched_spec {F : Type _}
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
        | none => False ⦄
end RecallsUtf8

section RecallsLossy
open sinks.Lossy.Insts
recall sinks.Lossy.matched_spec {F : Type _}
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
            fnInst.call_mut self (ln, s) = ok (res, self1) ⦄
end RecallsLossy

section RecallsBytes
open sinks.Bytes.Insts
recall sinks.Bytes.matched_spec {F : Type _}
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
        | some ln => fnInst.call_mut self (ln, mat.bytes) = ok (res, self1) ⦄
end RecallsBytes

end Specs.GrepSearcher.Sink
