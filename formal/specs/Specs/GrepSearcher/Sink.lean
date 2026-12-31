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

recall IoError.error_message_spec (env : GsEnv) {T : Type _}
    (dispInst : core.fmt.Display T) (message : T) (msg : String)
    (h_to_str : toStringBlanket dispInst message ⦃ (s : String) => s = msg ⦄)
    (h_other : IoErrorOtherContract env) :
    ioErrErrorMsg dispInst message ⦃ (result : IoError) =>
      ioErrIsOther env result msg ⦄

recall Sink.context_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (ctx : SinkContext) :
    Sink.context.default E self srch ctx
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄

recall Sink.context_break_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.context_break.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄

recall Sink.binary_data_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (off : U64) :
    Sink.binary_data.default E self srch off
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄

recall Sink.begin_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) :
    Sink.begin.default E self srch
      ⦃ (res : CoreResult Bool E) (self1 : Self) =>
        defaultSinkOkPost self res self1 ⦄

recall Sink.finish_default_spec {Self : Type _} (E : Type _)
    (self : Self) (srch : Searcher) (sf : SinkFinish) :
    Sink.finish.default E self srch sf
      ⦃ (res : CoreResult Unit E) (self1 : Self) =>
        res = .Ok () ∧ self1 = self ⦄

recall BoxSink.matched_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (mat : SinkMatch)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.matched self srch mat ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkMatched inst self srch mat ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄

recall BoxSink.context_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (ctx : SinkContext)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.context self srch ctx ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkContext inst self srch ctx ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄

recall BoxSink.context_break_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.context_break self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkContextBreak inst self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄

recall BoxSink.binary_data_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (off : U64)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.binary_data self srch off ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkBinaryData inst self srch off ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄

recall BoxSink.begin_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher)
    (P : CoreResult Bool E → S → Prop)
    (h_inner : inst.begin self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄) :
    boxSinkBegin inst self srch ⦃ (r : CoreResult Bool E) (s1 : S) => P r s1 ⦄

recall BoxSink.finish_spec {S E : Type _} (inst : Sink S E)
    (self : S) (srch : Searcher) (sf : SinkFinish)
    (P : CoreResult Unit E → S → Prop)
    (h_inner : inst.finish self srch sf ⦃ (r : CoreResult Unit E) (s1 : S) => P r s1 ⦄) :
    boxSinkFinish inst self srch sf ⦃ (r : CoreResult Unit E) (s1 : S) => P r s1 ⦄

recall SinkFinish.byte_count_spec (self : SinkFinish) :
    SinkFinish.impl.byte_count self ⦃ (result : U64) =>
      result = self.byte_count ⦄

recall SinkFinish.binary_byte_offset_spec (self : SinkFinish) :
    SinkFinish.impl.binary_byte_offset self ⦃ (result : Option U64) =>
      result = self.binary_byte_offset ⦄

recall SinkMatch.bytes_spec (self : SinkMatch) :
    SinkMatch.impl.bytes self ⦃ (result : Slice U8) =>
      result = self.bytes ⦄

recall SinkMatch.lines_spec (env : GsEnv) (self : SinkMatch)
    (h_lt : LtMetadataClause env) :
    SinkMatch.lines self ⦃ (result : LineIter) =>
      result.stepper.line_term = env.ltByte self.line_term ∧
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
recall sinks.UTF8.matched_spec (env : GsEnv) {F : Type _}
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
            res = .Err e ∧ ioErrIsOther env e (env.utf8ErrMsg uerr) ⦄
end RecallsUtf8

section RecallsLossy
open sinks.Lossy.Insts
recall sinks.Lossy.matched_spec (env : GsEnv) {F : Type _}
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
            fnInst.call_mut self (ln, s) = ok (res, self1) ⦄
end RecallsLossy

section RecallsBytes
open sinks.Bytes.Insts
recall sinks.Bytes.matched_spec (env : GsEnv) {F : Type _}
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
        | some ln => fnInst.call_mut self (ln, mat.bytes) = ok (res, self1) ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_searcher.sink.SinkError.error_io_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 core.io.error.Error,
 alloc.string.ToString.Blanket.to_string,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms SinkError.error_io_default_spec

/--
info: 'grep_searcher.sink.SinkError.error_config_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 alloc.string.ToString.Blanket.to_string,
 LineTerminator.Insts.CoreFmtDebug.fmt,
 alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms SinkError.error_config_default_spec

/--
info: 'grep_searcher.sink.IoError.error_io_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms IoError.error_io_spec

/--
info: 'grep_searcher.sink.IoError.error_message_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 io_error_other,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 core.io.error.Error,
 Utf8Error,
 alloc.string.ToString.Blanket.to_string]
-/
#guard_msgs in
#print axioms IoError.error_message_spec

/--
info: 'grep_searcher.sink.Sink.context_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding]
-/
#guard_msgs in
#print axioms Sink.context_default_spec

/--
info: 'grep_searcher.sink.Sink.context_break_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding]
-/
#guard_msgs in
#print axioms Sink.context_break_default_spec

/--
info: 'grep_searcher.sink.Sink.binary_data_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding]
-/
#guard_msgs in
#print axioms Sink.binary_data_default_spec

/--
info: 'grep_searcher.sink.Sink.begin_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding]
-/
#guard_msgs in
#print axioms Sink.begin_default_spec

/--
info: 'grep_searcher.sink.Sink.finish_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding]
-/
#guard_msgs in
#print axioms Sink.finish_default_spec

/--
info: 'grep_searcher.sink.BoxSink.matched_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms BoxSink.matched_spec

/--
info: 'grep_searcher.sink.BoxSink.context_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms BoxSink.context_spec

/--
info: 'grep_searcher.sink.BoxSink.context_break_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms BoxSink.context_break_spec

/--
info: 'grep_searcher.sink.BoxSink.binary_data_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms BoxSink.binary_data_spec

/--
info: 'grep_searcher.sink.BoxSink.begin_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms BoxSink.begin_spec

/--
info: 'grep_searcher.sink.BoxSink.finish_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms BoxSink.finish_spec

/--
info: 'grep_searcher.sink.SinkFinish.byte_count_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SinkFinish.byte_count_spec

/--
info: 'grep_searcher.sink.SinkFinish.binary_byte_offset_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SinkFinish.binary_byte_offset_spec

/--
info: 'grep_searcher.sink.SinkMatch.bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound, LineTerminator]
-/
#guard_msgs in
#print axioms SinkMatch.bytes_spec

/--
info: 'grep_searcher.sink.SinkMatch.lines_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 core.cell.RefCell,
 ByteSet.contains,
 LineTerminator.as_byte,
 LineTerminator.as_bytes,
 encoding_opaque.Encoding,
 core.io.error.Error,
 Utf8Error,
 LineTerminator.Insts.CoreCloneClone.clone,
 LineTerminator.Insts.CoreCmpPartialEqLineTerminator.eq]
-/
#guard_msgs in
#print axioms SinkMatch.lines_spec

/--
info: 'grep_searcher.sink.SinkMatch.absolute_byte_offset_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator]
-/
#guard_msgs in
#print axioms SinkMatch.absolute_byte_offset_spec

/--
info: 'grep_searcher.sink.SinkMatch.line_number_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator]
-/
#guard_msgs in
#print axioms SinkMatch.line_number_spec

/--
info: 'grep_searcher.sink.SinkMatch.buffer_spec' depends on axioms: [propext, Classical.choice, Quot.sound, LineTerminator]
-/
#guard_msgs in
#print axioms SinkMatch.buffer_spec

/--
info: 'grep_searcher.sink.SinkMatch.bytes_range_in_buffer_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 core.ops.range.Range.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms SinkMatch.bytes_range_in_buffer_spec

/--
info: 'grep_searcher.sink.SinkContext.bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SinkContext.bytes_spec

/--
info: 'grep_searcher.sink.SinkContext.kind_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SinkContext.kind_spec

/--
info: 'grep_searcher.sink.SinkContext.absolute_byte_offset_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SinkContext.absolute_byte_offset_spec

/--
info: 'grep_searcher.sink.SinkContext.line_number_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SinkContext.line_number_spec

/--
info: 'grep_searcher.sink.sinks.UTF8.matched_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 io_error_other,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error,
 core.str.converts.from_utf8,
 Utf8Error,
 alloc.string.ToString.Blanket.to_string,
 Utf8Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms sinks.UTF8.matched_spec

/--
info: 'grep_searcher.sink.sinks.Lossy.matched_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 io_error_other,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.borrow.Cow.into_owned,
 alloc.string.String.from_utf8_lossy,
 core.io.error.Error,
 core.str.converts.from_utf8,
 Utf8Error,
 alloc.string.ToString.Blanket.to_string,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
-/
#guard_msgs in
#print axioms sinks.Lossy.matched_spec

/--
info: 'grep_searcher.sink.sinks.Bytes.matched_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 io_error_other,
 core.cell.RefCell,
 encoding_opaque.Encoding,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error,
 Utf8Error,
 alloc.string.ToString.Blanket.to_string]
-/
#guard_msgs in
#print axioms sinks.Bytes.matched_spec

-- === End axiom guards ===

end RecallsBytes

end Specs.GrepSearcher.Sink
