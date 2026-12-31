import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::summary`

Stage 2 specification statements for `SummaryKind`, `SummaryBuilder`, `Summary`, and `SummarySink`
(including the extracted `Sink` backing lifecycle methods).
-/

namespace Proofs.GrepPrinter.Summary

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.summary
open Specs.Defs.GrepPrinter

@[step]
theorem SummaryBuilder.new_spec
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view)
    (hHDef : hConfigDefault ⦃ _ => True ⦄)
    (arcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    summary.SummaryBuilder.new ⦃ b =>
      b.config.kind = .Count ∧
      colorSpecsViewOf view b.config.colors = {} ∧
      b.config.stats = false ∧
      b.config.path = true ∧
      b.config.exclude_zero = true ∧
      (arcVal b.config.separator_field).val = [58#u8] ∧
      b.config.separator_path = none ∧
      b.config.escape_path = false ∧
      b.config.path_terminator = none ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.build_spec
    {W : Type _} (wInst : PrinterWriteColor W) (self : summary.SummaryBuilder) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hClone : summaryConfigClone self.config ⦃ c => c = self.config ⦄) :
    summary.SummaryBuilder.build wInst self wtr ⦃ s =>
      s.config = self.config ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.build_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (self : summary.SummaryBuilder) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hTerm : GrepPrinterTermcolorContract)
    (hClone : summaryConfigClone self.config ⦃ c => c = self.config ⦄) :
    summary.SummaryBuilder.build_no_color wInst self wtr ⦃ s =>
      s.config = self.config ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.kind_spec (self : summary.SummaryBuilder) (k : summary.SummaryKind) :
    summary.SummaryBuilder.kind self k ⦃ p =>
      p.1.config = { self.config with kind := k } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.color_specs_spec
    (self : summary.SummaryBuilder) (specs : color.ColorSpecs) :
    summary.SummaryBuilder.color_specs self specs ⦃ p =>
      p.1.config = { self.config with colors := specs } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.hyperlink_spec
    (self : summary.SummaryBuilder) (cfg : hyperlink.HyperlinkConfig) :
    summary.SummaryBuilder.hyperlink self cfg ⦃ p =>
      p.1.config = { self.config with hyperlink := cfg } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.stats_spec (self : summary.SummaryBuilder) (yes : Bool) :
    summary.SummaryBuilder.stats self yes ⦃ p =>
      p.1.config = { self.config with stats := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.path_spec (self : summary.SummaryBuilder) (yes : Bool) :
    summary.SummaryBuilder.path self yes ⦃ p =>
      p.1.config = { self.config with path := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.exclude_zero_spec (self : summary.SummaryBuilder) (yes : Bool) :
    summary.SummaryBuilder.exclude_zero self yes ⦃ p =>
      p.1.config = { self.config with exclude_zero := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.separator_field_spec
    (self : summary.SummaryBuilder) (sep : alloc.vec.Vec Std.U8)
    (arcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    summary.SummaryBuilder.separator_field self sep ⦃ p =>
      arcVal p.1.config.separator_field = sep ∧
      p.1.config = { self.config with separator_field := p.1.config.separator_field } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.separator_path_spec
    (self : summary.SummaryBuilder) (sep : Option Std.U8) :
    summary.SummaryBuilder.separator_path self sep ⦃ p =>
      p.1.config = { self.config with separator_path := sep } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.escape_path_spec (self : summary.SummaryBuilder) (yes : Bool) :
    summary.SummaryBuilder.escape_path self yes ⦃ p =>
      p.1.config = { self.config with escape_path := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem SummaryBuilder.path_terminator_spec
    (self : summary.SummaryBuilder) (term : Option Std.U8) :
    summary.SummaryBuilder.path_terminator self term ⦃ p =>
      p.1.config = { self.config with path_terminator := term } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem summary_new_spec
    {W : Type _} (wInst : PrinterWriteColor W) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view)
    (hHDef : hConfigDefault ⦃ _ => True ⦄)
    (arcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal })
    (hClone : ∀ c, summaryConfigClone c ⦃ c' => c' = c ⦄) :
    summary.Summary.new wInst wtr ⦃ s =>
      s.config.kind = .Count ∧
      s.config.path = true ∧
      s.config.exclude_zero = true ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  sorry

@[step]
theorem SummaryNoColor.new_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hTerm : GrepPrinterTermcolorContract)
    (hHDef : hConfigDefault ⦃ _ => True ⦄)
    (arcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal })
    (hClone : ∀ c, summaryConfigClone c ⦃ c' => c' = c ⦄) :
    summary.SummaryNoColor.new_no_color wInst wtr ⦃ s =>
      s.config.kind = .Count ∧
      s.config.path = true ∧
      s.config.exclude_zero = true ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  sorry

@[step]
theorem summary_sink_spec
    {W M C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (self : summary.Summary W) (matcher : M)
    (hInterp : hyperlink.Interpolator.new self.config.hyperlink ⦃ _ => True ⦄)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract) :
    summary.Summary.sink wInst mInst self matcher ⦃ p =>
      p.1.matcher = matcher ∧
      p.1.printer = self ∧
      p.1.path = none ∧
      p.1.match_count = 0#u64 ∧
      p.1.binary_byte_offset = none ∧
      p.1.stats.isSome = (self.config.stats || summaryKindRequiresStats self.config.kind) ∧
      p.1.kind = self.config.kind ∧
      p.1.invert_match_result = summaryKindInvertsMatch self.config.kind ∧
      ∀ s', p.2 s' = s'.printer ⦄ := by
  sorry

@[step]
theorem summary_sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : summary.Summary W) (matcher : M) (path : P)
    (hAsRef : ∀ x, asRef.as_ref x ⦃ _ => True ⦄)
    (hInterp : hyperlink.Interpolator.new self.config.hyperlink ⦃ _ => True ⦄)
    (hPath : GrepPrinterPathToBytesContract)
    (hOnce : onceCellNew (Option hyperlink.HyperlinkPath) ⦃ _ => True ⦄)
    (hBstr : GrepPrinterBstrCharContract)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract) :
    summary.Summary.sink_with_path wInst mInst asRef self matcher path ⦃ p =>
      p.1.matcher = matcher ∧
      p.1.printer = self ∧
      p.1.path.isSome = (self.config.path || summaryKindRequiresPath self.config.kind) ∧
      p.1.match_count = 0#u64 ∧
      p.1.binary_byte_offset = none ∧
      p.1.stats.isSome = (self.config.stats || summaryKindRequiresStats self.config.kind) ∧
      p.1.kind = self.config.kind ∧
      p.1.invert_match_result = summaryKindInvertsMatch self.config.kind ∧
      ∀ s', p.2 s' = s'.printer ⦄ := by
  sorry

@[step]
theorem summary_has_written_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal }) :
    summary.Summary.has_written self ⦃ b =>
      b = decide ((rcVal self.wtr).total_count > 0#u64) ⦄ := by
  sorry

@[step]
theorem summary_get_mut_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal }) :
    summary.Summary.get_mut self ⦃ p =>
      p.1 = (rcVal self.wtr).wtr ∧
      ∀ w', (rcVal (p.2 w').wtr).wtr = w' ∧ (p.2 w').config = self.config ⦄ := by
  sorry

@[step]
theorem summary_into_inner_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal }) :
    summary.Summary.into_inner self ⦃ w => w = (rcVal self.wtr).wtr ⦄ := by
  sorry

@[step]
theorem SummarySink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : summary.SummarySink M W C E) :
    summary.SummarySink.has_match mInst wInst self ⦃ b =>
      b = ((decide (self.match_count > 0#u64)) != self.invert_match_result) ⦄ := by
  sorry

@[step]
theorem SummarySink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E) :
    SummarySink.impl.binary_byte_offset mInst wInst self ⦃ o =>
      o = self.binary_byte_offset ⦄ := by
  sorry

@[step]
theorem SummarySink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E)
    (hOpt : GrepPrinterOptionAsRefContract) :
    SummarySink.impl.stats mInst wInst self ⦃ st => st = self.stats ⦄ := by
  sorry

@[step]
theorem SummarySink.begin_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E) (searcher : PrinterSearcher)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hInst : GrepPrinterInstantContract)
    (hErrFmt : ∀ s, sinkErrMsg stringDisplayInst s ⦃ _ => True ⦄)
    (hFmt : ∀ a, alloc.fmt.format a ⦃ _ => True ⦄)
    (hMust : ∀ s : String, core.hint.must_use s ⦃ s' => s' = s ⦄) :
    SummarySink.begin_impl mInst wInst self searcher ⦃ res =>
      let cfg := self.printer.config
      let out := res.2.1
      if self.path.isNone && summaryKindRequiresPath cfg.kind then
        (∃ e, res.1 = .Err e) ∧ out = self
      else
        res.1 = .Ok true ∧
        out.match_count = 0#u64 ∧
        out.binary_byte_offset = none ∧
        (rcVal out.printer.wtr).count = 0#u64 ⦄ := by
  sorry

@[step]
theorem SummarySink.binary_data_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : summary.SummarySink M W C E) (searcher : PrinterSearcher) (off : Std.U64)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hLog : GrepPrinterLogHooksContract) :
    summary.SummarySink.binary_data_impl mInst wInst self searcher off ⦃ res =>
      res.1 = .Ok true ∧
      res.2.1 = self ∧
      ∀ s', res.2.2 s' = { self with printer := s'.printer } ⦄ := by
  sorry

@[step]
theorem SummarySink.matched_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : summary.SummarySink M W C E) (searcher : PrinterSearcher) (mat : PrinterSinkMatch)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hOpaque : GrepPrinterSinkOpaqueHelpersContract)
    (hMulti : searcherMultiLine mInst searcher self.matcher ⦃ _ => True ⦄)
    (hNoOv : self.match_count.val + 1 ≤ U64.max) :
    summary.SummarySink.matched_impl mInst wInst self searcher mat ⦃ res =>
      match res.1 with
      | .Ok cont =>
        self.match_count.val ≤ res.2.1.match_count.val ∧
        (self.stats.isSome = true → cont = true) ∧
        (self.stats.isNone = true → cont = !(summaryKindQuitEarly self.kind))
      | .Err _ => res.2.1 = self ⦄ := by
  sorry

@[step]
theorem SummarySink.finish_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : summary.SummarySink M W C E) (searcher : PrinterSearcher) (fin : PrinterSinkFinish)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract)
    (hCw : GrepPrinterCounterWriteAllContract) :
    summary.SummarySink.finish_impl mInst wInst self searcher fin ⦃ res =>
      res.2.1.stats.isSome = self.stats.isSome ∧
      (res.1 = .Ok () ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

end Proofs.GrepPrinter.Summary
