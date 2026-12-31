import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::standard`

Stage 2 specification statements for `StandardBuilder`, `Standard`, and `StandardSink`
(including the extracted `Sink` backing lifecycle methods).
-/

namespace Proofs.GrepPrinter.Standard

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.standard
open Specs.Defs.GrepPrinter

@[step]
theorem StandardBuilder.new_spec
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view)
    (hHDef : hConfigDefault ⦃ _ => True ⦄)
    (arcOptVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArcOpt : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcOptVal })
    (arcVecVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArcVec : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVecVal }) :
    standard.StandardBuilder.new ⦃ b =>
      colorSpecsViewOf view b.config.colors = {} ∧
      b.config.stats = false ∧
      b.config.heading = false ∧
      b.config.path = true ∧
      b.config.only_matching = false ∧
      b.config.per_match = false ∧
      b.config.per_match_one_line = false ∧
      arcOptVal b.config.replacement = none ∧
      b.config.max_columns = none ∧
      b.config.max_columns_preview = false ∧
      b.config.column = false ∧
      b.config.byte_offset = false ∧
      b.config.trim_ascii = false ∧
      arcOptVal b.config.separator_search = none ∧
      (∃ v, arcOptVal b.config.separator_context = some v ∧ v.val = [45#u8, 45#u8]) ∧
      (arcVecVal b.config.separator_field_match).val = [58#u8] ∧
      (arcVecVal b.config.separator_field_context).val = [45#u8] ∧
      b.config.separator_path = none ∧
      b.config.escape_path = false ∧
      b.config.path_terminator = none ⦄ := by
  sorry

@[step]
theorem StandardBuilder.build_spec
    {W : Type _} (wInst : PrinterWriteColor W) (self : standard.StandardBuilder) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hClone : standardConfigClone self.config ⦃ c => c = self.config ⦄) :
    standard.StandardBuilder.build wInst self wtr ⦃ s =>
      s.config = self.config ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  sorry

@[step]
theorem StandardBuilder.build_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (self : standard.StandardBuilder) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hTerm : GrepPrinterTermcolorContract)
    (hClone : standardConfigClone self.config ⦃ c => c = self.config ⦄) :
    standard.StandardBuilder.build_no_color wInst self wtr ⦃ s =>
      s.config = self.config ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  sorry

@[step]
theorem StandardBuilder.color_specs_spec
    (self : standard.StandardBuilder) (specs : color.ColorSpecs) :
    standard.StandardBuilder.color_specs self specs ⦃ p =>
      p.1.config = { self.config with colors := specs } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.hyperlink_spec
    (self : standard.StandardBuilder) (cfg : hyperlink.HyperlinkConfig) :
    standard.StandardBuilder.hyperlink self cfg ⦃ p =>
      p.1.config = { self.config with hyperlink := cfg } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.stats_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.stats self yes ⦃ p =>
      p.1.config = { self.config with stats := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.heading_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.heading self yes ⦃ p =>
      p.1.config = { self.config with heading := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.path_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.path self yes ⦃ p =>
      p.1.config = { self.config with path := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.only_matching_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.only_matching self yes ⦃ p =>
      p.1.config = { self.config with only_matching := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.per_match_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.per_match self yes ⦃ p =>
      p.1.config = { self.config with per_match := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.per_match_one_line_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.per_match_one_line self yes ⦃ p =>
      p.1.config = { self.config with per_match_one_line := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.replacement_spec
    (self : standard.StandardBuilder) (rep : Option (alloc.vec.Vec Std.U8))
    (arcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    standard.StandardBuilder.replacement self rep ⦃ p =>
      arcVal p.1.config.replacement = rep ∧
      p.1.config = { self.config with replacement := p.1.config.replacement } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.max_columns_spec
    (self : standard.StandardBuilder) (lim : Option Std.U64) :
    standard.StandardBuilder.max_columns self lim ⦃ p =>
      p.1.config = { self.config with max_columns := lim } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.max_columns_preview_spec
    (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.max_columns_preview self yes ⦃ p =>
      p.1.config = { self.config with max_columns_preview := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.column_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.column self yes ⦃ p =>
      p.1.config = { self.config with column := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.byte_offset_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.byte_offset self yes ⦃ p =>
      p.1.config = { self.config with byte_offset := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.trim_ascii_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.trim_ascii self yes ⦃ p =>
      p.1.config = { self.config with trim_ascii := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.separator_search_spec
    (self : standard.StandardBuilder) (sep : Option (alloc.vec.Vec Std.U8))
    (arcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    standard.StandardBuilder.separator_search self sep ⦃ p =>
      arcVal p.1.config.separator_search = sep ∧
      p.1.config = { self.config with separator_search := p.1.config.separator_search } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.separator_context_spec
    (self : standard.StandardBuilder) (sep : Option (alloc.vec.Vec Std.U8))
    (arcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    standard.StandardBuilder.separator_context self sep ⦃ p =>
      arcVal p.1.config.separator_context = sep ∧
      p.1.config = { self.config with separator_context := p.1.config.separator_context } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.separator_field_match_spec
    (self : standard.StandardBuilder) (sep : alloc.vec.Vec Std.U8)
    (arcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    standard.StandardBuilder.separator_field_match self sep ⦃ p =>
      arcVal p.1.config.separator_field_match = sep ∧
      p.1.config =
        { self.config with separator_field_match := p.1.config.separator_field_match } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.separator_field_context_spec
    (self : standard.StandardBuilder) (sep : alloc.vec.Vec Std.U8)
    (arcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    standard.StandardBuilder.separator_field_context self sep ⦃ p =>
      arcVal p.1.config.separator_field_context = sep ∧
      p.1.config =
        { self.config with separator_field_context := p.1.config.separator_field_context } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.separator_path_spec
    (self : standard.StandardBuilder) (sep : Option Std.U8) :
    standard.StandardBuilder.separator_path self sep ⦃ p =>
      p.1.config = { self.config with separator_path := sep } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.escape_path_spec (self : standard.StandardBuilder) (yes : Bool) :
    standard.StandardBuilder.escape_path self yes ⦃ p =>
      p.1.config = { self.config with escape_path := yes } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem StandardBuilder.path_terminator_spec
    (self : standard.StandardBuilder) (term : Option Std.U8) :
    standard.StandardBuilder.path_terminator self term ⦃ p =>
      p.1.config = { self.config with path_terminator := term } ∧ ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem standard_new_spec
    {W : Type _} (wInst : PrinterWriteColor W) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view)
    (hHDef : hConfigDefault ⦃ _ => True ⦄)
    (arcOptVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArcOpt : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcOptVal })
    (arcVecVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArcVec : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVecVal })
    (hClone : ∀ c, standardConfigClone c ⦃ c' => c' = c ⦄) :
    standard.Standard.new wInst wtr ⦃ s =>
      s.config.path = true ∧
      s.config.heading = false ∧
      s.config.stats = false ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  sorry

@[step]
theorem StandardNoColor.new_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (wtr : W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hTerm : GrepPrinterTermcolorContract)
    (hHDef : hConfigDefault ⦃ _ => True ⦄)
    (arcOptVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArcOpt : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcOptVal })
    (arcVecVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArcVec : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVecVal })
    (hClone : ∀ c, standardConfigClone c ⦃ c' => c' = c ⦄) :
    standard.StandardNoColor.new_no_color wInst wtr ⦃ s =>
      s.config.path = true ∧
      s.config.heading = false ∧
      s.config.stats = false ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  sorry

@[step]
theorem standard_sink_spec
    {W M C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (self : standard.Standard W) (matcher : M)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view)
    (arcOptVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArcOpt : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcOptVal })
    (hSupp : wInst.supports_color (rcVal self.wtr).wtr ⦃ _ => True ⦄)
    (hInterp : hyperlink.Interpolator.new self.config.hyperlink ⦃ _ => True ⦄)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract) :
    standard.Standard.sink wInst mInst self matcher ⦃ p =>
      p.1.matcher = matcher ∧
      p.1.standard = self ∧
      p.1.path = none ∧
      p.1.match_count = 0#u64 ∧
      p.1.binary_byte_offset = none ∧
      p.1.stats.isSome = self.config.stats ∧
      ∀ s', p.2 s' = s'.standard ⦄ := by
  sorry

@[step]
theorem standard_sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : standard.Standard W) (matcher : M) (path : P)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view)
    (arcOptVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArcOpt : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcOptVal })
    (hAsRef : ∀ x, asRef.as_ref x ⦃ _ => True ⦄)
    (hSupp : wInst.supports_color (rcVal self.wtr).wtr ⦃ _ => True ⦄)
    (hInterp : hyperlink.Interpolator.new self.config.hyperlink ⦃ _ => True ⦄)
    (hPath : GrepPrinterPathToBytesContract)
    (hOnce : onceCellNew (Option hyperlink.HyperlinkPath) ⦃ _ => True ⦄)
    (hBstr : GrepPrinterBstrCharContract)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract) :
    standard.Standard.sink_with_path wInst mInst asRef self matcher path ⦃ p =>
      p.1.matcher = matcher ∧
      p.1.standard = self ∧
      p.1.path.isSome = self.config.path ∧
      p.1.match_count = 0#u64 ∧
      p.1.binary_byte_offset = none ∧
      p.1.stats.isSome = self.config.stats ∧
      ∀ s', p.2 s' = s'.standard ⦄ := by
  sorry

@[step]
theorem standard_has_written_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal }) :
    standard.Standard.has_written self ⦃ b =>
      b = decide ((rcVal self.wtr).total_count > 0#u64) ⦄ := by
  sorry

@[step]
theorem standard_get_mut_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal }) :
    standard.Standard.get_mut self ⦃ p =>
      p.1 = (rcVal self.wtr).wtr ∧
      ∀ w', (rcVal (p.2 w').wtr).wtr = w' ∧ (p.2 w').config = self.config ⦄ := by
  sorry

@[step]
theorem standard_into_inner_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal }) :
    standard.Standard.into_inner self ⦃ w => w = (rcVal self.wtr).wtr ⦄ := by
  sorry

@[step]
theorem StandardSink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : standard.StandardSink M W C E) :
    standard.StandardSink.has_match mInst wInst self ⦃ b =>
      b = decide (self.match_count > 0#u64) ⦄ := by
  sorry

@[step]
theorem StandardSink.match_count_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.impl.match_count mInst wInst self ⦃ n =>
      n = self.match_count ⦄ := by
  sorry

@[step]
theorem StandardSink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.impl.binary_byte_offset mInst wInst self ⦃ o =>
      o = self.binary_byte_offset ⦄ := by
  sorry

@[step]
theorem StandardSink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E)
    (hOpt : GrepPrinterOptionAsRefContract) :
    StandardSink.impl.stats mInst wInst self ⦃ st => st = self.stats ⦄ := by
  sorry

@[step]
theorem StandardSink.begin_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : standard.StandardSink M W C E) (searcher : PrinterSearcher)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hInst : GrepPrinterInstantContract) :
    standard.StandardSink.begin_impl mInst wInst self searcher ⦃ res =>
      res.1 = .Ok true ∧
      res.2.1.match_count = 0#u64 ∧
      res.2.1.binary_byte_offset = none ∧
      (rcVal res.2.1.standard.wtr).count = 0#u64 ⦄ := by
  sorry

@[step]
theorem StandardSink.binary_data_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : standard.StandardSink M W C E) (searcher : PrinterSearcher) (off : Std.U64)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hLog : GrepPrinterLogHooksContract) :
    standard.StandardSink.binary_data_impl mInst wInst self searcher off ⦃ res =>
      res.1 = .Ok true ∧
      res.2.1 = { self with binary_byte_offset := some off } ∧
      ∀ s', res.2.2 s' = { self with standard := s'.standard } ⦄ := by
  sorry

@[step]
theorem StandardSink.context_break_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : standard.StandardSink M W C E) (searcher : PrinterSearcher)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hCw : GrepPrinterCounterWriteAllContract)
    (hSearch : GrepPrinterSearchBoundaryContract) :
    standard.StandardSink.context_break_impl mInst wInst self searcher ⦃ res =>
      res.2.1.match_count = self.match_count ∧
      res.2.1.binary_byte_offset = self.binary_byte_offset ∧
      (res.1 = .Ok true ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

@[step]
theorem StandardSink.matched_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : standard.StandardSink M W C E) (searcher : PrinterSearcher) (mat : PrinterSinkMatch)
    (hNoOv : self.match_count.val + 1 ≤ U64.max)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hOpaque : GrepPrinterSinkOpaqueHelpersContract)
    (hCw : GrepPrinterCounterWriteAllContract) :
    standard.StandardSink.matched_impl mInst wInst self searcher mat ⦃ res =>
      res.2.1.match_count.val = self.match_count.val + 1 ∧
      (res.1 = .Ok true ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

@[step]
theorem StandardSink.context_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : standard.StandardSink M W C E) (searcher : PrinterSearcher) (ctx : PrinterSinkContext)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hOpaque : GrepPrinterSinkOpaqueHelpersContract)
    (hCw : GrepPrinterCounterWriteAllContract) :
    standard.StandardSink.context_impl mInst wInst self searcher ctx ⦃ res =>
      res.2.1.match_count = self.match_count ∧
      (res.1 = .Ok true ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

@[step]
theorem StandardSink.finish_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : standard.StandardSink M W C E) (searcher : PrinterSearcher) (fin : PrinterSinkFinish)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := rcVal })
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract)
    (hCw : GrepPrinterCounterWriteAllContract) :
    standard.StandardSink.finish_impl mInst wInst self searcher fin ⦃ res =>
      res.2.1.stats.isSome = self.stats.isSome ∧
      (res.1 = .Ok () ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

end Proofs.GrepPrinter.Standard
