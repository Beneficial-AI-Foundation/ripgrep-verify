import Aeneas
import Proofs.GrepPrinter.Summary

/-!
# Public API Specifications for `grep_printer::summary`

Recalled specification statements for `crates/printer/src/summary.rs`.
-/

namespace Specs.GrepPrinter.Summary

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.summary
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Summary

recall SummaryBuilder.new_spec
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hSepArc : ArcOpsContract sepArcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    SummaryBuilder.new ⦃ (b : SummaryBuilder) =>
      summaryDefaultConfigPost colorView hArcVal sepArcVal b.config ⦄

recall SummaryBuilder.build_spec
    {W : Type _} (wInst : PrinterWriteColor W) (self : SummaryBuilder) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hSepArc : ArcOpsContract sepArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract) :
    SummaryBuilder.build wInst self wtr ⦃ (s : summary.Summary W) =>
      s.config.kind = self.config.kind ∧
      colorSpecsViewOf colorView s.config.colors = colorSpecsViewOf colorView self.config.colors ∧
      hArcVal s.config.hyperlink = hArcVal self.config.hyperlink ∧
      s.config.stats = self.config.stats ∧
      s.config.path = self.config.path ∧
      s.config.exclude_zero = self.config.exclude_zero ∧
      sepArcVal s.config.separator_field = sepArcVal self.config.separator_field ∧
      s.config.separator_path = self.config.separator_path ∧
      s.config.escape_path = self.config.escape_path ∧
      s.config.path_terminator = self.config.path_terminator ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄

recall SummaryBuilder.build_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (self : SummaryBuilder) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (noColInner : PrinterNoColor W → W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hSepArc : ArcOpsContract sepArcVal)
    (hNoCol : NoColorModel wInst noColInner)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract) :
    SummaryBuilder.build_no_color wInst self wtr ⦃ (s : summary.Summary (PrinterNoColor W)) =>
      s.config.kind = self.config.kind ∧
      colorSpecsViewOf colorView s.config.colors = colorSpecsViewOf colorView self.config.colors ∧
      hArcVal s.config.hyperlink = hArcVal self.config.hyperlink ∧
      s.config.stats = self.config.stats ∧
      s.config.path = self.config.path ∧
      s.config.exclude_zero = self.config.exclude_zero ∧
      sepArcVal s.config.separator_field = sepArcVal self.config.separator_field ∧
      s.config.separator_path = self.config.separator_path ∧
      s.config.escape_path = self.config.escape_path ∧
      s.config.path_terminator = self.config.path_terminator ∧
      noColInner (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄

recall SummaryBuilder.kind_spec (self : SummaryBuilder) (k : SummaryKind) :
    SummaryBuilder.kind self k
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with kind := k } out back ⦄

recall SummaryBuilder.color_specs_spec (self : SummaryBuilder) (specs : color.ColorSpecs) :
    SummaryBuilder.color_specs self specs
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with colors := specs } out back ⦄

recall SummaryBuilder.hyperlink_spec (self : SummaryBuilder) (cfg : hyperlink.HyperlinkConfig) :
    SummaryBuilder.hyperlink self cfg
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with hyperlink := cfg } out back ⦄

recall SummaryBuilder.stats_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.stats self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with stats := yes } out back ⦄

recall SummaryBuilder.path_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.path self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with path := yes } out back ⦄

recall SummaryBuilder.exclude_zero_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.exclude_zero self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with exclude_zero := yes } out back ⦄

recall SummaryBuilder.separator_field_spec
    (self : SummaryBuilder) (sep : alloc.vec.Vec Std.U8)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSepArc : ArcOpsContract sepArcVal) :
    SummaryBuilder.separator_field self sep
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        sepArcVal out.config.separator_field = sep ∧
        out.config = { self.config with separator_field := out.config.separator_field } ∧
        ∀ b' : SummaryBuilder, back b' = b' ⦄

recall SummaryBuilder.separator_path_spec (self : SummaryBuilder) (sep : Option Std.U8) :
    SummaryBuilder.separator_path self sep
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with separator_path := sep } out back ⦄

recall SummaryBuilder.escape_path_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.escape_path self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with escape_path := yes } out back ⦄

recall SummaryBuilder.path_terminator_spec (self : SummaryBuilder) (term : Option Std.U8) :
    SummaryBuilder.path_terminator self term
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with path_terminator := term } out back ⦄

recall summary_new_spec
    {W : Type _} (wInst : PrinterWriteColor W) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hSepArc : ArcOpsContract sepArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    summary.Summary.new wInst wtr ⦃ (s : summary.Summary W) =>
      summaryDefaultConfigPost colorView hArcVal sepArcVal s.config ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄

recall SummaryNoColor.new_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (noColInner : PrinterNoColor W → W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hSepArc : ArcOpsContract sepArcVal)
    (hNoCol : NoColorModel wInst noColInner)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    SummaryNoColor.new_no_color wInst wtr ⦃ (s : summary.Summary (PrinterNoColor W)) =>
      summaryDefaultConfigPost colorView hArcVal sepArcVal s.config ∧
      noColInner (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ⦄

recall summary_sink_spec
    {W M C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (self : summary.Summary W) (matcher : M)
    (nanos : PrinterDuration → Nat)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hDur : DurationOpsContract nanos)
    (hHArc : ArcOpsContract hArcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hStd : GrepPrinterStdContract) :
    summary.Summary.sink wInst mInst self matcher
      ⦃ ((out, back) : SummarySink M W C E × (SummarySink M W C E → summary.Summary W)) =>
        summarySinkInitPost nanos hArcVal bufVal self matcher (fun o => o = none) out back ⦄

recall summary_sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : summary.Summary W) (matcher : M) (path : P) (pathVal : PrinterPathT)
    (nanos : PrinterDuration → Nat)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (pathBytes : PrinterPathT → List Std.U8)
    (hAsRef : asRef.as_ref path ⦃ (q : PrinterPathT) => q = pathVal ⦄)
    (hDur : DurationOpsContract nanos)
    (hHArc : ArcOpsContract hArcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hPath : PathBytesModel pathBytes)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStd : GrepPrinterStdContract)
    (hBstr : GrepPrinterBstrContract)
    (hShared : GrepPrinterShared0TContract)
    (hSlice : GrepPrinterSliceContract)
    (hCap :
      (self.config.path || summaryKindRequiresPath self.config.kind) = true →
      (printerPathDisplayBytes self.config.separator_path self.config.escape_path
        (pathBytes pathVal)).length ≤ Usize.max) :
    summary.Summary.sink_with_path wInst mInst asRef self matcher path
      ⦃ ((out, back) : SummarySink M W C E × (SummarySink M W C E → summary.Summary W)) =>
        summarySinkInitPost nanos hArcVal bufVal self matcher
          (fun o =>
            match o with
            | some pp =>
              (self.config.path || summaryKindRequiresPath self.config.kind) = true ∧
              cowBytesOf pp.bytes =
                replaceSeparatorBytes self.config.separator_path (pathBytes pathVal)
            | none =>
              (self.config.path || summaryKindRequiresPath self.config.kind) = false)
          out back ⦄

recall summary_has_written_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hNoOv : (rcVal self.wtr).total_count.val + (rcVal self.wtr).count.val ≤ U64.max) :
    summary.Summary.has_written self ⦃ (b : Bool) =>
      b = decide ((rcVal self.wtr).total_count.val + (rcVal self.wtr).count.val > 0) ⦄

recall summary_has_written_overflow
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hOv : U64.max < (rcVal self.wtr).total_count.val + (rcVal self.wtr).count.val) :
    summary.Summary.has_written self = fail .integerOverflow

recall summary_get_mut_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    summary.Summary.get_mut self ⦃ ((w, back) : W × (W → summary.Summary W)) =>
      w = (rcVal self.wtr).wtr ∧
      ∀ w' : W,
        let s' := back w'
        s'.config = self.config ∧
        rcVal s'.wtr = { rcVal self.wtr with wtr := w' } ⦄

recall summary_into_inner_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    summary.Summary.into_inner self ⦃ (w : W) => w = (rcVal self.wtr).wtr ⦄

recall SummarySink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E) :
    SummarySink.has_match mInst wInst self ⦃ (b : Bool) =>
      b = ((decide (self.match_count > 0#u64)) != self.invert_match_result) ⦄

recall SummarySink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E) :
    SummarySink.impl.binary_byte_offset mInst wInst self ⦃ (o : Option Std.U64) =>
      o = self.binary_byte_offset ⦄

recall SummarySink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E)
    (hCore : GrepPrinterCoreContract) :
    SummarySink.impl.stats mInst wInst self ⦃ (st : Option PrinterStats) =>
      st = self.stats ⦄

end Specs.GrepPrinter.Summary
