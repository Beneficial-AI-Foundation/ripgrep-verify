import Aeneas
import Proofs.GrepPrinter.Standard

/-!
# Public API Specifications for `grep_printer::standard`

Recalled specification statements for `crates/printer/src/standard.rs`.
-/

namespace Specs.GrepPrinter.Standard

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.standard grep_printer.std.time
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Standard

recall StandardBuilder.new_spec
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    StandardBuilder.new ⦃ (b : StandardBuilder) =>
      standardDefaultConfigPost colorView hArcVal optArcVal vecArcVal b.config ⦄

recall StandardBuilder.build_spec
    {W : Type _} (wInst : PrinterWriteColor W) (self : StandardBuilder) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract) :
    StandardBuilder.build wInst self wtr ⦃ (s : standard.Standard W) =>
      standardConfigEquiv colorView hArcVal optArcVal vecArcVal s.config self.config ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄

recall StandardBuilder.build_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (self : StandardBuilder) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (noColInner : PrinterNoColor W → W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hNoCol : NoColorModel wInst noColInner)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract) :
    StandardBuilder.build_no_color wInst self wtr ⦃ (s : standard.Standard (PrinterNoColor W)) =>
      standardConfigEquiv colorView hArcVal optArcVal vecArcVal s.config self.config ∧
      noColInner (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄

recall StandardBuilder.color_specs_spec (self : StandardBuilder) (specs : color.ColorSpecs) :
    StandardBuilder.color_specs self specs
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with colors := specs } out back ⦄

recall StandardBuilder.hyperlink_spec (self : StandardBuilder) (cfg : hyperlink.HyperlinkConfig) :
    StandardBuilder.hyperlink self cfg
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with hyperlink := cfg } out back ⦄

recall StandardBuilder.stats_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.stats self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with stats := yes } out back ⦄

recall StandardBuilder.heading_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.heading self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with heading := yes } out back ⦄

recall StandardBuilder.path_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.path self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with path := yes } out back ⦄

recall StandardBuilder.only_matching_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.only_matching self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with only_matching := yes } out back ⦄

recall StandardBuilder.per_match_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.per_match self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with per_match := yes } out back ⦄

recall StandardBuilder.per_match_one_line_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.per_match_one_line self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config)
          { self.config with per_match_one_line := yes } out back ⦄

recall StandardBuilder.replacement_spec
    (self : StandardBuilder) (rep : Option (alloc.vec.Vec Std.U8))
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hOptArc : ArcOpsContract optArcVal) :
    StandardBuilder.replacement self rep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.replacement)
          (fun r => { self.config with replacement := r }) optArcVal rep out back ⦄

recall StandardBuilder.max_columns_spec (self : StandardBuilder) (lim : Option Std.U64) :
    StandardBuilder.max_columns self lim
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with max_columns := lim } out back ⦄

recall StandardBuilder.max_columns_preview_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.max_columns_preview self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config)
          { self.config with max_columns_preview := yes } out back ⦄

recall StandardBuilder.column_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.column self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with column := yes } out back ⦄

recall StandardBuilder.byte_offset_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.byte_offset self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with byte_offset := yes } out back ⦄

recall StandardBuilder.trim_ascii_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.trim_ascii self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with trim_ascii := yes } out back ⦄

recall StandardBuilder.separator_search_spec
    (self : StandardBuilder) (sep : Option (alloc.vec.Vec Std.U8))
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hOptArc : ArcOpsContract optArcVal) :
    StandardBuilder.separator_search self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_search)
          (fun ss => { self.config with separator_search := ss }) optArcVal sep out back ⦄

recall StandardBuilder.separator_context_spec
    (self : StandardBuilder) (sep : Option (alloc.vec.Vec Std.U8))
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hOptArc : ArcOpsContract optArcVal) :
    StandardBuilder.separator_context self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_context)
          (fun sc => { self.config with separator_context := sc }) optArcVal sep out back ⦄

recall StandardBuilder.separator_field_match_spec
    (self : StandardBuilder) (sep : alloc.vec.Vec Std.U8)
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hVecArc : ArcOpsContract vecArcVal) :
    StandardBuilder.separator_field_match self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_field_match)
          (fun sf => { self.config with separator_field_match := sf })
          vecArcVal sep out back ⦄

recall StandardBuilder.separator_field_context_spec
    (self : StandardBuilder) (sep : alloc.vec.Vec Std.U8)
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hVecArc : ArcOpsContract vecArcVal) :
    StandardBuilder.separator_field_context self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_field_context)
          (fun sf => { self.config with separator_field_context := sf })
          vecArcVal sep out back ⦄

recall StandardBuilder.separator_path_spec (self : StandardBuilder) (sep : Option Std.U8) :
    StandardBuilder.separator_path self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with separator_path := sep } out back ⦄

recall StandardBuilder.escape_path_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.escape_path self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with escape_path := yes } out back ⦄

recall StandardBuilder.path_terminator_spec (self : StandardBuilder) (term : Option Std.U8) :
    StandardBuilder.path_terminator self term
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config)
          { self.config with path_terminator := term } out back ⦄

recall standard_new_spec
    {W : Type _} (wInst : PrinterWriteColor W) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    standard.Standard.new wInst wtr ⦃ (s : standard.Standard W) =>
      standardDefaultConfigPost colorView hArcVal optArcVal vecArcVal s.config ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄

recall StandardNoColor.new_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (noColInner : PrinterNoColor W → W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hNoCol : NoColorModel wInst noColInner)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    StandardNoColor.new_no_color wInst wtr ⦃ (s : standard.Standard (PrinterNoColor W)) =>
      standardDefaultConfigPost colorView hArcVal optArcVal vecArcVal s.config ∧
      noColInner (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄

recall standard_sink_spec
    {W M C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (self : standard.Standard W) (matcher : M)
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (supportsColor : Bool)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hSupp : wInst.supports_color (rcVal self.wtr).wtr ⦃ (b : Bool) => b = supportsColor ⦄) :
    standard.Standard.sink wInst mInst self matcher
      ⦃ ((out, back) : StandardSink M W C E × (StandardSink M W C E → standard.Standard W)) =>
        standardSinkInitPost nanos nowVal colorView hArcVal optArcVal bufVal supportsColor
          self matcher (fun o => o = none) out back ⦄

recall standard_sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : standard.Standard W) (matcher : M) (path : P) (pathVal : PrinterPathT)
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (pathBytes : PrinterPathT → List Std.U8)
    (supportsColor : Bool)
    (hAsRef : self.config.path = true → asRef.as_ref path ⦃ (q : PrinterPathT) => q = pathVal ⦄)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hPath : PathBytesModel pathBytes)
    (hSupp : wInst.supports_color (rcVal self.wtr).wtr ⦃ (b : Bool) => b = supportsColor ⦄)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStd : GrepPrinterStdContract)
    (hBstr : GrepPrinterBstrContract)
    (hCap :
      self.config.path = true →
      (printerPathDisplayBytes self.config.separator_path self.config.escape_path
        (pathBytes pathVal)).length ≤ Isize.max.toNat) :
    standard.Standard.sink_with_path wInst mInst asRef self matcher path
      ⦃ ((out, back) : StandardSink M W C E × (StandardSink M W C E → standard.Standard W)) =>
        standardSinkInitPost nanos nowVal colorView hArcVal optArcVal bufVal supportsColor
          self matcher
          (fun o =>
            match o with
            | some pp =>
              self.config.path = true ∧
              PrinterPathInitPost self.config.separator_path self.config.escape_path
                (pathBytes pathVal) pp
            | none => self.config.path = false)
          out back ⦄

recall standard_has_written_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hNoOv : CounterTotalFits (rcVal self.wtr)) :
    standard.Standard.has_written self ⦃ (b : Bool) =>
      b = CounterHasWrittenBool (rcVal self.wtr) ⦄

recall standard_has_written_overflow
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hOv : U64.max < (rcVal self.wtr).total_count.val + (rcVal self.wtr).count.val) :
    standard.Standard.has_written self = fail .integerOverflow

recall standard_get_mut_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    standard.Standard.get_mut self ⦃ ((w, back) : W × (W → standard.Standard W)) =>
      w = (rcVal self.wtr).wtr ∧
      ∀ (w' : W),
        let s' := back w'
        s'.config = self.config ∧
        s'.«matches» = self.«matches» ∧
        rcVal s'.wtr = { rcVal self.wtr with wtr := w' } ⦄

recall standard_into_inner_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    standard.Standard.into_inner self ⦃ (w : W) => w = (rcVal self.wtr).wtr ⦄

recall StandardSink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.has_match mInst wInst self ⦃ (b : Bool) =>
      b = decide (self.match_count > 0#u64) ⦄

recall StandardSink.match_count_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.impl.match_count mInst wInst self ⦃ (n : Std.U64) => n = self.match_count ⦄

recall StandardSink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.impl.binary_byte_offset mInst wInst self ⦃ (o : Option Std.U64) =>
      match o, self.binary_byte_offset with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄

recall StandardSink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E)
    (hCore : GrepPrinterCoreContract) :
    StandardSink.impl.stats mInst wInst self ⦃ (st : Option PrinterStats) =>
      match st, self.stats with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄

end Specs.GrepPrinter.Standard
