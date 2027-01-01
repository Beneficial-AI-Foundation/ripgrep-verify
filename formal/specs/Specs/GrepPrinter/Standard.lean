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

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 alloc.string.ToString.Blanket.to_string,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default,
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms StandardBuilder.new_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.HyperlinkSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 alloc.sync.Arc.new,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.io.error.Error,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms StandardBuilder.build_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.build_no_color_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.NoColor,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 termcolor.NoColor.new,
 alloc.sync.Arc.new,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.io.error.Error,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms StandardBuilder.build_no_color_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.color_specs_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.color_specs_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.hyperlink_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.hyperlink_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.stats_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.stats_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.heading_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.heading_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.path_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.only_matching_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.only_matching_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.per_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.per_match_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.per_match_one_line_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.per_match_one_line_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.replacement_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms StandardBuilder.replacement_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.max_columns_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.max_columns_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.max_columns_preview_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.max_columns_preview_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.column_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.column_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.byte_offset_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.byte_offset_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.trim_ascii_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.trim_ascii_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.separator_search_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms StandardBuilder.separator_search_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.separator_context_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms StandardBuilder.separator_context_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.separator_field_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms StandardBuilder.separator_field_match_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.separator_field_context_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms StandardBuilder.separator_field_context_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.separator_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.separator_path_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.escape_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.escape_path_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardBuilder.path_terminator_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms StandardBuilder.path_terminator_spec

/--
info: 'Proofs.GrepPrinter.Standard.standard_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.HyperlinkSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.io.error.Error,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 alloc.string.ToString.Blanket.to_string,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default,
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms standard_new_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardNoColor.new_no_color_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.NoColor,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 termcolor.NoColor.new,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.io.error.Error,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 alloc.string.ToString.Blanket.to_string,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default,
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms StandardNoColor.new_no_color_spec

/--
info: 'Proofs.GrepPrinter.Standard.standard_sink_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.HyperlinkSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 Instant,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 alloc.sync.Arc.new,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.io.error.Error,
 Instant.now,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add]
-/
#guard_msgs in
#print axioms standard_sink_spec

/--
info: 'Proofs.GrepPrinter.Standard.standard_has_written_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms standard_has_written_spec

/--
info: 'Proofs.GrepPrinter.Standard.standard_has_written_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms standard_has_written_overflow

/--
info: 'Proofs.GrepPrinter.Standard.standard_get_mut_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms standard_get_mut_spec

/--
info: 'Proofs.GrepPrinter.Standard.standard_into_inner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms standard_into_inner_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardSink.has_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.HyperlinkSpec,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.time.Duration,
 Instant,
 core.cell.once.OnceCell,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms StandardSink.has_match_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardSink.match_count_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.HyperlinkSpec,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.time.Duration,
 Instant,
 core.cell.once.OnceCell,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms StandardSink.match_count_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardSink.binary_byte_offset_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.HyperlinkSpec,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.time.Duration,
 Instant,
 core.cell.once.OnceCell,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms StandardSink.binary_byte_offset_spec

/--
info: 'Proofs.GrepPrinter.Standard.StandardSink.stats_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_printer.grep_matcher.Match,
 termcolor.ColorSpec,
 termcolor.HyperlinkSpec,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 Instant,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.io.error.Error,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms StandardSink.stats_spec

-- === End axiom guards ===

end Specs.GrepPrinter.Standard
