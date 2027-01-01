import Aeneas
import Proofs.GrepPrinter.Summary

/-!
# Public API Specifications for `grep_printer::summary`

Recalled specification statements for `crates/printer/src/summary.rs`.
-/

namespace Specs.GrepPrinter.Summary

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.summary grep_printer.std.time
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
      summaryConfigEquiv colorView hArcVal sepArcVal s.config self.config ∧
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
      summaryConfigEquiv colorView hArcVal sepArcVal s.config self.config ∧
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
        arcBuilderSetterPost (·.config) (·.separator_field)
          (fun sf => { self.config with separator_field := sf }) sepArcVal sep out back ⦄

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
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄)
    (hHArc : ArcOpsContract hArcVal)
    (hBufRc : RefCellOpsContract bufVal) :
    summary.Summary.sink wInst mInst self matcher
      ⦃ ((out, back) : SummarySink M W C E × (SummarySink M W C E → summary.Summary W)) =>
        summarySinkInitPost nanos nowVal hArcVal bufVal self matcher (fun o => o = none)
          out back ⦄

recall summary_sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : summary.Summary W) (matcher : M) (path : P) (pathVal : PrinterPathT)
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (pathBytes : PrinterPathT → List Std.U8)
    (hAsRef : (self.config.path || summaryKindRequiresPath self.config.kind) = true →
      asRef.as_ref path ⦃ (q : PrinterPathT) => q = pathVal ⦄)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄)
    (hHArc : ArcOpsContract hArcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hPath : PathBytesModel pathBytes)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStd : GrepPrinterStdContract)
    (hBstr : GrepPrinterBstrContract)
    (hCap :
      (self.config.path || summaryKindRequiresPath self.config.kind) = true →
      (printerPathDisplayBytes self.config.separator_path self.config.escape_path
        (pathBytes pathVal)).length ≤ Isize.max.toNat) :
    summary.Summary.sink_with_path wInst mInst asRef self matcher path
      ⦃ ((out, back) : SummarySink M W C E × (SummarySink M W C E → summary.Summary W)) =>
        summarySinkInitPost nanos nowVal hArcVal bufVal self matcher
          (fun o =>
            match o with
            | some pp =>
              (self.config.path || summaryKindRequiresPath self.config.kind) = true ∧
              PrinterPathInitPost self.config.separator_path self.config.escape_path
                (pathBytes pathVal) pp
            | none =>
              (self.config.path || summaryKindRequiresPath self.config.kind) = false)
          out back ⦄

recall summary_has_written_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hNoOv : CounterTotalFits (rcVal self.wtr)) :
    summary.Summary.has_written self ⦃ (b : Bool) =>
      b = CounterHasWrittenBool (rcVal self.wtr) ⦄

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
      ∀ (w' : W),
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
      match o, self.binary_byte_offset with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄

recall SummarySink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E)
    (hCore : GrepPrinterCoreContract) :
    SummarySink.impl.stats mInst wInst self ⦃ (st : Option PrinterStats) =>
      match st, self.stats with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.new_spec' depends on axioms: [propext,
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
#print axioms SummaryBuilder.new_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms SummaryBuilder.build_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.build_no_color_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms SummaryBuilder.build_no_color_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.kind_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.kind_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.color_specs_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.color_specs_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.hyperlink_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.hyperlink_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.stats_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.stats_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.path_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.exclude_zero_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.exclude_zero_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.separator_field_spec' depends on axioms: [propext,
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
#print axioms SummaryBuilder.separator_field_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.separator_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.separator_path_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.escape_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.escape_path_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryBuilder.path_terminator_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 alloc.sync.Arc]
-/
#guard_msgs in
#print axioms SummaryBuilder.path_terminator_spec

/--
info: 'Proofs.GrepPrinter.Summary.summary_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms summary_new_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummaryNoColor.new_no_color_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms SummaryNoColor.new_no_color_spec

/--
info: 'Proofs.GrepPrinter.Summary.summary_sink_spec' depends on axioms: [propext,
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
 alloc.sync.Arc.new,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.io.error.Error,
 Instant.now,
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
#print axioms summary_sink_spec

/--
info: 'Proofs.GrepPrinter.Summary.summary_has_written_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms summary_has_written_spec

/--
info: 'Proofs.GrepPrinter.Summary.summary_has_written_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms summary_has_written_overflow

/--
info: 'Proofs.GrepPrinter.Summary.summary_get_mut_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms summary_get_mut_spec

/--
info: 'Proofs.GrepPrinter.Summary.summary_into_inner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms summary_into_inner_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummarySink.has_match_spec' depends on axioms: [propext,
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
#print axioms SummarySink.has_match_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummarySink.binary_byte_offset_spec' depends on axioms: [propext,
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
#print axioms SummarySink.binary_byte_offset_spec

/--
info: 'Proofs.GrepPrinter.Summary.SummarySink.stats_spec' depends on axioms: [propext,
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
#print axioms SummarySink.stats_spec

-- === End axiom guards ===

end Specs.GrepPrinter.Summary
