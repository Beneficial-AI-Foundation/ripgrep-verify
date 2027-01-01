import Aeneas
import Proofs.GrepPrinter.Util

/-!
# Public API Specifications for `grep_printer::util` and `grep_printer::counter`

Recalled specification statements for `crates/printer/src/util.rs`
and `crates/printer/src/counter.rs`.
-/

namespace Specs.GrepPrinter.Util

open Aeneas Aeneas.Std Result
open Specs.PureCodecs
open grep_printer grep_printer.counter
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Util

recall replace_controls_spec
    (bytes : Slice Std.U8)
    (hCore : GrepPrinterCoreContract)
    (hBstr : GrepPrinterBstrContract)
    (hCap : (replaceControlsBytes bytes.val).length ≤ Isize.max.toNat) :
    util.replace_controls bytes ⦃ (res : PrinterCowBytes) =>
      match res with
      | .Borrowed s =>
        hasControlUnit bytes.val = false ∧
        s = bytes ∧
        replaceControlsBytes bytes.val = bytes.val
      | .Owned v =>
        hasControlUnit bytes.val = true ∧
        v.val = replaceControlsBytes bytes.val ⦄

recall replace_controls_capacity_panic
    (bytes : Slice Std.U8)
    (hCore : GrepPrinterCoreContract)
    (hBstr : GrepPrinterBstrContract)
    (hOv : Usize.max < (replaceControlsBytes bytes.val).length) :
    util.replace_controls bytes = fail .panic

recall CounterWriter.new_spec {W : Type _} (wtr : W) :
    CounterWriter.new wtr ⦃ (cw : PrinterCounterWriter W) =>
      cw.wtr = wtr ∧ cw.count = 0#u64 ∧ cw.total_count = 0#u64 ⦄

recall CounterWriter.count_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.impl.count self ⦃ (n : Std.U64) => n = self.count ⦄

recall CounterWriter.total_count_spec
    {W : Type _} (self : PrinterCounterWriter W)
    (hNoOv : CounterTotalFits self) :
    CounterWriter.impl.total_count self ⦃ (n : Std.U64) =>
      n.val = self.total_count.val + self.count.val ⦄

recall CounterWriter.total_count_overflow
    {W : Type _} (self : PrinterCounterWriter W)
    (hOv : U64.max < self.total_count.val + self.count.val) :
    CounterWriter.impl.total_count self = fail .integerOverflow

recall CounterWriter.reset_count_spec
    {W : Type _} (self : PrinterCounterWriter W)
    (hNoOv : CounterTotalFits self) :
    CounterWriter.reset_count self ⦃ (cw : PrinterCounterWriter W) =>
      cw.wtr = self.wtr ∧
      cw.count = 0#u64 ∧
      cw.total_count.val = self.total_count.val + self.count.val ⦄

recall CounterWriter.reset_count_overflow
    {W : Type _} (self : PrinterCounterWriter W)
    (hOv : U64.max < self.total_count.val + self.count.val) :
    CounterWriter.reset_count self = fail .integerOverflow

recall CounterWriter.get_mut_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.get_mut self ⦃ ((w, back) : W × (W → PrinterCounterWriter W)) =>
      w = self.wtr ∧ ∀ (w' : W), back w' = { self with wtr := w' } ⦄

recall CounterWriter.into_inner_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.into_inner self ⦃ (w : W) => w = self.wtr ⦄

recall CounterWriter.write_spec
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (innerRes : PrinterRes Std.Usize PrinterIoErr) (innerW' : W)
    (hWrite : wInst.write self.wtr buf ⦃ ((r, w') : PrinterRes Std.Usize PrinterIoErr × W) =>
      r = innerRes ∧ w' = innerW' ⦄)
    (hNoOv : match innerRes with | .Ok n => self.count.val + n.val ≤ U64.max | .Err _ => True) :
    counterWrite wInst self buf ⦃ ((res, cw') : PrinterRes Std.Usize PrinterIoErr ×
        PrinterCounterWriter W) =>
      res = innerRes ∧
      cw'.wtr = innerW' ∧
      cw'.total_count = self.total_count ∧
      match res with
      | .Ok n => cw'.count.val = self.count.val + n.val
      | .Err _ => cw'.count = self.count ⦄

recall CounterWriter.write_overflow
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (n : Std.Usize) (w' : W)
    (hWrite : wInst.write self.wtr buf = ok (.Ok n, w'))
    (hOv : U64.max < self.count.val + n.val) :
    counterWrite wInst self buf = fail .integerOverflow

recall CounterWriter.flush_spec
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W)
    (innerRes : PrinterRes Unit PrinterIoErr) (innerW' : W)
    (hFlush : wInst.flush self.wtr ⦃ ((r, w') : PrinterRes Unit PrinterIoErr × W) =>
      r = innerRes ∧ w' = innerW' ⦄) :
    counterFlush wInst self ⦃ ((res, cw') : PrinterRes Unit PrinterIoErr ×
        PrinterCounterWriter W) =>
      res = innerRes ∧
      cw' = { self with wtr := innerW' } ⦄

recall CounterWriter.write_all_spec
    {W : Type} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (isInt : PrinterIoErr → Bool) (wzErr : PrinterIoErr)
    (written : Nat) (innerRes : PrinterRes Unit PrinterIoErr) (innerW' : W)
    (hCw : GrepPrinterCounterWriteAllContract)
    (hRun : WriteAllRun W wInst isInt wzErr self.wtr buf.val written innerRes innerW')
    (hNoOv : self.count.val + written ≤ U64.max) :
    counterWriteAll wInst self buf ⦃ ((res, cw') : PrinterRes Unit PrinterIoErr ×
        PrinterCounterWriter W) =>
      res = innerRes ∧
      cw'.wtr = innerW' ∧
      cw'.count.val = self.count.val + written ∧
      cw'.total_count = self.total_count ⦄

recall CounterWriter.write_all_overflow
    {W : Type} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (isInt : PrinterIoErr → Bool) (wzErr : PrinterIoErr)
    (written : Nat) (innerRes : PrinterRes Unit PrinterIoErr) (innerW' : W)
    (hCw : GrepPrinterCounterWriteAllContract)
    (hRun : WriteAllRun W wInst isInt wzErr self.wtr buf.val written innerRes innerW')
    (hOv : U64.max < self.count.val + written) :
    counterWriteAll wInst self buf = fail .integerOverflow

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'Proofs.GrepPrinter.Util.replace_controls_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bstr.utf8.decode,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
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
#print axioms replace_controls_spec

/--
info: 'Proofs.GrepPrinter.Util.replace_controls_capacity_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bstr.utf8.decode,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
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
#print axioms replace_controls_capacity_panic

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.new_spec

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.count_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.count_spec

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.total_count_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.total_count_spec

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.total_count_overflow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.total_count_overflow

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.reset_count_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.reset_count_spec

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.reset_count_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.reset_count_overflow

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.get_mut_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.get_mut_spec

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.into_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CounterWriter.into_inner_spec

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.write_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms CounterWriter.write_spec

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.write_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms CounterWriter.write_overflow

/--
info: 'Proofs.GrepPrinter.Util.CounterWriter.flush_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.io.error.Error]
-/
#guard_msgs in
#print axioms CounterWriter.flush_spec

-- === End axiom guards ===

end Specs.GrepPrinter.Util
