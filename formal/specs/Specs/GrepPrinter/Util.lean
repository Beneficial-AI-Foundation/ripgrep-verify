import Aeneas
import Proofs.GrepPrinter.Util

/-!
# Public API Specifications for `grep_printer::util` & `counter`

Recalled specification statements for `crates/printer/src/util.rs` and `counter.rs`.
-/

namespace Specs.GrepPrinter.Util

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.counter
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Util

recall replace_controls_spec
    (bytes : Slice Std.U8)
    (hCore : GrepPrinterCoreContract)
    (hBstr : GrepPrinterBstrContract)
    (hShared : GrepPrinterShared0TContract)
    (hSlice : GrepPrinterSliceContract)
    (hCap : (replaceControlsBytes bytes.val).length ≤ Usize.max) :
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
    (hShared : GrepPrinterShared0TContract)
    (hSlice : GrepPrinterSliceContract)
    (hOv : Usize.max < (replaceControlsBytes bytes.val).length) :
    util.replace_controls bytes = fail .panic

recall CounterWriter.new_spec {W : Type _} (wtr : W) :
    CounterWriter.new wtr ⦃ (cw : PrinterCounterWriter W) =>
      cw.wtr = wtr ∧ cw.count = 0#u64 ∧ cw.total_count = 0#u64 ⦄

recall CounterWriter.count_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.impl.count self ⦃ (n : Std.U64) => n = self.count ⦄

recall CounterWriter.total_count_spec
    {W : Type _} (self : PrinterCounterWriter W)
    (hNoOv : self.total_count.val + self.count.val ≤ U64.max) :
    CounterWriter.impl.total_count self ⦃ (n : Std.U64) =>
      n.val = self.total_count.val + self.count.val ⦄

recall CounterWriter.total_count_overflow
    {W : Type _} (self : PrinterCounterWriter W)
    (hOv : U64.max < self.total_count.val + self.count.val) :
    CounterWriter.impl.total_count self = fail .integerOverflow

recall CounterWriter.reset_count_spec
    {W : Type _} (self : PrinterCounterWriter W)
    (hNoOv : self.total_count.val + self.count.val ≤ U64.max) :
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
      w = self.wtr ∧ ∀ w' : W, back w' = { self with wtr := w' } ⦄

recall CounterWriter.into_inner_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.into_inner self ⦃ (w : W) => w = self.wtr ⦄

recall CounterWriter.write_spec
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (hWrite : wInst.write self.wtr buf ⦃ ((r, w') : PrinterRes Std.Usize PrinterIoErr × W) =>
      match r with
      | .Ok n => self.count.val + n.val ≤ U64.max
      | .Err _ => True ⦄) :
    counterWrite wInst self buf ⦃ ((res, cw') : PrinterRes Std.Usize PrinterIoErr ×
        PrinterCounterWriter W) =>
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
    (hFlush : wInst.flush self.wtr ⦃ (_ : PrinterRes Unit PrinterIoErr × W) => True ⦄) :
    counterFlush wInst self ⦃ ((res, cw') : PrinterRes Unit PrinterIoErr ×
        PrinterCounterWriter W) =>
      cw'.count = self.count ∧
      cw'.total_count = self.total_count ∧
      match res with
      | .Ok () => True
      | .Err _ => True ⦄

recall CounterWriter.write_all_spec
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (hCw : GrepPrinterCounterWriteAllContract)
    (hNoOv : self.count.val + buf.val.length ≤ U64.max) :
    counterWriteAll wInst self buf ⦃ ((res, cw') : PrinterRes Unit PrinterIoErr ×
        PrinterCounterWriter W) =>
      cw'.total_count = self.total_count ∧
      match res with
      | .Ok () => cw'.count.val = self.count.val + buf.val.length
      | .Err _ =>
        self.count.val ≤ cw'.count.val ∧
        cw'.count.val ≤ self.count.val + buf.val.length ⦄

end Specs.GrepPrinter.Util
