import Aeneas
import Proofs.GrepPrinter.Json

/-!
# Public API Specifications for `grep_printer::json`

Recalled specification statements for `crates/printer/src/json.rs`.
-/

namespace Specs.GrepPrinter.Json

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.json grep_printer.stats
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Json

recall JSONBuilder.new_spec
    (repVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcOpsContract repVal) :
    JSONBuilder.new ⦃ (b : JSONBuilder) =>
      b.config.pretty = false ∧
      b.config.always_begin_end = false ∧
      repVal b.config.replacement = none ⦄

recall JSONBuilder.build_spec
    {W : Type _} (wInst : PrinterWrite W) (self : JSONBuilder) (wtr : W)
    (repVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcOpsContract repVal) :
    JSONBuilder.build wInst self wtr ⦃ (p : json.JSON W) =>
      p.config.pretty = self.config.pretty ∧
      p.config.always_begin_end = self.config.always_begin_end ∧
      repVal p.config.replacement = repVal self.config.replacement ∧
      p.wtr.wtr = wtr ∧
      p.wtr.count = 0#u64 ∧
      p.wtr.total_count = 0#u64 ∧
      p.«matches».val = [] ⦄

recall JSONBuilder.pretty_spec (self : JSONBuilder) (yes : Bool) :
    JSONBuilder.pretty self yes
      ⦃ ((out, back) : JSONBuilder × (JSONBuilder → JSONBuilder)) =>
        builderSetterPost (·.config) { self.config with pretty := yes } out back ⦄

recall JSONBuilder.always_begin_end_spec (self : JSONBuilder) (yes : Bool) :
    JSONBuilder.always_begin_end self yes
      ⦃ ((out, back) : JSONBuilder × (JSONBuilder → JSONBuilder)) =>
        builderSetterPost (·.config) { self.config with always_begin_end := yes } out back ⦄

recall JSONBuilder.replacement_spec
    (self : JSONBuilder) (rep : Option (alloc.vec.Vec Std.U8))
    (repVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcOpsContract repVal) :
    JSONBuilder.replacement self rep
      ⦃ ((out, back) : JSONBuilder × (JSONBuilder → JSONBuilder)) =>
        out.config.pretty = self.config.pretty ∧
        out.config.always_begin_end = self.config.always_begin_end ∧
        repVal out.config.replacement = rep ∧
        ∀ b' : JSONBuilder, back b' = b' ⦄

recall JSON.new_spec
    {W : Type _} (wInst : PrinterWrite W) (wtr : W)
    (repVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcOpsContract repVal) :
    json.JSON.new wInst wtr ⦃ (p : json.JSON W) =>
      p.config.pretty = false ∧
      p.config.always_begin_end = false ∧
      repVal p.config.replacement = none ∧
      p.wtr.wtr = wtr ∧
      p.wtr.count = 0#u64 ∧
      p.wtr.total_count = 0#u64 ∧
      p.«matches».val = [] ⦄

recall JSON.sink_spec
    {W M C E : Type _} (wInst : PrinterWrite W) (mInst : PrinterMatcher M C E)
    (self : json.JSON W) (matcher : M)
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hStd : GrepPrinterStdContract) :
    json.JSON.sink wInst mInst self matcher
      ⦃ ((out, back) : JSONSink M W C E × (JSONSink M W C E → json.JSON W)) =>
        jsonSinkInitPost nanos self matcher none out back ⦄

recall JSON.sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWrite W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : json.JSON W) (matcher : M) (path : P) (pathVal : PrinterPathT)
    (nanos : PrinterDuration → Nat)
    (hAsRef : asRef.as_ref path ⦃ (q : PrinterPathT) => q = pathVal ⦄)
    (hDur : DurationOpsContract nanos)
    (hStd : GrepPrinterStdContract) :
    json.JSON.sink_with_path wInst mInst asRef self matcher path
      ⦃ ((out, back) : JSONSink M W C E × (JSONSink M W C E → json.JSON W)) =>
        jsonSinkInitPost nanos self matcher (some pathVal) out back ⦄

recall JSON.has_written_spec
    {W : Type _} (self : json.JSON W)
    (hNoOv : let cw := self.wtr; cw.total_count.val + cw.count.val ≤ U64.max) :
    json.JSON.has_written self ⦃ (b : Bool) =>
      let cw := self.wtr
      b = decide (cw.total_count.val + cw.count.val > 0) ⦄

recall JSON.has_written_overflow
    {W : Type _} (self : json.JSON W)
    (hOv : let cw := self.wtr; U64.max < cw.total_count.val + cw.count.val) :
    json.JSON.has_written self = fail .integerOverflow

recall JSON.get_mut_spec {W : Type _} (self : json.JSON W) :
    json.JSON.get_mut self ⦃ ((w, back) : W × (W → json.JSON W)) =>
      w = self.wtr.wtr ∧
      ∀ w' : W, back w' = { self with wtr := { self.wtr with wtr := w' } } ⦄

recall JSON.into_inner_spec {W : Type _} (self : json.JSON W) :
    json.JSON.into_inner self ⦃ (w : W) => w = self.wtr.wtr ⦄

recall JSONSink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.has_match mInst wInst self ⦃ (b : Bool) =>
      b = decide (self.match_count > 0#u64) ⦄

recall JSONSink.match_count_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.match_count mInst wInst self ⦃ (n : Std.U64) => n = self.match_count ⦄

recall JSONSink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.binary_byte_offset mInst wInst self ⦃ (o : Option Std.U64) =>
      o = self.binary_byte_offset ⦄

recall JSONSink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.stats mInst wInst self ⦃ (st : PrinterStats) => st = self.stats ⦄

end Specs.GrepPrinter.Json
