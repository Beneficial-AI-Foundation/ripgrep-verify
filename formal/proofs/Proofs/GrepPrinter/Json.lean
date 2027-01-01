import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter
import Proofs.GrepPrinter.Stats
import Proofs.GrepPrinter.Util

/-!
# Proof Stubs for `grep_printer::json`

Stage 2 specification statements for `JSONBuilder`, `JSON` (constructors, `sink`, `sink_with_path`,
`has_written` + checked overflow, `get_mut`, `into_inner`), and `JSONSink` pure accessors,
importing sibling specifications from `Stats` and `Util`.

## Deferred Stateful Execution Surface

The five stateful `Sink` execution callbacks (`JSONSink.begin_impl`, `binary_data_impl`,
`matched_impl`, `context_impl`, `finish_impl`), the opaque `Sink` trait impl (`opaque-084`),
the opaque JSON serializer (`opaque-052..058`, `opaque-060`), and `JSONSink::fmt` (`opaque-064`)
are explicitly deferred due to unmodeled opaque serialization/matcher-callback boundaries.
-/

namespace Proofs.GrepPrinter.Json

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.json grep_printer.stats grep_printer.std.time
open Specs.Defs.GrepPrinter

/-- Shared initialization postcondition for `JSON::sink` and `JSON::sink_with_path`, covering
all 7 zeroed `Stats` fields, fresh `replacer.space = none`, `start_time = nowVal`,
`begin_printed = false`, `match_count = 0`, and printer write-back. -/
def jsonSinkInitPost {M W C E : Type _} (nanos : PrinterDuration → Nat)
    (nowVal : PrinterInstant)
    (self : json.JSON W) (matcher : M) (expectedPath : Option PrinterPathT)
    (out : JSONSink M W C E) (back : JSONSink M W C E → json.JSON W) : Prop :=
  out.matcher = matcher ∧
  out.replacer.space = none ∧
  out.json = self ∧
  out.path = expectedPath ∧
  out.start_time = nowVal ∧
  out.match_count = 0#u64 ∧
  out.binary_byte_offset = none ∧
  out.begin_printed = false ∧
  StatsZeroPost nanos out.stats ∧
  ∀ (s' : JSONSink M W C E), back s' = s'.json

@[step]
theorem JSONBuilder.new_spec
    (repVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcOpsContract repVal) :
    JSONBuilder.new ⦃ (b : JSONBuilder) =>
      b.config.pretty = false ∧
      b.config.always_begin_end = false ∧
      repVal b.config.replacement = none ⦄ := by
  unfold JSONBuilder.new json.Config.Insts.CoreDefaultDefault.default
  step with hArc.1
  agrind

@[step]
theorem JSONBuilder.build_spec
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
      p.«matches».val = [] ⦄ := by
  unfold JSONBuilder.build json.Config.Insts.CoreCloneClone.clone
  simp only [lift, core.clone.impls.CloneBool.clone]
  step with hArc.2.1
  step*

@[step]
theorem JSONBuilder.pretty_spec (self : JSONBuilder) (yes : Bool) :
    JSONBuilder.pretty self yes
      ⦃ ((out, back) : JSONBuilder × (JSONBuilder → JSONBuilder)) =>
        builderSetterPost (·.config) { self.config with pretty := yes } out back ⦄ := by
  unfold JSONBuilder.pretty builderSetterPost
  simp

@[step]
theorem JSONBuilder.always_begin_end_spec (self : JSONBuilder) (yes : Bool) :
    JSONBuilder.always_begin_end self yes
      ⦃ ((out, back) : JSONBuilder × (JSONBuilder → JSONBuilder)) =>
        builderSetterPost (·.config) { self.config with always_begin_end := yes } out back ⦄ := by
  unfold JSONBuilder.always_begin_end builderSetterPost
  simp

@[step]
theorem JSONBuilder.replacement_spec
    (self : JSONBuilder) (rep : Option (alloc.vec.Vec Std.U8))
    (repVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcOpsContract repVal) :
    JSONBuilder.replacement self rep
      ⦃ ((out, back) : JSONBuilder × (JSONBuilder → JSONBuilder)) =>
        arcBuilderSetterPost (·.config) (·.replacement)
          (fun r => { self.config with replacement := r }) repVal rep out back ⦄ := by
  unfold JSONBuilder.replacement arcBuilderSetterPost
  step with hArc.1
  agrind

@[step]
theorem JSON.new_spec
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
      p.«matches».val = [] ⦄ := by
  unfold json.JSON.new
  step with JSONBuilder.new_spec repVal hArc
  step with JSONBuilder.build_spec wInst _ wtr repVal hArc
  agrind

@[step]
theorem JSON.sink_spec
    {W M C E : Type _} (wInst : PrinterWrite W) (mInst : PrinterMatcher M C E)
    (self : json.JSON W) (matcher : M)
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄) :
    json.JSON.sink wInst mInst self matcher
      ⦃ ((out, back) : JSONSink M W C E × (JSONSink M W C E → json.JSON W)) =>
        jsonSinkInitPost nanos nowVal self matcher none out back ⦄ := by
  unfold json.JSON.sink util.Replacer.new jsonSinkInitPost
  step with hNow
  step with Proofs.GrepPrinter.Stats.new_spec nanos hDur
  agrind

@[step]
theorem JSON.sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWrite W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : json.JSON W) (matcher : M) (path : P) (pathVal : PrinterPathT)
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (hAsRef : asRef.as_ref path ⦃ (q : PrinterPathT) => q = pathVal ⦄)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄) :
    json.JSON.sink_with_path wInst mInst asRef self matcher path
      ⦃ ((out, back) : JSONSink M W C E × (JSONSink M W C E → json.JSON W)) =>
        jsonSinkInitPost nanos nowVal self matcher (some pathVal) out back ⦄ := by
  unfold json.JSON.sink_with_path util.Replacer.new jsonSinkInitPost
  step with hAsRef
  step with hNow
  step with Proofs.GrepPrinter.Stats.new_spec nanos hDur
  agrind

/-- Bounded specification for `JSON::has_written`: tests `total_count + count > 0` via
`CounterWriter::total_count` under checked-arithmetic representability (`CounterTotalFits`). -/
@[step]
theorem JSON.has_written_spec
    {W : Type _} (self : json.JSON W)
    (hNoOv : CounterTotalFits self.wtr) :
    json.JSON.has_written self ⦃ (b : Bool) =>
      b = CounterHasWrittenBool self.wtr ⦄ := by
  unfold json.JSON.has_written CounterHasWrittenBool
  step
  agrind

/-- Checked-arithmetic overflow equation for `JSON::has_written`. -/
theorem JSON.has_written_overflow
    {W : Type _} (self : json.JSON W)
    (hOv : ¬ CounterTotalFits self.wtr) :
    json.JSON.has_written self = fail .integerOverflow := by
  unfold json.JSON.has_written
  have hgt : U64.max < self.wtr.total_count.val + self.wtr.count.val := by
    unfold CounterTotalFits at hOv
    scalar_tac
  rw [Proofs.GrepPrinter.Util.CounterWriter.total_count_overflow self.wtr hgt, bind_fail]

@[step]
theorem JSON.get_mut_spec {W : Type _} (self : json.JSON W) :
    json.JSON.get_mut self ⦃ ((w, back) : W × (W → json.JSON W)) =>
      w = self.wtr.wtr ∧
      ∀ (w' : W), back w' = { self with wtr := { self.wtr with wtr := w' } } ⦄ := by
  unfold json.JSON.get_mut
  step
  agrind

@[step]
theorem JSON.into_inner_spec {W : Type _} (self : json.JSON W) :
    json.JSON.into_inner self ⦃ (w : W) => w = self.wtr.wtr ⦄ := by
  unfold json.JSON.into_inner
  step
  agrind

@[step]
theorem JSONSink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.has_match mInst wInst self ⦃ (b : Bool) =>
      b = decide (self.match_count > 0#u64) ⦄ := by
  unfold JSONSink.has_match
  simp

@[step]
theorem JSONSink.match_count_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.match_count mInst wInst self ⦃ (n : Std.U64) => n = self.match_count ⦄ := by
  unfold JSONSink.impl.match_count
  simp

@[step]
theorem JSONSink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.binary_byte_offset mInst wInst self ⦃ (o : Option Std.U64) =>
      match o, self.binary_byte_offset with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄ := by
  unfold JSONSink.impl.binary_byte_offset
  cases self.binary_byte_offset
  · simp
  · simp

@[step]
theorem JSONSink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.stats mInst wInst self ⦃ (st : PrinterStats) => st = self.stats ⦄ := by
  unfold JSONSink.impl.stats
  simp

end Proofs.GrepPrinter.Json
