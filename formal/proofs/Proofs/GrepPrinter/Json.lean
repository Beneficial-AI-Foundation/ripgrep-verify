import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::json`

Stage 2 specification statements for `JSONBuilder`, `JSON`, and `JSONSink`
(including the extracted `Sink` backing lifecycle methods).
-/

namespace Proofs.GrepPrinter.Json

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.json grep_printer.stats
open Specs.Defs.GrepPrinter

@[step]
theorem JSONBuilder.new_spec
    (arcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    json.JSONBuilder.new ⦃ b =>
      b.config.pretty = false ∧
      b.config.always_begin_end = false ∧
      arcVal b.config.replacement = none ⦄ := by
  sorry

@[step]
theorem JSONBuilder.build_spec
    {W : Type _} (wInst : PrinterWrite W) (self : json.JSONBuilder) (wtr : W)
    (hClone : jsonConfigClone self.config ⦃ c => c = self.config ⦄) :
    json.JSONBuilder.build wInst self wtr ⦃ p =>
      p.config = self.config ∧
      p.wtr.wtr = wtr ∧
      p.wtr.count = 0#u64 ∧
      p.wtr.total_count = 0#u64 ∧
      p.«matches».val = [] ⦄ := by
  sorry

@[step]
theorem JSONBuilder.pretty_spec (self : json.JSONBuilder) (yes : Bool) :
    json.JSONBuilder.pretty self yes ⦃ p =>
      p.1.config = { self.config with pretty := yes } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem JSONBuilder.always_begin_end_spec (self : json.JSONBuilder) (yes : Bool) :
    json.JSONBuilder.always_begin_end self yes ⦃ p =>
      p.1.config = { self.config with always_begin_end := yes } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem JSONBuilder.replacement_spec
    (self : json.JSONBuilder) (rep : Option (alloc.vec.Vec Std.U8))
    (arcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    json.JSONBuilder.replacement self rep ⦃ p =>
      p.1.config.pretty = self.config.pretty ∧
      p.1.config.always_begin_end = self.config.always_begin_end ∧
      arcVal p.1.config.replacement = rep ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem JSON.new_spec
    {W : Type _} (wInst : PrinterWrite W) (wtr : W)
    (arcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal })
    (hClone : ∀ c, jsonConfigClone c ⦃ c' => c' = c ⦄) :
    json.JSON.new wInst wtr ⦃ p =>
      p.config.pretty = false ∧
      p.config.always_begin_end = false ∧
      arcVal p.config.replacement = none ∧
      p.wtr.wtr = wtr ∧
      p.wtr.count = 0#u64 ∧
      p.wtr.total_count = 0#u64 ∧
      p.«matches».val = [] ⦄ := by
  sorry

@[step]
theorem JSON.sink_spec
    {W M C E : Type _} (wInst : PrinterWrite W) (mInst : PrinterMatcher M C E)
    (self : json.JSON W) (matcher : M)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract) :
    json.JSON.sink wInst mInst self matcher ⦃ p =>
      p.1.matcher = matcher ∧
      p.1.json = self ∧
      p.1.path = none ∧
      p.1.match_count = 0#u64 ∧
      p.1.binary_byte_offset = none ∧
      p.1.begin_printed = false ∧
      p.1.stats.searches = 0#u64 ∧
      p.1.stats.«matches» = 0#u64 ∧
      ∀ s', p.2 s' = s'.json ⦄ := by
  sorry

@[step]
theorem JSON.sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWrite W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : json.JSON W) (matcher : M) (path : P)
    (hAsRef : ∀ x, asRef.as_ref x ⦃ _ => True ⦄)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract) :
    json.JSON.sink_with_path wInst mInst asRef self matcher path ⦃ p =>
      p.1.matcher = matcher ∧
      p.1.json = self ∧
      p.1.path.isSome = true ∧
      p.1.match_count = 0#u64 ∧
      p.1.binary_byte_offset = none ∧
      p.1.begin_printed = false ∧
      p.1.stats.searches = 0#u64 ∧
      p.1.stats.«matches» = 0#u64 ∧
      ∀ s', p.2 s' = s'.json ⦄ := by
  sorry

@[step]
theorem JSON.has_written_spec {W : Type _} (self : json.JSON W) :
    json.JSON.has_written self ⦃ b => b = decide (self.wtr.total_count > 0#u64) ⦄ := by
  sorry

@[step]
theorem JSON.get_mut_spec {W : Type _} (self : json.JSON W) :
    json.JSON.get_mut self ⦃ p =>
      p.1 = self.wtr.wtr ∧
      ∀ w', p.2 w' = { self with wtr := { self.wtr with wtr := w' } } ⦄ := by
  sorry

@[step]
theorem JSON.into_inner_spec {W : Type _} (self : json.JSON W) :
    json.JSON.into_inner self ⦃ w => w = self.wtr.wtr ⦄ := by
  sorry

@[step]
theorem JSONSink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : json.JSONSink M W C E) :
    json.JSONSink.has_match mInst wInst self ⦃ b => b = decide (self.match_count > 0#u64) ⦄ := by
  sorry

@[step]
theorem JSONSink.match_count_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.match_count mInst wInst self ⦃ n => n = self.match_count ⦄ := by
  sorry

@[step]
theorem JSONSink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.binary_byte_offset mInst wInst self ⦃ o =>
      o = self.binary_byte_offset ⦄ := by
  sorry

@[step]
theorem JSONSink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) :
    JSONSink.impl.stats mInst wInst self ⦃ st => st = self.stats ⦄ := by
  sorry

@[step]
theorem JSONSink.begin_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : JSONSink M W C E) (searcher : PrinterSearcher)
    (hInst : GrepPrinterInstantContract)
    (hWriteMsg : GrepPrinterWriteJsonMessageContract)
    (hWrite : ∀ w s, wInst.write w s ⦃ _ => True ⦄)
    (hPath : GrepPrinterPathToBytesContract) :
    JSONSink.begin_impl mInst wInst self searcher ⦃ res =>
      let cfg := self.json.config
      let out := res.2.1
      out.match_count = 0#u64 ∧
      out.binary_byte_offset = none ∧
      (cfg.always_begin_end = false →
        let cw := out.json.wtr
        res.1 = .Ok true ∧ cw.count = 0#u64) ∧
      (res.1 = .Ok true ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

@[step]
theorem JSONSink.binary_data_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : json.JSONSink M W C E) (searcher : PrinterSearcher) (off : Std.U64)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hLog : GrepPrinterLogHooksContract) :
    json.JSONSink.binary_data_impl mInst wInst self searcher off ⦃ res =>
      res.1 = .Ok true ∧
      res.2.1 = self ∧
      ∀ s', res.2.2 s' = { self with json := s'.json } ⦄ := by
  sorry

@[step]
theorem JSONSink.matched_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : json.JSONSink M W C E) (searcher : PrinterSearcher) (mat : PrinterSinkMatch)
    (hNoOv : self.match_count.val + 1 ≤ U64.max)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hWriteMsg : GrepPrinterWriteJsonMessageContract)
    (hOpaque : GrepPrinterSinkOpaqueHelpersContract)
    (hWrite : ∀ w s, wInst.write w s ⦃ _ => True ⦄)
    (hStatsOv : (Stats.«matches» self.stats).val + self.json.«matches».val.length ≤ U64.max) :
    JSONSink.matched_impl mInst wInst self searcher mat ⦃ res =>
      let out := res.2.1
      out.match_count.val = self.match_count.val + 1 ∧
      (res.1 = .Ok true ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

@[step]
theorem JSONSink.context_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : json.JSONSink M W C E) (searcher : PrinterSearcher) (ctx : PrinterSinkContext)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hWriteMsg : GrepPrinterWriteJsonMessageContract)
    (hOpaque : GrepPrinterSinkOpaqueHelpersContract)
    (hWrite : ∀ w s, wInst.write w s ⦃ _ => True ⦄) :
    json.JSONSink.context_impl mInst wInst self searcher ctx ⦃ res =>
      res.2.1.match_count = self.match_count ∧
      (res.1 = .Ok true ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

@[step]
theorem JSONSink.finish_impl_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWrite W)
    (self : json.JSONSink M W C E) (searcher : PrinterSearcher) (fin : PrinterSinkFinish)
    (hSearch : GrepPrinterSearchBoundaryContract)
    (hInst : GrepPrinterInstantContract)
    (hDur : GrepPrinterDurationContract)
    (hWriteMsg : GrepPrinterWriteJsonMessageContract)
    (hWrite : ∀ w s, wInst.write w s ⦃ _ => True ⦄)
    (hPath : GrepPrinterPathToBytesContract)
    (hNoOvS : (Stats.searches self.stats).val + 1 ≤ U64.max)
    (hNoOvSw : (Stats.searches_with_match self.stats).val + 1 ≤ U64.max) :
    JSONSink.finish_impl mInst wInst self searcher fin ⦃ res =>
      let st0 := self.stats
      let st1 := res.2.1.stats
      st1.searches.val = st0.searches.val + 1 ∧
      st1.searches_with_match.val =
        st0.searches_with_match.val + (if self.match_count > 0#u64 then 1 else 0) ∧
      (res.1 = .Ok () ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

end Proofs.GrepPrinter.Json
