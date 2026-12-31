import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::stats`

Stage 2 specification statements for `Stats` constructors, getters, additive mutators,
overflow boundaries, and `Add` / `AddAssign` trait implementations.
-/

namespace Proofs.GrepPrinter.Stats

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.stats
open Specs.Defs.GrepPrinter

@[step]
theorem default_spec (hDur : GrepPrinterDurationContract) :
    statsDefault ⦃ s =>
      s.searches = 0#u64 ∧
      s.searches_with_match = 0#u64 ∧
      s.bytes_searched = 0#u64 ∧
      s.bytes_printed = 0#u64 ∧
      s.matched_lines = 0#u64 ∧
      s.«matches» = 0#u64 ∧
      ∃ nanos, DurationContract
        { zero := durationDefault, add := durationAdd,
          addAssign := durationAddAssign, nanos := nanos } ∧
        nanos s.elapsed = 0 ⦄ := by
  sorry

@[step]
theorem new_spec (hDur : GrepPrinterDurationContract) :
    stats.Stats.new ⦃ s =>
      s.searches = 0#u64 ∧
      s.searches_with_match = 0#u64 ∧
      s.bytes_searched = 0#u64 ∧
      s.bytes_printed = 0#u64 ∧
      s.matched_lines = 0#u64 ∧
      s.«matches» = 0#u64 ∧
      ∃ nanos, DurationContract
        { zero := durationDefault, add := durationAdd,
          addAssign := durationAddAssign, nanos := nanos } ∧
        nanos s.elapsed = 0 ⦄ := by
  sorry

@[step]
theorem elapsed_spec (self : PrinterStats) :
    Stats.impl.elapsed self ⦃ d => d = self.elapsed ⦄ := by
  sorry

@[step]
theorem searches_spec (self : PrinterStats) :
    Stats.impl.searches self ⦃ n => n = self.searches ⦄ := by
  sorry

@[step]
theorem searches_with_match_spec (self : PrinterStats) :
    Stats.impl.searches_with_match self ⦃ n => n = self.searches_with_match ⦄ := by
  sorry

@[step]
theorem bytes_searched_spec (self : PrinterStats) :
    Stats.impl.bytes_searched self ⦃ n => n = self.bytes_searched ⦄ := by
  sorry

@[step]
theorem bytes_printed_spec (self : PrinterStats) :
    Stats.impl.bytes_printed self ⦃ n => n = self.bytes_printed ⦄ := by
  sorry

@[step]
theorem matched_lines_spec (self : PrinterStats) :
    Stats.impl.matched_lines self ⦃ n => n = self.matched_lines ⦄ := by
  sorry

@[step]
theorem matches_spec (self : PrinterStats) :
    Stats.impl.matches self ⦃ n => n = self.«matches» ⦄ := by
  sorry

@[step]
theorem add_elapsed_spec
    (self : PrinterStats) (d : PrinterDuration)
    (nanos : PrinterDuration → Nat)
    (hDur : DurationContract
      { zero := durationDefault, add := durationAdd,
        addAssign := durationAddAssign, nanos := nanos })
    (hBound : nanos self.elapsed + nanos d ≤ U64.max * 1000000000 + 999999999) :
    stats.Stats.add_elapsed self d ⦃ s =>
      nanos s.elapsed = nanos self.elapsed + nanos d ∧
      s.searches = self.searches ∧
      s.searches_with_match = self.searches_with_match ∧
      s.bytes_searched = self.bytes_searched ∧
      s.bytes_printed = self.bytes_printed ∧
      s.matched_lines = self.matched_lines ∧
      s.«matches» = self.«matches» ⦄ := by
  sorry

@[step]
theorem add_searches_spec
    (self : PrinterStats) (n : Std.U64) (hNoOv : self.searches.val + n.val ≤ U64.max) :
    stats.Stats.add_searches self n ⦃ s =>
      s.searches.val = self.searches.val + n.val ∧
      s = { self with searches := s.searches } ⦄ := by
  sorry

theorem add_searches_overflow
    (self : PrinterStats) (n : Std.U64) (hOv : U64.max < self.searches.val + n.val) :
    stats.Stats.add_searches self n = fail .integerOverflow := by
  sorry

@[step]
theorem add_searches_with_match_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.searches_with_match.val + n.val ≤ U64.max) :
    stats.Stats.add_searches_with_match self n ⦃ s =>
      s.searches_with_match.val = self.searches_with_match.val + n.val ∧
      s = { self with searches_with_match := s.searches_with_match } ⦄ := by
  sorry

theorem add_searches_with_match_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.searches_with_match.val + n.val) :
    stats.Stats.add_searches_with_match self n = fail .integerOverflow := by
  sorry

@[step]
theorem add_bytes_searched_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.bytes_searched.val + n.val ≤ U64.max) :
    stats.Stats.add_bytes_searched self n ⦃ s =>
      s.bytes_searched.val = self.bytes_searched.val + n.val ∧
      s = { self with bytes_searched := s.bytes_searched } ⦄ := by
  sorry

theorem add_bytes_searched_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.bytes_searched.val + n.val) :
    stats.Stats.add_bytes_searched self n = fail .integerOverflow := by
  sorry

@[step]
theorem add_bytes_printed_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.bytes_printed.val + n.val ≤ U64.max) :
    stats.Stats.add_bytes_printed self n ⦃ s =>
      s.bytes_printed.val = self.bytes_printed.val + n.val ∧
      s = { self with bytes_printed := s.bytes_printed } ⦄ := by
  sorry

theorem add_bytes_printed_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.bytes_printed.val + n.val) :
    stats.Stats.add_bytes_printed self n = fail .integerOverflow := by
  sorry

@[step]
theorem add_matched_lines_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.matched_lines.val + n.val ≤ U64.max) :
    stats.Stats.add_matched_lines self n ⦃ s =>
      s.matched_lines.val = self.matched_lines.val + n.val ∧
      s = { self with matched_lines := s.matched_lines } ⦄ := by
  sorry

theorem add_matched_lines_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.matched_lines.val + n.val) :
    stats.Stats.add_matched_lines self n = fail .integerOverflow := by
  sorry

@[step]
theorem add_matches_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.«matches».val + n.val ≤ U64.max) :
    stats.Stats.add_matches self n ⦃ s =>
      s.«matches».val = self.«matches».val + n.val ∧
      s = { self with «matches» := s.«matches» } ⦄ := by
  sorry

theorem add_matches_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.«matches».val + n.val) :
    stats.Stats.add_matches self n = fail .integerOverflow := by
  sorry

@[step]
theorem add_ref_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationContract
      { zero := durationDefault, add := durationAdd,
        addAssign := durationAddAssign, nanos := nanos })
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ U64.max * 1000000000 + 999999999)
    (hS : self.searches.val + rhs.searches.val ≤ U64.max)
    (hSw : self.searches_with_match.val + rhs.searches_with_match.val ≤ U64.max)
    (hBs : self.bytes_searched.val + rhs.bytes_searched.val ≤ U64.max)
    (hBp : self.bytes_printed.val + rhs.bytes_printed.val ≤ U64.max)
    (hMl : self.matched_lines.val + rhs.matched_lines.val ≤ U64.max)
    (hM : self.«matches».val + rhs.«matches».val ≤ U64.max) :
    statsAddRef self rhs ⦃ s =>
      nanos s.elapsed = nanos self.elapsed + nanos rhs.elapsed ∧
      s.searches.val = self.searches.val + rhs.searches.val ∧
      s.searches_with_match.val = self.searches_with_match.val + rhs.searches_with_match.val ∧
      s.bytes_searched.val = self.bytes_searched.val + rhs.bytes_searched.val ∧
      s.bytes_printed.val = self.bytes_printed.val + rhs.bytes_printed.val ∧
      s.matched_lines.val = self.matched_lines.val + rhs.matched_lines.val ∧
      s.«matches».val = self.«matches».val + rhs.«matches».val ⦄ := by
  sorry

@[step]
theorem add_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationContract
      { zero := durationDefault, add := durationAdd,
        addAssign := durationAddAssign, nanos := nanos })
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ U64.max * 1000000000 + 999999999)
    (hS : self.searches.val + rhs.searches.val ≤ U64.max)
    (hSw : self.searches_with_match.val + rhs.searches_with_match.val ≤ U64.max)
    (hBs : self.bytes_searched.val + rhs.bytes_searched.val ≤ U64.max)
    (hBp : self.bytes_printed.val + rhs.bytes_printed.val ≤ U64.max)
    (hMl : self.matched_lines.val + rhs.matched_lines.val ≤ U64.max)
    (hM : self.«matches».val + rhs.«matches».val ≤ U64.max) :
    statsAdd self rhs ⦃ s =>
      nanos s.elapsed = nanos self.elapsed + nanos rhs.elapsed ∧
      s.searches.val = self.searches.val + rhs.searches.val ∧
      s.searches_with_match.val = self.searches_with_match.val + rhs.searches_with_match.val ∧
      s.bytes_searched.val = self.bytes_searched.val + rhs.bytes_searched.val ∧
      s.bytes_printed.val = self.bytes_printed.val + rhs.bytes_printed.val ∧
      s.matched_lines.val = self.matched_lines.val + rhs.matched_lines.val ∧
      s.«matches».val = self.«matches».val + rhs.«matches».val ⦄ := by
  sorry

@[step]
theorem add_assign_ref_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationContract
      { zero := durationDefault, add := durationAdd,
        addAssign := durationAddAssign, nanos := nanos })
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ U64.max * 1000000000 + 999999999)
    (hS : self.searches.val + rhs.searches.val ≤ U64.max)
    (hSw : self.searches_with_match.val + rhs.searches_with_match.val ≤ U64.max)
    (hBs : self.bytes_searched.val + rhs.bytes_searched.val ≤ U64.max)
    (hBp : self.bytes_printed.val + rhs.bytes_printed.val ≤ U64.max)
    (hMl : self.matched_lines.val + rhs.matched_lines.val ≤ U64.max)
    (hM : self.«matches».val + rhs.«matches».val ≤ U64.max) :
    statsAddAssignRef self rhs ⦃ s =>
      nanos s.elapsed = nanos self.elapsed + nanos rhs.elapsed ∧
      s.searches.val = self.searches.val + rhs.searches.val ∧
      s.searches_with_match.val = self.searches_with_match.val + rhs.searches_with_match.val ∧
      s.bytes_searched.val = self.bytes_searched.val + rhs.bytes_searched.val ∧
      s.bytes_printed.val = self.bytes_printed.val + rhs.bytes_printed.val ∧
      s.matched_lines.val = self.matched_lines.val + rhs.matched_lines.val ∧
      s.«matches».val = self.«matches».val + rhs.«matches».val ⦄ := by
  sorry

@[step]
theorem add_assign_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationContract
      { zero := durationDefault, add := durationAdd,
        addAssign := durationAddAssign, nanos := nanos })
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ U64.max * 1000000000 + 999999999)
    (hS : self.searches.val + rhs.searches.val ≤ U64.max)
    (hSw : self.searches_with_match.val + rhs.searches_with_match.val ≤ U64.max)
    (hBs : self.bytes_searched.val + rhs.bytes_searched.val ≤ U64.max)
    (hBp : self.bytes_printed.val + rhs.bytes_printed.val ≤ U64.max)
    (hMl : self.matched_lines.val + rhs.matched_lines.val ≤ U64.max)
    (hM : self.«matches».val + rhs.«matches».val ≤ U64.max) :
    statsAddAssign self rhs ⦃ s =>
      nanos s.elapsed = nanos self.elapsed + nanos rhs.elapsed ∧
      s.searches.val = self.searches.val + rhs.searches.val ∧
      s.searches_with_match.val = self.searches_with_match.val + rhs.searches_with_match.val ∧
      s.bytes_searched.val = self.bytes_searched.val + rhs.bytes_searched.val ∧
      s.bytes_printed.val = self.bytes_printed.val + rhs.bytes_printed.val ∧
      s.matched_lines.val = self.matched_lines.val + rhs.matched_lines.val ∧
      s.«matches».val = self.«matches».val + rhs.«matches».val ⦄ := by
  sorry

end Proofs.GrepPrinter.Stats
