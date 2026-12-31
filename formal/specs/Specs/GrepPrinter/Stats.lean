import Aeneas
import Proofs.GrepPrinter.Stats

/-!
# Public API Specifications for `grep_printer::stats`

Recalled specification statements for `crates/printer/src/stats.rs`.
-/

namespace Specs.GrepPrinter.Stats

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.stats
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Stats

recall default_spec
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos) :
    statsDefault ⦃ (s : PrinterStats) => StatsZeroPost nanos s ⦄

recall new_spec
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos) :
    stats.Stats.new ⦃ (s : PrinterStats) => StatsZeroPost nanos s ⦄

recall elapsed_spec (self : PrinterStats) :
    Stats.impl.elapsed self ⦃ (d : PrinterDuration) => d = self.elapsed ⦄

recall searches_spec (self : PrinterStats) :
    Stats.impl.searches self ⦃ (n : Std.U64) => n = self.searches ⦄

recall searches_with_match_spec (self : PrinterStats) :
    Stats.impl.searches_with_match self ⦃ (n : Std.U64) => n = self.searches_with_match ⦄

recall bytes_searched_spec (self : PrinterStats) :
    Stats.impl.bytes_searched self ⦃ (n : Std.U64) => n = self.bytes_searched ⦄

recall bytes_printed_spec (self : PrinterStats) :
    Stats.impl.bytes_printed self ⦃ (n : Std.U64) => n = self.bytes_printed ⦄

recall matched_lines_spec (self : PrinterStats) :
    Stats.impl.matched_lines self ⦃ (n : Std.U64) => n = self.matched_lines ⦄

recall matches_spec (self : PrinterStats) :
    Stats.impl.matches self ⦃ (n : Std.U64) => n = self.«matches» ⦄

recall add_elapsed_spec
    (self : PrinterStats) (d : PrinterDuration)
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBound : nanos self.elapsed + nanos d ≤ maxDurationNanos) :
    stats.Stats.add_elapsed self d ⦃ (s : PrinterStats) =>
      nanos s.elapsed = nanos self.elapsed + nanos d ∧
      s = { self with elapsed := s.elapsed } ⦄

recall add_elapsed_overflow
    (self : PrinterStats) (d : PrinterDuration)
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : maxDurationNanos < nanos self.elapsed + nanos d) :
    stats.Stats.add_elapsed self d = fail .panic

recall add_searches_spec
    (self : PrinterStats) (n : Std.U64) (hNoOv : self.searches.val + n.val ≤ U64.max) :
    stats.Stats.add_searches self n ⦃ (s : PrinterStats) =>
      s.searches.val = self.searches.val + n.val ∧
      s = { self with searches := s.searches } ⦄

recall add_searches_overflow
    (self : PrinterStats) (n : Std.U64) (hOv : U64.max < self.searches.val + n.val) :
    stats.Stats.add_searches self n = fail .integerOverflow

recall add_searches_with_match_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.searches_with_match.val + n.val ≤ U64.max) :
    stats.Stats.add_searches_with_match self n ⦃ (s : PrinterStats) =>
      s.searches_with_match.val = self.searches_with_match.val + n.val ∧
      s = { self with searches_with_match := s.searches_with_match } ⦄

recall add_searches_with_match_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.searches_with_match.val + n.val) :
    stats.Stats.add_searches_with_match self n = fail .integerOverflow

recall add_bytes_searched_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.bytes_searched.val + n.val ≤ U64.max) :
    stats.Stats.add_bytes_searched self n ⦃ (s : PrinterStats) =>
      s.bytes_searched.val = self.bytes_searched.val + n.val ∧
      s = { self with bytes_searched := s.bytes_searched } ⦄

recall add_bytes_searched_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.bytes_searched.val + n.val) :
    stats.Stats.add_bytes_searched self n = fail .integerOverflow

recall add_bytes_printed_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.bytes_printed.val + n.val ≤ U64.max) :
    stats.Stats.add_bytes_printed self n ⦃ (s : PrinterStats) =>
      s.bytes_printed.val = self.bytes_printed.val + n.val ∧
      s = { self with bytes_printed := s.bytes_printed } ⦄

recall add_bytes_printed_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.bytes_printed.val + n.val) :
    stats.Stats.add_bytes_printed self n = fail .integerOverflow

recall add_matched_lines_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.matched_lines.val + n.val ≤ U64.max) :
    stats.Stats.add_matched_lines self n ⦃ (s : PrinterStats) =>
      s.matched_lines.val = self.matched_lines.val + n.val ∧
      s = { self with matched_lines := s.matched_lines } ⦄

recall add_matched_lines_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.matched_lines.val + n.val) :
    stats.Stats.add_matched_lines self n = fail .integerOverflow

recall add_matches_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.«matches».val + n.val ≤ U64.max) :
    stats.Stats.add_matches self n ⦃ (s : PrinterStats) =>
      s.«matches».val = self.«matches».val + n.val ∧
      s = { self with «matches» := s.«matches» } ⦄

recall add_matches_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.«matches».val + n.val) :
    stats.Stats.add_matches self n = fail .integerOverflow

recall add_ref_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAddRef self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄

recall add_ref_elapsed_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : maxDurationNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAddRef self rhs = fail .panic

recall add_ref_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ maxDurationNanos)
    (hCounterOv :
      U64.max < self.searches.val + rhs.searches.val ∨
      U64.max < self.searches_with_match.val + rhs.searches_with_match.val ∨
      U64.max < self.bytes_searched.val + rhs.bytes_searched.val ∨
      U64.max < self.bytes_printed.val + rhs.bytes_printed.val ∨
      U64.max < self.matched_lines.val + rhs.matched_lines.val ∨
      U64.max < self.«matches».val + rhs.«matches».val) :
    statsAddRef self rhs = fail .integerOverflow

recall add_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAdd self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄

recall add_elapsed_overflow_eq
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : maxDurationNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAdd self rhs = fail .panic

recall add_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ maxDurationNanos)
    (hCounterOv :
      U64.max < self.searches.val + rhs.searches.val ∨
      U64.max < self.searches_with_match.val + rhs.searches_with_match.val ∨
      U64.max < self.bytes_searched.val + rhs.bytes_searched.val ∨
      U64.max < self.bytes_printed.val + rhs.bytes_printed.val ∨
      U64.max < self.matched_lines.val + rhs.matched_lines.val ∨
      U64.max < self.«matches».val + rhs.«matches».val) :
    statsAdd self rhs = fail .integerOverflow

recall add_assign_ref_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAddAssignRef self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄

recall add_assign_ref_elapsed_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : maxDurationNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAddAssignRef self rhs = fail .panic

recall add_assign_ref_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ maxDurationNanos)
    (hCounterOv :
      U64.max < self.searches.val + rhs.searches.val ∨
      U64.max < self.searches_with_match.val + rhs.searches_with_match.val ∨
      U64.max < self.bytes_searched.val + rhs.bytes_searched.val ∨
      U64.max < self.bytes_printed.val + rhs.bytes_printed.val ∨
      U64.max < self.matched_lines.val + rhs.matched_lines.val ∨
      U64.max < self.«matches».val + rhs.«matches».val) :
    statsAddAssignRef self rhs = fail .integerOverflow

recall add_assign_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAddAssign self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄

recall add_assign_elapsed_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : maxDurationNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAddAssign self rhs = fail .panic

recall add_assign_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ maxDurationNanos)
    (hCounterOv :
      U64.max < self.searches.val + rhs.searches.val ∨
      U64.max < self.searches_with_match.val + rhs.searches_with_match.val ∨
      U64.max < self.bytes_searched.val + rhs.bytes_searched.val ∨
      U64.max < self.bytes_printed.val + rhs.bytes_printed.val ∨
      U64.max < self.matched_lines.val + rhs.matched_lines.val ∨
      U64.max < self.«matches».val + rhs.«matches».val) :
    statsAddAssign self rhs = fail .integerOverflow

end Specs.GrepPrinter.Stats
