import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::stats`

Stage 2 specification statements for `Stats` constructors, getters, `Clone`, `PartialEq`,
single-field additive mutators, `Add` / `AddAssign` trait implementations, and checked-arithmetic
overflow boundaries.

## Checked-Arithmetic Scope Note

Aeneas models Rust `+` / `+=` on `u64` with checked overflow (`fail .integerOverflow`), which
corresponds to Rust's checked / debug arithmetic profile (whereas release builds wrap `u64`
counters while `core::time::Duration` addition still panics in both debug and release builds).
The overflow equations below characterize the extracted checked-arithmetic semantics in exact
Rust evaluation order (`elapsed` first -> `fail .panic`, then the six `u64` counters ->
`fail .integerOverflow`). Joint returning witness: `grepPrinter_master_joint_witness`.
-/

namespace Proofs.GrepPrinter.Stats

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.stats
open Specs.Defs.GrepPrinter

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h
private theorem u64_add_overflow (a b : Std.U64) (hOv : U64.max < a.val + b.val) :
    a + b = fail .integerOverflow := by
  change UScalar.add a b = fail .integerOverflow
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hnot : ¬ a.val + b.val < 18446744073709551616 := by scalar_tac
  simp [UScalar.check_bounds, hnot]
private theorem u64_add_ok (a b : Std.U64) (hLe : a.val + b.val ≤ U64.max) :
    ∃ c : Std.U64, a + b = ok c ∧ c.val = a.val + b.val := by
  have hspec : (a + b) ⦃ (c : Std.U64) => c.val = a.val + b.val ⦄ := by
    step*
  exact exists_ok_of_spec hspec
private theorem counter_chain_overflow (self rhs : PrinterStats) (d2 : PrinterDuration)
    (hCounterOv : StatsCounterOverflowDomain self rhs) :
    (do
      let i ← self.searches + rhs.searches
      let i1 ← self.searches_with_match + rhs.searches_with_match
      let i2 ← self.bytes_searched + rhs.bytes_searched
      let i3 ← self.bytes_printed + rhs.bytes_printed
      let i4 ← self.matched_lines + rhs.matched_lines
      let i5 ← self.«matches» + rhs.«matches»
      ok ({ elapsed := d2, searches := i, searches_with_match := i1,
            bytes_searched := i2, bytes_printed := i3,
            matched_lines := i4, «matches» := i5 } : PrinterStats)) = fail .integerOverflow := by
  by_cases h0 : U64.max < self.searches.val + rhs.searches.val
  · rw [u64_add_overflow self.searches rhs.searches h0, bind_fail]
  · obtain ⟨i0, hi0, _⟩ := u64_add_ok self.searches rhs.searches (by scalar_tac)
    rw [hi0, bind_ok]
    by_cases h1 : U64.max < self.searches_with_match.val + rhs.searches_with_match.val
    · rw [u64_add_overflow self.searches_with_match rhs.searches_with_match h1, bind_fail]
    · obtain ⟨i1, hi1, _⟩ := u64_add_ok self.searches_with_match rhs.searches_with_match (by scalar_tac)
      rw [hi1, bind_ok]
      by_cases h2 : U64.max < self.bytes_searched.val + rhs.bytes_searched.val
      · rw [u64_add_overflow self.bytes_searched rhs.bytes_searched h2, bind_fail]
      · obtain ⟨i2, hi2, _⟩ := u64_add_ok self.bytes_searched rhs.bytes_searched (by scalar_tac)
        rw [hi2, bind_ok]
        by_cases h3 : U64.max < self.bytes_printed.val + rhs.bytes_printed.val
        · rw [u64_add_overflow self.bytes_printed rhs.bytes_printed h3, bind_fail]
        · obtain ⟨i3, hi3, _⟩ := u64_add_ok self.bytes_printed rhs.bytes_printed (by scalar_tac)
          rw [hi3, bind_ok]
          by_cases h4 : U64.max < self.matched_lines.val + rhs.matched_lines.val
          · rw [u64_add_overflow self.matched_lines rhs.matched_lines h4, bind_fail]
          · obtain ⟨i4, hi4, _⟩ := u64_add_ok self.matched_lines rhs.matched_lines (by scalar_tac)
            rw [hi4, bind_ok]
            have h5 : U64.max < self.«matches».val + rhs.«matches».val := by
              unfold StatsCounterOverflowDomain at hCounterOv
              rcases hCounterOv with h | h | h | h | h | h
              · exact False.elim (h0 h)
              · exact False.elim (h1 h)
              · exact False.elim (h2 h)
              · exact False.elim (h3 h)
              · exact False.elim (h4 h)
              · exact h
            rw [u64_add_overflow self.«matches» rhs.«matches» h5, bind_fail]

/-- Conditional specification for `Stats::default`: all 6 `u64` counters are `0` and `elapsed`
has `nanos s.elapsed = 0` under the caller's faithful `DurationOpsContract nanos`. -/
@[step]
theorem default_spec
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos) :
    statsDefault ⦃ (s : PrinterStats) => StatsZeroPost nanos s ⦄ := by
  unfold statsDefault Stats.Insts.CoreDefaultDefault.default
    util.NiceDuration.Insts.CoreDefaultDefault.default
  have hdef : (do
      let d ← core.time.Duration.Insts.CoreDefaultDefault.default
      ok d) ⦃ (d : PrinterDuration) => nanos d = 0 ⦄ := by
    apply WP.spec_bind hDur.2.2.2.1
    intro d hd
    simp only [WP.spec_ok]
    exact hd
  apply WP.spec_bind hdef
  intro nd hnd
  simp only [WP.spec_ok, StatsZeroPost]
  exact ⟨hnd, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Conditional specification for `Stats::new` (delegates to `Stats::default`). -/
@[step]
theorem new_spec
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos) :
    stats.Stats.new ⦃ (s : PrinterStats) => StatsZeroPost nanos s ⦄ := by
  unfold stats.Stats.new
  exact default_spec nanos hDur

/-- Exact specification for `<Stats as core::clone::Clone>::clone`: copies all 7 fields verbatim. -/
@[step]
theorem clone_spec (self : PrinterStats) :
    statsClone self ⦃ (s : PrinterStats) => s = self ⦄ := by
  unfold statsClone Stats.Insts.CoreCloneClone.clone
    util.NiceDuration.Insts.CoreCloneClone.clone
  simp [core.clone.impls.CloneU64.clone, lift]

/-- Conditional specification for `<Stats as core::cmp::PartialEq>::eq`: compares all 6 `u64`
counters and `elapsed` (equivalent to structural equality `self = other` by injectivity of
faithful `DurationOpsContract nanos`). -/
@[step]
theorem eq_spec
    (self other : PrinterStats)
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos) :
    statsEq self other ⦃ (b : Bool) => b = true ↔ self = other ⦄ := by
  unfold statsEq Stats.Insts.CoreCmpPartialEqStats.eq
    util.NiceDuration.Insts.CoreCmpPartialEqNiceDuration.eq
  have hinj := hDur.2.1
  have heq := hDur.2.2.2.2.1 self.elapsed other.elapsed
  by_cases h1 : self.searches = other.searches
  · simp only [h1, ↓reduceIte]
    by_cases h2 : self.searches_with_match = other.searches_with_match
    · simp only [h2, ↓reduceIte]
      by_cases h3 : self.bytes_searched = other.bytes_searched
      · simp only [h3, ↓reduceIte]
        by_cases h4 : self.bytes_printed = other.bytes_printed
        · simp only [h4, ↓reduceIte]
          by_cases h5 : self.matched_lines = other.matched_lines
          · simp only [h5, ↓reduceIte]
            by_cases h6 : self.«matches» = other.«matches»
            · simp only [h6, ↓reduceIte]
              apply WP.spec_mono heq
              intro b hb
              rw [hb, decide_eq_true_iff]
              constructor
              · intro hnd
                have hel : self.elapsed = other.elapsed := hinj _ _ hnd
                cases self; cases other
                simp only at h1 h2 h3 h4 h5 h6 hel
                subst hel; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                rfl
              · intro hst
                rw [hst]
            · simp only [h6, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
              intro hst; exact h6 (by rw [hst])
          · simp only [h5, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
            intro hst; exact h5 (by rw [hst])
        · simp only [h4, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
          intro hst; exact h4 (by rw [hst])
      · simp only [h3, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hst; exact h3 (by rw [hst])
    · simp only [h2, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
      intro hst; exact h2 (by rw [hst])
  · simp only [h1, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hst; exact h1 (by rw [hst])

@[step]
theorem elapsed_spec (self : PrinterStats) :
    Stats.impl.elapsed self ⦃ (d : PrinterDuration) => d = self.elapsed ⦄ := by
  unfold Stats.impl.elapsed; simp

@[step]
theorem searches_spec (self : PrinterStats) :
    Stats.impl.searches self ⦃ (n : Std.U64) => n = self.searches ⦄ := by
  unfold Stats.impl.searches; simp

@[step]
theorem searches_with_match_spec (self : PrinterStats) :
    Stats.impl.searches_with_match self ⦃ (n : Std.U64) => n = self.searches_with_match ⦄ := by
  unfold Stats.impl.searches_with_match; simp

@[step]
theorem bytes_searched_spec (self : PrinterStats) :
    Stats.impl.bytes_searched self ⦃ (n : Std.U64) => n = self.bytes_searched ⦄ := by
  unfold Stats.impl.bytes_searched; simp

@[step]
theorem bytes_printed_spec (self : PrinterStats) :
    Stats.impl.bytes_printed self ⦃ (n : Std.U64) => n = self.bytes_printed ⦄ := by
  unfold Stats.impl.bytes_printed; simp

@[step]
theorem matched_lines_spec (self : PrinterStats) :
    Stats.impl.matched_lines self ⦃ (n : Std.U64) => n = self.matched_lines ⦄ := by
  unfold Stats.impl.matched_lines; simp

@[step]
theorem matches_spec (self : PrinterStats) :
    Stats.impl.matches self ⦃ (n : Std.U64) => n = self.«matches» ⦄ := by
  unfold Stats.impl.matches; simp

/-- Bounded conditional specification for `Stats::add_elapsed` within `durationMaxNanos`. -/
@[step]
theorem add_elapsed_spec
    (self : PrinterStats) (d : PrinterDuration)
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBound : nanos self.elapsed + nanos d ≤ durationMaxNanos) :
    stats.Stats.add_elapsed self d ⦃ (s : PrinterStats) =>
      nanos s.elapsed = nanos self.elapsed + nanos d ∧
      s = { self with elapsed := s.elapsed } ⦄ := by
  unfold stats.Stats.add_elapsed
  dsimp only
  apply WP.spec_bind (hDur.2.2.2.2.2.2.2.1 self.elapsed d hBound)
  intro d1 hd1
  simp only [WP.spec_ok]
  exact ⟨hd1, trivial⟩

/-- Duration-overflow panic equation for `Stats::add_elapsed`. -/
theorem add_elapsed_overflow
    (self : PrinterStats) (d : PrinterDuration)
    (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : durationMaxNanos < nanos self.elapsed + nanos d) :
    stats.Stats.add_elapsed self d = fail .panic := by
  unfold stats.Stats.add_elapsed
  dsimp only
  rw [hDur.2.2.2.2.2.2.2.2 self.elapsed d hOv, bind_fail]

@[step]
theorem add_searches_spec
    (self : PrinterStats) (n : Std.U64) (hNoOv : self.searches.val + n.val ≤ U64.max) :
    stats.Stats.add_searches self n ⦃ (s : PrinterStats) =>
      s.searches.val = self.searches.val + n.val ∧
      s = { self with searches := s.searches } ⦄ := by
  unfold stats.Stats.add_searches
  step*

theorem add_searches_overflow
    (self : PrinterStats) (n : Std.U64) (hOv : U64.max < self.searches.val + n.val) :
    stats.Stats.add_searches self n = fail .integerOverflow := by
  unfold stats.Stats.add_searches
  rw [u64_add_overflow _ _ hOv, bind_fail]

@[step]
theorem add_searches_with_match_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.searches_with_match.val + n.val ≤ U64.max) :
    stats.Stats.add_searches_with_match self n ⦃ (s : PrinterStats) =>
      s.searches_with_match.val = self.searches_with_match.val + n.val ∧
      s = { self with searches_with_match := s.searches_with_match } ⦄ := by
  unfold stats.Stats.add_searches_with_match
  step*

theorem add_searches_with_match_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.searches_with_match.val + n.val) :
    stats.Stats.add_searches_with_match self n = fail .integerOverflow := by
  unfold stats.Stats.add_searches_with_match
  rw [u64_add_overflow _ _ hOv, bind_fail]

@[step]
theorem add_bytes_searched_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.bytes_searched.val + n.val ≤ U64.max) :
    stats.Stats.add_bytes_searched self n ⦃ (s : PrinterStats) =>
      s.bytes_searched.val = self.bytes_searched.val + n.val ∧
      s = { self with bytes_searched := s.bytes_searched } ⦄ := by
  unfold stats.Stats.add_bytes_searched
  step*

theorem add_bytes_searched_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.bytes_searched.val + n.val) :
    stats.Stats.add_bytes_searched self n = fail .integerOverflow := by
  unfold stats.Stats.add_bytes_searched
  rw [u64_add_overflow _ _ hOv, bind_fail]

@[step]
theorem add_bytes_printed_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.bytes_printed.val + n.val ≤ U64.max) :
    stats.Stats.add_bytes_printed self n ⦃ (s : PrinterStats) =>
      s.bytes_printed.val = self.bytes_printed.val + n.val ∧
      s = { self with bytes_printed := s.bytes_printed } ⦄ := by
  unfold stats.Stats.add_bytes_printed
  step*

theorem add_bytes_printed_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.bytes_printed.val + n.val) :
    stats.Stats.add_bytes_printed self n = fail .integerOverflow := by
  unfold stats.Stats.add_bytes_printed
  rw [u64_add_overflow _ _ hOv, bind_fail]

@[step]
theorem add_matched_lines_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.matched_lines.val + n.val ≤ U64.max) :
    stats.Stats.add_matched_lines self n ⦃ (s : PrinterStats) =>
      s.matched_lines.val = self.matched_lines.val + n.val ∧
      s = { self with matched_lines := s.matched_lines } ⦄ := by
  unfold stats.Stats.add_matched_lines
  step*

theorem add_matched_lines_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.matched_lines.val + n.val) :
    stats.Stats.add_matched_lines self n = fail .integerOverflow := by
  unfold stats.Stats.add_matched_lines
  rw [u64_add_overflow _ _ hOv, bind_fail]

@[step]
theorem add_matches_spec
    (self : PrinterStats) (n : Std.U64)
    (hNoOv : self.«matches».val + n.val ≤ U64.max) :
    stats.Stats.add_matches self n ⦃ (s : PrinterStats) =>
      s.«matches».val = self.«matches».val + n.val ∧
      s = { self with «matches» := s.«matches» } ⦄ := by
  unfold stats.Stats.add_matches
  step*

theorem add_matches_overflow
    (self : PrinterStats) (n : Std.U64)
    (hOv : U64.max < self.«matches».val + n.val) :
    stats.Stats.add_matches self n = fail .integerOverflow := by
  unfold stats.Stats.add_matches
  rw [u64_add_overflow _ _ hOv, bind_fail]

/-! ## Aggregate `Add` and `AddAssign` Specifications + Ordered Overflow Equations -/

@[step]
theorem add_ref_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAddRef self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄ := by
  unfold statsAddRef Stats.Insts.CoreOpsArithAddSharedAStatsStats.add
  dsimp only
  rcases hBounds with ⟨hEl, h0, h1, h2, h3, h4, h5⟩
  apply WP.spec_bind (hDur.2.2.2.2.2.1 self.elapsed rhs.elapsed hEl)
  intro d2 hd2
  step*
  unfold StatsSumPost
  exact ⟨hd2, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

/-- Execution-order overflow equation for `Stats + &Stats`: elapsed overflow panics first. -/
theorem add_ref_elapsed_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : durationMaxNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAddRef self rhs = fail .panic := by
  unfold statsAddRef Stats.Insts.CoreOpsArithAddSharedAStatsStats.add
  dsimp only
  rw [hDur.2.2.2.2.2.2.1 self.elapsed rhs.elapsed hOv, bind_fail]

/-- Execution-order overflow equation for `Stats + &Stats`: any `u64` counter overflow after
valid `elapsed` addition returns `fail .integerOverflow`. -/
theorem add_ref_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ durationMaxNanos)
    (hCounterOv : StatsCounterOverflowDomain self rhs) :
    statsAddRef self rhs = fail .integerOverflow := by
  unfold statsAddRef Stats.Insts.CoreOpsArithAddSharedAStatsStats.add
  dsimp only
  obtain ⟨d2, hd2, _⟩ := exists_ok_of_spec (hDur.2.2.2.2.2.1 self.elapsed rhs.elapsed hEl)
  rw [hd2, bind_ok]
  exact counter_chain_overflow self rhs d2 hCounterOv

@[step]
theorem add_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAdd self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄ := by
  unfold statsAdd Stats.Insts.CoreOpsArithAddStatsStats.add
  exact add_ref_spec self rhs nanos hDur hBounds

theorem add_elapsed_overflow_eq
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : durationMaxNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAdd self rhs = fail .panic := by
  unfold statsAdd Stats.Insts.CoreOpsArithAddStatsStats.add
  exact add_ref_elapsed_overflow self rhs nanos hDur hOv

theorem add_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ durationMaxNanos)
    (hCounterOv : StatsCounterOverflowDomain self rhs) :
    statsAdd self rhs = fail .integerOverflow := by
  unfold statsAdd Stats.Insts.CoreOpsArithAddStatsStats.add
  exact add_ref_counter_overflow self rhs nanos hDur hEl hCounterOv

@[step]
theorem add_assign_ref_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAddAssignRef self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄ := by
  unfold statsAddAssignRef Stats.Insts.CoreOpsArithAddAssignSharedAStats.add_assign
  dsimp only
  rcases hBounds with ⟨hEl, h0, h1, h2, h3, h4, h5⟩
  apply WP.spec_bind (hDur.2.2.2.2.2.2.2.1 self.elapsed rhs.elapsed hEl)
  intro d2 hd2
  step*
  unfold StatsSumPost
  exact ⟨hd2, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem add_assign_ref_elapsed_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : durationMaxNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAddAssignRef self rhs = fail .panic := by
  unfold statsAddAssignRef Stats.Insts.CoreOpsArithAddAssignSharedAStats.add_assign
  dsimp only
  rw [hDur.2.2.2.2.2.2.2.2 self.elapsed rhs.elapsed hOv, bind_fail]

theorem add_assign_ref_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ durationMaxNanos)
    (hCounterOv : StatsCounterOverflowDomain self rhs) :
    statsAddAssignRef self rhs = fail .integerOverflow := by
  unfold statsAddAssignRef Stats.Insts.CoreOpsArithAddAssignSharedAStats.add_assign
  dsimp only
  obtain ⟨d2, hd2, _⟩ := exists_ok_of_spec (hDur.2.2.2.2.2.2.2.1 self.elapsed rhs.elapsed hEl)
  rw [hd2, bind_ok]
  exact counter_chain_overflow self rhs d2 hCounterOv

@[step]
theorem add_assign_spec
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hBounds : StatsAddBounds nanos self rhs) :
    statsAddAssign self rhs ⦃ (s : PrinterStats) => StatsSumPost nanos self rhs s ⦄ := by
  unfold statsAddAssign Stats.Insts.CoreOpsArithAddAssignStats.add_assign
  exact add_assign_ref_spec self rhs nanos hDur hBounds

theorem add_assign_elapsed_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hOv : durationMaxNanos < nanos self.elapsed + nanos rhs.elapsed) :
    statsAddAssign self rhs = fail .panic := by
  unfold statsAddAssign Stats.Insts.CoreOpsArithAddAssignStats.add_assign
  exact add_assign_ref_elapsed_overflow self rhs nanos hDur hOv

theorem add_assign_counter_overflow
    (self rhs : PrinterStats) (nanos : PrinterDuration → Nat)
    (hDur : DurationOpsContract nanos)
    (hEl : nanos self.elapsed + nanos rhs.elapsed ≤ durationMaxNanos)
    (hCounterOv : StatsCounterOverflowDomain self rhs) :
    statsAddAssign self rhs = fail .integerOverflow := by
  unfold statsAddAssign Stats.Insts.CoreOpsArithAddAssignStats.add_assign
  exact add_assign_ref_counter_overflow self rhs nanos hDur hEl hCounterOv

end Proofs.GrepPrinter.Stats
