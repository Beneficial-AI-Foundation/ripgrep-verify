import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter
import Proofs.GrepPrinter.Color
import Proofs.GrepPrinter.Hyperlink
import Proofs.GrepPrinter.Stats
import Proofs.GrepPrinter.Util

/-!
# Proof Stubs for `grep_printer::summary`

Stage 2 specification statements for `SummaryBuilder`, `Summary`, `SummaryNoColor`, and
`SummarySink` pure accessors, importing sibling specifications from `Color`, `Hyperlink`, `Stats`,
and `Util`.

## Deferred Stateful Execution Surface

The four stateful `Sink` execution callbacks (`SummarySink.begin_impl`, `binary_data_impl`,
`matched_impl`, `finish_impl`), the opaque `Sink` trait impl (`opaque-085`), and
`SummarySink::fmt` (`opaque-065`) are explicitly deferred due to Aeneas `RefCell`
interior-mutability modeling loss on `Summary.wtr : RefCell<CounterWriter<W>>`.
-/

namespace Proofs.GrepPrinter.Summary

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.summary grep_printer.std.time
open Specs.Defs.GrepPrinter

/-- Complete default-configuration predicate for `SummaryBuilder::new` and `Summary::new*`. -/
def summaryDefaultConfigPost
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (cfg : summary.Config) : Prop :=
  cfg.kind = .Count ∧
  colorSpecsViewOf colorView cfg.colors = {} ∧
  IsDisabledHyperlinkConfig hArcVal cfg.hyperlink ∧
  cfg.stats = false ∧
  cfg.path = true ∧
  cfg.exclude_zero = true ∧
  (sepArcVal cfg.separator_field).val = [58#u8] ∧
  cfg.separator_path = none ∧
  cfg.escape_path = false ∧
  cfg.path_terminator = none

/-- Exact config-clone preservation predicate for `SummaryBuilder::build` and `build_no_color`. -/
def summaryConfigEquiv
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (c1 c2 : summary.Config) : Prop :=
  c1.kind = c2.kind ∧
  colorSpecsViewOf colorView c1.colors = colorSpecsViewOf colorView c2.colors ∧
  hArcVal c1.hyperlink = hArcVal c2.hyperlink ∧
  c1.stats = c2.stats ∧
  c1.path = c2.path ∧
  c1.exclude_zero = c2.exclude_zero ∧
  sepArcVal c1.separator_field = sepArcVal c2.separator_field ∧
  c1.separator_path = c2.separator_path ∧
  c1.escape_path = c2.escape_path ∧
  c1.path_terminator = c2.path_terminator

/-- Shared initialization postcondition for `Summary::sink` and `Summary::sink_with_path`,
covering all 7 zeroed `Stats` fields when enabled, exact `start_time`, `kind`,
`invert_match_result`, initialized `interpolator`, and printer write-back. -/
def summarySinkInitPost {M W C E : Type _}
    (nanos : PrinterDuration → Nat)
    (nowVal : PrinterInstant)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (self : summary.Summary W) (matcher : M)
    (pathPred : Option util.PrinterPath → Prop)
    (out : SummarySink M W C E) (back : SummarySink M W C E → summary.Summary W) : Prop :=
  out.matcher = matcher ∧
  out.printer = self ∧
  hArcVal out.interpolator.config = hArcVal self.config.hyperlink ∧
  (bufVal out.interpolator.buf).val = [] ∧
  pathPred out.path ∧
  out.start_time = nowVal ∧
  out.match_count = 0#u64 ∧
  out.binary_byte_offset = none ∧
  (match out.stats with
   | some st =>
     (self.config.stats || summaryKindRequiresStats self.config.kind) = true ∧
     StatsZeroPost nanos st
   | none =>
     (self.config.stats || summaryKindRequiresStats self.config.kind) = false) ∧
  out.kind = self.config.kind ∧
  out.invert_match_result = summaryKindInvertsMatch self.config.kind ∧
  ∀ (s' : SummarySink M W C E), back s' = s'.printer

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m
  · exact ⟨_, rfl, by simpa [hm, WP.spec_ok] using h⟩
  · simp [hm, WP.spec_vis] at h
  · simp [hm, WP.spec_div] at h

private theorem option_clone_u8_spec (hCore : GrepPrinterCoreContract) (o : Option Std.U8) :
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneU8 o
      ⦃ (o' : Option Std.U8) => o' = o ⦄ := by
  have hopt := hCore.2.2.1 core.clone.CloneU8 o
  cases o
  · exact hopt
  · rename_i x
    exact hopt x (by simp [core.clone.impls.CloneU8.clone, liftFun1])

private theorem slice_to_vec_u8_spec (s : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ⦃ (v : alloc.vec.Vec Std.U8) => v.val = s.val ⦄ := by
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl) as ⟨v, hv⟩
  exact congrArg Slice.val hv.symm

private theorem summary_config_clone_spec
    (self : summary.Config)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hSepArc : ArcOpsContract sepArcVal)
    (hCore : GrepPrinterCoreContract) :
    summary.Config.Insts.CoreCloneClone.clone self
      ⦃ (c : summary.Config) =>
        summaryConfigEquiv colorView hArcVal sepArcVal c self ⦄ := by
  unfold summary.Config.Insts.CoreCloneClone.clone summary.SummaryKind.Insts.CoreCloneClone.clone
  simp only [lift, core.clone.impls.CloneBool.clone]
  step with Proofs.GrepPrinter.Color.ColorSpecs.clone_spec self.colors colorView hSpec as ⟨cs, hcs⟩
  step with Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.clone_spec
    self.hyperlink hArcVal hHArc as ⟨hc, hhc⟩
  step with hSepArc.2.1 self.separator_field as ⟨a, ha⟩
  step with option_clone_u8_spec hCore self.separator_path as ⟨o, ho⟩
  step with option_clone_u8_spec hCore self.path_terminator as ⟨o1, ho1⟩
  unfold summaryConfigEquiv
  agrind

@[step]
theorem SummaryBuilder.new_spec
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hSepArc : ArcOpsContract sepArcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    SummaryBuilder.new ⦃ (b : SummaryBuilder) =>
      summaryDefaultConfigPost colorView hArcVal sepArcVal b.config ⦄ := by
  unfold SummaryBuilder.new summary.Config.Insts.CoreDefaultDefault.default
  step with Proofs.GrepPrinter.Color.ColorSpecs.default_spec colorView hSpec as ⟨cs, hcs⟩
  step with Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.default_spec
    hArcVal hHArc hCore hAlloc as ⟨hc, hhc⟩
  simp only [lift]
  step with slice_to_vec_u8_spec as ⟨v, hv⟩
  step with hSepArc.1 v as ⟨a, ha⟩
  unfold summaryDefaultConfigPost
  agrind

@[step]
theorem SummaryBuilder.build_spec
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
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold SummaryBuilder.build
  step with summary_config_clone_spec self.config colorView hArcVal sepArcVal
    hSpec hHArc hSepArc hCore as ⟨c, hc⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.new_spec wtr as ⟨cw, hcw⟩
  step with hRcM.1 cw as ⟨rc, hrc⟩
  agrind

/-- Conditional specification for `SummaryBuilder::build_no_color`: wraps `wtr` in `NoColor`
preserving writer identity via `NoColorModel wInst noColInner`. -/
@[step]
theorem SummaryBuilder.build_no_color_spec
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
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold SummaryBuilder.build_no_color
  step with summary_config_clone_spec self.config colorView hArcVal sepArcVal
    hSpec hHArc hSepArc hCore as ⟨c, hc⟩
  step with hNoCol wtr as ⟨nc, hnc⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.new_spec nc as ⟨cw, hcw⟩
  step with hRcM.1 cw as ⟨rc, hrc⟩
  agrind

@[step]
theorem SummaryBuilder.kind_spec (self : SummaryBuilder) (k : SummaryKind) :
    SummaryBuilder.kind self k
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with kind := k } out back ⦄ := by
  unfold SummaryBuilder.kind builderSetterPost
  simp

@[step]
theorem SummaryBuilder.color_specs_spec (self : SummaryBuilder) (specs : color.ColorSpecs) :
    SummaryBuilder.color_specs self specs
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with colors := specs } out back ⦄ := by
  unfold SummaryBuilder.color_specs builderSetterPost
  simp

@[step]
theorem SummaryBuilder.hyperlink_spec (self : SummaryBuilder) (cfg : hyperlink.HyperlinkConfig) :
    SummaryBuilder.hyperlink self cfg
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with hyperlink := cfg } out back ⦄ := by
  unfold SummaryBuilder.hyperlink builderSetterPost
  simp

@[step]
theorem SummaryBuilder.stats_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.stats self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with stats := yes } out back ⦄ := by
  unfold SummaryBuilder.stats builderSetterPost
  simp

@[step]
theorem SummaryBuilder.path_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.path self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with path := yes } out back ⦄ := by
  unfold SummaryBuilder.path builderSetterPost
  simp

@[step]
theorem SummaryBuilder.exclude_zero_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.exclude_zero self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with exclude_zero := yes } out back ⦄ := by
  unfold SummaryBuilder.exclude_zero builderSetterPost
  simp

@[step]
theorem SummaryBuilder.separator_field_spec
    (self : SummaryBuilder) (sep : alloc.vec.Vec Std.U8)
    (sepArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSepArc : ArcOpsContract sepArcVal) :
    SummaryBuilder.separator_field self sep
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_field)
          (fun sf => { self.config with separator_field := sf }) sepArcVal sep out back ⦄ := by
  unfold SummaryBuilder.separator_field arcBuilderSetterPost
  step with hSepArc.1 sep
  agrind

@[step]
theorem SummaryBuilder.separator_path_spec (self : SummaryBuilder) (sep : Option Std.U8) :
    SummaryBuilder.separator_path self sep
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with separator_path := sep } out back ⦄ := by
  unfold SummaryBuilder.separator_path builderSetterPost
  simp

@[step]
theorem SummaryBuilder.escape_path_spec (self : SummaryBuilder) (yes : Bool) :
    SummaryBuilder.escape_path self yes
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with escape_path := yes } out back ⦄ := by
  unfold SummaryBuilder.escape_path builderSetterPost
  simp

@[step]
theorem SummaryBuilder.path_terminator_spec (self : SummaryBuilder) (term : Option Std.U8) :
    SummaryBuilder.path_terminator self term
      ⦃ ((out, back) : SummaryBuilder × (SummaryBuilder → SummaryBuilder)) =>
        builderSetterPost (·.config) { self.config with path_terminator := term } out back ⦄ := by
  unfold SummaryBuilder.path_terminator builderSetterPost
  simp

@[step]
theorem summary_new_spec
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
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  unfold summary.Summary.new
  step with SummaryBuilder.new_spec colorView hArcVal sepArcVal
    hSpec hHArc hSepArc hCore hAlloc as ⟨sb, hsb⟩
  step with SummaryBuilder.build_spec wInst sb wtr colorView hArcVal sepArcVal rcVal
    hSpec hHArc hSepArc hRc hCore as ⟨s, hs⟩
  unfold summaryDefaultConfigPost IsDisabledHyperlinkConfig at hsb ⊢
  unfold summaryConfigEquiv at hs
  agrind

@[step]
theorem SummaryNoColor.new_no_color_spec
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
      (rcVal s.wtr).total_count = 0#u64 ⦄ := by
  unfold SummaryNoColor.new_no_color
  step with SummaryBuilder.new_spec colorView hArcVal sepArcVal
    hSpec hHArc hSepArc hCore hAlloc as ⟨sb, hsb⟩
  step with SummaryBuilder.build_no_color_spec wInst sb wtr colorView hArcVal sepArcVal
    noColInner rcVal hSpec hHArc hSepArc hNoCol hRc hCore as ⟨s, hs⟩
  unfold summaryDefaultConfigPost IsDisabledHyperlinkConfig at hsb ⊢
  unfold summaryConfigEquiv at hs
  agrind

@[step]
theorem summary_sink_spec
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
          out back ⦄ := by
  unfold summary.Summary.sink summarySinkInitPost
  step with Proofs.GrepPrinter.Hyperlink.Interpolator.new_spec
    self.config.hyperlink hArcVal bufVal hHArc hBufRc as ⟨interp, hinterp⟩
  have hst : (if self.config.stats = true then do
      let s ← stats.Stats.new
      ok (some s)
    else do
      let b ← summary.SummaryKind.requires_stats self.config.kind
      if b = true then do
        let s ← stats.Stats.new
        ok (some s)
      else ok none)
      ⦃ (st : Option PrinterStats) =>
        match st with
        | some s =>
          (self.config.stats || summaryKindRequiresStats self.config.kind) = true ∧
          StatsZeroPost nanos s
        | none =>
          (self.config.stats || summaryKindRequiresStats self.config.kind) = false ⦄ := by
    cases hcs : self.config.stats
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      have hreq : summary.SummaryKind.requires_stats self.config.kind =
          ok (summaryKindRequiresStats self.config.kind) := by
        unfold summary.SummaryKind.requires_stats summaryKindRequiresStats
        cases self.config.kind
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      rw [hreq, bind_ok]
      cases hkr : summaryKindRequiresStats self.config.kind
      · simp
      · simp only [↓reduceIte]
        step with Proofs.GrepPrinter.Stats.new_spec nanos hDur
        agrind
    · simp only [↓reduceIte, Bool.true_or]
      step with Proofs.GrepPrinter.Stats.new_spec nanos hDur
      agrind
  apply WP.spec_bind hst
  intro st hst_post
  have hkind : (match self.config.kind with
    | summary.SummaryKind.Count => ok (summary.SummaryKind.Count, false)
    | summary.SummaryKind.CountMatches => ok (summary.SummaryKind.CountMatches, false)
    | summary.SummaryKind.PathWithMatch => ok (summary.SummaryKind.PathWithMatch, false)
    | summary.SummaryKind.PathWithoutMatch => ok (summary.SummaryKind.PathWithoutMatch, true)
    | summary.SummaryKind.QuietWithMatch => ok (summary.SummaryKind.QuietWithMatch, false)
    | summary.SummaryKind.QuietWithoutMatch => ok (summary.SummaryKind.QuietWithoutMatch, true)) =
      ok (self.config.kind, summaryKindInvertsMatch self.config.kind) := by
    unfold summaryKindInvertsMatch
    cases self.config.kind
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  apply WP.spec_bind (by rw [hkind]; simp only [WP.spec_ok] :
    (match self.config.kind with
    | summary.SummaryKind.Count => ok (summary.SummaryKind.Count, false)
    | summary.SummaryKind.CountMatches => ok (summary.SummaryKind.CountMatches, false)
    | summary.SummaryKind.PathWithMatch => ok (summary.SummaryKind.PathWithMatch, false)
    | summary.SummaryKind.PathWithoutMatch => ok (summary.SummaryKind.PathWithoutMatch, true)
    | summary.SummaryKind.QuietWithMatch => ok (summary.SummaryKind.QuietWithMatch, false)
    | summary.SummaryKind.QuietWithoutMatch => ok (summary.SummaryKind.QuietWithoutMatch, true))
      ⦃ p => p = (self.config.kind, summaryKindInvertsMatch self.config.kind) ⦄)
  intro p hp
  rcases p with ⟨kind, inv⟩
  injection hp with hkeq hinveq
  subst hkeq
  subst hinveq
  step with hNow as ⟨t, ht⟩
  agrind

@[step]
theorem summary_sink_with_path_spec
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
          out back ⦄ := by
  sorry

/-- Bounded conditional specification for `Summary::has_written`: borrows the inner
`CounterWriter` via `RefCell` and tests `total_count + count > 0` under `CounterTotalFits`. -/
@[step]
theorem summary_has_written_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hNoOv : CounterTotalFits (rcVal self.wtr)) :
    summary.Summary.has_written self ⦃ (b : Bool) =>
      b = CounterHasWrittenBool (rcVal self.wtr) ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold summary.Summary.has_written CounterHasWrittenBool
  step with hRcM.2.2.1 self.wtr as ⟨r, hr⟩
  step with hRcM.2.2.2.1 r as ⟨cw, hcw⟩
  have hcweq : cw = rcVal self.wtr := by rw [hcw, hr]
  rw [hcweq]
  step with Proofs.GrepPrinter.Util.CounterWriter.total_count_spec (rcVal self.wtr) hNoOv as ⟨i, hi⟩
  agrind

/-- Checked-arithmetic overflow equation for `Summary::has_written`. -/
theorem summary_has_written_overflow
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hOv : U64.max < (rcVal self.wtr).total_count.val + (rcVal self.wtr).count.val) :
    summary.Summary.has_written self = fail .integerOverflow := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold summary.Summary.has_written
  rcases exists_ok_of_spec (hRcM.2.2.1 self.wtr) with ⟨r, hr_eq, hr⟩
  rcases exists_ok_of_spec (hRcM.2.2.2.1 r) with ⟨cw, hcw_eq, hcw⟩
  have hcweq : cw = rcVal self.wtr := by rw [hcw, hr]
  rw [hr_eq, bind_ok, hcw_eq, bind_ok, hcweq,
    Proofs.GrepPrinter.Util.CounterWriter.total_count_overflow (rcVal self.wtr) hOv, bind_fail]

/-- Conditional specification for `Summary::get_mut`: borrows `wtr` and writes back only the
inner writer, preserving `config`, `count`, and `total_count`. -/
@[step]
theorem summary_get_mut_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    summary.Summary.get_mut self ⦃ ((w, back) : W × (W → summary.Summary W)) =>
      w = (rcVal self.wtr).wtr ∧
      ∀ (w' : W),
        let s' := back w'
        s'.config = self.config ∧
        rcVal s'.wtr = { rcVal self.wtr with wtr := w' } ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold summary.Summary.get_mut
  step with hRcM.2.2.2.2.1 self.wtr as ⟨cw, back1, h1⟩
  rcases h1 with ⟨hcw, hback1⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.get_mut_spec cw as ⟨t, back2, h2⟩
  rcases h2 with ⟨ht, hback2⟩
  agrind

/-- `opaque-passthrough` (conditional): `Summary::into_inner` unwraps `self.wtr` via opaque
`RefCell::into_inner` under `RefCellOpsContract rcVal`, then projects `.wtr`. -/
@[step]
theorem summary_into_inner_spec
    {W : Type _} (self : summary.Summary W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    summary.Summary.into_inner self ⦃ (w : W) => w = (rcVal self.wtr).wtr ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold summary.Summary.into_inner
  step with hRcM.2.1 self.wtr as ⟨cw, hcw⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.into_inner_spec cw
  agrind

@[step]
theorem SummarySink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E) :
    SummarySink.has_match mInst wInst self ⦃ (b : Bool) =>
      b = ((decide (self.match_count > 0#u64)) != self.invert_match_result) ⦄ := by
  unfold SummarySink.has_match
  simp

@[step]
theorem SummarySink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E) :
    SummarySink.impl.binary_byte_offset mInst wInst self ⦃ (o : Option Std.U64) =>
      match o, self.binary_byte_offset with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄ := by
  unfold SummarySink.impl.binary_byte_offset
  cases self.binary_byte_offset
  · simp
  · simp

/-- `opaque-passthrough` (conditional): `SummarySink::stats` delegates directly to opaque
`Option::as_ref` under `GrepPrinterCoreContract` with no additional translated logic. -/
@[step]
theorem SummarySink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : SummarySink M W C E)
    (hCore : GrepPrinterCoreContract) :
    SummarySink.impl.stats mInst wInst self ⦃ (st : Option PrinterStats) =>
      match st, self.stats with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄ := by
  unfold SummarySink.impl.stats
  step with hCore.2.1 self.stats as ⟨st, hst⟩
  subst hst
  cases self.stats
  · trivial
  · rfl

end Proofs.GrepPrinter.Summary
