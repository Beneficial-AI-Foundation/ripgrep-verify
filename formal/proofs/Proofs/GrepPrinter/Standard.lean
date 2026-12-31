import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter
import Proofs.GrepPrinter.Color
import Proofs.GrepPrinter.Hyperlink
import Proofs.GrepPrinter.Stats
import Proofs.GrepPrinter.Util

/-!
# Proof Stubs for `grep_printer::standard`

Stage 2 specification statements for `StandardBuilder`, `Standard`, `StandardNoColor`, and
`StandardSink` pure accessors, importing sibling specifications from `Color`, `Hyperlink`, `Stats`,
and `Util`.

## Deferred Stateful Execution Surface

The six stateful `Sink` execution callbacks (`StandardSink.begin_impl`, `binary_data_impl`,
`context_break_impl`, `matched_impl`, `context_impl`, `finish_impl`), the opaque `Sink` trait
impl (`opaque-086`), and `StandardSink::fmt` (`opaque-066`) are explicitly deferred due to Aeneas
`RefCell` interior-mutability modeling loss on `Standard.wtr : RefCell<CounterWriter<W>>`.
-/

namespace Proofs.GrepPrinter.Standard

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.standard grep_printer.std.time
open Specs.Defs.GrepPrinter

/-- Complete default-configuration predicate for `StandardBuilder::new` and `Standard::new*`. -/
def standardDefaultConfigPost
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (cfg : standard.Config) : Prop :=
  colorSpecsViewOf colorView cfg.colors = {} ∧
  IsDisabledHyperlinkConfig hArcVal cfg.hyperlink ∧
  cfg.stats = false ∧
  cfg.heading = false ∧
  cfg.path = true ∧
  cfg.only_matching = false ∧
  cfg.per_match = false ∧
  cfg.per_match_one_line = false ∧
  optArcVal cfg.replacement = none ∧
  cfg.max_columns = none ∧
  cfg.max_columns_preview = false ∧
  cfg.column = false ∧
  cfg.byte_offset = false ∧
  cfg.trim_ascii = false ∧
  optArcVal cfg.separator_search = none ∧
  (∃ v, optArcVal cfg.separator_context = some v ∧ v.val = [45#u8, 45#u8]) ∧
  (vecArcVal cfg.separator_field_match).val = [58#u8] ∧
  (vecArcVal cfg.separator_field_context).val = [45#u8] ∧
  cfg.separator_path = none ∧
  cfg.escape_path = false ∧
  cfg.path_terminator = none

/-- Exact `Standard::needs_match_granularity` boolean formula. -/
def standardNeedsMatchGranularity
    (colorView : PrinterColorSpec → ColorSpecView)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (supportsColor : Bool) (cfg : standard.Config) : Bool :=
  (supportsColor && !(colorView cfg.colors.matched).isNone) ||
  cfg.column ||
  (optArcVal cfg.replacement).isSome ||
  cfg.per_match ||
  cfg.only_matching ||
  cfg.stats

/-- Shared initialization postcondition for `Standard::sink` and `Standard::sink_with_path`,
covering fresh `replacer.space = none`, `start_time = nowVal`, initialized `interpolator`,
`stats`, `needs_match_granularity`, and printer write-back. -/
def standardSinkInitPost {M W C E : Type _}
    (nanos : PrinterDuration → Nat)
    (nowVal : PrinterInstant)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (supportsColor : Bool)
    (self : standard.Standard W) (matcher : M)
    (pathPred : Option util.PrinterPath → Prop)
    (out : StandardSink M W C E) (back : StandardSink M W C E → standard.Standard W) : Prop :=
  out.matcher = matcher ∧
  out.standard = self ∧
  out.replacer.space = none ∧
  hArcVal out.interpolator.config = hArcVal self.config.hyperlink ∧
  (bufVal out.interpolator.buf).val = [] ∧
  pathPred out.path ∧
  out.start_time = nowVal ∧
  out.match_count = 0#u64 ∧
  out.binary_byte_offset = none ∧
  (match out.stats with
   | some st => self.config.stats = true ∧ StatsZeroPost nanos st
   | none => self.config.stats = false) ∧
  out.needs_match_granularity =
    standardNeedsMatchGranularity colorView optArcVal supportsColor self.config ∧
  ∀ (s' : StandardSink M W C E), back s' = s'.standard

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

private theorem option_clone_u64_spec (hCore : GrepPrinterCoreContract) (o : Option Std.U64) :
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneU64 o
      ⦃ (o' : Option Std.U64) => o' = o ⦄ := by
  have hopt := hCore.2.2.1 core.clone.CloneU64 o
  cases o
  · exact hopt
  · rename_i x
    exact hopt x (by simp [core.clone.impls.CloneU64.clone, liftFun1])

private theorem slice_to_vec_u8_spec (s : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ⦃ (v : alloc.vec.Vec Std.U8) => v.val = s.val ⦄ := by
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl) as ⟨v, hv⟩
  exact congrArg Slice.val hv.symm

@[step]
theorem StandardBuilder.new_spec
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    StandardBuilder.new ⦃ (b : StandardBuilder) =>
      standardDefaultConfigPost colorView hArcVal optArcVal vecArcVal b.config ⦄ := by
  unfold StandardBuilder.new standard.Config.Insts.CoreDefaultDefault.default
  step with Proofs.GrepPrinter.Color.ColorSpecs.default_spec colorView hSpec as ⟨cs, hcs⟩
  step with Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.default_spec
    hArcVal hHArc hCore hAlloc as ⟨hc, hhc⟩
  step with hOptArc.1 none as ⟨a, ha⟩
  simp only [lift]
  step with hOptArc.1 (some (alloc.slice.Slice.into_vec
    (Std.Array.to_slice (Array.repeat 2#usize 45#u8)))) as ⟨a2, ha2⟩
  step with slice_to_vec_u8_spec as ⟨v, hv⟩
  step with hVecArc.1 v as ⟨a3, ha3⟩
  step with slice_to_vec_u8_spec as ⟨v1, hv1⟩
  step with hVecArc.1 v1 as ⟨a4, ha4⟩
  unfold standardDefaultConfigPost
  have hrep : (alloc.slice.Slice.into_vec
      (Std.Array.to_slice (Array.repeat 2#usize 45#u8))).val = [45#u8, 45#u8] := rfl
  agrind

/-- Exact config-clone preservation predicate for `StandardBuilder::build*`. -/
def standardConfigEquiv
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (c1 c2 : standard.Config) : Prop :=
  colorSpecsViewOf colorView c1.colors = colorSpecsViewOf colorView c2.colors ∧
  hArcVal c1.hyperlink = hArcVal c2.hyperlink ∧
  c1.stats = c2.stats ∧
  c1.heading = c2.heading ∧
  c1.path = c2.path ∧
  c1.only_matching = c2.only_matching ∧
  c1.per_match = c2.per_match ∧
  c1.per_match_one_line = c2.per_match_one_line ∧
  optArcVal c1.replacement = optArcVal c2.replacement ∧
  c1.max_columns = c2.max_columns ∧
  c1.max_columns_preview = c2.max_columns_preview ∧
  c1.column = c2.column ∧
  c1.byte_offset = c2.byte_offset ∧
  c1.trim_ascii = c2.trim_ascii ∧
  optArcVal c1.separator_search = optArcVal c2.separator_search ∧
  optArcVal c1.separator_context = optArcVal c2.separator_context ∧
  vecArcVal c1.separator_field_match = vecArcVal c2.separator_field_match ∧
  vecArcVal c1.separator_field_context = vecArcVal c2.separator_field_context ∧
  c1.separator_path = c2.separator_path ∧
  c1.escape_path = c2.escape_path ∧
  c1.path_terminator = c2.path_terminator

private theorem standard_config_clone_spec
    (self : standard.Config)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hCore : GrepPrinterCoreContract) :
    standard.Config.Insts.CoreCloneClone.clone self
      ⦃ (c : standard.Config) =>
        standardConfigEquiv colorView hArcVal optArcVal vecArcVal c self ⦄ := by
  unfold standard.Config.Insts.CoreCloneClone.clone
  simp only [lift, core.clone.impls.CloneBool.clone]
  step with Proofs.GrepPrinter.Color.ColorSpecs.clone_spec self.colors colorView hSpec as ⟨cs, hcs⟩
  step with Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.clone_spec
    self.hyperlink hArcVal hHArc as ⟨hc, hhc⟩
  step with hOptArc.2.1 self.replacement as ⟨a, ha⟩
  step with option_clone_u64_spec hCore self.max_columns as ⟨o, ho⟩
  step with hOptArc.2.1 self.separator_search as ⟨a1, ha1⟩
  step with hOptArc.2.1 self.separator_context as ⟨a2, ha2⟩
  step with hVecArc.2.1 self.separator_field_match as ⟨a3, ha3⟩
  step with hVecArc.2.1 self.separator_field_context as ⟨a4, ha4⟩
  step with option_clone_u8_spec hCore self.separator_path as ⟨o1, ho1⟩
  step with option_clone_u8_spec hCore self.path_terminator as ⟨o2, ho2⟩
  unfold standardConfigEquiv
  agrind

@[step]
theorem StandardBuilder.build_spec
    {W : Type _} (wInst : PrinterWriteColor W) (self : StandardBuilder) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract) :
    StandardBuilder.build wInst self wtr ⦃ (s : standard.Standard W) =>
      standardConfigEquiv colorView hArcVal optArcVal vecArcVal s.config self.config ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold StandardBuilder.build
  step with standard_config_clone_spec self.config colorView hArcVal optArcVal vecArcVal
    hSpec hHArc hOptArc hVecArc hCore as ⟨c, hc⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.new_spec wtr as ⟨cw, hcw⟩
  step with hRcM.1 cw as ⟨rc, hrc⟩
  agrind

/-- Conditional specification for `StandardBuilder::build_no_color`: wraps `wtr` in `NoColor`
preserving writer identity via `NoColorModel wInst noColInner`. -/
@[step]
theorem StandardBuilder.build_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (self : StandardBuilder) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (noColInner : PrinterNoColor W → W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hNoCol : NoColorModel wInst noColInner)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract) :
    StandardBuilder.build_no_color wInst self wtr ⦃ (s : standard.Standard (PrinterNoColor W)) =>
      standardConfigEquiv colorView hArcVal optArcVal vecArcVal s.config self.config ∧
      noColInner (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold StandardBuilder.build_no_color
  step with standard_config_clone_spec self.config colorView hArcVal optArcVal vecArcVal
    hSpec hHArc hOptArc hVecArc hCore as ⟨c, hc⟩
  step with hNoCol wtr as ⟨nc, hnc⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.new_spec nc as ⟨cw, hcw⟩
  step with hRcM.1 cw as ⟨rc, hrc⟩
  agrind

@[step]
theorem StandardBuilder.color_specs_spec (self : StandardBuilder) (specs : color.ColorSpecs) :
    StandardBuilder.color_specs self specs
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with colors := specs } out back ⦄ := by
  unfold StandardBuilder.color_specs builderSetterPost
  simp

@[step]
theorem StandardBuilder.hyperlink_spec (self : StandardBuilder) (cfg : hyperlink.HyperlinkConfig) :
    StandardBuilder.hyperlink self cfg
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with hyperlink := cfg } out back ⦄ := by
  unfold StandardBuilder.hyperlink builderSetterPost
  simp

@[step]
theorem StandardBuilder.stats_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.stats self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with stats := yes } out back ⦄ := by
  unfold StandardBuilder.stats builderSetterPost
  simp

@[step]
theorem StandardBuilder.heading_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.heading self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with heading := yes } out back ⦄ := by
  unfold StandardBuilder.heading builderSetterPost
  simp

@[step]
theorem StandardBuilder.path_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.path self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with path := yes } out back ⦄ := by
  unfold StandardBuilder.path builderSetterPost
  simp

@[step]
theorem StandardBuilder.only_matching_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.only_matching self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with only_matching := yes } out back ⦄ := by
  unfold StandardBuilder.only_matching builderSetterPost
  simp

@[step]
theorem StandardBuilder.per_match_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.per_match self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with per_match := yes } out back ⦄ := by
  unfold StandardBuilder.per_match builderSetterPost
  simp

@[step]
theorem StandardBuilder.per_match_one_line_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.per_match_one_line self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config)
          { self.config with per_match_one_line := yes } out back ⦄ := by
  unfold StandardBuilder.per_match_one_line builderSetterPost
  simp

@[step]
theorem StandardBuilder.replacement_spec
    (self : StandardBuilder) (rep : Option (alloc.vec.Vec Std.U8))
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hOptArc : ArcOpsContract optArcVal) :
    StandardBuilder.replacement self rep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.replacement)
          (fun r => { self.config with replacement := r }) optArcVal rep out back ⦄ := by
  unfold StandardBuilder.replacement arcBuilderSetterPost
  step with hOptArc.1 rep
  agrind

@[step]
theorem StandardBuilder.max_columns_spec (self : StandardBuilder) (lim : Option Std.U64) :
    StandardBuilder.max_columns self lim
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with max_columns := lim } out back ⦄ := by
  unfold StandardBuilder.max_columns builderSetterPost
  simp

@[step]
theorem StandardBuilder.max_columns_preview_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.max_columns_preview self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config)
          { self.config with max_columns_preview := yes } out back ⦄ := by
  unfold StandardBuilder.max_columns_preview builderSetterPost
  simp

@[step]
theorem StandardBuilder.column_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.column self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with column := yes } out back ⦄ := by
  unfold StandardBuilder.column builderSetterPost
  simp

@[step]
theorem StandardBuilder.byte_offset_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.byte_offset self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with byte_offset := yes } out back ⦄ := by
  unfold StandardBuilder.byte_offset builderSetterPost
  simp

@[step]
theorem StandardBuilder.trim_ascii_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.trim_ascii self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with trim_ascii := yes } out back ⦄ := by
  unfold StandardBuilder.trim_ascii builderSetterPost
  simp

@[step]
theorem StandardBuilder.separator_search_spec
    (self : StandardBuilder) (sep : Option (alloc.vec.Vec Std.U8))
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hOptArc : ArcOpsContract optArcVal) :
    StandardBuilder.separator_search self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_search)
          (fun ss => { self.config with separator_search := ss }) optArcVal sep out back ⦄ := by
  unfold StandardBuilder.separator_search arcBuilderSetterPost
  step with hOptArc.1 sep
  agrind

@[step]
theorem StandardBuilder.separator_context_spec
    (self : StandardBuilder) (sep : Option (alloc.vec.Vec Std.U8))
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (hOptArc : ArcOpsContract optArcVal) :
    StandardBuilder.separator_context self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_context)
          (fun sc => { self.config with separator_context := sc }) optArcVal sep out back ⦄ := by
  unfold StandardBuilder.separator_context arcBuilderSetterPost
  step with hOptArc.1 sep
  agrind

@[step]
theorem StandardBuilder.separator_field_match_spec
    (self : StandardBuilder) (sep : alloc.vec.Vec Std.U8)
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hVecArc : ArcOpsContract vecArcVal) :
    StandardBuilder.separator_field_match self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_field_match)
          (fun sf => { self.config with separator_field_match := sf })
          vecArcVal sep out back ⦄ := by
  unfold StandardBuilder.separator_field_match arcBuilderSetterPost
  step with hVecArc.1 sep
  agrind

@[step]
theorem StandardBuilder.separator_field_context_spec
    (self : StandardBuilder) (sep : alloc.vec.Vec Std.U8)
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hVecArc : ArcOpsContract vecArcVal) :
    StandardBuilder.separator_field_context self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        arcBuilderSetterPost (·.config) (·.separator_field_context)
          (fun sf => { self.config with separator_field_context := sf })
          vecArcVal sep out back ⦄ := by
  unfold StandardBuilder.separator_field_context arcBuilderSetterPost
  step with hVecArc.1 sep
  agrind

@[step]
theorem StandardBuilder.separator_path_spec (self : StandardBuilder) (sep : Option Std.U8) :
    StandardBuilder.separator_path self sep
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with separator_path := sep } out back ⦄ := by
  unfold StandardBuilder.separator_path builderSetterPost
  simp

@[step]
theorem StandardBuilder.escape_path_spec (self : StandardBuilder) (yes : Bool) :
    StandardBuilder.escape_path self yes
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config) { self.config with escape_path := yes } out back ⦄ := by
  unfold StandardBuilder.escape_path builderSetterPost
  simp

@[step]
theorem StandardBuilder.path_terminator_spec (self : StandardBuilder) (term : Option Std.U8) :
    StandardBuilder.path_terminator self term
      ⦃ ((out, back) : StandardBuilder × (StandardBuilder → StandardBuilder)) =>
        builderSetterPost (·.config)
          { self.config with path_terminator := term } out back ⦄ := by
  unfold StandardBuilder.path_terminator builderSetterPost
  simp

@[step]
theorem standard_new_spec
    {W : Type _} (wInst : PrinterWriteColor W) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    standard.Standard.new wInst wtr ⦃ (s : standard.Standard W) =>
      standardDefaultConfigPost colorView hArcVal optArcVal vecArcVal s.config ∧
      (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  unfold standard.Standard.new
  step with StandardBuilder.new_spec colorView hArcVal optArcVal vecArcVal
    hSpec hHArc hOptArc hVecArc hCore hAlloc as ⟨sb, hsb⟩
  step with StandardBuilder.build_spec wInst sb wtr colorView hArcVal optArcVal vecArcVal rcVal
    hSpec hHArc hOptArc hVecArc hRc hCore as ⟨s, hs⟩
  unfold standardDefaultConfigPost IsDisabledHyperlinkConfig at hsb ⊢
  unfold standardConfigEquiv at hs
  agrind

@[step]
theorem StandardNoColor.new_no_color_spec
    {W : Type _} (wInst : PrinterWrite W) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (vecArcVal : PrinterArc (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (noColInner : PrinterNoColor W → W)
    (rcVal : PrinterRefCell (PrinterCounterWriter (PrinterNoColor W)) →
      PrinterCounterWriter (PrinterNoColor W))
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hVecArc : ArcOpsContract vecArcVal)
    (hNoCol : NoColorModel wInst noColInner)
    (hRc : RefCellOpsContract rcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    StandardNoColor.new_no_color wInst wtr ⦃ (s : standard.Standard (PrinterNoColor W)) =>
      standardDefaultConfigPost colorView hArcVal optArcVal vecArcVal s.config ∧
      noColInner (rcVal s.wtr).wtr = wtr ∧
      (rcVal s.wtr).count = 0#u64 ∧
      (rcVal s.wtr).total_count = 0#u64 ∧
      s.«matches».val = [] ⦄ := by
  unfold StandardNoColor.new_no_color
  step with StandardBuilder.new_spec colorView hArcVal optArcVal vecArcVal
    hSpec hHArc hOptArc hVecArc hCore hAlloc as ⟨sb, hsb⟩
  step with StandardBuilder.build_no_color_spec wInst sb wtr colorView hArcVal optArcVal vecArcVal
    noColInner rcVal hSpec hHArc hOptArc hVecArc hNoCol hRc hCore as ⟨s, hs⟩
  unfold standardDefaultConfigPost IsDisabledHyperlinkConfig at hsb ⊢
  unfold standardConfigEquiv at hs
  agrind

private theorem standard_needs_match_granularity_spec
    {W : Type _} (wInst : PrinterWriteColor W)
    (self : standard.Standard W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (supportsColor : Bool)
    (hSpec : ColorSpecOpsContract colorView)
    (hOptArc : ArcOpsContract optArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hSupp : wInst.supports_color (rcVal self.wtr).wtr ⦃ (b : Bool) => b = supportsColor ⦄) :
    standard.Standard.needs_match_granularity wInst self ⦃ (b : Bool) =>
      b = standardNeedsMatchGranularity colorView optArcVal supportsColor self.config ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold standard.Standard.needs_match_granularity
    counter.CounterWriter.Insts.TermcolorWriteColor.supports_color
    standardNeedsMatchGranularity
  step with hRcM.2.2.1 self.wtr as ⟨r, hr⟩
  step with hRcM.2.2.2.1 r as ⟨cw, hcw⟩
  have hcweq : cw = rcVal self.wtr := by rw [hcw, hr]
  rw [hcweq]
  step with hSupp as ⟨sc, hsc⟩
  subst hsc
  step with Proofs.GrepPrinter.Color.ColorSpecs.matched_spec self.config.colors as ⟨cs, hcs⟩
  subst hcs
  step with hSpec.2.2.2.1 self.config.colors.matched as ⟨isN, hisN⟩
  subst hisN
  cases sc
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
    cases self.config.column
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step with hOptArc.2.2.1 self.config.replacement as ⟨o, ho⟩
      subst ho
      by_cases hrep : (optArcVal self.config.replacement).isSome = true
      · simp [hrep]
      · simp only [hrep, Bool.false_or]
        cases self.config.per_match
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          cases self.config.only_matching
          · simp
          · simp
        · simp
    · simp
  · simp only [↓reduceIte, Bool.true_and]
    cases (colorView self.config.colors.matched).isNone
    · simp
    · simp only [not_true_eq_false, Bool.not_true, ↓reduceIte, Bool.false_or]
      cases self.config.column
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        step with hOptArc.2.2.1 self.config.replacement as ⟨o, ho⟩
        subst ho
        by_cases hrep : (optArcVal self.config.replacement).isSome = true
        · simp [hrep]
        · simp only [hrep, Bool.false_or]
          cases self.config.per_match
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
            cases self.config.only_matching
            · simp
            · simp
          · simp
      · simp

@[step]
theorem standard_sink_spec
    {W M C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (self : standard.Standard W) (matcher : M)
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (supportsColor : Bool)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hSupp : wInst.supports_color (rcVal self.wtr).wtr ⦃ (b : Bool) => b = supportsColor ⦄) :
    standard.Standard.sink wInst mInst self matcher
      ⦃ ((out, back) : StandardSink M W C E × (StandardSink M W C E → standard.Standard W)) =>
        standardSinkInitPost nanos nowVal colorView hArcVal optArcVal bufVal supportsColor
          self matcher (fun o => o = none) out back ⦄ := by
  unfold standard.Standard.sink util.Replacer.new standardSinkInitPost
  step with Proofs.GrepPrinter.Hyperlink.Interpolator.new_spec
    self.config.hyperlink hArcVal bufVal hHArc hBufRc as ⟨interp, hinterp⟩
  have hst : (if self.config.stats = true then do
      let s ← stats.Stats.new
      ok (some s)
    else ok none)
      ⦃ (st : Option PrinterStats) =>
        match st with
        | some s => self.config.stats = true ∧ StatsZeroPost nanos s
        | none => self.config.stats = false ⦄ := by
    cases self.config.stats
    · simp
    · simp only [↓reduceIte]
      step with Proofs.GrepPrinter.Stats.new_spec nanos hDur
      agrind
  apply WP.spec_bind hst
  intro st hst_post
  step with standard_needs_match_granularity_spec wInst self colorView optArcVal rcVal
    supportsColor hSpec hOptArc hRc hSupp as ⟨nmg, hnmg⟩
  step with hNow as ⟨t, ht⟩
  agrind

@[step]
theorem standard_sink_with_path_spec
    {W M P C E : Type _} (wInst : PrinterWriteColor W) (mInst : PrinterMatcher M C E)
    (asRef : PrinterAsRefPath P)
    (self : standard.Standard W) (matcher : M) (path : P) (pathVal : PrinterPathT)
    (nanos : PrinterDuration → Nat) (nowVal : PrinterInstant)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (optArcVal : PrinterArc (Option (alloc.vec.Vec Std.U8)) → Option (alloc.vec.Vec Std.U8))
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (pathBytes : PrinterPathT → List Std.U8)
    (supportsColor : Bool)
    (hAsRef : self.config.path = true → asRef.as_ref path ⦃ (q : PrinterPathT) => q = pathVal ⦄)
    (hDur : DurationOpsContract nanos)
    (hNow : Instant.now ⦃ (t : PrinterInstant) => t = nowVal ⦄)
    (hSpec : ColorSpecOpsContract colorView)
    (hHArc : ArcOpsContract hArcVal)
    (hOptArc : ArcOpsContract optArcVal)
    (hRc : RefCellOpsContract rcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hPath : PathBytesModel pathBytes)
    (hSupp : wInst.supports_color (rcVal self.wtr).wtr ⦃ (b : Bool) => b = supportsColor ⦄)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStd : GrepPrinterStdContract)
    (hBstr : GrepPrinterBstrContract)
    (hCap :
      self.config.path = true →
      (printerPathDisplayBytes self.config.separator_path self.config.escape_path
        (pathBytes pathVal)).length ≤ Isize.max.toNat) :
    standard.Standard.sink_with_path wInst mInst asRef self matcher path
      ⦃ ((out, back) : StandardSink M W C E × (StandardSink M W C E → standard.Standard W)) =>
        standardSinkInitPost nanos nowVal colorView hArcVal optArcVal bufVal supportsColor
          self matcher
          (fun o =>
            match o with
            | some pp =>
              self.config.path = true ∧
              PrinterPathInitPost self.config.separator_path self.config.escape_path
                (pathBytes pathVal) pp
            | none => self.config.path = false)
          out back ⦄ := by
  sorry

/-- Bounded conditional specification for `Standard::has_written`: borrows the inner
`CounterWriter` via `RefCell` and tests `total_count + count > 0` under `CounterTotalFits`. -/
@[step]
theorem standard_has_written_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hNoOv : CounterTotalFits (rcVal self.wtr)) :
    standard.Standard.has_written self ⦃ (b : Bool) =>
      b = CounterHasWrittenBool (rcVal self.wtr) ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold standard.Standard.has_written CounterHasWrittenBool
  step with hRcM.2.2.1 self.wtr as ⟨r, hr⟩
  step with hRcM.2.2.2.1 r as ⟨cw, hcw⟩
  have hcweq : cw = rcVal self.wtr := by rw [hcw, hr]
  rw [hcweq]
  step with Proofs.GrepPrinter.Util.CounterWriter.total_count_spec (rcVal self.wtr) hNoOv as ⟨i, hi⟩
  agrind

/-- Checked-arithmetic overflow equation for `Standard::has_written`. -/
theorem standard_has_written_overflow
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal)
    (hOv : U64.max < (rcVal self.wtr).total_count.val + (rcVal self.wtr).count.val) :
    standard.Standard.has_written self = fail .integerOverflow := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold standard.Standard.has_written
  rcases exists_ok_of_spec (hRcM.2.2.1 self.wtr) with ⟨r, hr_eq, hr⟩
  rcases exists_ok_of_spec (hRcM.2.2.2.1 r) with ⟨cw, hcw_eq, hcw⟩
  have hcweq : cw = rcVal self.wtr := by rw [hcw, hr]
  rw [hr_eq, bind_ok, hcw_eq, bind_ok, hcweq,
    Proofs.GrepPrinter.Util.CounterWriter.total_count_overflow (rcVal self.wtr) hOv, bind_fail]

/-- Conditional specification for `Standard::get_mut`: borrows `wtr` and writes back only the
inner writer, preserving `config`, `matches`, `count`, and `total_count`. -/
@[step]
theorem standard_get_mut_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    standard.Standard.get_mut self ⦃ ((w, back) : W × (W → standard.Standard W)) =>
      w = (rcVal self.wtr).wtr ∧
      ∀ (w' : W),
        let s' := back w'
        s'.config = self.config ∧
        s'.«matches» = self.«matches» ∧
        rcVal s'.wtr = { rcVal self.wtr with wtr := w' } ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold standard.Standard.get_mut
  step with hRcM.2.2.2.2.1 self.wtr as ⟨cw, back1, h1⟩
  rcases h1 with ⟨hcw, hback1⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.get_mut_spec cw as ⟨t, back2, h2⟩
  rcases h2 with ⟨ht, hback2⟩
  agrind

/-- `opaque-passthrough` (conditional): `Standard::into_inner` unwraps `self.wtr` via opaque
`RefCell::into_inner` under `RefCellOpsContract rcVal`, then projects `.wtr`. -/
@[step]
theorem standard_into_inner_spec
    {W : Type _} (self : standard.Standard W)
    (rcVal : PrinterRefCell (PrinterCounterWriter W) → PrinterCounterWriter W)
    (hRc : RefCellOpsContract rcVal) :
    standard.Standard.into_inner self ⦃ (w : W) => w = (rcVal self.wtr).wtr ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold standard.Standard.into_inner
  step with hRcM.2.1 self.wtr as ⟨cw, hcw⟩
  step with Proofs.GrepPrinter.Util.CounterWriter.into_inner_spec cw
  agrind

@[step]
theorem StandardSink.has_match_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.has_match mInst wInst self ⦃ (b : Bool) =>
      b = decide (self.match_count > 0#u64) ⦄ := by
  unfold StandardSink.has_match
  simp

@[step]
theorem StandardSink.match_count_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.impl.match_count mInst wInst self ⦃ (n : Std.U64) => n = self.match_count ⦄ := by
  unfold StandardSink.impl.match_count
  simp

@[step]
theorem StandardSink.binary_byte_offset_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E) :
    StandardSink.impl.binary_byte_offset mInst wInst self ⦃ (o : Option Std.U64) =>
      match o, self.binary_byte_offset with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄ := by
  unfold StandardSink.impl.binary_byte_offset
  cases self.binary_byte_offset
  · simp
  · simp

/-- `opaque-passthrough` (conditional): `StandardSink::stats` delegates directly to opaque
`Option::as_ref` under `GrepPrinterCoreContract` with no additional translated logic. -/
@[step]
theorem StandardSink.stats_spec
    {M W C E : Type _} (mInst : PrinterMatcher M C E) (wInst : PrinterWriteColor W)
    (self : StandardSink M W C E)
    (hCore : GrepPrinterCoreContract) :
    StandardSink.impl.stats mInst wInst self ⦃ (st : Option PrinterStats) =>
      match st, self.stats with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄ := by
  unfold StandardSink.impl.stats
  step with hCore.2.1 self.stats as ⟨st, hst⟩
  subst hst
  cases self.stats
  · trivial
  · rfl

end Proofs.GrepPrinter.Standard
