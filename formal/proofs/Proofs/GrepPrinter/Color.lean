import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::color`

Stage 2 specification statements for `default_color_specs`, `UserColorSpec`, and `ColorSpecs`.
-/

namespace Proofs.GrepPrinter.Color

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.color
open Specs.Defs.GrepPrinter

@[step]
theorem default_color_specs_spec
    (hCore : GrepPrinterCoreStdAllocContract)
    (hTerm : GrepPrinterTermcolorContract) :
    color.default_color_specs ⦃ specs =>
      specs.val = defaultColorSpecsModel ⦄ := by
  sorry

@[step]
theorem UserColorSpec.from_str_spec
    (s : Str)
    (hCore : GrepPrinterCoreStdAllocContract)
    (hTerm : GrepPrinterTermcolorContract) :
    userColorFromStr s ⦃ res =>
      let colons := (s.val.filter (· == 58#u8)).length
      match res with
      | .Ok spec =>
        (colons = 1 → spec.value = .None) ∧
        (colons = 1 ∨ colons = 2)
      | .Err err =>
        (colons = 0 ∨ colons ≥ 3 → ∃ m, err = .InvalidFormat m) ∧
        ((∃ m, err = .InvalidFormat m) ∨
         (∃ m, err = .UnrecognizedOutType m) ∨
         (∃ m, err = .UnrecognizedSpecType m) ∨
         (∃ m, err = .UnrecognizedStyle m) ∨
         (∃ inv msg, err = .UnrecognizedColor inv msg)) ⦄ := by
  sorry

@[step]
theorem UserColorSpec.to_color_spec_spec
    (self : color.UserColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.UserColorSpec.to_color_spec self ⦃ cs =>
      view cs = applySpecValue self.value ColorSpecView.empty ⦄ := by
  sorry

@[step]
theorem ColorSpecs.default_spec
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    colorSpecsDefault ⦃ cs =>
      colorSpecsViewOf view cs = {} ⦄ := by
  sorry

@[step]
theorem ColorSpecs.new_spec
    (specs : Slice color.UserColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.ColorSpecs.new specs ⦃ cs =>
      colorSpecsViewOf view cs = mergeColorSpecs specs.val ⦄ := by
  sorry

@[step]
theorem ColorSpecs.default_with_color_spec
    (view : PrinterColorSpec → ColorSpecView)
    (hCore : GrepPrinterCoreStdAllocContract)
    (hTerm : GrepPrinterTermcolorContract)
    (hSpec : ColorSpecOpsContract view) :
    color.ColorSpecs.default_with_color ⦃ cs =>
      colorSpecsViewOf view cs = mergeColorSpecs defaultColorSpecsModel ⦄ := by
  sorry

@[step]
theorem ColorSpecs.path_spec (self : ColorSpecs) :
    ColorSpecs.impl.path self ⦃ c => c = self.path ⦄ := by
  sorry

@[step]
theorem ColorSpecs.line_spec (self : ColorSpecs) :
    ColorSpecs.impl.line self ⦃ c => c = self.line ⦄ := by
  sorry

@[step]
theorem ColorSpecs.column_spec (self : ColorSpecs) :
    ColorSpecs.impl.column self ⦃ c => c = self.column ⦄ := by
  sorry

@[step]
theorem ColorSpecs.matched_spec (self : ColorSpecs) :
    ColorSpecs.impl.matched self ⦃ c => c = self.matched ⦄ := by
  sorry

@[step]
theorem ColorSpecs.highlight_spec (self : ColorSpecs) :
    ColorSpecs.impl.highlight self ⦃ c => c = self.highlight ⦄ := by
  sorry

end Proofs.GrepPrinter.Color
