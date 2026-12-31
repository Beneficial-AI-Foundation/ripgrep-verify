import Aeneas
import Proofs.GrepPrinter.Color

/-!
# Public API Specifications for `grep_printer::color`

Recalled specification statements for `crates/printer/src/color.rs`.
-/

namespace Specs.GrepPrinter.Color

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.color
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Color

recall UserColorSpec.from_str_spec
    (s : Str)
    (toLower : List Std.U8 → List Std.U8)
    (toStrFn : List Std.U8 → String)
    (parseErrMsg : List Std.U8 → String)
    (hUtf8 : IsValidUtf8 s.val)
    (hSpanCap : s.val.length + 1 ≤ Usize.max)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsModel toLower toStrFn)
    (hParseCol : TermcolorParseColorModel parseErrMsg) :
    userColorFromStr s ⦃ (res : PrinterRes color.UserColorSpec color.ColorError) =>
      let parseCol : List Std.U8 → Except (String × String) PrinterColor := fun bs =>
        match parseTermcolorColorVal bs with
        | some c => .ok c
        | none => .error (toStrFn bs, parseErrMsg bs)
      match res, parseUserColorSpecPure toLower toStrFn parseCol s.val with
      | .Ok spec, .ok expected => spec = expected
      | .Err err, .error expected => err = expected
      | _, _ => False ⦄

recall default_color_specs_spec
    (toLower : List Std.U8 → List Std.U8)
    (toStrFn : List Std.U8 → String)
    (parseErrMsg : List Std.U8 → String)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsModel toLower toStrFn)
    (hParseCol : TermcolorParseColorModel parseErrMsg) :
    color.default_color_specs ⦃ (specs : alloc.vec.Vec color.UserColorSpec) =>
      specs.val = defaultColorSpecsModel ⦄

recall UserColorSpec.to_color_spec_spec
    (self : color.UserColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.UserColorSpec.to_color_spec self ⦃ (cs : PrinterColorSpec) =>
      view cs = applySpecValue self.value ColorSpecView.empty ⦄

recall ColorSpecs.default_spec
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    colorSpecsDefault ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = {} ⦄

recall ColorSpecs.new_spec
    (specs : Slice color.UserColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.ColorSpecs.new specs ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = mergeColorSpecs specs.val ⦄

recall ColorSpecs.default_with_color_spec
    (view : PrinterColorSpec → ColorSpecView)
    (toLower : List Std.U8 → List Std.U8)
    (toStrFn : List Std.U8 → String)
    (parseErrMsg : List Std.U8 → String)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsModel toLower toStrFn)
    (hParseCol : TermcolorParseColorModel parseErrMsg)
    (hSpec : ColorSpecOpsContract view) :
    color.ColorSpecs.default_with_color ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = mergeColorSpecs defaultColorSpecsModel ⦄

recall ColorSpecs.clone_spec
    (self : color.ColorSpecs)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    colorSpecsClone self ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = colorSpecsViewOf view self ⦄

recall ColorSpecs.path_spec (self : ColorSpecs) :
    ColorSpecs.impl.path self ⦃ (c : PrinterColorSpec) => c = self.path ⦄

recall ColorSpecs.line_spec (self : ColorSpecs) :
    ColorSpecs.impl.line self ⦃ (c : PrinterColorSpec) => c = self.line ⦄

recall ColorSpecs.column_spec (self : ColorSpecs) :
    ColorSpecs.impl.column self ⦃ (c : PrinterColorSpec) => c = self.column ⦄

recall ColorSpecs.matched_spec (self : ColorSpecs) :
    ColorSpecs.impl.matched self ⦃ (c : PrinterColorSpec) => c = self.matched ⦄

recall ColorSpecs.highlight_spec (self : ColorSpecs) :
    ColorSpecs.impl.highlight self ⦃ (c : PrinterColorSpec) => c = self.highlight ⦄

end Specs.GrepPrinter.Color
