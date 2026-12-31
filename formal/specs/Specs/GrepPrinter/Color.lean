import Aeneas
import Proofs.GrepPrinter.Color

/-!
# Public API Specifications for `grep_printer::color`

Recalled specification statements for `crates/printer/src/color.rs`.
-/

namespace Specs.GrepPrinter.Color

open Aeneas Aeneas.Std Result
open Specs.Utf8
open grep_printer grep_printer.color
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Color

recall UserColorSpec.from_str_spec
    (s : Str) (orig : String)
    (lowerFn : String → String)
    (errGiven : PrinterParseColorErr → String)
    (hUtf8 : s.val = stringUtf8Bytes orig)
    (hLowerCap : 2 * s.val.length ≤ Isize.max.toNat)
    (hSpanCap : (splitByteOn 58#u8 s.val).length ≤ usizePairVecCap)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven) :
    userColorFromStr s ⦃ (res : PrinterRes color.UserColorSpec color.ColorError) =>
      match res, parseUserColorSpecStr orig with
      | .Ok spec, .Ok expected => spec = expected
      | .Err err, .Err expected => err = expected
      | _, _ => False ⦄

recall default_color_specs_spec
    (lowerFn : String → String)
    (errGiven : PrinterParseColorErr → String)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven) :
    color.default_color_specs ⦃ (specs : alloc.vec.Vec color.UserColorSpec) =>
      specs.val = unixDefaultColorSpecs ⦄

recall UserColorSpec.to_color_spec_spec
    (self : color.UserColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.UserColorSpec.to_color_spec self ⦃ (cs : PrinterColorSpec) =>
      view cs = applySpecValue self.value {} ⦄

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
      colorSpecsViewOf view cs = applyUserColorSpecs specs.val ⦄

recall ColorSpecs.default_with_color_spec
    (view : PrinterColorSpec → ColorSpecView)
    (lowerFn : String → String)
    (errGiven : PrinterParseColorErr → String)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven)
    (hSpec : ColorSpecOpsContract view) :
    color.ColorSpecs.default_with_color ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = unixDefaultColorSpecsView ⦄

recall ColorSpecs.clone_spec
    (self : color.ColorSpecs)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    colorSpecsClone self ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = colorSpecsViewOf view self ⦄

recall ColorError.fmt_spec (self : color.ColorError) (f : core.fmt.Formatter) :
    colorErrorFmt self f
      ⦃ (res : PrinterRes Unit core.fmt.Error × core.fmt.Formatter) =>
        printerAeneasFmtStubPost f res ⦄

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
