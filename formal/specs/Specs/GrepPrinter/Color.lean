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

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'Proofs.GrepPrinter.Color.UserColorSpec.from_str_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ParseColorError,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ParseColorError.invalid,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreCmpPartialEqStr.eq,
 Str.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreOpsIndexIndex.index,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 alloc.string.ToString.Blanket.to_string,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.Color.Insts.CoreStrTraitsFromStrParseColorError.from_str,
 termcolor.ParseColorError.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut]
-/
#guard_msgs in
#print axioms UserColorSpec.from_str_spec

/--
info: 'Proofs.GrepPrinter.Color.default_color_specs_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ParseColorError,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ParseColorError.invalid,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreCmpPartialEqStr.eq,
 Str.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreOpsIndexIndex.index,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.fmt.Formatter.debug_tuple_field2_finish,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 alloc.string.ToString.Blanket.to_string,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.Color.Insts.CoreStrTraitsFromStrParseColorError.from_str,
 termcolor.ParseColorError.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut]
-/
#guard_msgs in
#print axioms default_color_specs_spec

/--
info: 'Proofs.GrepPrinter.Color.UserColorSpec.to_color_spec_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms UserColorSpec.to_color_spec_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms ColorSpecs.default_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms ColorSpecs.new_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.default_with_color_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 termcolor.ParseColorError,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 termcolor.ParseColorError.invalid,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreCmpPartialEqStr.eq,
 Str.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreOpsIndexIndex.index,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 core.cell.once.OnceCell,
 core.fmt.Formatter.debug_tuple_field2_finish,
 core.option.Option.as_ref,
 core.slice.Slice.first,
 core.slice.Slice.last_mut,
 core.slice.Slice.starts_with,
 core.str.Str.as_bytes,
 core.str.Str.parse,
 alloc.string.ToString.Blanket.to_string,
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
 termcolor.Color.Insts.CoreStrTraitsFromStrParseColorError.from_str,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default,
 termcolor.ParseColorError.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.option.Option.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreDefaultDefault.default,
 core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign,
 core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add,
 core.cell.once.OnceCell.Insts.CoreCloneClone.clone,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut]
-/
#guard_msgs in
#print axioms ColorSpecs.default_with_color_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec,
 termcolor.ColorSpec.bg,
 termcolor.ColorSpec.clear,
 termcolor.ColorSpec.is_none,
 termcolor.ColorSpec.set_bg,
 termcolor.ColorSpec.set_bold,
 termcolor.ColorSpec.set_fg,
 termcolor.ColorSpec.set_intense,
 termcolor.ColorSpec.set_italic,
 termcolor.ColorSpec.set_underline,
 termcolor.ColorSpec.Insts.CoreCloneClone.clone,
 termcolor.ColorSpec.Insts.CoreCmpPartialEqColorSpec.eq,
 termcolor.ColorSpec.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms ColorSpecs.clone_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorError.fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms ColorError.fmt_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec]
-/
#guard_msgs in
#print axioms ColorSpecs.path_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.line_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec]
-/
#guard_msgs in
#print axioms ColorSpecs.line_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.column_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec]
-/
#guard_msgs in
#print axioms ColorSpecs.column_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.matched_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec]
-/
#guard_msgs in
#print axioms ColorSpecs.matched_spec

/--
info: 'Proofs.GrepPrinter.Color.ColorSpecs.highlight_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 termcolor.ColorSpec]
-/
#guard_msgs in
#print axioms ColorSpecs.highlight_spec

-- === End axiom guards ===

end Specs.GrepPrinter.Color
