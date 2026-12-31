import Aeneas
import Proofs.GrepPrinter.Hyperlink

/-!
# Public API Specifications for `grep_printer::hyperlink`

Recalled specification statements for `crates/printer/src/hyperlink/mod.rs`.
-/

namespace Specs.GrepPrinter.Hyperlink

open Aeneas Aeneas.Std Result alloc.vec
open Specs.Utf8
open grep_printer grep_printer.hyperlink
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Hyperlink

recall HyperlinkEnvironment.default_spec (hCore : GrepPrinterCoreContract) :
    hEnvDefault ⦃ (e : HyperlinkEnvironment) =>
      e.host = none ∧ e.wsl_prefix = none ⦄

recall HyperlinkEnvironment.new_spec (hCore : GrepPrinterCoreContract) :
    hyperlink.HyperlinkEnvironment.new ⦃ (e : HyperlinkEnvironment) =>
      e.host = none ∧ e.wsl_prefix = none ⦄

recall HyperlinkEnvironment.host_spec
    (self : HyperlinkEnvironment) (host : Option String) :
    HyperlinkEnvironment.impl.host self host
      ⦃ ((out, back) : HyperlinkEnvironment × (HyperlinkEnvironment → HyperlinkEnvironment)) =>
        out = { self with host := host } ∧ ∀ (e' : HyperlinkEnvironment), back e' = e' ⦄

recall HyperlinkEnvironment.wsl_prefix_spec
    (self : HyperlinkEnvironment) (prefix_ : Option String) :
    HyperlinkEnvironment.impl.wsl_prefix self prefix_
      ⦃ ((out, back) : HyperlinkEnvironment × (HyperlinkEnvironment → HyperlinkEnvironment)) =>
        out = { self with wsl_prefix := prefix_ } ∧
        ∀ (e' : HyperlinkEnvironment), back e' = e' ⦄

recall HyperlinkFormat.default_spec (hAlloc : GrepPrinterAllocContract) :
    hFormatDefault ⦃ (f : HyperlinkFormat) =>
      f.parts.val = [] ∧ f.is_line_dependent = false ⦄

recall HyperlinkFormat.empty_spec (hAlloc : GrepPrinterAllocContract) :
    hyperlink.HyperlinkFormat.empty ⦃ (f : HyperlinkFormat) =>
      f.parts.val = [] ∧ f.is_line_dependent = false ⦄

recall HyperlinkFormat.is_empty_spec (self : HyperlinkFormat) :
    HyperlinkFormat.is_empty self ⦃ (b : Bool) => b = List.isEmpty self.parts.val ⦄

recall HyperlinkConfig.new_spec
    (env : HyperlinkEnvironment) (fmt : HyperlinkFormat)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal) :
    hyperlink.HyperlinkConfig.new env fmt ⦃ (cfg : HyperlinkConfig) =>
      arcVal cfg = { env := env, format := fmt } ⦄

recall HyperlinkConfig.default_spec
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    hConfigDefault ⦃ (cfg : HyperlinkConfig) =>
      IsDisabledHyperlinkConfig arcVal cfg ⦄

recall HyperlinkConfig.clone_spec
    (self : HyperlinkConfig)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal) :
    hConfigClone self ⦃ (cfg : HyperlinkConfig) =>
      arcVal cfg = arcVal self ⦄

recall HyperlinkFormat.into_config_spec
    (self : HyperlinkFormat) (env : HyperlinkEnvironment)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal) :
    hyperlink.HyperlinkFormat.into_config self env ⦃ (cfg : HyperlinkConfig) =>
      arcVal cfg = { env := env, format := self } ⦄

recall Interpolator.new_spec
    (config : HyperlinkConfig)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcOpsContract arcVal)
    (hRc : RefCellOpsContract bufVal) :
    hyperlink.Interpolator.new config ⦃ (it : hyperlink.Interpolator) =>
      arcVal it.config = arcVal config ∧ (bufVal it.buf).val = [] ⦄

recall parse_hyperlink_format_spec
    (input : Str) (cs : List Char)
    (hUtf8 : decodeUtf8Chars input.val = some cs)
    (hCap : input.val.length ≤ Isize.max.toNat)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStr : GrepPrinterStrContract) :
    hyperlink.parse_hyperlink_format input
      ⦃ (res : PrinterRes HyperlinkFormat HyperlinkFormatError) =>
        HyperlinkParsePost cs res ⦄

recall HyperlinkFormat.from_str_spec
    (s : Str) (cs : List Char)
    (hUtf8 : decodeUtf8Chars s.val = some cs)
    (hCap : s.val.length ≤ Isize.max.toNat)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStr : GrepPrinterStrContract)
    (hAlias : GrepPrinterFindAliasContract) :
    hFormatFromStr s ⦃ (res : PrinterRes HyperlinkFormat HyperlinkFormatError) =>
      let effectiveChars :=
        match lookupHyperlinkAlias (String.ofList cs) with
        | some fmt => fmt.toList
        | none => cs
      HyperlinkParsePost effectiveChars res ⦄

recall HyperlinkFormat.fmt_spec
    (self : HyperlinkFormat) (f : core.fmt.Formatter)
    (hAlloc : GrepPrinterAllocContract)
    (hTextCap : ∀ (v : alloc.vec.Vec Std.U8),
      hyperlink.Part.Text v ∈ self.parts.val →
      (lossyUtf8Bytes v.val).length ≤ Isize.max.toNat) :
    hFormatFmt self f
      ⦃ (res : PrinterRes Unit core.fmt.Error × core.fmt.Formatter) =>
        printerAeneasFmtStubPost f res ⦄

recall HyperlinkFormatError.fmt_spec
    (self : HyperlinkFormatError) (f : core.fmt.Formatter)
    (hAliasNames : GrepPrinterFormatAliasNamesContract) :
    hFormatErrorFmt self f
      ⦃ (res : PrinterRes Unit core.fmt.Error × core.fmt.Formatter) =>
        printerAeneasFmtStubPost f res ⦄

recall HyperlinkAlias.name_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.name self ⦃ (n : Str) => n = self.«name» ⦄

recall HyperlinkAlias.description_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.description self ⦃ (d : Str) => d = self.description ⦄

recall HyperlinkAlias.display_priority_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.display_priority self ⦃ (p : Option Std.I16) =>
      match p, self.display_priority with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄

recall hyperlink_aliases_spec (hAliases : GrepPrinterHyperlinkAliasesContract) :
    hyperlink.hyperlink_aliases ⦃ (v : alloc.vec.Vec HyperlinkAlias) =>
      ∃ (sl : Slice HyperlinkAlias),
        hyperlink.aliases.HYPERLINK_PATTERN_ALIASES = ok sl ∧
        v.val = sl.val ∧
        v.val.map extractedAliasToTuple =
          unixHyperlinkAliases.map HyperlinkAliasEntry.toTuple ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkEnvironment.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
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
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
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
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms HyperlinkEnvironment.default_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkEnvironment.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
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
 core.cell.once.OnceCell.get_or_init,
 core.cell.once.OnceCell.new,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_control,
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
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms HyperlinkEnvironment.new_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkEnvironment.host_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HyperlinkEnvironment.host_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkEnvironment.wsl_prefix_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HyperlinkEnvironment.wsl_prefix_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkFormat.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms HyperlinkFormat.default_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkFormat.empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms HyperlinkFormat.empty_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkFormat.is_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HyperlinkFormat.is_empty_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms HyperlinkConfig.new_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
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
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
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
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index]
-/
#guard_msgs in
#print axioms HyperlinkConfig.default_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms HyperlinkConfig.clone_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkFormat.into_config_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 alloc.sync.Arc.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
-/
#guard_msgs in
#print axioms HyperlinkFormat.into_config_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.Interpolator.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 alloc.sync.Arc.new,
 core.cell.RefCell.borrow,
 core.cell.RefCell.get_mut,
 core.cell.RefCell.into_inner,
 core.cell.RefCell.new,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefCell.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms Interpolator.new_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.parse_hyperlink_format_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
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
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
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
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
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
#print axioms parse_hyperlink_format_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkFormat.from_str_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 find_alias_format,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.time.Duration,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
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
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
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
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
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
#print axioms HyperlinkFormat.from_str_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkFormat.fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.sync.Arc,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.str.Str.to_lowercase,
 alloc.string.String.as_bytes,
 alloc.string.String.clear,
 alloc.string.String.from_utf8_lossy,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.sync.Arc.new,
 alloc.vec.Vec.as_slice,
 alloc.vec.Vec.clear,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreCloneClone.clone,
 alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms HyperlinkFormat.fmt_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkFormatError.fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 format_alias_names,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms HyperlinkFormatError.fmt_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkAlias.name_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HyperlinkAlias.name_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkAlias.description_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HyperlinkAlias.description_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.HyperlinkAlias.display_priority_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HyperlinkAlias.display_priority_spec

/--
info: 'Proofs.GrepPrinter.Hyperlink.hyperlink_aliases_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 hyperlink_aliases]
-/
#guard_msgs in
#print axioms hyperlink_aliases_spec

-- === End axiom guards ===

end Specs.GrepPrinter.Hyperlink
