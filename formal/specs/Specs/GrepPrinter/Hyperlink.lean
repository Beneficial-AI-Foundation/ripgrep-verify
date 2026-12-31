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

end Specs.GrepPrinter.Hyperlink
