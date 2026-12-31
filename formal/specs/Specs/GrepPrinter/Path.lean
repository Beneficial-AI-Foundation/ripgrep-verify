import Aeneas
import Proofs.GrepPrinter.Path

/-!
# Public API Specifications for `grep_printer::path`

Recalled specification statements for `crates/printer/src/path.rs`.
-/

namespace Specs.GrepPrinter.Path

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.path
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Path

recall PathPrinterBuilder.new_spec
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (hSpec : ColorSpecOpsContract colorView)
    (hArc : ArcOpsContract hArcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    PathPrinterBuilder.new ⦃ (b : PathPrinterBuilder) =>
      colorSpecsViewOf colorView b.config.colors = {} ∧
      IsDisabledHyperlinkConfig hArcVal b.config.hyperlink ∧
      b.config.separator = none ∧
      b.config.escape = false ∧
      b.config.terminator = 10#u8 ⦄

recall PathPrinterBuilder.build_spec
    {W : Type _} (wInst : PrinterWriteColor W)
    (self : PathPrinterBuilder) (wtr : W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hSpec : ColorSpecOpsContract colorView)
    (hArc : ArcOpsContract hArcVal)
    (hRc : RefCellOpsContract bufVal)
    (hCore : GrepPrinterCoreContract) :
    PathPrinterBuilder.build wInst self wtr ⦃ (p : PathPrinter W) =>
      colorSpecsViewOf colorView p.config.colors = colorSpecsViewOf colorView self.config.colors ∧
      hArcVal p.config.hyperlink = hArcVal self.config.hyperlink ∧
      p.config.separator = self.config.separator ∧
      p.config.escape = self.config.escape ∧
      p.config.terminator = self.config.terminator ∧
      hArcVal p.interpolator.config = hArcVal self.config.hyperlink ∧
      (bufVal p.interpolator.buf).val = [] ∧
      p.wtr = wtr ⦄

recall PathPrinterBuilder.color_specs_spec
    (self : PathPrinterBuilder) (specs : color.ColorSpecs) :
    PathPrinterBuilder.color_specs self specs
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with colors := specs } out back ⦄

recall PathPrinterBuilder.hyperlink_spec
    (self : PathPrinterBuilder) (cfg : hyperlink.HyperlinkConfig) :
    PathPrinterBuilder.hyperlink self cfg
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with hyperlink := cfg } out back ⦄

recall PathPrinterBuilder.separator_spec
    (self : PathPrinterBuilder) (sep : Option Std.U8) :
    PathPrinterBuilder.separator self sep
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with separator := sep } out back ⦄

recall PathPrinterBuilder.escape_spec
    (self : PathPrinterBuilder) (yes : Bool) :
    PathPrinterBuilder.escape self yes
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with escape := yes } out back ⦄

recall PathPrinterBuilder.terminator_spec
    (self : PathPrinterBuilder) (term : Std.U8) :
    PathPrinterBuilder.terminator self term
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with terminator := term } out back ⦄

recall PathPrinter.write_spec
    {W : Type _} (wInst : PrinterWriteColor W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hspecView : PrinterHyperlinkSpec → Option (List Std.U8))
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (pathBytes : PrinterPathT → List Std.U8)
    (pathBufBytes : PrinterPathBuf → List Std.U8)
    (osStrBytes : PrinterOsStr → List Std.U8)
    (canonFn : List Std.U8 → PrinterRes (List Std.U8) PrinterIoErr)
    (wm : WriteColorModel W wInst colorView hspecView)
    (self : PathPrinter W) (p : PrinterPathT)
    (hInterpSync : hArcVal self.interpolator.config = hArcVal self.config.hyperlink)
    (hSpec : ColorSpecOpsContract colorView)
    (hHspec : HyperlinkSpecContract hspecView)
    (hArc : ArcOpsContract hArcVal)
    (hBufRc : RefCellOpsContract bufVal)
    (hPathStd : PathStdOpsContract pathBytes pathBufBytes osStrBytes canonFn)
    (hPath : PathBytesModel pathBytes)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hBstr : GrepPrinterBstrContract)
    (hU32 : GrepPrinterU32Contract)
    (hMut : GrepPrinterMutATContract)
    (hLogCanon : GrepPrinterLogCanonErrContract)
    (hLogSlash : GrepPrinterLogNoLeadingSlashContract)
    (hDispCap :
      (printerPathDisplayBytes self.config.separator self.config.escape (pathBytes p)).length ≤
        Isize.max.toNat)
    (hHyperCap :
      wm.supportsColor self.wtr = true →
      ∀ (canonBytes : List Std.U8),
        canonFn (replaceSeparatorBytes self.config.separator (pathBytes p)) = .Ok canonBytes →
        canonBytes.head? = some 47#u8 →
        let encoded := percentEncodePathBytes canonBytes
        let inner := hArcVal self.config.hyperlink
        let parts := inner.format.parts
        encoded.length ≤ Isize.max.toNat ∧
        (wm.supportsHyperlinks self.wtr = true →
         parts.val.isEmpty = false →
         (∀ (s : String), inner.env.host = some s → StringRepresentable s) ∧
         (∀ (s : String), inner.env.wsl_prefix = some s → StringRepresentable s) ∧
         (interpolatePartsBytes parts.val inner.env encoded none none).length ≤
           Isize.max.toNat)) :
    PathPrinter.write wInst self p
      ⦃ ((res, out) : PrinterRes Unit PrinterIoErr × PathPrinter W) =>
        let disp := printerPathDisplayBytes self.config.separator self.config.escape (pathBytes p)
        PathWriteExecution wm hArcVal bufVal canonFn self out (pathBytes p) res ∧
        match res with
        | .Ok () =>
          wm.writtenBytes out.wtr = wm.writtenBytes self.wtr ++ disp ++ [self.config.terminator]
        | .Err _ =>
          ∃ pre suf : List Std.U8,
            pre ++ suf = disp ++ [self.config.terminator] ∧
            wm.writtenBytes out.wtr = wm.writtenBytes self.wtr ++ pre ⦄

end Specs.GrepPrinter.Path
