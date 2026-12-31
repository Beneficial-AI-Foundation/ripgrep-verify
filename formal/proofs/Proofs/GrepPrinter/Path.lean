import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter
import Proofs.GrepPrinter.Color
import Proofs.GrepPrinter.Hyperlink
import Proofs.GrepPrinter.Util

/-!
# Proof Stubs for `grep_printer::path`

Stage 2 specification statements for `PathPrinterBuilder` and `PathPrinter`, importing sibling
specifications from `Color`, `Hyperlink`, and `Util`. `PathPrinter<W>` holds `wtr : W` directly
without `RefCell`, so `PathPrinter::write` receives a full byte- and event-trace specification
over `WriteColorTraceModel`.
-/

namespace Proofs.GrepPrinter.Path

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.path
open Specs.Defs.GrepPrinter

/-- Conditional specification for `PathPrinterBuilder::new`: initializes empty colors, disabled
default hyperlink configuration, `separator = none`, `escape = false`, and `terminator = '\n'`. -/
@[step]
theorem PathPrinterBuilder.new_spec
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
      b.config.terminator = 10#u8 ⦄ := by
  sorry

/-- Conditional specification for `PathPrinterBuilder::build`: clones the builder configuration,
initializes the hyperlink `Interpolator` from `self.config.hyperlink`, and wraps `wtr` verbatim. -/
@[step]
theorem PathPrinterBuilder.build_spec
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
      p.wtr = wtr ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.color_specs_spec
    (self : PathPrinterBuilder) (specs : color.ColorSpecs) :
    PathPrinterBuilder.color_specs self specs
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with colors := specs } out back ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.hyperlink_spec
    (self : PathPrinterBuilder) (cfg : hyperlink.HyperlinkConfig) :
    PathPrinterBuilder.hyperlink self cfg
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with hyperlink := cfg } out back ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.separator_spec
    (self : PathPrinterBuilder) (sep : Option Std.U8) :
    PathPrinterBuilder.separator self sep
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with separator := sep } out back ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.escape_spec
    (self : PathPrinterBuilder) (yes : Bool) :
    PathPrinterBuilder.escape self yes
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with escape := yes } out back ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.terminator_spec
    (self : PathPrinterBuilder) (term : Std.U8) :
    PathPrinterBuilder.terminator self term
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with terminator := term } out back ⦄ := by
  sorry

/-- Conditional specification for `PathPrinter::write` over `WriteColorTraceModel W wInst`:
computes `displayBytes = printerPathDisplayBytes self.config.separator self.config.escape
(pathBytes p)`.
- When `supportsColor self.wtr = false`, emits `displayBytes` followed by `[terminator]` with no
  color or hyperlink calls; on `Ok ()` the writer trace appends `[.write displayBytes,
  .write [terminator]]` verbatim.
- When `supportsColor self.wtr = true`, emits optional hyperlink open, `setColor` on the path
  color spec, `write displayBytes`, `reset`, optional hyperlink close, and `write [terminator]`;
  on `Ok ()`, the net payload bytes equal
  `traceBytes (wm.trace self.wtr) ++ displayBytes ++ [terminator]`.
- On `Err _`, a writer step failed and the emitted payload bytes remain a prefix of the expected
  output. Joint returning witness: `writerAndCounter_joint_witness`. -/
@[step]
theorem PathPrinter.write_spec
    {W : Type _} (wInst : PrinterWriteColor W)
    (wm : WriteColorTraceModel W wInst)
    (self : PathPrinter W) (p : PrinterPathT)
    (pathBytes : PrinterPathT → List Std.U8)
    (hPath : PathBytesModel pathBytes)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStd : GrepPrinterStdContract)
    (hBstr : GrepPrinterBstrContract)
    (hShared : GrepPrinterShared0TContract)
    (hSlice : GrepPrinterSliceContract)
    (hMut : GrepPrinterMutATContract)
    (hTerm : GrepPrinterTermcolorContract)
    (hLogCanon : GrepPrinterLogCanonErrContract)
    (hLogSlash : GrepPrinterLogNoLeadingSlashContract)
    (hCap :
      (printerPathDisplayBytes self.config.separator self.config.escape (pathBytes p)).length ≤
        Usize.max) :
    PathPrinter.write wInst self p
      ⦃ ((res, out) : PrinterRes Unit PrinterIoErr × PathPrinter W) =>
        let displayBytes :=
          printerPathDisplayBytes self.config.separator self.config.escape (pathBytes p)
        out.config = self.config ∧
        match res with
        | .Ok () =>
          traceBytes (wm.trace out.wtr) =
            traceBytes (wm.trace self.wtr) ++ displayBytes ++ [self.config.terminator] ∧
          (wm.supportsColor self.wtr = false →
            wm.trace out.wtr =
              wm.trace self.wtr ++ [.write displayBytes, .write [self.config.terminator]]) ∧
          (wm.supportsColor self.wtr = true →
            ∃ hOpen hClose : List WriteColorOp,
              (∀ op ∈ hOpen, ∃ hs, op = .setHyperlink hs) ∧
              (∀ op ∈ hClose, ∃ hs, op = .setHyperlink hs) ∧
              let pathCols := self.config.colors
              wm.trace out.wtr =
                wm.trace self.wtr ++ hOpen ++
                [.setColor pathCols.path, .write displayBytes, .reset] ++
                hClose ++ [.write [self.config.terminator]])
        | .Err _ =>
          ∃ suf : List Std.U8,
            traceBytes (wm.trace out.wtr) ++ suf =
              traceBytes (wm.trace self.wtr) ++ displayBytes ++ [self.config.terminator] ⦄ := by
  sorry

end Proofs.GrepPrinter.Path
