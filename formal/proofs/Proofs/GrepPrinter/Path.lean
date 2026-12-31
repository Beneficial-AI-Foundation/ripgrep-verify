import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::path`

Stage 2 specification statements for `PathPrinterBuilder` and `PathPrinter`.
-/

namespace Proofs.GrepPrinter.Path

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter

@[step]
theorem PathPrinterBuilder.new_spec
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view)
    (hHDef : hConfigDefault ⦃ _ => True ⦄) :
    path.PathPrinterBuilder.new ⦃ b =>
      colorSpecsViewOf view b.config.colors = {} ∧
      b.config.separator = none ∧
      b.config.escape = false ∧
      b.config.terminator = 10#u8 ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.build_spec
    {W : Type _} (wInst : PrinterWriteColor W)
    (self : path.PathPrinterBuilder) (wtr : W)
    (hCloneCfg : pathConfigClone self.config ⦃ c => c = self.config ⦄)
    (hInterp : hyperlink.Interpolator.new self.config.hyperlink ⦃ _ => True ⦄) :
    path.PathPrinterBuilder.build wInst self wtr ⦃ p =>
      p.config = self.config ∧ p.wtr = wtr ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.color_specs_spec
    (self : path.PathPrinterBuilder) (specs : color.ColorSpecs) :
    path.PathPrinterBuilder.color_specs self specs ⦃ p =>
      p.1.config = { self.config with colors := specs } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.hyperlink_spec
    (self : path.PathPrinterBuilder) (cfg : hyperlink.HyperlinkConfig) :
    path.PathPrinterBuilder.hyperlink self cfg ⦃ p =>
      p.1.config = { self.config with hyperlink := cfg } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.separator_spec
    (self : path.PathPrinterBuilder) (sep : Option Std.U8) :
    path.PathPrinterBuilder.separator self sep ⦃ p =>
      p.1.config = { self.config with separator := sep } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.escape_spec
    (self : path.PathPrinterBuilder) (yes : Bool) :
    path.PathPrinterBuilder.escape self yes ⦃ p =>
      p.1.config = { self.config with escape := yes } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem PathPrinterBuilder.terminator_spec
    (self : path.PathPrinterBuilder) (term : Std.U8) :
    path.PathPrinterBuilder.terminator self term ⦃ p =>
      p.1.config = { self.config with terminator := term } ∧
      ∀ b', p.2 b' = b' ⦄ := by
  sorry

@[step]
theorem PathPrinter.write_spec
    {W : Type _} (wInst : PrinterWriteColor W)
    (self : path.PathPrinter W) (p : PrinterPathT)
    (hCore : GrepPrinterCoreStdAllocContract)
    (hPath : GrepPrinterPathToBytesContract)
    (hBstr : GrepPrinterBstrCharContract)
    (hSupp : ∀ w, wInst.supports_color w ⦃ _ => True ⦄)
    (hSetCol : ∀ w c, wInst.set_color w c ⦃ _ => True ⦄)
    (hReset : ∀ w, wInst.reset w ⦃ _ => True ⦄)
    (hWriteAll : ∀ w s, wInst.coreiowriteWriteInst.write_all w s ⦃ _ => True ⦄)
    (hOnce : onceCellNew (Option hyperlink.HyperlinkPath) ⦃ _ => True ⦄)
    (hStart : ∀ pp, path.PathPrinter.start_hyperlink wInst self pp ⦃ _ => True ⦄)
    (hFin : ∀ st w, hyperlink.Interpolator.finish wInst self.interpolator st w ⦃ _ => True ⦄) :
    path.PathPrinter.write wInst self p ⦃ res =>
      res.2.config = self.config ∧
      (res.1 = .Ok () ∨ ∃ e, res.1 = .Err e) ⦄ := by
  sorry

end Proofs.GrepPrinter.Path
