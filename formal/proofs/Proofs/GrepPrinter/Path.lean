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
without `RefCell`, so `PathPrinter::write` receives a complete relational step-execution and
payload-prefix specification over `WriteColorModel` (supporting both ordinary no-op `NoColor`
writers and colored/hyperlink writers, exact `OnceCell` + canonicalization + hyperlink open/close
framing, `out.interpolator` state, and exact failing-operation `PrinterIoErr` propagation).
-/

namespace Proofs.GrepPrinter.Path

open Aeneas Aeneas.Std Result
open grep_printer grep_printer.path
open Specs.Defs.GrepPrinter

private theorem option_clone_u8_spec (hCore : GrepPrinterCoreContract) (o : Option Std.U8) :
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneU8 o
      ⦃ (o' : Option Std.U8) => o' = o ⦄ := by
  have hopt := hCore.2.2.1 core.clone.CloneU8 o
  cases o
  · exact hopt
  · rename_i x
    exact hopt x (by simp [core.clone.impls.CloneU8.clone, liftFun1])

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
  unfold PathPrinterBuilder.new path.Config.Insts.CoreDefaultDefault.default
  step with Proofs.GrepPrinter.Color.ColorSpecs.default_spec colorView hSpec as ⟨cs, hcs⟩
  step with Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.default_spec
    hArcVal hArc hCore hAlloc as ⟨hc, hhc⟩
  agrind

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
  unfold PathPrinterBuilder.build path.Config.Insts.CoreCloneClone.clone
  step with Proofs.GrepPrinter.Hyperlink.Interpolator.new_spec
    self.config.hyperlink hArcVal bufVal hArc hRc as ⟨interp, hinterp⟩
  step with Proofs.GrepPrinter.Color.ColorSpecs.clone_spec self.config.colors colorView hSpec
    as ⟨cs, hcs⟩
  step with Proofs.GrepPrinter.Hyperlink.HyperlinkConfig.clone_spec
    self.config.hyperlink hArcVal hArc as ⟨hc, hhc⟩
  step with option_clone_u8_spec hCore self.config.separator as ⟨o, ho⟩
  simp only [lift, core.clone.impls.CloneU8.clone, bind_ok]
  agrind

@[step]
theorem PathPrinterBuilder.color_specs_spec
    (self : PathPrinterBuilder) (specs : color.ColorSpecs) :
    PathPrinterBuilder.color_specs self specs
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with colors := specs } out back ⦄ := by
  unfold PathPrinterBuilder.color_specs builderSetterPost
  simp

@[step]
theorem PathPrinterBuilder.hyperlink_spec
    (self : PathPrinterBuilder) (cfg : hyperlink.HyperlinkConfig) :
    PathPrinterBuilder.hyperlink self cfg
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with hyperlink := cfg } out back ⦄ := by
  unfold PathPrinterBuilder.hyperlink builderSetterPost
  simp

@[step]
theorem PathPrinterBuilder.separator_spec
    (self : PathPrinterBuilder) (sep : Option Std.U8) :
    PathPrinterBuilder.separator self sep
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with separator := sep } out back ⦄ := by
  unfold PathPrinterBuilder.separator builderSetterPost
  simp

@[step]
theorem PathPrinterBuilder.escape_spec
    (self : PathPrinterBuilder) (yes : Bool) :
    PathPrinterBuilder.escape self yes
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with escape := yes } out back ⦄ := by
  unfold PathPrinterBuilder.escape builderSetterPost
  simp

@[step]
theorem PathPrinterBuilder.terminator_spec
    (self : PathPrinterBuilder) (term : Std.U8) :
    PathPrinterBuilder.terminator self term
      ⦃ ((out, back) : PathPrinterBuilder × (PathPrinterBuilder → PathPrinterBuilder)) =>
        builderSetterPost (·.config) { self.config with terminator := term } out back ⦄ := by
  unfold PathPrinterBuilder.terminator builderSetterPost
  simp

/-- Conditional specification for `PathPrinter::write` over relational `WriteColorModel`:
- Threads all reached boundaries including `GrepPrinterU32Contract` (for multibyte C1 checks
  in `HyperlinkPath::encode`), `GrepPrinterAllocContract` (`Vec.clear` + `String.as_bytes`),
  aligned Unix `PathStdOpsModelFor` + `PathBytesModel`, `OnceCell` initialization, and
  `HyperlinkSpecContract`.
- Bounds display bytes, canonicalized percent-encoded path bytes, `env` strings (`host`,
  `wsl_prefix`), and the full interpolated hyperlink URI within Rust's `isize::MAX` ceiling.
- Establishes exact `PathWriteExecution` (2-step plain path or 6-step colored path with
  hyperlink open/close iff `expectedPathHyperlinkUri = some uri`, exact `out.interpolator`
  buffer state, and exact failing-step `PrinterIoErr` propagation), plus exact payload bytes on
  `Ok ()` and an actual byte prefix (`pre ++ suf = disp ++ [term]`) on `Err e`.
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem PathPrinter.write_spec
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
            wm.writtenBytes out.wtr = wm.writtenBytes self.wtr ++ pre ⦄ := by
  sorry

end Proofs.GrepPrinter.Path
