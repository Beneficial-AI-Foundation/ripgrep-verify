import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::hyperlink`

Stage 2 specification statements for `HyperlinkConfig`, `HyperlinkFormat`, `HyperlinkAlias`,
`HyperlinkEnvironment`, `parse_hyperlink_format`, and `hyperlink_aliases`.
-/

namespace Proofs.GrepPrinter.Hyperlink

open Aeneas Aeneas.Std Result alloc.vec
open grep_printer grep_printer.hyperlink
open Specs.Defs.GrepPrinter

@[step]
theorem HyperlinkEnvironment.default_spec :
    hEnvDefault ⦃ e => e.host = none ∧ e.wsl_prefix = none ⦄ := by
  sorry

@[step]
theorem HyperlinkEnvironment.new_spec :
    hyperlink.HyperlinkEnvironment.new ⦃ e => e.host = none ∧ e.wsl_prefix = none ⦄ := by
  sorry

@[step]
theorem HyperlinkEnvironment.host_spec
    (self : HyperlinkEnvironment) (host : Option String) :
    HyperlinkEnvironment.impl.host self host ⦃ p =>
      p.1 = { self with host := host } ∧
      ∀ e', p.2 e' = e' ⦄ := by
  sorry

@[step]
theorem HyperlinkEnvironment.wsl_prefix_spec
    (self : HyperlinkEnvironment) (prefix_ : Option String) :
    HyperlinkEnvironment.impl.wsl_prefix self prefix_ ⦃ p =>
      p.1 = { self with wsl_prefix := prefix_ } ∧
      ∀ e', p.2 e' = e' ⦄ := by
  sorry

@[step]
theorem HyperlinkFormat.default_spec :
    hFormatDefault ⦃ f => f.parts.val = [] ∧ f.is_line_dependent = false ⦄ := by
  sorry

@[step]
theorem HyperlinkFormat.empty_spec :
    hyperlink.HyperlinkFormat.empty ⦃ f =>
      f.parts.val = [] ∧ f.is_line_dependent = false ⦄ := by
  sorry

@[step]
theorem HyperlinkFormat.is_empty_spec (self : HyperlinkFormat) :
    HyperlinkFormat.is_empty self ⦃ b => b = List.isEmpty self.parts.val ⦄ := by
  sorry

@[step]
theorem HyperlinkConfig.new_spec
    (env : hyperlink.HyperlinkEnvironment) (fmt : hyperlink.HyperlinkFormat)
    (arcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    hyperlink.HyperlinkConfig.new env fmt ⦃ cfg =>
      arcVal cfg = { env := env, format := fmt } ⦄ := by
  sorry

@[step]
theorem HyperlinkConfig.default_spec
    (arcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal })
    (hDef : arcDefault hConfigInnerDefault
        ⦃ cfg => arcVal cfg =
          { env := { host := none, wsl_prefix := none },
            format := { parts := Vec.new Part, is_line_dependent := false } } ⦄) :
    hConfigDefault ⦃ cfg =>
      (arcVal cfg).env = { host := none, wsl_prefix := none } ∧
      (arcVal cfg).format.parts.val = [] ∧
      (arcVal cfg).format.is_line_dependent = false ⦄ := by
  sorry

@[step]
theorem HyperlinkFormat.into_config_spec
    (self : hyperlink.HyperlinkFormat) (env : hyperlink.HyperlinkEnvironment)
    (arcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (hArc : ArcContract { mkArc := arcNew, derefArc := arcDeref, val := arcVal }) :
    hyperlink.HyperlinkFormat.into_config self env ⦃ cfg =>
      arcVal cfg = { env := env, format := self } ⦄ := by
  sorry

@[step]
theorem parse_hyperlink_format_spec
    (input : Str)
    (hCore : GrepPrinterCoreStdAllocContract) :
    hyperlink.parse_hyperlink_format input ⦃ res =>
      match res with
      | .Ok fmt =>
        hyperlinkPartsValid fmt.parts.val ∧
        fmt.is_line_dependent = hasHyperlinkPart .Line fmt.parts.val
      | .Err err =>
        err.kind = .NoVariables ∨
        err.kind = .NoPathVariable ∨
        err.kind = .NoLineVariable ∨
        (∃ v, err.kind = .InvalidVariable v) ∨
        err.kind = .InvalidScheme ∨
        err.kind = .InvalidCloseVariable ∨
        err.kind = .UnclosedVariable ⦄ := by
  sorry

@[step]
theorem HyperlinkFormat.from_str_spec
    (s : Str)
    (hCore : GrepPrinterCoreStdAllocContract)
    (hAlias : GrepPrinterFindAliasContract) :
    hFormatFromStr s ⦃ res =>
      match res with
      | .Ok fmt =>
        hyperlinkPartsValid fmt.parts.val ∧
        fmt.is_line_dependent = hasHyperlinkPart .Line fmt.parts.val
      | .Err err =>
        err.kind = .NoVariables ∨
        err.kind = .NoPathVariable ∨
        err.kind = .NoLineVariable ∨
        (∃ v, err.kind = .InvalidVariable v) ∨
        err.kind = .InvalidScheme ∨
        err.kind = .InvalidCloseVariable ∨
        err.kind = .UnclosedVariable ⦄ := by
  sorry

@[step]
theorem HyperlinkAlias.name_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.name self ⦃ n => n = self.«name» ⦄ := by
  sorry

@[step]
theorem HyperlinkAlias.description_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.description self ⦃ d => d = self.description ⦄ := by
  sorry

@[step]
theorem HyperlinkAlias.display_priority_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.display_priority self ⦃ p => p = self.display_priority ⦄ := by
  sorry

/-- `opaque-passthrough`: `hyperlink_aliases` is extracted as an opaque axiom. -/
@[step]
theorem hyperlink_aliases_spec (hAliases : GrepPrinterHyperlinkAliasesContract) :
    hyperlink.hyperlink_aliases ⦃ v => v.val.length > 0 ⦄ := by
  sorry

end Proofs.GrepPrinter.Hyperlink
