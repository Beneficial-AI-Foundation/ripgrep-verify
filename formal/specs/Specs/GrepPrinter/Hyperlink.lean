import Aeneas
import Proofs.GrepPrinter.Hyperlink

/-!
# Public API Specifications for `grep_printer::hyperlink`

Recalled public API specification statements for `HyperlinkConfig`, `HyperlinkFormat`,
`HyperlinkAlias`, `HyperlinkEnvironment`, and `hyperlink_aliases`
(`crates/printer/src/hyperlink/mod.rs`).
-/

namespace Specs.GrepPrinter.Hyperlink

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Hyperlink

recall HyperlinkEnvironment.default_spec
recall HyperlinkEnvironment.new_spec
recall HyperlinkEnvironment.host_spec
recall HyperlinkEnvironment.wsl_prefix_spec
recall HyperlinkFormat.default_spec
recall HyperlinkFormat.empty_spec
recall HyperlinkFormat.is_empty_spec
recall HyperlinkConfig.new_spec
recall HyperlinkConfig.default_spec
recall HyperlinkFormat.into_config_spec
recall parse_hyperlink_format_spec
recall HyperlinkFormat.from_str_spec
recall HyperlinkAlias.name_spec
recall HyperlinkAlias.description_spec
recall HyperlinkAlias.display_priority_spec
recall hyperlink_aliases_spec

end Specs.GrepPrinter.Hyperlink
