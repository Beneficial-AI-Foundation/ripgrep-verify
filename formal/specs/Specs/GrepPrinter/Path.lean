import Aeneas
import Proofs.GrepPrinter.Path

/-!
# Public API Specifications for `grep_printer::path`

Recalled public API specification statements for `PathPrinterBuilder` and `PathPrinter`
(`crates/printer/src/path.rs`).
-/

namespace Specs.GrepPrinter.Path

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Path

recall PathPrinterBuilder.new_spec
recall PathPrinterBuilder.build_spec
recall PathPrinterBuilder.color_specs_spec
recall PathPrinterBuilder.hyperlink_spec
recall PathPrinterBuilder.separator_spec
recall PathPrinterBuilder.escape_spec
recall PathPrinterBuilder.terminator_spec
recall PathPrinter.write_spec

end Specs.GrepPrinter.Path
