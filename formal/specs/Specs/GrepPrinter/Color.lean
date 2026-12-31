import Aeneas
import Proofs.GrepPrinter.Color

/-!
# Public API Specifications for `grep_printer::color`

Recalled public API specification statements for `default_color_specs`, `UserColorSpec`,
and `ColorSpecs` (`crates/printer/src/color.rs`).
-/

namespace Specs.GrepPrinter.Color

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Color

recall default_color_specs_spec
recall UserColorSpec.from_str_spec
recall UserColorSpec.to_color_spec_spec
recall ColorSpecs.default_spec
recall ColorSpecs.new_spec
recall ColorSpecs.default_with_color_spec
recall ColorSpecs.path_spec
recall ColorSpecs.line_spec
recall ColorSpecs.column_spec
recall ColorSpecs.matched_spec
recall ColorSpecs.highlight_spec

end Specs.GrepPrinter.Color
