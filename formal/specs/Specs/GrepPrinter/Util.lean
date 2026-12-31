import Aeneas
import Proofs.GrepPrinter.Util

/-!
# Public API Specifications for `grep_printer::util`

Recalled public API specification statement for `replace_controls` (`crates/printer/src/util.rs`).
-/

namespace Specs.GrepPrinter.Util

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Util

recall replace_controls_spec

end Specs.GrepPrinter.Util
