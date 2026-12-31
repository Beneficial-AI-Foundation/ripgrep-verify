import Aeneas
import Proofs.GrepPrinter.Stats

/-!
# Public API Specifications for `grep_printer::stats`

Recalled public API specification statements for `Stats` (`crates/printer/src/stats.rs`).
-/

namespace Specs.GrepPrinter.Stats

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Stats

recall default_spec
recall new_spec
recall elapsed_spec
recall searches_spec
recall searches_with_match_spec
recall bytes_searched_spec
recall bytes_printed_spec
recall matched_lines_spec
recall matches_spec
recall add_elapsed_spec
recall add_searches_spec
recall add_searches_overflow
recall add_searches_with_match_spec
recall add_searches_with_match_overflow
recall add_bytes_searched_spec
recall add_bytes_searched_overflow
recall add_bytes_printed_spec
recall add_bytes_printed_overflow
recall add_matched_lines_spec
recall add_matched_lines_overflow
recall add_matches_spec
recall add_matches_overflow
recall add_ref_spec
recall add_spec
recall add_assign_ref_spec
recall add_assign_spec

end Specs.GrepPrinter.Stats
