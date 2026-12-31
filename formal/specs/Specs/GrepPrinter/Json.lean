import Aeneas
import Proofs.GrepPrinter.Json

/-!
# Public API Specifications for `grep_printer::json`

Recalled public API specification statements for `JSONBuilder`, `JSON`, and `JSONSink`
(`crates/printer/src/json.rs`).
-/

namespace Specs.GrepPrinter.Json

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Json

recall JSONBuilder.new_spec
recall JSONBuilder.build_spec
recall JSONBuilder.pretty_spec
recall JSONBuilder.always_begin_end_spec
recall JSONBuilder.replacement_spec
recall JSON.new_spec
recall JSON.sink_spec
recall JSON.sink_with_path_spec
recall JSON.has_written_spec
recall JSON.get_mut_spec
recall JSON.into_inner_spec
recall JSONSink.has_match_spec
recall JSONSink.match_count_spec
recall JSONSink.binary_byte_offset_spec
recall JSONSink.stats_spec
recall JSONSink.begin_impl_spec
recall JSONSink.binary_data_impl_spec
recall JSONSink.matched_impl_spec
recall JSONSink.context_impl_spec
recall JSONSink.finish_impl_spec

end Specs.GrepPrinter.Json
