import Aeneas
import Proofs.GrepPrinter.Summary

/-!
# Public API Specifications for `grep_printer::summary`

Recalled public API specification statements for `SummaryBuilder`, `Summary`, and `SummarySink`
(`crates/printer/src/summary.rs`).
-/

namespace Specs.GrepPrinter.Summary

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter
open Proofs.GrepPrinter.Summary

recall SummaryBuilder.new_spec
recall SummaryBuilder.build_spec
recall SummaryBuilder.build_no_color_spec
recall SummaryBuilder.kind_spec
recall SummaryBuilder.color_specs_spec
recall SummaryBuilder.hyperlink_spec
recall SummaryBuilder.stats_spec
recall SummaryBuilder.path_spec
recall SummaryBuilder.exclude_zero_spec
recall SummaryBuilder.separator_field_spec
recall SummaryBuilder.separator_path_spec
recall SummaryBuilder.escape_path_spec
recall SummaryBuilder.path_terminator_spec
recall summary_new_spec
recall SummaryNoColor.new_no_color_spec
recall summary_sink_spec
recall summary_sink_with_path_spec
recall summary_has_written_spec
recall summary_get_mut_spec
recall summary_into_inner_spec
recall SummarySink.has_match_spec
recall SummarySink.binary_byte_offset_spec
recall SummarySink.stats_spec
recall SummarySink.begin_impl_spec
recall SummarySink.binary_data_impl_spec
recall SummarySink.matched_impl_spec
recall SummarySink.finish_impl_spec

end Specs.GrepPrinter.Summary
