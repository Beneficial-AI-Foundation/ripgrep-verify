import Aeneas
import Proofs.GrepMatcher.Lib

/-!
# Public API Specifications for `grep_matcher` (`Specs.GrepMatcher.Lib`)

Recalled specification statements for the public API of
`crates/matcher/src/lib.rs` (72 recalled statements: 58 `@[step]` triples,
1 exact non-`@[step]` specialization, and 13 untagged panic/overflow equations;
4 `opaque-passthrough` theorems: `Str.index_match_spec`, `Str.index_match_panic`,
`Matcher.find_iter_at_default_spec`, `Matcher.captures_iter_at_default_spec`;
`Matcher::{replace, replace_with_captures, replace_with_captures_at}` deferred
due to Aeneas `FnMut(..., &mut Vec<u8>)` signature loss).
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function
open Specs.External Specs.GrepMatcher

namespace grep_matcher

open Match.Insts SliceU8.Insts Str.Insts LineTerminator.Insts
open NoCaptures.Insts NoError.Insts core.io.error.Error.Insts

recall Match.new_spec
recall Match.new_panic
recall Match.zero_spec
recall Match.impl.start_spec
recall Match.impl.end_spec
recall Match.with_start_spec
recall Match.with_start_panic
recall Match.with_end_spec
recall Match.with_end_panic
recall Match.offset_spec
recall Match.offset_overflow
recall Match.len_spec
recall Match.len_underflow
recall Match.is_empty_spec
recall Match.eq_spec
recall SliceU8.index_match_spec
recall SliceU8.index_match_panic
recall SliceU8.index_mut_match_spec
recall SliceU8.index_mut_match_panic
recall Str.index_match_spec
recall Str.index_match_panic

recall LineTerminator.byte_spec
recall LineTerminator.crlf_spec
recall LineTerminator.is_crlf_spec
recall LineTerminator.as_byte_spec
recall LineTerminator.as_bytes_crlf_spec
recall LineTerminator.as_bytes_spec
recall LineTerminator.is_suffix_spec
recall LineTerminator.default_spec
recall LineTerminator.eq_spec

recall ByteSet.empty_spec
recall ByteSet.full_spec
recall ByteSet.contains_spec
recall ByteSet.add_spec
recall ByteSet.add_all_spec
recall ByteSet.remove_spec
recall ByteSet.remove_all_spec

recall NoCaptures.new_spec
recall NoCaptures.len_spec
recall NoCaptures.get_spec
recall NoCaptures.as_match_panic
recall NoCaptures.is_empty_spec
recall Captures.as_match_default_spec
recall Captures.as_match_default_panic
recall Captures.is_empty_default_spec
recall Captures.interpolate_default_spec
recall Captures.interpolate_default_oob_panic

recall NoError.description_spec
recall NoError.eq_spec
recall NoError.display_panic
recall NoError.into_io_error_panic

recall Matcher.capture_count_default_spec
recall Matcher.capture_index_default_spec
recall Matcher.captures_at_default_spec
recall Matcher.non_matching_bytes_default_spec
recall Matcher.line_terminator_default_spec
recall Matcher.find_default_spec
recall Matcher.captures_default_spec
recall Matcher.shortest_match_at_default_spec
recall Matcher.shortest_match_default_spec
recall Matcher.is_match_at_default_spec
recall Matcher.is_match_default_spec
recall Matcher.find_candidate_line_default_spec
recall Matcher.try_find_iter_at_default_spec
recall Matcher.try_find_iter_default_spec
recall Matcher.try_captures_iter_at_default_spec
recall Matcher.try_captures_iter_at_default_missing_group0_panic
recall Matcher.try_captures_iter_default_spec
recall Matcher.find_iter_at_default_spec
recall Matcher.find_iter_default_spec
recall Matcher.captures_iter_at_default_spec
recall Matcher.captures_iter_default_spec

end grep_matcher
