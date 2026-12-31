import Aeneas
import Ripgrep.Extraction.GrepMatcher.GrepMatcher
import Specs.Defs.ExternalContracts
import Specs.Defs.GrepMatcher
import Proofs.GrepMatcher.Lib

/-!
# Specifications for `grep_matcher` (`Specs.GrepMatcher.Lib`)

Covers the public API of `crates/matcher/src/lib.rs`:
- `Match` (constructors, accessors, mutators, `offset`, `len`, `is_empty`,
  `PartialEq`, shared/mutable `[u8]` indexing, and shared `str` indexing
  including invalid-range / non-UTF-8-boundary panic paths)
- `LineTerminator` (`byte`, `crlf`, `is_crlf`, `as_byte`, `as_bytes`,
  `is_suffix`, `Default`, `PartialEq`)
- `ByteSet` (`empty`, `full`, `add`, `add_all`, `remove`, `remove_all`,
  `contains`)
- `Captures` defaults (`as_match`, `is_empty`, stateful OOB-aware `interpolate`)
  and `NoCaptures`
- `NoError` (`Error::description`, `PartialEq`, `Display` panic,
  `From<NoError> for io::Error` panic)
- `Matcher` trait defaults (all 18 transparent defaults and 2 dispatch-consistent
  opaque-passthrough defaults `find_iter_at` / `captures_iter_at`).

Explicitly deferred / omitted items:
- `Matcher::replace`, `Matcher::replace_with_captures`, and
  `Matcher::replace_with_captures_at` (`opaque-012`, `opaque-013`): deferred
  because Aeneas extracts `FnMut F (A × Vec U8) Bool` returning `Result (Bool × F)`
  without mutable `&mut Vec<u8>` write-back.
- Blanket `impl<'a, M: Matcher> Matcher for &'a M`: pure reference-erasure
  delegation omitted to avoid trivial body-restatement theorems.
- Derived `Clone`, `Copy`, `Debug`, `Eq`, `Hash` impls: omitted unless substantive.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function
open Specs.External Specs.GrepMatcher

namespace grep_matcher

open Match.Insts SliceU8.Insts Str.Insts LineTerminator.Insts
open NoCaptures.Insts NoError.Insts core.io.error.Error.Insts

/-! ## `Match` -/

/-- **Spec theorem for `grep_matcher::Match::new`**

Constructs a valid half-open byte range `[start, end)` when `start ≤ end`.
Claim: `conditional` on `h_order`. -/
recall Match.new_spec (start «end» : Usize) (h_order : start.val ≤ «end».val) :
    Match.new start «end» ⦃ (m : Match) =>
      m.start = start ∧ m.end = «end» ∧ MatchValid m ⦄

/-- `Match::new` panics via `assert!(start <= end)` (extracted as `massert`,
yielding `fail .assertionFailure`) when `start > end`.
Claim: `conditional` on `h_bad`. -/
recall Match.new_panic (start «end» : Usize) (h_bad : «end».val < start.val) :
    Match.new start «end» = fail .assertionFailure

/-- **Spec theorem for `grep_matcher::Match::zero`**

Constructs an empty `Match` at `[offset, offset)`.
Claim: `exact`. -/
recall Match.zero_spec (offset : Usize) :
    Match.zero offset ⦃ (m : Match) =>
      m.start = offset ∧ m.end = offset ∧ MatchValid m ⦄

/-- **Spec theorem for `grep_matcher::Match::start`**

Returns the start byte offset of a `Match`.
Claim: `exact`. -/
recall Match.impl.start_spec (self : Match) :
    Match.impl.start self ⦃ (res : Usize) => res = self.start ⦄

/-- **Spec theorem for `grep_matcher::Match::end`**

Returns the end byte offset of a `Match`.
Claim: `exact`. -/
recall Match.impl.end_spec (self : Match) :
    Match.impl.end self ⦃ (res : Usize) => res = self.end ⦄

/-- **Spec theorem for `grep_matcher::Match::with_start`**

Returns a `Match` with updated `start` when `start ≤ self.end`.
Claim: `conditional` on `h_order`. -/
recall Match.with_start_spec (self : Match) (start : Usize)
    (h_order : start.val ≤ self.end.val) :
    Match.with_start self start ⦃ (m : Match) =>
      m.start = start ∧ m.end = self.end ∧ MatchValid m ⦄

/-- `Match::with_start` panics when `start > self.end`.
Claim: `conditional` on `h_bad`. -/
recall Match.with_start_panic (self : Match) (start : Usize)
    (h_bad : self.end.val < start.val) :
    Match.with_start self start = fail .panic

/-- **Spec theorem for `grep_matcher::Match::with_end`**

Returns a `Match` with updated `end` when `self.start ≤ end`.
Claim: `conditional` on `h_order`. -/
recall Match.with_end_spec (self : Match) («end» : Usize)
    (h_order : self.start.val ≤ «end».val) :
    Match.with_end self «end» ⦃ (m : Match) =>
      m.start = self.start ∧ m.end = «end» ∧ MatchValid m ⦄

/-- `Match::with_end` panics when `self.start > end`.
Claim: `conditional` on `h_bad`. -/
recall Match.with_end_panic (self : Match) («end» : Usize)
    (h_bad : «end».val < self.start.val) :
    Match.with_end self «end» = fail .panic

/-- **Spec theorem for `grep_matcher::Match::offset`**

Shifts both `start` and `end` by `amount` when neither addition overflows
`usize`, preserving `MatchValid`.
Claim: `conditional` on `h_start` and `h_end`. -/
recall Match.offset_spec (self : Match) (amount : Usize)
    (h_start : self.start.val + amount.val ≤ Usize.max)
    (h_end : self.end.val + amount.val ≤ Usize.max) :
    Match.offset self amount ⦃ (m : Match) =>
      m.start.val = self.start.val + amount.val ∧
      m.end.val = self.end.val + amount.val ∧
      (MatchValid self → MatchValid m) ⦄

/-- `Match::offset` panics (via `checked_add(..).unwrap()`) when either endpoint
addition overflows `usize`.
Claim: `conditional` on `h_ovf`. -/
recall Match.offset_overflow (self : Match) (amount : Usize)
    (h_ovf : Usize.max < self.start.val + amount.val ∨
      Usize.max < self.end.val + amount.val) :
    Match.offset self amount = fail .panic

/-- **Spec theorem for `grep_matcher::Match::len`**

Returns `self.end - self.start` for a valid `Match`.
Claim: `conditional` on `h_valid`. -/
recall Match.len_spec (self : Match) (h_valid : MatchValid self) :
    Match.len self ⦃ (n : Usize) => n.val = self.end.val - self.start.val ⦄

/-- `Match::len` overflows on subtraction when `self.end < self.start`.
Claim: `conditional` on `h_bad`. -/
recall Match.len_underflow (self : Match) (h_bad : self.end.val < self.start.val) :
    Match.len self = fail .integerOverflow

/-- **Spec theorem for `grep_matcher::Match::is_empty`**

Returns `true` iff `self.start = self.end` for a valid `Match`.
Claim: `conditional` on `h_valid`. -/
recall Match.is_empty_spec (self : Match) (h_valid : MatchValid self) :
    Match.is_empty self ⦃ (b : Bool) => b = decide (self.start = self.end) ⦄

/-- **Spec theorem for `<Match as PartialEq>::eq`**

Tests structural equality on `(start, end)`.
Claim: `exact`. -/
recall Match.eq_spec (self other : Match) :
    CoreCmpPartialEqMatch.eq self other ⦃ (b : Bool) => b = true ↔ self = other ⦄

/-- **Spec theorem for `<[u8] as Index<Match>>::index`**

Returns the subslice `self[index.start..index.end]` when `index` is valid and
within `self.length`.
Claim: `conditional` on `h_bounds`. -/
recall SliceU8.index_match_spec (self : Slice U8) (index : Match)
    (h_bounds : MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMatchSliceU8.index self index ⦃ (sub : Slice U8) =>
      sub.val = sliceRange self.val index.start.val index.end.val ⦄

/-- `<[u8] as Index<Match>>::index` panics when `index` is reversed or out of
bounds for `self`.
Claim: `conditional` on `h_bad`. -/
recall SliceU8.index_match_panic (self : Slice U8) (index : Match)
    (h_bad : ¬ MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMatchSliceU8.index self index = fail .panic

/-- **Spec theorem for `<[u8] as IndexMut<Match>>::index_mut`**

Returns the mutable subslice `self[index.start..index.end]` and a write-back
continuation that splices any equal-length replacement slice into `[start, end)`.
Claim: `conditional` on `h_bounds`. -/
recall SliceU8.index_mut_match_spec (self : Slice U8) (index : Match)
    (h_bounds : MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMutMatchSliceU8.index_mut self index ⦃
      ((sub, back) : Slice U8 × (Slice U8 → Slice U8)) =>
      sub.val = sliceRange self.val index.start.val index.end.val ∧
      ∀ (s' : Slice U8), s'.val.length = sub.val.length →
        (back s').val =
          self.val.take index.start.val ++ s'.val ++ self.val.drop index.end.val ⦄

/-- `<[u8] as IndexMut<Match>>::index_mut` panics when `index` is reversed or out
of bounds for `self`.
Claim: `conditional` on `h_bad`. -/
recall SliceU8.index_mut_match_panic (self : Slice U8) (index : Match)
    (h_bad : ¬ MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMutMatchSliceU8.index_mut self index = fail .panic

/-- **Spec theorem for `<str as Index<Match>>::index`**

`opaque-passthrough`: constructs `Range { start := index.start, end := index.end }`
and forwards to the external declaration `CoreOpsIndexIndex.index`
(`ext-grep_matcher-Str`), assuming `GrepMatcherStrIndexRangeContract`; the
proved glue transfers `MatchInBounds` and UTF-8 boundary hypotheses to
`StrRangeValid`.
Claim: `conditional` on `GrepMatcherStrIndexRangeContract`, `h_bounds`,
`h_bstart`, and `h_bend`. -/
recall Str.index_match_spec (self : Str) (index : Match)
    (h_str_idx : GrepMatcherStrIndexRangeContract)
    (h_bounds : MatchInBounds index self.val.length)
    (h_bstart : isUtf8Boundary self index.start.val)
    (h_bend : isUtf8Boundary self index.end.val) :
    CoreOpsIndexIndexMatchStr.index self index ⦃ (sub : Str) =>
      sub.val = sliceRange self.val index.start.val index.end.val ⦄

/-- `<str as Index<Match>>::index` panics on reversed, out-of-bounds, or
non-UTF-8-boundary ranges.
`opaque-passthrough`: forwards to `CoreOpsIndexIndex.index`
(`ext-grep_matcher-Str`) under `GrepMatcherStrIndexRangeContract`.
Claim: `conditional` on `GrepMatcherStrIndexRangeContract` and `h_bad`. -/
recall Str.index_match_panic (self : Str) (index : Match)
    (h_str_idx : GrepMatcherStrIndexRangeContract)
    (h_bad : ¬ StrRangeValid self { start := index.start, «end» := index.end }) :
    CoreOpsIndexIndexMatchStr.index self index = fail .panic

/-! ## `LineTerminator` -/

/-- **Spec theorem for `grep_matcher::LineTerminator::byte`**

Constructs a single-byte line terminator.
Claim: `exact`. -/
recall LineTerminator.byte_spec (byte : U8) :
    LineTerminator.byte byte ⦃ (lt : LineTerminator) => lt = .Byte byte ⦄

/-- **Spec theorem for `grep_matcher::LineTerminator::crlf`**

Constructs the CRLF (`\r\n`) line terminator.
Claim: `exact`. -/
recall LineTerminator.crlf_spec :
    LineTerminator.crlf ⦃ (lt : LineTerminator) => lt = .CRLF ⦄

/-- **Spec theorem for `grep_matcher::LineTerminator::is_crlf`**

Returns `true` iff the line terminator is `CRLF`.
Claim: `exact`. -/
recall LineTerminator.is_crlf_spec (self : LineTerminator) :
    LineTerminator.is_crlf self ⦃ (b : Bool) => b = true ↔ self = .CRLF ⦄

/-- **Spec theorem for `grep_matcher::LineTerminator::as_byte`**

Returns `b` for `Byte b`, and `10` (`\n`) for `CRLF`.
Claim: `exact`. -/
recall LineTerminator.as_byte_spec (self : LineTerminator) :
    LineTerminator.as_byte self ⦃ (b : U8) => b = lineTermByte self ⦄

/-- Exact specialization of `LineTerminator::as_bytes` for `CRLF`: returns
`[13, 10]` (`\r\n`) unconditionally without invoking `raw.from_ref`.
Claim: `exact`. -/
recall LineTerminator.as_bytes_crlf_spec :
    LineTerminator.as_bytes .CRLF ⦃ (s : Slice U8) => s.val = [13#u8, 10#u8] ⦄

/-- **Spec theorem for `grep_matcher::LineTerminator::as_bytes`**

Returns `[b]` for `Byte b` and `[13, 10]` for `CRLF`.
Claim: `conditional` on `GrepMatcherCoreContract` (`ext-grep_matcher-core`). -/
recall LineTerminator.as_bytes_spec (self : LineTerminator)
    (h_core : GrepMatcherCoreContract) :
    LineTerminator.as_bytes self ⦃ (s : Slice U8) => s.val = lineTermBytes self ⦄

/-- **Spec theorem for `grep_matcher::LineTerminator::is_suffix`**

Returns `true` iff `slice` is non-empty and its last byte equals
`self.as_byte()` (note: for `CRLF`, only the trailing `\n` byte is checked).
Joint returning witness: `grepMatcherCoreContract_witness`.
Claim: `conditional` on `GrepMatcherCoreContract` (`ext-grep_matcher-core`). -/
recall LineTerminator.is_suffix_spec (self : LineTerminator) (slice : Slice U8)
    (h_core : GrepMatcherCoreContract) :
    LineTerminator.is_suffix self slice ⦃ (b : Bool) =>
      b = (slice.val.getLast? == some (lineTermByte self)) ⦄

/-- **Spec theorem for `<LineTerminator as Default>::default`**

Returns the default `\n` (`10`) single-byte line terminator.
Claim: `exact`. -/
recall LineTerminator.default_spec :
    CoreDefaultDefault.default ⦃ (lt : LineTerminator) => lt = .Byte 10#u8 ⦄

/-- **Spec theorem for `<LineTerminator as PartialEq>::eq`**

Tests structural equality on `LineTerminator`.
Claim: `exact`. -/
recall LineTerminator.eq_spec (self other : LineTerminator) :
    CoreCmpPartialEqLineTerminator.eq self other ⦃ (b : Bool) =>
      b = true ↔ self = other ⦄

/-! ## `ByteSet` -/

/-- **Spec theorem for `grep_matcher::ByteSet::empty`**

Returns a `ByteSet` containing no byte values.
Claim: `exact`. -/
recall ByteSet.empty_spec :
    ByteSet.empty ⦃ (bs : ByteSet) => ∀ (b : U8), byteSetMem bs b = false ⦄

/-- **Spec theorem for `grep_matcher::ByteSet::full`**

Returns a `ByteSet` containing every byte value `0..=255`.
Claim: `exact`. -/
recall ByteSet.full_spec :
    ByteSet.full ⦃ (bs : ByteSet) => ∀ (b : U8), byteSetMem bs b = true ⦄

/-- **Spec theorem for `grep_matcher::ByteSet::contains`**

Tests whether `byte` belongs to `self`.
Claim: `exact`. -/
recall ByteSet.contains_spec (self : ByteSet) (byte : U8) :
    ByteSet.contains self byte ⦃ (res : Bool) => res = byteSetMem self byte ⦄

/-- **Spec theorem for `grep_matcher::ByteSet::add`**

Inserts `byte` into `self` without altering membership of any other byte.
Claim: `exact`. -/
recall ByteSet.add_spec (self : ByteSet) (byte : U8) :
    ByteSet.add self byte ⦃ (bs : ByteSet) =>
      ∀ (b : U8), byteSetMem bs b = (decide (b = byte) || byteSetMem self b) ⦄

/-- **Spec theorem for `grep_matcher::ByteSet::add_all`**

Inserts every byte in the inclusive range `[start, end]` (no-op when
`start > end`, handles `end = 255` without overflow).
Claim: `exact`. -/
recall ByteSet.add_all_spec (self : ByteSet) (start «end» : U8) :
    ByteSet.add_all self start «end» ⦃ (bs : ByteSet) =>
      ∀ (b : U8),
        byteSetMem bs b =
          (decide (start.val ≤ b.val ∧ b.val ≤ «end».val) || byteSetMem self b) ⦄

/-- **Spec theorem for `grep_matcher::ByteSet::remove`**

Removes `byte` from `self` without altering membership of any other byte.
Claim: `exact`. -/
recall ByteSet.remove_spec (self : ByteSet) (byte : U8) :
    ByteSet.remove self byte ⦃ (bs : ByteSet) =>
      ∀ (b : U8), byteSetMem bs b = (decide (b ≠ byte) && byteSetMem self b) ⦄

/-- **Spec theorem for `grep_matcher::ByteSet::remove_all`**

Removes every byte in the inclusive range `[start, end]` (no-op when
`start > end`, handles `end = 255` without overflow).
Claim: `exact`. -/
recall ByteSet.remove_all_spec (self : ByteSet) (start «end» : U8) :
    ByteSet.remove_all self start «end» ⦃ (bs : ByteSet) =>
      ∀ (b : U8),
        byteSetMem bs b =
          (!(decide (start.val ≤ b.val ∧ b.val ≤ «end».val)) && byteSetMem self b) ⦄

/-! ## `NoCaptures` and `Captures` defaults -/

/-- **Spec theorem for `grep_matcher::NoCaptures::new`**

Constructs the empty `NoCaptures` value (erased `Unit` representation; empty
capture semantics are given by `NoCaptures.len_spec` and `NoCaptures.get_spec`).
Claim: `exact`. -/
recall NoCaptures.new_spec :
    NoCaptures.new ⦃ (nc : NoCaptures) => nc = () ⦄

/-- **Spec theorem for `<NoCaptures as Captures>::len`**

Always returns `0`.
Claim: `exact`. -/
recall NoCaptures.len_spec (self : NoCaptures) :
    Grep_matcherCaptures.len self ⦃ (n : Usize) => n = 0#usize ⦄

/-- **Spec theorem for `<NoCaptures as Captures>::get`**

Always returns `none` for every capture index `i`.
Claim: `exact`. -/
recall NoCaptures.get_spec (self : NoCaptures) (i : Usize) :
    Grep_matcherCaptures.get self i ⦃ (res : Option Match) => res = none ⦄

/-- `<NoCaptures as Captures>::as_match` always panics because group 0 is `none`.
Claim: `exact`. -/
recall NoCaptures.as_match_panic (self : NoCaptures) :
    Grep_matcherCaptures.as_match self = fail .panic

/-- **Spec theorem for `<NoCaptures as Captures>::is_empty`**

Always returns `true`.
Claim: `exact`. -/
recall NoCaptures.is_empty_spec (self : NoCaptures) :
    Grep_matcherCaptures.is_empty self ⦃ (b : Bool) => b = true ⦄

/-- **Spec theorem for `grep_matcher::Captures::as_match` (default)**

Returns the overall match from capture group `0` when group `0` is present.
Claim: `conditional` on `h_get`. -/
recall Captures.as_match_default_spec {C : Type} (inst : Captures C)
    (self : C) (m : Match)
    (h_get : inst.get self 0#usize ⦃ (res : Option Match) => res = some m ⦄) :
    Captures.as_match.default inst self ⦃ (res : Match) => res = m ⦄

/-- `Captures::as_match` panics when capture group `0` is `none`.
Claim: `conditional` on `h_none`. -/
recall Captures.as_match_default_panic {C : Type} (inst : Captures C) (self : C)
    (h_none : inst.get self 0#usize = ok none) :
    Captures.as_match.default inst self = fail .panic

/-- **Spec theorem for `grep_matcher::Captures::is_empty` (default)**

Returns `true` iff `inst.len self` returns `0`.
Claim: `conditional` on `h_len`. -/
recall Captures.is_empty_default_spec {C : Type} (inst : Captures C)
    (self : C) (lenVal : Usize)
    (h_len : inst.len self ⦃ (n : Usize) => n = lenVal ⦄) :
    Captures.is_empty.default inst self ⦃ (b : Bool) => b = decide (lenVal = 0#usize) ⦄

/-- **Spec theorem for `grep_matcher::Captures::interpolate` (default)**

Appends the `$`-interpolated expansion of `replacement` against `haystack` and
`self` to `dst` without modifying the existing prefix of `dst`, threading
stateful `FnMut` resolver state `name_to_index` and requiring bounds only on
capture groups actually accessed (unused out-of-bounds groups do not block
success). Output growth is bounded by Rust's `isize::MAX` (`Isize.max`)
allocation ceiling. Joint returning witness: `capturesInterpolateModels_witness`
and `grepMatcherCoreContract_witness`.
Claim: `conditional` on `GrepMatcherMemchrContract`,
`GrepMatcherVecExtendU8Contract`, `GrepMatcherCoreContract`,
`CapturesGetModel`, `NameResolverModel`, `h_inv`, `h_interp`, and `h_cap`. -/
recall Captures.interpolate_default_spec {C F : Type} (inst : Captures C)
    (fnInst : FnMut F Str (Option Usize)) (InvF : F → Prop)
    (self : C) (name_to_index : F) (haystack replacement : Slice U8) (dst : Vec U8)
    (getFn : Nat → Option Match) (resolveFn : F → List U8 → Option Nat × F)
    (expanded : List U8) (f' : F)
    (h_memchr : GrepMatcherMemchrContract)
    (h_extend : GrepMatcherVecExtendU8Contract)
    (h_core : GrepMatcherCoreContract)
    (h_caps : CapturesGetModel inst self getFn)
    (h_inv : InvF name_to_index)
    (h_res : NameResolverModel fnInst InvF resolveFn)
    (h_interp : interpolateBytes resolveFn getFn haystack.val name_to_index replacement.val =
      some (expanded, f'))
    (h_cap : dst.val.length + expanded.length ≤ Isize.max.toNat) :
    Captures.interpolate.default inst fnInst self name_to_index haystack replacement dst ⦃
      (dst' : Vec U8) => dst'.val = dst.val ++ expanded ⦄

/-- `Captures::interpolate` panics (`fail .panic`) when an actually-accessed
capture group is out of bounds for `haystack` (signaled by
`interpolateBytes = none`), assuming the exact written output prefix up to
that failing capture (`interpolatePrefixLen`, including all repeated prior
capture expansions and literals) fits within `Isize.max`. Joint returning
witness: `capturesInterpolateModels_witness`.
Claim: `conditional` on `GrepMatcherMemchrContract`,
`GrepMatcherVecExtendU8Contract`, `GrepMatcherCoreContract`,
`CapturesGetModel`, `NameResolverModel`, `h_inv`, `h_oob`, and `h_cap`. -/
recall Captures.interpolate_default_oob_panic {C F : Type} (inst : Captures C)
    (fnInst : FnMut F Str (Option Usize)) (InvF : F → Prop)
    (self : C) (name_to_index : F) (haystack replacement : Slice U8) (dst : Vec U8)
    (getFn : Nat → Option Match) (resolveFn : F → List U8 → Option Nat × F)
    (h_memchr : GrepMatcherMemchrContract)
    (h_extend : GrepMatcherVecExtendU8Contract)
    (h_core : GrepMatcherCoreContract)
    (h_caps : CapturesGetModel inst self getFn)
    (h_inv : InvF name_to_index)
    (h_res : NameResolverModel fnInst InvF resolveFn)
    (h_oob : interpolateBytes resolveFn getFn haystack.val name_to_index replacement.val = none)
    (h_cap : dst.val.length +
      interpolatePrefixLen resolveFn getFn haystack.val name_to_index replacement.val ≤
      Isize.max.toNat) :
    Captures.interpolate.default inst fnInst self name_to_index haystack replacement dst =
      fail .panic

/-! ## `NoError` -/

/-- **Spec theorem for `<NoError as Error>::description`**

Always returns the static string `"no error"`.
Claim: `exact`. -/
recall NoError.description_spec (self : NoError) :
    CoreErrorError.description self ⦃ (s : Str) => s = toStr "no error" ⦄

/-- **Spec theorem for `<NoError as PartialEq>::eq`**

Always returns `true` for any two `NoError` values.
Claim: `exact`. -/
recall NoError.eq_spec (self other : NoError) :
    CoreCmpPartialEqNoError.eq self other ⦃ (b : Bool) => b = true ⦄

/-- `<NoError as Display>::fmt` always panics (`panic!("BUG for NoError: ...")`).
Claim: `exact`. -/
recall NoError.display_panic (self : NoError) (f : core.fmt.Formatter) :
    CoreFmtDisplay.fmt self f = fail .panic

/-- `<io::Error as From<NoError>>::from` always panics (`panic!("BUG for NoError: ...")`),
converting `NoError` into `io::Error`.
Claim: `exact`. -/
recall NoError.into_io_error_panic (ne : NoError) :
    CoreConvertFromNoError.from ne = fail .panic

/-! ## `Matcher` trait defaults -/

/-- **Spec theorem for `grep_matcher::Matcher::capture_count` (default)**

Defaults to `0` capture groups.
Claim: `exact`. -/
recall Matcher.capture_count_default_spec {M : Type} (C E : Type) (self : M) :
    Matcher.capture_count.default C E self ⦃ (n : Usize) => n = 0#usize ⦄

/-- **Spec theorem for `grep_matcher::Matcher::capture_index` (default)**

Defaults to `none` for every capture name.
Claim: `exact`. -/
recall Matcher.capture_index_default_spec {M : Type} (C E : Type)
    (self : M) (capName : Str) :
    Matcher.capture_index.default C E self capName ⦃ (res : Option Usize) => res = none ⦄

/-- **Spec theorem for `grep_matcher::Matcher::captures_at` (default)**

Defaults to `Ok false` leaving `caps` unchanged.
Claim: `exact`. -/
recall Matcher.captures_at_default_spec {M C : Type} (E : Type)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) :
    Matcher.captures_at.default E self haystack pos caps ⦃
      ((res, caps') : core.result.Result Bool E × C) =>
      match res with
      | .Ok b => b = false ∧ caps' = caps
      | .Err _ => False ⦄

/-- **Spec theorem for `grep_matcher::Matcher::non_matching_bytes` (default)**

Defaults to `none` (no non-matching byte set optimization).
Claim: `exact`. -/
recall Matcher.non_matching_bytes_default_spec {M : Type} (C E : Type) (self : M) :
    Matcher.non_matching_bytes.default C E self ⦃ (res : Option ByteSet) => res = none ⦄

/-- **Spec theorem for `grep_matcher::Matcher::line_terminator` (default)**

Defaults to `none` (no fixed line terminator).
Claim: `exact`. -/
recall Matcher.line_terminator_default_spec {M : Type} (C E : Type) (self : M) :
    Matcher.line_terminator.default C E self ⦃ (res : Option LineTerminator) => res = none ⦄

/-- **Spec theorem for `grep_matcher::Matcher::find` (default)**

Delegates to `find_at` with initial search cursor `0` (does not anchor the match
at `0`).
Claim: `conditional` on `h_find_at`. -/
recall Matcher.find_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8)
    (P : core.result.Result (Option Match) E → Prop)
    (h_find_at : inst.find_at self haystack 0#usize ⦃ (r : core.result.Result (Option Match) E) =>
      P r ⦄) :
    Matcher.find.default inst self haystack ⦃ (r : core.result.Result (Option Match) E) =>
      P r ⦄

/-- **Spec theorem for `grep_matcher::Matcher::captures` (default)**

Delegates to `captures_at` with initial search cursor `0`.
Claim: `conditional` on `h_cap_at`. -/
recall Matcher.captures_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (caps : C)
    (P : core.result.Result Bool E → C → Prop)
    (h_cap_at : inst.captures_at self haystack 0#usize caps ⦃
      ((r, c) : core.result.Result Bool E × C) => P r c ⦄) :
    Matcher.captures.default inst self haystack caps ⦃
      ((r, c) : core.result.Result Bool E × C) => P r c ⦄

/-- **Spec theorem for `grep_matcher::Matcher::shortest_match_at` (default)**

Returns the end offset of the match returned by `find_at` (or `none` if no
match), propagating matcher errors (no minimality claim beyond `find_at`).
Claim: `conditional` on `h_find_at`. -/
recall Matcher.shortest_match_at_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize)
    (findRes : core.result.Result (Option Match) E)
    (h_find_at : inst.find_at self haystack pos ⦃
      (r : core.result.Result (Option Match) E) => r = findRes ⦄) :
    Matcher.shortest_match_at.default inst self haystack pos ⦃
      (res : core.result.Result (Option Usize) E) =>
      match res with
      | .Ok none => findRes = .Ok none
      | .Ok (some endPos) => ∃ m, findRes = .Ok (some m) ∧ m.end = endPos
      | .Err err => findRes = .Err err ⦄

/-- **Spec theorem for `grep_matcher::Matcher::shortest_match` (default)**

Delegates to `shortest_match_at` with initial search cursor `0`.
Claim: `conditional` on `h_short_at`. -/
recall Matcher.shortest_match_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8)
    (P : core.result.Result (Option Usize) E → Prop)
    (h_short_at : inst.shortest_match_at self haystack 0#usize ⦃
      (r : core.result.Result (Option Usize) E) => P r ⦄) :
    Matcher.shortest_match.default inst self haystack ⦃
      (r : core.result.Result (Option Usize) E) => P r ⦄

/-- **Spec theorem for `grep_matcher::Matcher::is_match_at` (default)**

Returns `Ok true` iff `shortest_match_at` returns `Ok (some _)`, propagating
matcher errors.
Claim: `conditional` on `h_short_at`. -/
recall Matcher.is_match_at_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize)
    (shortRes : core.result.Result (Option Usize) E)
    (h_short_at : inst.shortest_match_at self haystack pos ⦃
      (r : core.result.Result (Option Usize) E) => r = shortRes ⦄) :
    Matcher.is_match_at.default inst self haystack pos ⦃
      (res : core.result.Result Bool E) =>
      match res with
      | .Ok b => ∃ o, shortRes = .Ok o ∧ b = o.isSome
      | .Err err => shortRes = .Err err ⦄

/-- **Spec theorem for `grep_matcher::Matcher::is_match` (default)**

Delegates to `is_match_at` with initial search cursor `0`.
Claim: `conditional` on `h_is_match_at`. -/
recall Matcher.is_match_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8)
    (P : core.result.Result Bool E → Prop)
    (h_is_match_at : inst.is_match_at self haystack 0#usize ⦃
      (r : core.result.Result Bool E) => P r ⦄) :
    Matcher.is_match.default inst self haystack ⦃
      (r : core.result.Result Bool E) => P r ⦄

/-- **Spec theorem for `grep_matcher::Matcher::find_candidate_line` (default)**

Wraps any `shortest_match` offset as `LineMatchKind.Confirmed`, never returning
`LineMatchKind.Candidate`, and propagates matcher errors.
Claim: `conditional` on `h_short`. -/
recall Matcher.find_candidate_line_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8)
    (shortRes : core.result.Result (Option Usize) E)
    (h_short : inst.shortest_match self haystack ⦃
      (r : core.result.Result (Option Usize) E) => r = shortRes ⦄) :
    Matcher.find_candidate_line.default inst self haystack ⦃
      (res : core.result.Result (Option LineMatchKind) E) =>
      match res with
      | .Ok none => shortRes = .Ok none
      | .Ok (some (.Confirmed off)) => shortRes = .Ok (some off)
      | .Ok (some (.Candidate _)) => False
      | .Err err => shortRes = .Err err ⦄

/-- **Spec theorem for `grep_matcher::Matcher::try_find_iter_at` (default)**

Iterates successive matches starting at `pos` under cursor-indexed joint
callback reachability invariant `Inv`, advancing past empty matches by
`m.end + 1` (skipping abutting empty matches), stopping early on `Ok false`,
and propagating callback or matcher errors per `tryFindIterSpec`.
(Extraction signature note: Aeneas erases the final callback state `matched : F`
from the return type of `try_find_iter_at.default`, so this theorem specifies
the exact returned status.) Joint returning witness:
`matcherIterationModels_witness` and `grepMatcherCoreContract_witness`.
Claim: `conditional` on `GrepMatcherCoreContract`, `h_len`, `h_inv`,
`FindAtModel`, and `CallbackModel`. -/
recall Matcher.try_find_iter_at_default_spec {M F C E E2 : Type}
    (inst : Matcher M C E)
    (fnInst : FnMut F Match (core.result.Result Bool E2))
    (Inv : Nat → F → Prop)
    (self : M) (haystack : Slice U8) (pos : Usize) (matched : F)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → core.result.Result Bool E2 × F)
    (h_core : GrepMatcherCoreContract)
    (h_len : haystack.val.length < Usize.max)
    (h_inv : Inv pos.val matched)
    (h_find : FindAtModel inst self haystack findFn)
    (h_cb : CallbackModel fnInst Inv
      (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m haystack.val.length)
      resBoolContinue cbFn) :
    Matcher.try_find_iter_at.default inst fnInst self haystack pos matched ⦃
      (res : core.result.Result (core.result.Result Unit E2) E) =>
      match res with
      | .Ok (.Ok ()) =>
        tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none = .Ok (.Ok ())
      | .Ok (.Err e2) =>
        tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none = .Ok (.Err e2)
      | .Err e =>
        tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none = .Err e ⦄

/-- **Spec theorem for `grep_matcher::Matcher::try_find_iter` (default)**

Delegates to `try_find_iter_at` with initial search cursor `0`.
Claim: `conditional` on `h_iter_at`. -/
recall Matcher.try_find_iter_default_spec {M F C E E2 : Type}
    (inst : Matcher M C E)
    (fnInst : FnMut F Match (core.result.Result Bool E2))
    (self : M) (haystack : Slice U8) (matched : F)
    (P : core.result.Result (core.result.Result Unit E2) E → Prop)
    (h_iter_at : inst.try_find_iter_at fnInst self haystack 0#usize matched ⦃
      (r : core.result.Result (core.result.Result Unit E2) E) => P r ⦄) :
    Matcher.try_find_iter.default inst fnInst self haystack matched ⦃
      (r : core.result.Result (core.result.Result Unit E2) E) => P r ⦄

/-- **Spec theorem for `grep_matcher::Matcher::try_captures_iter_at` (default)**

Iterates successive captures starting at `pos` under capture invariant `CapInv`
(required to be preserved only on continuing `Ok true` results) and
cursor-indexed callback invariant `Inv`, returning `(st, caps')` whenever
`tryCapturesIterOutcome` terminates with `.Done st caps'`. (Extraction
signature note: Aeneas returns `(status, caps')` and erases the final callback
state `matched : F`.) Joint returning witness: `matcherIterationModels_witness`
and `grepMatcherCoreContract_witness`.
Claim: `conditional` on `GrepMatcherCoreContract`, `h_len`, `h_cap_inv`,
`h_inv`, `CapturesAtModel`, `CallbackModel`, and `h_done`. -/
recall Matcher.try_captures_iter_at_default_spec {M F C E E2 : Type}
    (inst : Matcher M C E)
    (fnInst : FnMut F C (core.result.Result Bool E2))
    (CapInv : C → Prop) (Inv : Nat → F → Prop)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → core.result.Result Bool E2 × F)
    (st : core.result.Result (core.result.Result Unit E2) E)
    (caps' : C)
    (h_core : GrepMatcherCoreContract)
    (h_len : haystack.val.length < Usize.max)
    (h_cap_inv : CapInv caps)
    (h_inv : Inv pos.val matched)
    (h_cap : CapturesAtModel inst self haystack CapInv capFn firstMatchFn)
    (h_cb : CallbackModel fnInst Inv
      (fun cursor c m =>
        CapInv c ∧ firstMatchFn c = some m ∧ cursor ≤ m.start.val ∧
        MatchInBounds m haystack.val.length)
      resBoolContinue cbFn)
    (h_done : tryCapturesIterOutcome haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none = .Done st caps') :
    Matcher.try_captures_iter_at.default inst fnInst self haystack pos caps matched ⦃
      ((res, outCaps) : core.result.Result (core.result.Result Unit E2) E × C) =>
      res = st ∧ outCaps = caps' ⦄

/-- `Matcher::try_captures_iter_at` panics (`fail .panic`) whenever any
reachable iteration (either the initial call or after any finite successful
prefix) reports `Ok true` with capture group `0` equal to `none`, as captured
by `tryCapturesIterOutcome = .MissingGroup0`. Joint returning witness:
`matcherIterationModels_witness` and `grepMatcherCoreContract_witness`.
Claim: `conditional` on `GrepMatcherCoreContract`, `h_len`, `h_cap_inv`,
`h_inv`, `CapturesAtModel`, `CallbackModel`, and `h_miss`. -/
recall Matcher.try_captures_iter_at_default_missing_group0_panic {M F C E E2 : Type}
    (inst : Matcher M C E)
    (fnInst : FnMut F C (core.result.Result Bool E2))
    (CapInv : C → Prop) (Inv : Nat → F → Prop)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → core.result.Result Bool E2 × F)
    (h_core : GrepMatcherCoreContract)
    (h_len : haystack.val.length < Usize.max)
    (h_cap_inv : CapInv caps)
    (h_inv : Inv pos.val matched)
    (h_cap : CapturesAtModel inst self haystack CapInv capFn firstMatchFn)
    (h_cb : CallbackModel fnInst Inv
      (fun cursor c m =>
        CapInv c ∧ firstMatchFn c = some m ∧ cursor ≤ m.start.val ∧
        MatchInBounds m haystack.val.length)
      resBoolContinue cbFn)
    (h_miss : tryCapturesIterOutcome haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none = .MissingGroup0) :
    Matcher.try_captures_iter_at.default inst fnInst self haystack pos caps matched =
      fail .panic

/-- **Spec theorem for `grep_matcher::Matcher::try_captures_iter` (default)**

Delegates to `try_captures_iter_at` with initial search cursor `0`.
Claim: `conditional` on `h_iter_at`. -/
recall Matcher.try_captures_iter_default_spec {M F C E E2 : Type}
    (inst : Matcher M C E)
    (fnInst : FnMut F C (core.result.Result Bool E2))
    (self : M) (haystack : Slice U8) (caps : C) (matched : F)
    (P : core.result.Result (core.result.Result Unit E2) E → C → Prop)
    (h_iter_at :
      inst.try_captures_iter_at fnInst self haystack 0#usize caps matched ⦃
        ((r, c) : core.result.Result (core.result.Result Unit E2) E × C) => P r c ⦄) :
    Matcher.try_captures_iter.default inst fnInst self haystack caps matched ⦃
      ((r, c) : core.result.Result (core.result.Result Unit E2) E × C) => P r c ⦄

/-- **Spec theorem for `grep_matcher::Matcher::find_iter_at` (default)**

`opaque-passthrough`: forwards directly to the opaque extraction declaration
`Matcher.find_iter_at.default` (`opaque-014-grep_matcher-matcher-find_iter_at`),
assuming `MatcherFindIterAtContract` (conditioned on `TryFindIterAtDispatchModel`
at Rust's `E2 := Unit` specialization so overriding `try_find_iter_at`
implementations are respected); no additional translated glue exists.
Returning implementation witness: `matcherFindIterAtModel_witness`.
Claim: `conditional` on `MatcherFindIterAtContract`, `h_len`, `h_inv`,
`TryFindIterAtDispatchModel`, and `CallbackModel`. -/
recall Matcher.find_iter_at_default_spec {M F C E : Type}
    (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
    (Inv : Nat → F → Prop)
    (self : M) (haystack : Slice U8) (pos : Usize) (matched : F)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → Bool × F)
    (h_opaque : MatcherFindIterAtContract)
    (h_len : haystack.val.length < Usize.max)
    (h_inv : Inv pos.val matched)
    (h_disp : TryFindIterAtDispatchModel inst self haystack pos findFn)
    (h_cb : CallbackModel fnInst Inv
      (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m haystack.val.length)
      id cbFn) :
    Matcher.find_iter_at.default inst fnInst self haystack pos matched ⦃
      (res : core.result.Result Unit E) =>
      match res with
      | .Ok () => findIterSpec haystack.val.length findFn cbFn matched pos.val none = .Ok ()
      | .Err e => findIterSpec haystack.val.length findFn cbFn matched pos.val none = .Err e ⦄

/-- **Spec theorem for `grep_matcher::Matcher::find_iter` (default)**

Delegates to `find_iter_at` with initial search cursor `0` (inherits
`opaque-014-grep_matcher-matcher-find_iter_at` when `inst.find_iter_at` uses
the trait default).
Claim: `conditional` on `h_iter_at`. -/
recall Matcher.find_iter_default_spec {M F C E : Type}
    (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
    (self : M) (haystack : Slice U8) (matched : F)
    (P : core.result.Result Unit E → Prop)
    (h_iter_at : inst.find_iter_at fnInst self haystack 0#usize matched ⦃
      (r : core.result.Result Unit E) => P r ⦄) :
    Matcher.find_iter.default inst fnInst self haystack matched ⦃
      (r : core.result.Result Unit E) => P r ⦄

/-- **Spec theorem for `grep_matcher::Matcher::captures_iter_at` (default)**

`opaque-passthrough`: forwards directly to the opaque extraction declaration
`Matcher.captures_iter_at.default`
(`opaque-015-grep_matcher-matcher-captures_iter_at`), assuming
`MatcherCapturesIterAtContract` (conditioned on `TryCapturesIterAtDispatchModel`
at Rust's `E2 := Unit` specialization so overriding `try_captures_iter_at`
implementations are respected); no additional translated glue exists.
Returning implementation witness: `matcherCapturesIterAtModel_witness`.
Claim: `conditional` on `MatcherCapturesIterAtContract`, `h_len`, `h_cap_inv`,
`h_inv`, `TryCapturesIterAtDispatchModel`, `CallbackModel`, and `h_exp`. -/
recall Matcher.captures_iter_at_default_spec {M F C E : Type}
    (inst : Matcher M C E) (fnInst : FnMut F C Bool)
    (CapInv : C → Prop) (Inv : Nat → F → Prop)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F)
    (expected : core.result.Result Unit E × C)
    (h_opaque : MatcherCapturesIterAtContract)
    (h_len : haystack.val.length < Usize.max)
    (h_cap_inv : CapInv caps)
    (h_inv : Inv pos.val matched)
    (h_disp : TryCapturesIterAtDispatchModel inst self haystack pos CapInv capFn firstMatchFn)
    (h_cb : CallbackModel fnInst Inv
      (fun cursor c m =>
        CapInv c ∧ firstMatchFn c = some m ∧ cursor ≤ m.start.val ∧
        MatchInBounds m haystack.val.length)
      id cbFn)
    (h_exp : capturesIterSpec haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none = some expected) :
    Matcher.captures_iter_at.default inst fnInst self haystack pos caps matched ⦃
      ((res, caps') : core.result.Result Unit E × C) =>
      match res with
      | .Ok () => expected = (.Ok (), caps')
      | .Err e => expected = (.Err e, caps') ⦄

/-- **Spec theorem for `grep_matcher::Matcher::captures_iter` (default)**

Delegates to `captures_iter_at` with initial search cursor `0` (inherits
`opaque-015-grep_matcher-matcher-captures_iter_at` when `inst.captures_iter_at`
uses the trait default).
Claim: `conditional` on `h_iter_at`. -/
recall Matcher.captures_iter_default_spec {M F C E : Type}
    (inst : Matcher M C E) (fnInst : FnMut F C Bool)
    (self : M) (haystack : Slice U8) (caps : C) (matched : F)
    (P : core.result.Result Unit E → C → Prop)
    (h_iter_at :
      inst.captures_iter_at fnInst self haystack 0#usize caps matched ⦃
        ((r, c) : core.result.Result Unit E × C) => P r c ⦄) :
    Matcher.captures_iter.default inst fnInst self haystack caps matched ⦃
      ((r, c) : core.result.Result Unit E × C) => P r c ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_matcher.Match.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.new_spec

/--
info: 'grep_matcher.Match.new_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.new_panic

/--
info: 'grep_matcher.Match.zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.zero_spec

/--
info: 'grep_matcher.Match.impl.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.impl.start_spec

/--
info: 'grep_matcher.Match.impl.end_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.impl.end_spec

/--
info: 'grep_matcher.Match.with_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.with_start_spec

/--
info: 'grep_matcher.Match.with_start_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.with_start_panic

/--
info: 'grep_matcher.Match.with_end_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.with_end_spec

/--
info: 'grep_matcher.Match.with_end_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.with_end_panic

/--
info: 'grep_matcher.Match.offset_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.offset_spec

/--
info: 'grep_matcher.Match.offset_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.offset_overflow

/--
info: 'grep_matcher.Match.len_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.len_spec

/--
info: 'grep_matcher.Match.len_underflow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Match.len_underflow

/--
info: 'grep_matcher.Match.is_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.is_empty_spec

/--
info: 'grep_matcher.Match.eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Match.eq_spec

/--
info: 'grep_matcher.SliceU8.index_match_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SliceU8.index_match_spec

/--
info: 'grep_matcher.SliceU8.index_match_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SliceU8.index_match_panic

/--
info: 'grep_matcher.SliceU8.index_mut_match_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SliceU8.index_mut_match_spec

/--
info: 'grep_matcher.SliceU8.index_mut_match_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SliceU8.index_mut_match_panic

/--
info: 'grep_matcher.Str.index_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CoreOpsIndexIndex.index,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut]
-/
#guard_msgs in
#print axioms Str.index_match_spec

/--
info: 'grep_matcher.Str.index_match_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CoreOpsIndexIndex.index,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut]
-/
#guard_msgs in
#print axioms Str.index_match_panic

/--
info: 'grep_matcher.LineTerminator.byte_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LineTerminator.byte_spec

/--
info: 'grep_matcher.LineTerminator.crlf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LineTerminator.crlf_spec

/--
info: 'grep_matcher.LineTerminator.is_crlf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LineTerminator.is_crlf_spec

/--
info: 'grep_matcher.LineTerminator.as_byte_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LineTerminator.as_byte_spec

/--
info: 'grep_matcher.LineTerminator.as_bytes_crlf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.slice.raw.from_ref]
-/
#guard_msgs in
#print axioms LineTerminator.as_bytes_crlf_spec

/--
info: 'grep_matcher.LineTerminator.as_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.slice.Slice.last,
 core.slice.raw.from_ref,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
-/
#guard_msgs in
#print axioms LineTerminator.as_bytes_spec

/--
info: 'grep_matcher.LineTerminator.is_suffix_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.slice.Slice.last,
 core.slice.raw.from_ref,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
-/
#guard_msgs in
#print axioms LineTerminator.is_suffix_spec

/--
info: 'grep_matcher.LineTerminator.default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LineTerminator.default_spec

/--
info: 'grep_matcher.LineTerminator.eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LineTerminator.eq_spec

/--
info: 'grep_matcher.ByteSet.empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ByteSet.empty_spec

/--
info: 'grep_matcher.ByteSet.full_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ByteSet.full_spec

/--
info: 'grep_matcher.ByteSet.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ByteSet.contains_spec

/--
info: 'grep_matcher.ByteSet.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ByteSet.add_spec

/--
info: 'grep_matcher.ByteSet.add_all_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ByteSet.add_all_spec

/--
info: 'grep_matcher.ByteSet.remove_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ByteSet.remove_spec

/--
info: 'grep_matcher.ByteSet.remove_all_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ByteSet.remove_all_spec

/--
info: 'grep_matcher.NoCaptures.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NoCaptures.new_spec

/--
info: 'grep_matcher.NoCaptures.len_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NoCaptures.len_spec

/--
info: 'grep_matcher.NoCaptures.get_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NoCaptures.get_spec

/--
info: 'grep_matcher.NoCaptures.as_match_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 memchr_1.memchr.memchr,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms NoCaptures.as_match_panic

/--
info: 'grep_matcher.NoCaptures.is_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 memchr_1.memchr.memchr,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms NoCaptures.is_empty_spec

/--
info: 'grep_matcher.Captures.as_match_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Captures.as_match_default_spec

/--
info: 'grep_matcher.Captures.as_match_default_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Captures.as_match_default_panic

/--
info: 'grep_matcher.Captures.is_empty_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Captures.is_empty_default_spec

/--
info: 'grep_matcher.Captures.interpolate_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 memchr_1.memchr.memchr,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.slice.Slice.last,
 core.slice.raw.from_ref,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms Captures.interpolate_default_spec

/--
info: 'grep_matcher.Captures.interpolate_default_oob_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 memchr_1.memchr.memchr,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.slice.Slice.last,
 core.slice.raw.from_ref,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms Captures.interpolate_default_oob_panic

/--
info: 'grep_matcher.NoError.description_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NoError.description_spec

/--
info: 'grep_matcher.NoError.eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NoError.eq_spec

/--
info: 'grep_matcher.NoError.display_panic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms NoError.display_panic

/--
info: 'grep_matcher.NoError.into_io_error_panic' depends on axioms: [propext, Quot.sound, core.io.error.Error]
-/
#guard_msgs in
#print axioms NoError.into_io_error_panic

/--
info: 'grep_matcher.Matcher.capture_count_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.capture_count_default_spec

/--
info: 'grep_matcher.Matcher.capture_index_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.capture_index_default_spec

/--
info: 'grep_matcher.Matcher.captures_at_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.captures_at_default_spec

/--
info: 'grep_matcher.Matcher.non_matching_bytes_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.non_matching_bytes_default_spec

/--
info: 'grep_matcher.Matcher.line_terminator_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.line_terminator_default_spec

/--
info: 'grep_matcher.Matcher.find_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.find_default_spec

/--
info: 'grep_matcher.Matcher.captures_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.captures_default_spec

/--
info: 'grep_matcher.Matcher.shortest_match_at_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.shortest_match_at_default_spec

/--
info: 'grep_matcher.Matcher.shortest_match_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.shortest_match_default_spec

/--
info: 'grep_matcher.Matcher.is_match_at_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.is_match_at_default_spec

/--
info: 'grep_matcher.Matcher.is_match_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.is_match_default_spec

/--
info: 'grep_matcher.Matcher.find_candidate_line_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.find_candidate_line_default_spec

/--
info: 'grep_matcher.Matcher.try_find_iter_at_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.slice.Slice.last,
 core.slice.raw.from_ref,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
-/
#guard_msgs in
#print axioms Matcher.try_find_iter_at_default_spec

/--
info: 'grep_matcher.Matcher.try_find_iter_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.try_find_iter_default_spec

/--
info: 'grep_matcher.Matcher.try_captures_iter_at_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.slice.Slice.last,
 core.slice.raw.from_ref,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
-/
#guard_msgs in
#print axioms Matcher.try_captures_iter_at_default_spec

/--
info: 'grep_matcher.Matcher.try_captures_iter_at_default_missing_group0_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
 core.num.error.ParseIntError,
 core.option.Option.map_or,
 core.slice.Slice.last,
 core.slice.raw.from_ref,
 core.str.Str.parse,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
-/
#guard_msgs in
#print axioms Matcher.try_captures_iter_at_default_missing_group0_panic

/--
info: 'grep_matcher.Matcher.try_captures_iter_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.try_captures_iter_default_spec

/--
info: 'grep_matcher.Matcher.find_iter_at_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Matcher.find_iter_at.default]
-/
#guard_msgs in
#print axioms Matcher.find_iter_at_default_spec

/--
info: 'grep_matcher.Matcher.find_iter_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.find_iter_default_spec

/--
info: 'grep_matcher.Matcher.captures_iter_at_default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Matcher.captures_iter_at.default]
-/
#guard_msgs in
#print axioms Matcher.captures_iter_at_default_spec

/--
info: 'grep_matcher.Matcher.captures_iter_default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matcher.captures_iter_default_spec

-- === End axiom guards ===

end grep_matcher
