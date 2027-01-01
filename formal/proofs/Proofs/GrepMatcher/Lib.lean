import Aeneas
import Ripgrep.Extraction.GrepMatcher.GrepMatcher
import Specs.Defs.ExternalContracts
import Specs.Defs.GrepMatcher

/-!
# Specifications for `grep_matcher` (`Proofs.GrepMatcher.Lib`)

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
@[step]
theorem Match.new_spec (start «end» : Usize) (h_order : start.val ≤ «end».val) :
    Match.new start «end» ⦃ (m : Match) =>
      m.start = start ∧ m.end = «end» ∧ MatchValid m ⦄ := by
  unfold Match.new
  step*
  exact h_order

/-- `Match::new` panics via `assert!(start <= end)` (extracted as `massert`,
yielding `fail .assertionFailure`) when `start > end`.
Claim: `conditional` on `h_bad`. -/
theorem Match.new_panic (start «end» : Usize) (h_bad : «end».val < start.val) :
    Match.new start «end» = fail .assertionFailure := by
  unfold Match.new massert
  have hnot : ¬ (start ≤ «end») := by scalar_tac
  simp [hnot]

/-- **Spec theorem for `grep_matcher::Match::zero`**

Constructs an empty `Match` at `[offset, offset)`.
Claim: `exact`. -/
@[step]
theorem Match.zero_spec (offset : Usize) :
    Match.zero offset ⦃ (m : Match) =>
      m.start = offset ∧ m.end = offset ∧ MatchValid m ⦄ := by
  unfold Match.zero
  simp [MatchValid]

/-- **Spec theorem for `grep_matcher::Match::start`**

Returns the start byte offset of a `Match`.
Claim: `exact`. -/
@[step]
theorem Match.impl.start_spec (self : Match) :
    Match.impl.start self ⦃ (res : Usize) => res = self.start ⦄ := by
  unfold Match.impl.start
  simp

/-- **Spec theorem for `grep_matcher::Match::end`**

Returns the end byte offset of a `Match`.
Claim: `exact`. -/
@[step]
theorem Match.impl.end_spec (self : Match) :
    Match.impl.end self ⦃ (res : Usize) => res = self.end ⦄ := by
  unfold Match.impl.end
  simp

/-- **Spec theorem for `grep_matcher::Match::with_start`**

Returns a `Match` with updated `start` when `start ≤ self.end`.
Claim: `conditional` on `h_order`. -/
@[step]
theorem Match.with_start_spec (self : Match) (start : Usize)
    (h_order : start.val ≤ self.end.val) :
    Match.with_start self start ⦃ (m : Match) =>
      m.start = start ∧ m.end = self.end ∧ MatchValid m ⦄ := by
  unfold Match.with_start
  have hle : start ≤ self.end := by scalar_tac
  simp [hle, MatchValid, h_order]

/-- `Match::with_start` panics when `start > self.end`.
Claim: `conditional` on `h_bad`. -/
theorem Match.with_start_panic (self : Match) (start : Usize)
    (h_bad : self.end.val < start.val) :
    Match.with_start self start = fail .panic := by
  unfold Match.with_start
  have hnot : ¬ (start ≤ self.end) := by scalar_tac
  simp [hnot, core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
    core.fmt.rt.Argument, core.fmt.Arguments]

/-- **Spec theorem for `grep_matcher::Match::with_end`**

Returns a `Match` with updated `end` when `self.start ≤ end`.
Claim: `conditional` on `h_order`. -/
@[step]
theorem Match.with_end_spec (self : Match) («end» : Usize)
    (h_order : self.start.val ≤ «end».val) :
    Match.with_end self «end» ⦃ (m : Match) =>
      m.start = self.start ∧ m.end = «end» ∧ MatchValid m ⦄ := by
  unfold Match.with_end
  have hle : self.start ≤ «end» := by scalar_tac
  simp [hle, MatchValid, h_order]

/-- `Match::with_end` panics when `self.start > end`.
Claim: `conditional` on `h_bad`. -/
theorem Match.with_end_panic (self : Match) («end» : Usize)
    (h_bad : «end».val < self.start.val) :
    Match.with_end self «end» = fail .panic := by
  unfold Match.with_end
  have hnot : ¬ (self.start ≤ «end») := by scalar_tac
  simp [hnot, core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
    core.fmt.rt.Argument, core.fmt.Arguments]

/-- **Spec theorem for `grep_matcher::Match::offset`**

Shifts both `start` and `end` by `amount` when neither addition overflows
`usize`, preserving `MatchValid`.
Claim: `conditional` on `h_start` and `h_end`. -/
@[step]
theorem Match.offset_spec (self : Match) (amount : Usize)
    (h_start : self.start.val + amount.val ≤ Usize.max)
    (h_end : self.end.val + amount.val ≤ Usize.max) :
    Match.offset self amount ⦃ (m : Match) =>
      m.start.val = self.start.val + amount.val ∧
      m.end.val = self.end.val + amount.val ∧
      (MatchValid self → MatchValid m) ⦄ := by
  unfold Match.offset
  step as ⟨o, ho⟩
  cases ho_eq : o
  · rw [ho_eq] at ho
    scalar_tac
  · rw [ho_eq] at ho
    step as ⟨i, hi⟩
    step as ⟨o1, ho1⟩
    cases ho1_eq : o1
    · rw [ho1_eq] at ho1
      scalar_tac
    · rw [ho1_eq] at ho1
      step as ⟨i1, hi1⟩
      dsimp only at ho ho1
      injection hi with hval
      injection hi1 with hval1
      subst hval
      subst hval1
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      intro hv
      unfold MatchValid at hv ⊢
      scalar_tac

/-- `Match::offset` panics (via `checked_add(..).unwrap()`) when either endpoint
addition overflows `usize`.
Claim: `conditional` on `h_ovf`. -/
theorem Match.offset_overflow (self : Match) (amount : Usize)
    (h_ovf : Usize.max < self.start.val + amount.val ∨
      Usize.max < self.end.val + amount.val) :
    Match.offset self amount = fail .panic := by
  have checked_none : ∀ a b : Usize, Usize.max < a.val + b.val →
      Usize.checked_add a b = none := by
    intro a b hgt
    unfold Usize.checked_add core.num.checked_add_UScalar
    have hfail : a + b = fail .integerOverflow := by
      change UScalar.add a b = fail .integerOverflow
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
      have hnot : ¬ (a.val + b.val < 2 ^ System.Platform.numBits) := by scalar_tac
      simp [hnot]
    rw [hfail]
    rfl
  unfold Match.offset
  cases h_ovf
  · rename_i hs
    rw [checked_none self.start amount hs]
    simp [lift, core.option.Option.unwrap, bind_ok, bind_fail]
  · rename_i he
    cases hs : Usize.checked_add self.start amount
    · simp [lift, core.option.Option.unwrap, bind_ok, bind_fail]
    · rw [checked_none self.end amount he]
      simp [lift, core.option.Option.unwrap, bind_ok, bind_fail]

/-- **Spec theorem for `grep_matcher::Match::len`**

Returns `self.end - self.start` for a valid `Match`.
Claim: `conditional` on `h_valid`. -/
@[step]
theorem Match.len_spec (self : Match) (h_valid : MatchValid self) :
    Match.len self ⦃ (n : Usize) => n.val = self.end.val - self.start.val ⦄ := by
  unfold Match.len
  unfold MatchValid at h_valid
  step*

/-- `Match::len` overflows on subtraction when `self.end < self.start`.
Claim: `conditional` on `h_bad`. -/
theorem Match.len_underflow (self : Match) (h_bad : self.end.val < self.start.val) :
    Match.len self = fail .integerOverflow := by
  unfold Match.len
  change UScalar.sub self.end self.start = fail .integerOverflow
  unfold UScalar.sub
  split
  · rename_i hle
    scalar_tac
  · rfl

/-- **Spec theorem for `grep_matcher::Match::is_empty`**

Returns `true` iff `self.start = self.end` for a valid `Match`.
Claim: `conditional` on `h_valid`. -/
@[step]
theorem Match.is_empty_spec (self : Match) (h_valid : MatchValid self) :
    Match.is_empty self ⦃ (b : Bool) => b = decide (self.start = self.end) ⦄ := by
  unfold Match.is_empty
  step with Match.len_spec as ⟨n, hn⟩
  unfold MatchValid at h_valid
  by_cases h : self.start = self.end
  · have hval : self.start.val = self.end.val := congrArg (·.val) h
    have hn0 : n = 0#usize := by scalar_tac
    simp [h, hn0]
  · have hne : n ≠ 0#usize := by scalar_tac
    simp [h, hne]

/-- **Spec theorem for `<Match as PartialEq>::eq`**

Tests structural equality on `(start, end)`.
Claim: `exact`. -/
@[step]
theorem Match.eq_spec (self other : Match) :
    CoreCmpPartialEqMatch.eq self other ⦃ (b : Bool) => b = true ↔ self = other ⦄ := by
  unfold CoreCmpPartialEqMatch.eq
  cases self
  cases other
  split
  · rename_i h; dsimp only at h; simp [h]
  · rename_i h; dsimp only at h; simp [h]

/-- **Spec theorem for `<[u8] as Index<Match>>::index`**

Returns the subslice `self[index.start..index.end]` when `index` is valid and
within `self.length`.
Claim: `conditional` on `h_bounds`. -/
@[step]
theorem SliceU8.index_match_spec (self : Slice U8) (index : Match)
    (h_bounds : MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMatchSliceU8.index self index ⦃ (sub : Slice U8) =>
      sub.val = sliceRange self.val index.start.val index.end.val ⦄ := by
  unfold CoreOpsIndexIndexMatchSliceU8.index
  have h1 : index.start.val ≤ index.end.val := h_bounds.1
  have h2 : index.end.val ≤ self.val.length := h_bounds.2
  step*

/-- `<[u8] as Index<Match>>::index` panics when `index` is reversed or out of
bounds for `self`.
Claim: `conditional` on `h_bad`. -/
theorem SliceU8.index_match_panic (self : Slice U8) (index : Match)
    (h_bad : ¬ MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMatchSliceU8.index self index = fail .panic := by
  unfold CoreOpsIndexIndexMatchSliceU8.index
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hnot : ¬ (index.start.val ≤ index.end.val ∧ index.end.val ≤ self.val.length) := h_bad
  by_cases h1 : index.start.val ≤ index.end.val
  · have h2 : ¬ (index.end.val ≤ self.val.length) := fun h2 => hnot ⟨h1, h2⟩
    have hlt : ¬ (index.end.val ≤ self.length) := h2
    simp [h1, hlt]
  · simp [h1]

/-- **Spec theorem for `<[u8] as IndexMut<Match>>::index_mut`**

Returns the mutable subslice `self[index.start..index.end]` and a write-back
continuation that splices any equal-length replacement slice into `[start, end)`.
Claim: `conditional` on `h_bounds`. -/
@[step]
theorem SliceU8.index_mut_match_spec (self : Slice U8) (index : Match)
    (h_bounds : MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMutMatchSliceU8.index_mut self index ⦃
      ((sub, back) : Slice U8 × (Slice U8 → Slice U8)) =>
      sub.val = sliceRange self.val index.start.val index.end.val ∧
      ∀ (s' : Slice U8), s'.val.length = sub.val.length →
        (back s').val =
          self.val.take index.start.val ++ s'.val ++ self.val.drop index.end.val ⦄ := by
  unfold CoreOpsIndexIndexMutMatchSliceU8.index_mut
  have h1 : index.start.val ≤ index.end.val := h_bounds.1
  have h2 : index.end.val ≤ self.val.length := h_bounds.2
  step as ⟨p, hsub, hlen_sub, hback⟩
  refine ⟨by agrind, ?_⟩
  intro s' hs'
  have hlen : s'.val.length = index.end.val - index.start.val := by
    rw [hs']
    agrind
  have hupd : (p.2 s').val = List.setSlice! self.val index.start.val s'.val := by
    rw [hback s']
    simp_lists
  rw [hupd]
  apply List.ext_getElem
  · simp_lists [hlen, h1, h2]; scalar_tac
  · intro i hi1 hi2
    have hmin : min index.start.val self.val.length = index.start.val :=
      Nat.min_eq_left (Nat.le_trans h1 h2)
    simp_lists [hlen, h1, h2]
    by_cases hlt1 : i < index.start.val
    · simp_lists [hlt1]
    · by_cases hlt2 : i < index.end.val
      · simp_lists [hlt1, hlt2, hlen, h1, h2]
        simp [hmin]
      · simp_lists [hlt1, hlt2, hlen, h1, h2]
        have heq2 : index.end.val + (i - (index.start.val + (index.end.val - index.start.val))) = i := by
          scalar_tac
        simp [hmin, hlen, heq2]

/-- `<[u8] as IndexMut<Match>>::index_mut` panics when `index` is reversed or out
of bounds for `self`.
Claim: `conditional` on `h_bad`. -/
theorem SliceU8.index_mut_match_panic (self : Slice U8) (index : Match)
    (h_bad : ¬ MatchInBounds index self.val.length) :
    CoreOpsIndexIndexMutMatchSliceU8.index_mut self index = fail .panic := by
  unfold CoreOpsIndexIndexMutMatchSliceU8.index_mut
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  have hnot : ¬ (index.start.val ≤ index.end.val ∧ index.end.val ≤ self.val.length) := h_bad
  by_cases h1 : index.start.val ≤ index.end.val
  · have h2 : ¬ (index.end.val ≤ self.val.length) := fun h2 => hnot ⟨h1, h2⟩
    have hlt : ¬ (index.end.val ≤ self.length) := h2
    simp [h1, hlt]
  · simp [h1]

/-- **Spec theorem for `<str as Index<Match>>::index`**

`opaque-passthrough`: constructs `Range { start := index.start, end := index.end }`
and forwards to the external declaration `CoreOpsIndexIndex.index`
(`ext-grep_matcher-Str`), assuming `GrepMatcherStrIndexRangeContract`; the
proved glue transfers `MatchInBounds` and UTF-8 boundary hypotheses to
`StrRangeValid`.
Claim: `conditional` on `GrepMatcherStrIndexRangeContract`, `h_bounds`,
`h_bstart`, and `h_bend`. -/
@[step]
theorem Str.index_match_spec (self : Str) (index : Match)
    (h_str_idx : GrepMatcherStrIndexRangeContract)
    (h_bounds : MatchInBounds index self.val.length)
    (h_bstart : isUtf8Boundary self index.start.val)
    (h_bend : isUtf8Boundary self index.end.val) :
    CoreOpsIndexIndexMatchStr.index self index ⦃ (sub : Str) =>
      sub.val = sliceRange self.val index.start.val index.end.val ⦄ := by
  unfold CoreOpsIndexIndexMatchStr.index
  exact h_str_idx.1 self { start := index.start, «end» := index.end }
    ⟨h_bounds.1, h_bounds.2, h_bstart, h_bend⟩

/-- `<str as Index<Match>>::index` panics on reversed, out-of-bounds, or
non-UTF-8-boundary ranges.
`opaque-passthrough`: forwards to `CoreOpsIndexIndex.index`
(`ext-grep_matcher-Str`) under `GrepMatcherStrIndexRangeContract`.
Claim: `conditional` on `GrepMatcherStrIndexRangeContract` and `h_bad`. -/
theorem Str.index_match_panic (self : Str) (index : Match)
    (h_str_idx : GrepMatcherStrIndexRangeContract)
    (h_bad : ¬ StrRangeValid self { start := index.start, «end» := index.end }) :
    CoreOpsIndexIndexMatchStr.index self index = fail .panic := by
  unfold CoreOpsIndexIndexMatchStr.index
  exact h_str_idx.2 self { start := index.start, «end» := index.end } h_bad

/-! ## `LineTerminator` -/

/-- **Spec theorem for `grep_matcher::LineTerminator::byte`**

Constructs a single-byte line terminator.
Claim: `exact`. -/
@[step]
theorem LineTerminator.byte_spec (byte : U8) :
    LineTerminator.byte byte ⦃ (lt : LineTerminator) => lt = .Byte byte ⦄ := by
  unfold LineTerminator.byte
  simp

/-- **Spec theorem for `grep_matcher::LineTerminator::crlf`**

Constructs the CRLF (`\r\n`) line terminator.
Claim: `exact`. -/
@[step]
theorem LineTerminator.crlf_spec :
    LineTerminator.crlf ⦃ (lt : LineTerminator) => lt = .CRLF ⦄ := by
  unfold LineTerminator.crlf
  simp

/-- **Spec theorem for `grep_matcher::LineTerminator::is_crlf`**

Returns `true` iff the line terminator is `CRLF`.
Claim: `exact`. -/
@[step]
theorem LineTerminator.is_crlf_spec (self : LineTerminator) :
    LineTerminator.is_crlf self ⦃ (b : Bool) => b = true ↔ self = .CRLF ⦄ := by
  unfold LineTerminator.is_crlf
  unfold LineTerminatorImp.Insts.CoreCmpPartialEqLineTerminatorImp.eq
  cases self
  · rename_i b
    have hne : (LineTerminatorImp.Byte b).read_discriminant ≠
        LineTerminatorImp.CRLF.read_discriminant := by
      unfold LineTerminatorImp.read_discriminant; dsimp only
      intro h; have := congrArg (·.val) h; scalar_tac
    simp [hne]
  · simp

/-- **Spec theorem for `grep_matcher::LineTerminator::as_byte`**

Returns `b` for `Byte b`, and `10` (`\n`) for `CRLF`.
Claim: `exact`. -/
@[step]
theorem LineTerminator.as_byte_spec (self : LineTerminator) :
    LineTerminator.as_byte self ⦃ (b : U8) => b = lineTermByte self ⦄ := by
  unfold LineTerminator.as_byte lineTermByte
  cases self
  · simp
  · simp

/-- Exact specialization of `LineTerminator::as_bytes` for `CRLF`: returns
`[13, 10]` (`\r\n`) unconditionally without invoking `raw.from_ref`.
Claim: `exact`. -/
theorem LineTerminator.as_bytes_crlf_spec :
    LineTerminator.as_bytes .CRLF ⦃ (s : Slice U8) => s.val = [13#u8, 10#u8] ⦄ := by
  unfold LineTerminator.as_bytes
  simp

/-- **Spec theorem for `grep_matcher::LineTerminator::as_bytes`**

Returns `[b]` for `Byte b` and `[13, 10]` for `CRLF`.
Claim: `conditional` on `GrepMatcherCoreContract` (`ext-grep_matcher-core`). -/
@[step]
theorem LineTerminator.as_bytes_spec (self : LineTerminator)
    (h_core : GrepMatcherCoreContract) :
    LineTerminator.as_bytes self ⦃ (s : Slice U8) => s.val = lineTermBytes self ⦄ := by
  unfold LineTerminator.as_bytes lineTermBytes
  cases self
  · rename_i b
    exact h_core.2.1 b
  · simp

/-- **Spec theorem for `grep_matcher::LineTerminator::is_suffix`**

Returns `true` iff `slice` is non-empty and its last byte equals
`self.as_byte()` (note: for `CRLF`, only the trailing `\n` byte is checked).
Joint returning witness: `grepMatcherCoreContract_witness`.
Claim: `conditional` on `GrepMatcherCoreContract` (`ext-grep_matcher-core`). -/
@[step]
theorem LineTerminator.is_suffix_spec (self : LineTerminator) (slice : Slice U8)
    (h_core : GrepMatcherCoreContract) :
    LineTerminator.is_suffix self slice ⦃ (b : Bool) =>
      b = (slice.val.getLast? == some (lineTermByte self)) ⦄ := by
  unfold LineTerminator.is_suffix
  apply WP.spec_bind (h_core.1 slice)
  intro o ho
  subst ho
  apply h_core.2.2.1
    LineTerminator.is_suffix.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool
    slice.val.getLast? false self
  cases hlast : slice.val.getLast?
  · simp
  · rename_i x
    dsimp only [LineTerminator.is_suffix.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool,
      LineTerminator.is_suffix.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once]
    step with LineTerminator.as_byte_spec as ⟨tb, htb⟩
    rw [htb]
    by_cases h : x = lineTermByte self
    · simp [h]
    · simp [h]

/-- **Spec theorem for `<LineTerminator as Default>::default`**

Returns the default `\n` (`10`) single-byte line terminator.
Claim: `exact`. -/
@[step]
theorem LineTerminator.default_spec :
    CoreDefaultDefault.default ⦃ (lt : LineTerminator) => lt = .Byte 10#u8 ⦄ := by
  unfold CoreDefaultDefault.default LineTerminator.byte
  simp

/-- **Spec theorem for `<LineTerminator as PartialEq>::eq`**

Tests structural equality on `LineTerminator`.
Claim: `exact`. -/
@[step]
theorem LineTerminator.eq_spec (self other : LineTerminator) :
    CoreCmpPartialEqLineTerminator.eq self other ⦃ (b : Bool) =>
      b = true ↔ self = other ⦄ := by
  unfold CoreCmpPartialEqLineTerminator.eq
  unfold LineTerminatorImp.Insts.CoreCmpPartialEqLineTerminatorImp.eq
  cases self
  · rename_i b1
    cases other
    · rename_i b2
      have heq : (LineTerminatorImp.Byte b1).read_discriminant =
          (LineTerminatorImp.Byte b2).read_discriminant := rfl
      simp [heq, core.cmp.impls.PartialEqU8.eq, lift]
    · have hne : (LineTerminatorImp.Byte b1).read_discriminant ≠
          LineTerminatorImp.CRLF.read_discriminant := by
        unfold LineTerminatorImp.read_discriminant; dsimp only
        intro h; have := congrArg (·.val) h; scalar_tac
      simp [hne]
  · cases other
    · rename_i b2
      have hne : LineTerminatorImp.CRLF.read_discriminant ≠
          (LineTerminatorImp.Byte b2).read_discriminant := by
        unfold LineTerminatorImp.read_discriminant; dsimp only
        intro h; have := congrArg (·.val) h; scalar_tac
      simp [hne]
    · simp

/-! ## `ByteSet` -/

private theorem bitvec64_getLsbD_shl_one (k j : Nat) (hk : k < 64) (hj : j < 64) :
    ((1#64) <<< k).getLsbD j = decide (j = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hle : j < k
  · have hne : j ≠ k := Nat.ne_of_lt hle
    simp [hj, hle, hne]
  · have hge : k ≤ j := Nat.le_of_not_lt hle
    simp only [hj, decide_true, Bool.true_and, hle, decide_false, Bool.not_false]
    rw [BitVec.getLsbD_one]
    by_cases heq : j = k
    · subst heq; simp
    · have hsub : j - k ≠ 0 := by scalar_tac
      simp [heq, hsub]
private theorem bitvec64_and_shl_one_pos (w : BitVec 64) (k : Nat) (hk : k < 64) :
    (0 < (w &&& ((1#64) <<< k)).toNat) ↔ w.getLsbD k = true := by
  constructor
  · intro hpos
    by_contra hfalse
    have hwf : w.getLsbD k = false := by cases hw : w.getLsbD k <;> simp_all
    have hzero : (w &&& ((1#64) <<< k)) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, bitvec64_getLsbD_shl_one k i hk hi, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp [hwf]
      · simp [hik]
    rw [hzero] at hpos
    simp at hpos
  · intro htrue
    by_contra hle
    have h0 : (w &&& ((1#64) <<< k)).toNat = 0 := by scalar_tac
    have hzero : (w &&& ((1#64) <<< k)) = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    have hbit := congrArg (fun x => x.getLsbD k) hzero
    rw [BitVec.getLsbD_and, bitvec64_getLsbD_shl_one k k hk hk, BitVec.getLsbD_zero] at hbit
    simp [htrue] at hbit
private theorem byte_eq_iff_div_mod (a b : U8) :
    a = b ↔ (a.val / 64 = b.val / 64 ∧ a.val % 64 = b.val % 64) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro ⟨hd, hm⟩
    have hval : a.val = b.val := by scalar_tac
    exact UScalar.eq_of_val_eq hval
private theorem shl_u64_u8_eq (bit : U8) (hbit : bit.val < 64) :
    (1#u64 <<< bit) = ok ⟨(1#64) <<< bit.val⟩ := by
  change UScalar.shiftLeft_UScalar 1#u64 bit = ok ⟨(1#64) <<< bit.val⟩
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  simp [hbit]
private theorem wp_spec_ok_byteSet (bs : U64 × U64 × U64 × U64) (P : ByteSet → Prop) :
    (ok bs : Result ByteSet) ⦃ P ⦄ ↔ P bs :=
  WP.spec_ok (α := ByteSet) bs
private theorem decide_or_eq (p q : Prop) [Decidable p] [Decidable q] :
    (decide p || decide q) = decide (p ∨ q) := by
  by_cases hp : p
  · simp [hp]
  · by_cases hq : q
    · simp [hp, hq]
    · simp [hp, hq]
private theorem decide_and_not_eq (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && !decide q) = decide (p ∧ ¬ q) := by
  by_cases hp : p
  · by_cases hq : q
    · simp [hp, hq]
    · simp [hp, hq]
  · simp [hp]

/-- **Spec theorem for `grep_matcher::ByteSet::empty`**

Returns a `ByteSet` containing no byte values.
Claim: `exact`. -/
@[step]
theorem ByteSet.empty_spec :
    ByteSet.empty ⦃ (bs : ByteSet) => ∀ (b : U8), byteSetMem bs b = false ⦄ := by
  unfold ByteSet.empty
  rw [wp_spec_ok_byteSet]
  intro b
  unfold byteSetMem byteSetWord
  cases hd : b.val / 64
  · simp
  · rename_i n; cases n
    · simp
    · rename_i m; cases m
      · simp
      · simp

/-- **Spec theorem for `grep_matcher::ByteSet::full`**

Returns a `ByteSet` containing every byte value `0..=255`.
Claim: `exact`. -/
@[step]
theorem ByteSet.full_spec :
    ByteSet.full ⦃ (bs : ByteSet) => ∀ (b : U8), byteSetMem bs b = true ⦄ := by
  unfold ByteSet.full
  rw [wp_spec_ok_byteSet]
  intro b
  unfold byteSetMem byteSetWord
  have hmod : b.val % 64 < 64 := by scalar_tac
  have hall : ∀ k < 64, (core.num.U64.MAX).bv.getLsbD k = true := by
    intro k hk
    have hmax : (core.num.U64.MAX).bv = BitVec.allOnes 64 := by decide
    rw [hmax, BitVec.getLsbD_allOnes]
    simp [hk]
  cases hd : b.val / 64
  · exact hall _ hmod
  · rename_i n; cases n
    · exact hall _ hmod
    · rename_i m; cases m
      · exact hall _ hmod
      · exact hall _ hmod

/-- **Spec theorem for `grep_matcher::ByteSet::contains`**

Tests whether `byte` belongs to `self`.
Claim: `exact`. -/
@[step]
theorem ByteSet.contains_spec (self : ByteSet) (byte : U8) :
    ByteSet.contains self byte ⦃ (res : Bool) => res = byteSetMem self byte ⦄ := by
  unfold ByteSet.contains
  revert self
  dsimp only [ByteSet, BitSet]
  rintro ⟨w0, w1, w2, w3⟩
  step as ⟨bucket, hbucket⟩
  step as ⟨bit, hbit⟩
  have hbit_lt : bit.val < 64 := by scalar_tac
  have hbit_eq : bit.val = byte.val % 64 := by scalar_tac
  have hdiv_eq : bucket.val = byte.val / 64 := by scalar_tac
  have finish : ∀ (w : U64), w = byteSetWord (w0, w1, w2, w3) (byte.val / 64) →
      (do
        let i1 ← 1#u64 <<< bit
        let i2 ← lift (w &&& i1)
        ok (decide (i2 > 0#u64))) ⦃ (res : Bool) => res = byteSetMem (w0, w1, w2, w3) byte ⦄ := by
    intro w hw
    rw [hw, shl_u64_u8_eq bit hbit_lt, bind_ok]
    simp only [lift, bind_ok, WP.spec_ok]
    unfold byteSetMem
    have hgt : ((byteSetWord (w0, w1, w2, w3) (byte.val / 64) &&& ⟨(1#64) <<< bit.val⟩) > 0#u64) ↔
        (0 < ((byteSetWord (w0, w1, w2, w3) (byte.val / 64)).bv &&& ((1#64) <<< (byte.val % 64))).toNat) := by
      rw [hbit_eq]
      rfl
    have hpos := hgt.trans (bitvec64_and_shl_one_pos _ (byte.val % 64) (by scalar_tac))
    cases hmem : (byteSetWord (w0, w1, w2, w3) (byte.val / 64)).bv.getLsbD (byte.val % 64)
    · simp only [decide_eq_false_iff_not]
      intro h
      have := hpos.mp h
      rw [hmem] at this
      cases this
    · simp only [decide_eq_true_eq]
      exact hpos.mpr hmem
  have hb0 : bucket.val = 0 ∨ bucket.val = 1 ∨ bucket.val = 2 ∨ bucket.val = 3 := by scalar_tac
  cases hb0
  · rename_i h0
    have hbeq : bucket = ⟨0#8⟩ := UScalar.eq_of_val_eq h0
    have hdiv : byte.val / 64 = 0 := by scalar_tac
    subst hbeq
    change (do
      let i ← ok w0
      let i1 ← 1#u64 <<< bit
      let i2 ← lift (i &&& i1)
      ok (decide (i2 > 0#u64))) ⦃ (res : Bool) => res = byteSetMem ((w0, w1, w2, w3) : ByteSet) byte ⦄
    rw [bind_ok]
    exact finish w0 (by rw [hdiv]; rfl)
  · rename_i hr; cases hr
    · rename_i h1
      have hbeq : bucket = ⟨1#8⟩ := UScalar.eq_of_val_eq h1
      have hdiv : byte.val / 64 = 1 := by scalar_tac
      subst hbeq
      change (do
        let i ← ok w1
        let i1 ← 1#u64 <<< bit
        let i2 ← lift (i &&& i1)
        ok (decide (i2 > 0#u64))) ⦃ (res : Bool) => res = byteSetMem ((w0, w1, w2, w3) : ByteSet) byte ⦄
      rw [bind_ok]
      exact finish w1 (by rw [hdiv]; rfl)
    · rename_i hr2; cases hr2
      · rename_i h2
        have hbeq : bucket = ⟨2#8⟩ := UScalar.eq_of_val_eq h2
        have hdiv : byte.val / 64 = 2 := by scalar_tac
        subst hbeq
        change (do
          let i ← ok w2
          let i1 ← 1#u64 <<< bit
          let i2 ← lift (i &&& i1)
          ok (decide (i2 > 0#u64))) ⦃ (res : Bool) => res = byteSetMem ((w0, w1, w2, w3) : ByteSet) byte ⦄
        rw [bind_ok]
        exact finish w2 (by rw [hdiv]; rfl)
      · rename_i h3
        have hbeq : bucket = ⟨3#8⟩ := UScalar.eq_of_val_eq h3
        have hdiv : byte.val / 64 = 3 := by scalar_tac
        subst hbeq
        change (do
          let i ← ok w3
          let i1 ← 1#u64 <<< bit
          let i2 ← lift (i &&& i1)
          ok (decide (i2 > 0#u64))) ⦃ (res : Bool) => res = byteSetMem ((w0, w1, w2, w3) : ByteSet) byte ⦄
        rw [bind_ok]
        exact finish w3 (by rw [hdiv]; rfl)

/-- **Spec theorem for `grep_matcher::ByteSet::add`**

Inserts `byte` into `self` without altering membership of any other byte.
Claim: `exact`. -/
@[step]
theorem ByteSet.add_spec (self : ByteSet) (byte : U8) :
    ByteSet.add self byte ⦃ (bs : ByteSet) =>
      ∀ (b : U8), byteSetMem bs b = (decide (b = byte) || byteSetMem self b) ⦄ := by
  unfold ByteSet.add
  revert self
  dsimp only [ByteSet, BitSet]
  rintro ⟨w0, w1, w2, w3⟩
  step as ⟨bucket, hbucket⟩
  step as ⟨bit, hbit⟩
  have hbit_eq : bit.val = byte.val % 64 := by scalar_tac
  have hbit_lt : bit.val < 64 := by scalar_tac
  have hdiv_eq : bucket.val = byte.val / 64 := by scalar_tac
  have hb_cases : bucket.val = 0 ∨ bucket.val = 1 ∨ bucket.val = 2 ∨ bucket.val = 3 := by scalar_tac
  cases hb_cases
  · rename_i h0
    have hbeq : bucket = ⟨0#8⟩ := UScalar.eq_of_val_eq h0
    have hdiv0 : byte.val / 64 = 0 := by scalar_tac
    subst hbeq
    change (do
      let i ← 1#u64 <<< bit
      let i5 ← lift (w0 ||| i)
      ok ((i5, w1, w2, w3) : ByteSet)) ⦃ (bs : ByteSet) =>
        ∀ (b : U8), byteSetMem bs b = (decide (b = byte) || byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
    rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
    simp only [lift, bind_ok]
    refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
    unfold byteSetMem byteSetWord
    have hbmod : b.val % 64 < 64 := by scalar_tac
    cases hbd : b.val / 64
    · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
      have heq : decide (b = byte) = decide (b.val % 64 = byte.val % 64) := by
        simp [byte_eq_iff_div_mod, hsame]
      rw [heq, hbit_eq]
      change (w0.bv ||| ((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
      rw [BitVec.getLsbD_or, bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod,
        Bool.or_comm]
      rfl
    · rename_i n
      have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
      cases n
      · simp [hne]
      · rename_i m; cases m
        · simp [hne]
        · simp [hne]
  · rename_i hr; cases hr
    · rename_i h1
      have hbeq : bucket = ⟨1#8⟩ := UScalar.eq_of_val_eq h1
      have hdiv1 : byte.val / 64 = 1 := by scalar_tac
      subst hbeq
      change (do
        let i ← 1#u64 <<< bit
        let i5 ← lift (w1 ||| i)
        ok ((w0, i5, w2, w3) : ByteSet)) ⦃ (bs : ByteSet) =>
          ∀ (b : U8), byteSetMem bs b = (decide (b = byte) || byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
      rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
      simp only [lift, bind_ok]
      refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
      unfold byteSetMem byteSetWord
      have hbmod : b.val % 64 < 64 := by scalar_tac
      cases hbd : b.val / 64
      · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
        simp [hne]
      · rename_i n; cases n
        · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
          have heq : decide (b = byte) = decide (b.val % 64 = byte.val % 64) := by
            simp [byte_eq_iff_div_mod, hsame]
          rw [heq, hbit_eq]
          change (w1.bv ||| ((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
          rw [BitVec.getLsbD_or, bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod,
            Bool.or_comm]
          rfl
        · rename_i m
          have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
          cases m
          · simp [hne]
          · simp [hne]
    · rename_i hr2; cases hr2
      · rename_i h2
        have hbeq : bucket = ⟨2#8⟩ := UScalar.eq_of_val_eq h2
        have hdiv2 : byte.val / 64 = 2 := by scalar_tac
        subst hbeq
        change (do
          let i ← 1#u64 <<< bit
          let i5 ← lift (w2 ||| i)
          ok ((w0, w1, i5, w3) : ByteSet)) ⦃ (bs : ByteSet) =>
            ∀ (b : U8), byteSetMem bs b = (decide (b = byte) || byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
        rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
        simp only [lift, bind_ok]
        refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
        unfold byteSetMem byteSetWord
        have hbmod : b.val % 64 < 64 := by scalar_tac
        cases hbd : b.val / 64
        · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
          simp [hne]
        · rename_i n; cases n
          · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
            simp [hne]
          · rename_i m; cases m
            · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
              have heq : decide (b = byte) = decide (b.val % 64 = byte.val % 64) := by
                simp [byte_eq_iff_div_mod, hsame]
              rw [heq, hbit_eq]
              change (w2.bv ||| ((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
              rw [BitVec.getLsbD_or, bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod,
                Bool.or_comm]
              rfl
            · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
              simp [hne]
      · rename_i h3
        have hbeq : bucket = ⟨3#8⟩ := UScalar.eq_of_val_eq h3
        have hdiv3 : byte.val / 64 = 3 := by scalar_tac
        subst hbeq
        change (do
          let i ← 1#u64 <<< bit
          let i5 ← lift (w3 ||| i)
          ok ((w0, w1, w2, i5) : ByteSet)) ⦃ (bs : ByteSet) =>
            ∀ (b : U8), byteSetMem bs b = (decide (b = byte) || byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
        rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
        simp only [lift, bind_ok]
        refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
        unfold byteSetMem byteSetWord
        have hbmod : b.val % 64 < 64 := by scalar_tac
        cases hbd : b.val / 64
        · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
          simp [hne]
        · rename_i n; cases n
          · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
            simp [hne]
          · rename_i m; cases m
            · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
              simp [hne]
            · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
              have heq : decide (b = byte) = decide (b.val % 64 = byte.val % 64) := by
                simp [byte_eq_iff_div_mod, hsame]
              rw [heq, hbit_eq]
              change (w3.bv ||| ((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
              rw [BitVec.getLsbD_or, bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod,
                Bool.or_comm]
              rfl

/-- **Spec theorem for `grep_matcher::ByteSet::add_all`**

Inserts every byte in the inclusive range `[start, end]` (no-op when
`start > end`, handles `end = 255` without overflow).
Claim: `exact`. -/
@[step]
theorem ByteSet.add_all_spec (self : ByteSet) (start «end» : U8) :
    ByteSet.add_all self start «end» ⦃ (bs : ByteSet) =>
      ∀ (b : U8),
        byteSetMem bs b =
          (decide (start.val ≤ b.val ∧ b.val ≤ «end».val) || byteSetMem self b) ⦄ := by
  unfold ByteSet.add_all
  step as ⟨iter, hstart, hend, hexh⟩
  unfold ByteSet.add_all_loop
  let meas : core.ops.range.RangeInclusive U8 × ByteSet → Nat := fun p =>
    if p.1.exhausted ∨ p.1.«end».val < p.1.start.val then 0
    else p.1.«end».val - p.1.start.val + 1
  let inv : core.ops.range.RangeInclusive U8 × ByteSet → Prop := fun p =>
    p.1.«end» = «end» ∧
    (∀ b : U8,
      byteSetMem p.2 b =
        ((if p.1.exhausted then
            decide (start.val ≤ b.val ∧ b.val ≤ «end».val)
          else
            decide (start.val ≤ b.val ∧ b.val < p.1.start.val ∧ b.val ≤ «end».val)) ||
          byteSetMem self b)) ∧
    (¬ p.1.exhausted → start.val ≤ p.1.start.val)
  apply loop.spec_decr_nat meas inv _ _ (iter, self)
  · rintro ⟨it, bs⟩ ⟨hit_end, hmem, hge⟩
    unfold ByteSet.add_all_loop.body
    step as ⟨o, it', hnext⟩
    by_cases hempty : it.exhausted ∨ it.«end».val < it.start.val
    · simp only [hempty, ↓reduceIte] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      simp only [WP.spec_ok]
      intro b
      rw [hmem b]
      cases hempty
      · rename_i he; simp [he]
      · rename_i hlt
        by_cases he : it'.exhausted
        · simp [he]
        · simp only [he]
          have hcond : (start.val ≤ b.val ∧ b.val < it'.start.val ∧ b.val ≤ «end».val) ↔
              (start.val ≤ b.val ∧ b.val ≤ «end».val) := by
            constructor
            · intro h; exact ⟨h.1, h.2.2⟩
            · intro h; exact ⟨h.1, by scalar_tac, h.2⟩
          exact congrArg (· || byteSetMem self b) (decide_eq_decide.mpr hcond)
    · simp only [hempty, ↓reduceIte] at hnext
      have hnotexh : it.exhausted = false := by
        cases h : it.exhausted
        · rfl
        · exact absurd (Or.inl h) hempty
      have hle_end : it.start.val ≤ it.«end».val := by
        by_contra hlt
        exact hempty (Or.inr (Nat.lt_of_not_ge hlt))
      have hstart_le : start.val ≤ it.start.val := hge (by simp [hnotexh])
      by_cases hlt : it.start.val < it.«end».val
      · simp only [hlt, ↓reduceIte] at hnext
        obtain ⟨rfl, hs', he', hexh'⟩ := hnext
        step with ByteSet.add_spec as ⟨bs1, hbs1⟩
        refine ⟨⟨by rw [he', hit_end], ?_, by intro _; scalar_tac⟩, ?_⟩
        · intro b
          rw [hbs1 b, hmem b]
          simp only [hnotexh, hexh', Bool.false_eq_true, ↓reduceIte]
          have hcond : (b = it.start ∨
              (start.val ≤ b.val ∧ b.val < it.start.val ∧ b.val ≤ «end».val)) ↔
              (start.val ≤ b.val ∧ b.val < it'.start.val ∧ b.val ≤ «end».val) := by
            constructor
            · intro h
              cases h
              · rename_i heq; subst heq; refine ⟨hstart_le, by scalar_tac, by scalar_tac⟩
              · rename_i h2; exact ⟨h2.1, by scalar_tac, h2.2.2⟩
            · intro ⟨h1, h2, h3⟩
              by_cases heq : b.val = it.start.val
              · exact Or.inl (UScalar.eq_of_val_eq heq)
              · exact Or.inr ⟨h1, by scalar_tac, h3⟩
          rw [← Bool.or_assoc, decide_or_eq]
          exact congrArg (· || byteSetMem self b) (decide_eq_decide.mpr hcond)
        · dsimp only [meas]
          split
          · rename_i hc
            cases hc
            · rename_i hx; rw [hexh'] at hx; cases hx
            · scalar_tac
          · scalar_tac
      · simp only [hlt, ↓reduceIte] at hnext
        obtain ⟨rfl, hs', he', hexh'⟩ := hnext
        have heq_end : it.start.val = «end».val := by scalar_tac
        step with ByteSet.add_spec as ⟨bs1, hbs1⟩
        refine ⟨⟨by rw [he', hit_end], ?_, by simp [hexh']⟩, ?_⟩
        · intro b
          rw [hbs1 b, hmem b]
          simp only [hnotexh, hexh', Bool.false_eq_true, ↓reduceIte]
          have hcond : (b = it.start ∨
              (start.val ≤ b.val ∧ b.val < it.start.val ∧ b.val ≤ «end».val)) ↔
              (start.val ≤ b.val ∧ b.val ≤ «end».val) := by
            constructor
            · intro h
              cases h
              · rename_i heq; subst heq; exact ⟨hstart_le, by scalar_tac⟩
              · rename_i h2; exact ⟨h2.1, h2.2.2⟩
            · intro ⟨h1, h2⟩
              by_cases heq : b.val = it.start.val
              · exact Or.inl (UScalar.eq_of_val_eq heq)
              · exact Or.inr ⟨h1, by scalar_tac, h2⟩
          rw [← Bool.or_assoc, decide_or_eq]
          exact congrArg (· || byteSetMem self b) (decide_eq_decide.mpr hcond)
        · dsimp only [meas]
          split
          · scalar_tac
          · rename_i hnot; exact absurd (Or.inl hexh') hnot
  · refine ⟨hend, ?_, by intro _; scalar_tac⟩
    intro b
    simp only [hexh, Bool.false_eq_true, ↓reduceIte, hstart]
    have hnot : ¬ (start.val ≤ b.val ∧ b.val < start.val ∧ b.val ≤ «end».val) := by scalar_tac
    simp [hnot]

/-- **Spec theorem for `grep_matcher::ByteSet::remove`**

Removes `byte` from `self` without altering membership of any other byte.
Claim: `exact`. -/
@[step]
theorem ByteSet.remove_spec (self : ByteSet) (byte : U8) :
    ByteSet.remove self byte ⦃ (bs : ByteSet) =>
      ∀ (b : U8), byteSetMem bs b = (decide (b ≠ byte) && byteSetMem self b) ⦄ := by
  unfold ByteSet.remove
  revert self
  dsimp only [ByteSet, BitSet]
  rintro ⟨w0, w1, w2, w3⟩
  step as ⟨bucket, hbucket⟩
  step as ⟨bit, hbit⟩
  have hbit_eq : bit.val = byte.val % 64 := by scalar_tac
  have hbit_lt : bit.val < 64 := by scalar_tac
  have hdiv_eq : bucket.val = byte.val / 64 := by scalar_tac
  have hb_cases : bucket.val = 0 ∨ bucket.val = 1 ∨ bucket.val = 2 ∨ bucket.val = 3 := by scalar_tac
  cases hb_cases
  · rename_i h0
    have hbeq : bucket = ⟨0#8⟩ := UScalar.eq_of_val_eq h0
    have hdiv0 : byte.val / 64 = 0 := by scalar_tac
    subst hbeq
    change (do
      let i ← 1#u64 <<< bit
      let i1 ← lift (~~~i)
      let i6 ← lift (w0 &&& i1)
      ok ((i6, w1, w2, w3) : ByteSet)) ⦃ (bs : ByteSet) =>
        ∀ (b : U8), byteSetMem bs b = (decide (b ≠ byte) && byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
    rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
    simp only [lift, bind_ok]
    refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
    unfold byteSetMem byteSetWord
    have hbmod : b.val % 64 < 64 := by scalar_tac
    cases hbd : b.val / 64
    · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
      have hne : decide (b ≠ byte) = !(decide (b.val % 64 = byte.val % 64)) := by
        simp [byte_eq_iff_div_mod, hsame]
      rw [hne, hbit_eq]
      change (w0.bv &&& ~~~((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
        bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod]
      simp [hbmod, Bool.and_comm]
    · rename_i n
      have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
      cases n
      · simp [hne]
      · rename_i m; cases m
        · simp [hne]
        · simp [hne]
  · rename_i hr; cases hr
    · rename_i h1
      have hbeq : bucket = ⟨1#8⟩ := UScalar.eq_of_val_eq h1
      have hdiv1 : byte.val / 64 = 1 := by scalar_tac
      subst hbeq
      change (do
        let i ← 1#u64 <<< bit
        let i1 ← lift (~~~i)
        let i6 ← lift (w1 &&& i1)
        ok ((w0, i6, w2, w3) : ByteSet)) ⦃ (bs : ByteSet) =>
          ∀ (b : U8), byteSetMem bs b = (decide (b ≠ byte) && byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
      rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
      simp only [lift, bind_ok]
      refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
      unfold byteSetMem byteSetWord
      have hbmod : b.val % 64 < 64 := by scalar_tac
      cases hbd : b.val / 64
      · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
        simp [hne]
      · rename_i n; cases n
        · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
          have hne : decide (b ≠ byte) = !(decide (b.val % 64 = byte.val % 64)) := by
            simp [byte_eq_iff_div_mod, hsame]
          rw [hne, hbit_eq]
          change (w1.bv &&& ~~~((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
            bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod]
          simp [hbmod, Bool.and_comm]
        · rename_i m
          have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
          cases m
          · simp [hne]
          · simp [hne]
    · rename_i hr2; cases hr2
      · rename_i h2
        have hbeq : bucket = ⟨2#8⟩ := UScalar.eq_of_val_eq h2
        have hdiv2 : byte.val / 64 = 2 := by scalar_tac
        subst hbeq
        change (do
          let i ← 1#u64 <<< bit
          let i1 ← lift (~~~i)
          let i6 ← lift (w2 &&& i1)
          ok ((w0, w1, i6, w3) : ByteSet)) ⦃ (bs : ByteSet) =>
            ∀ (b : U8), byteSetMem bs b = (decide (b ≠ byte) && byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
        rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
        simp only [lift, bind_ok]
        refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
        unfold byteSetMem byteSetWord
        have hbmod : b.val % 64 < 64 := by scalar_tac
        cases hbd : b.val / 64
        · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
          simp [hne]
        · rename_i n; cases n
          · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
            simp [hne]
          · rename_i m; cases m
            · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
              have hne : decide (b ≠ byte) = !(decide (b.val % 64 = byte.val % 64)) := by
                simp [byte_eq_iff_div_mod, hsame]
              rw [hne, hbit_eq]
              change (w2.bv &&& ~~~((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
              rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
                bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod]
              simp [hbmod, Bool.and_comm]
            · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
              simp [hne]
      · rename_i h3
        have hbeq : bucket = ⟨3#8⟩ := UScalar.eq_of_val_eq h3
        have hdiv3 : byte.val / 64 = 3 := by scalar_tac
        subst hbeq
        change (do
          let i ← 1#u64 <<< bit
          let i1 ← lift (~~~i)
          let i6 ← lift (w3 &&& i1)
          ok ((w0, w1, w2, i6) : ByteSet)) ⦃ (bs : ByteSet) =>
            ∀ (b : U8), byteSetMem bs b = (decide (b ≠ byte) && byteSetMem ((w0, w1, w2, w3) : ByteSet) b) ⦄
        rw [shl_u64_u8_eq bit hbit_lt, bind_ok]
        simp only [lift, bind_ok]
        refine (WP.spec_ok (α := ByteSet) _).mpr (fun b => ?_)
        unfold byteSetMem byteSetWord
        have hbmod : b.val % 64 < 64 := by scalar_tac
        cases hbd : b.val / 64
        · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
          simp [hne]
        · rename_i n; cases n
          · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
            simp [hne]
          · rename_i m; cases m
            · have hne : b ≠ byte := by intro heq; subst heq; scalar_tac
              simp [hne]
            · have hsame : b.val / 64 = byte.val / 64 := by scalar_tac
              have hne : decide (b ≠ byte) = !(decide (b.val % 64 = byte.val % 64)) := by
                simp [byte_eq_iff_div_mod, hsame]
              rw [hne, hbit_eq]
              change (w3.bv &&& ~~~((1#64) <<< (byte.val % 64))).getLsbD (b.val % 64) = _
              rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
                bitvec64_getLsbD_shl_one (byte.val % 64) (b.val % 64) (by scalar_tac) hbmod]
              simp [hbmod, Bool.and_comm]

/-- **Spec theorem for `grep_matcher::ByteSet::remove_all`**

Removes every byte in the inclusive range `[start, end]` (no-op when
`start > end`, handles `end = 255` without overflow).
Claim: `exact`. -/
@[step]
theorem ByteSet.remove_all_spec (self : ByteSet) (start «end» : U8) :
    ByteSet.remove_all self start «end» ⦃ (bs : ByteSet) =>
      ∀ (b : U8),
        byteSetMem bs b =
          (!(decide (start.val ≤ b.val ∧ b.val ≤ «end».val)) && byteSetMem self b) ⦄ := by
  unfold ByteSet.remove_all
  step as ⟨iter, hstart, hend, hexh⟩
  unfold ByteSet.remove_all_loop
  let meas : core.ops.range.RangeInclusive U8 × ByteSet → Nat := fun p =>
    if p.1.exhausted ∨ p.1.«end».val < p.1.start.val then 0
    else p.1.«end».val - p.1.start.val + 1
  let inv : core.ops.range.RangeInclusive U8 × ByteSet → Prop := fun p =>
    p.1.«end» = «end» ∧
    (∀ b : U8,
      byteSetMem p.2 b =
        ((!(if p.1.exhausted then
              decide (start.val ≤ b.val ∧ b.val ≤ «end».val)
            else
              decide (start.val ≤ b.val ∧ b.val < p.1.start.val ∧ b.val ≤ «end».val))) &&
          byteSetMem self b)) ∧
    (¬ p.1.exhausted → start.val ≤ p.1.start.val)
  apply loop.spec_decr_nat meas inv _ _ (iter, self)
  · rintro ⟨it, bs⟩ ⟨hit_end, hmem, hge⟩
    unfold ByteSet.remove_all_loop.body
    step as ⟨o, it', hnext⟩
    by_cases hempty : it.exhausted ∨ it.«end».val < it.start.val
    · simp only [hempty, ↓reduceIte] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      simp only [WP.spec_ok]
      intro b
      rw [hmem b]
      cases hempty
      · rename_i he; simp [he]
      · rename_i hlt
        by_cases he : it'.exhausted
        · simp [he]
        · simp only [he]
          have hcond : (start.val ≤ b.val ∧ b.val < it'.start.val ∧ b.val ≤ «end».val) ↔
              (start.val ≤ b.val ∧ b.val ≤ «end».val) := by
            constructor
            · intro h; exact ⟨h.1, h.2.2⟩
            · intro h; exact ⟨h.1, by scalar_tac, h.2⟩
          exact congrArg (fun x => (!x) && byteSetMem self b) (decide_eq_decide.mpr hcond)
    · simp only [hempty, ↓reduceIte] at hnext
      have hnotexh : it.exhausted = false := by
        cases h : it.exhausted
        · rfl
        · exact absurd (Or.inl h) hempty
      have hle_end : it.start.val ≤ it.«end».val := by
        by_contra hlt
        exact hempty (Or.inr (Nat.lt_of_not_ge hlt))
      have hstart_le : start.val ≤ it.start.val := hge (by simp [hnotexh])
      by_cases hlt : it.start.val < it.«end».val
      · simp only [hlt, ↓reduceIte] at hnext
        obtain ⟨rfl, hs', he', hexh'⟩ := hnext
        step with ByteSet.remove_spec as ⟨bs1, hbs1⟩
        refine ⟨⟨by rw [he', hit_end], ?_, by intro _; scalar_tac⟩, ?_⟩
        · intro b
          rw [hbs1 b, hmem b]
          simp only [hnotexh, hexh', Bool.false_eq_true, ↓reduceIte]
          have hcond : (b ≠ it.start ∧
              ¬ (start.val ≤ b.val ∧ b.val < it.start.val ∧ b.val ≤ «end».val)) ↔
              ¬ (start.val ≤ b.val ∧ b.val < it'.start.val ∧ b.val ≤ «end».val) := by
            constructor
            · intro ⟨hne, hn2⟩ ⟨h1, h2, h3⟩
              by_cases heq : b.val = it.start.val
              · exact hne (UScalar.eq_of_val_eq heq)
              · exact hn2 ⟨h1, by scalar_tac, h3⟩
            · intro hnot
              refine ⟨?_, ?_⟩
              · intro heq; subst heq; exact hnot ⟨hstart_le, by scalar_tac, by scalar_tac⟩
              · intro ⟨h1, h2, h3⟩; exact hnot ⟨h1, by scalar_tac, h3⟩
          rw [← Bool.and_assoc, decide_and_not_eq]
          exact congrArg (· && byteSetMem self b) (decide_eq_decide.mpr hcond)
        · dsimp only [meas]
          split
          · rename_i hc
            cases hc
            · rename_i hx; rw [hexh'] at hx; cases hx
            · scalar_tac
          · scalar_tac
      · simp only [hlt, ↓reduceIte] at hnext
        obtain ⟨rfl, hs', he', hexh'⟩ := hnext
        have heq_end : it.start.val = «end».val := by scalar_tac
        step with ByteSet.remove_spec as ⟨bs1, hbs1⟩
        refine ⟨⟨by rw [he', hit_end], ?_, by simp [hexh']⟩, ?_⟩
        · intro b
          rw [hbs1 b, hmem b]
          simp only [hnotexh, hexh', Bool.false_eq_true, ↓reduceIte]
          have hcond : (b ≠ it.start ∧
              ¬ (start.val ≤ b.val ∧ b.val < it.start.val ∧ b.val ≤ «end».val)) ↔
              ¬ (start.val ≤ b.val ∧ b.val ≤ «end».val) := by
            constructor
            · intro ⟨hne, hn2⟩ ⟨h1, h2⟩
              by_cases heq : b.val = it.start.val
              · exact hne (UScalar.eq_of_val_eq heq)
              · exact hn2 ⟨h1, by scalar_tac, h2⟩
            · intro hnot
              refine ⟨?_, ?_⟩
              · intro heq; subst heq; exact hnot ⟨hstart_le, by scalar_tac⟩
              · intro ⟨h1, h2, h3⟩; exact hnot ⟨h1, h3⟩
          rw [← Bool.and_assoc, decide_and_not_eq]
          exact congrArg (· && byteSetMem self b) (decide_eq_decide.mpr hcond)
        · dsimp only [meas]
          split
          · scalar_tac
          · rename_i hnot; exact absurd (Or.inl hexh') hnot
  · refine ⟨hend, ?_, by intro _; scalar_tac⟩
    intro b
    simp only [hexh, Bool.false_eq_true, ↓reduceIte, hstart]
    have hnot : ¬ (start.val ≤ b.val ∧ b.val < start.val ∧ b.val ≤ «end».val) := by scalar_tac
    simp [hnot]

/-! ## `NoCaptures` and `Captures` defaults -/

/-- **Spec theorem for `grep_matcher::NoCaptures::new`**

Constructs the empty `NoCaptures` value (erased `Unit` representation; empty
capture semantics are given by `NoCaptures.len_spec` and `NoCaptures.get_spec`).
Claim: `exact`. -/
@[step]
theorem NoCaptures.new_spec :
    NoCaptures.new ⦃ (nc : NoCaptures) => nc = () ⦄ := by
  unfold NoCaptures.new
  simp

/-- **Spec theorem for `<NoCaptures as Captures>::len`**

Always returns `0`.
Claim: `exact`. -/
@[step]
theorem NoCaptures.len_spec (self : NoCaptures) :
    Grep_matcherCaptures.len self ⦃ (n : Usize) => n = 0#usize ⦄ := by
  unfold Grep_matcherCaptures.len
  simp

/-- **Spec theorem for `<NoCaptures as Captures>::get`**

Always returns `none` for every capture index `i`.
Claim: `exact`. -/
@[step]
theorem NoCaptures.get_spec (self : NoCaptures) (i : Usize) :
    Grep_matcherCaptures.get self i ⦃ (res : Option Match) => res = none ⦄ := by
  unfold Grep_matcherCaptures.get
  simp

/-- `<NoCaptures as Captures>::as_match` always panics because group 0 is `none`.
Claim: `exact`. -/
theorem NoCaptures.as_match_panic (self : NoCaptures) :
    Grep_matcherCaptures.as_match self = fail .panic := by
  simp [Grep_matcherCaptures.get, core.option.Option.unwrap]

/-- **Spec theorem for `<NoCaptures as Captures>::is_empty`**

Always returns `true`.
Claim: `exact`. -/
@[step]
theorem NoCaptures.is_empty_spec (self : NoCaptures) :
    Grep_matcherCaptures.is_empty self ⦃ (b : Bool) => b = true ⦄ := by
  simp [Grep_matcherCaptures.len]

/-- **Spec theorem for `grep_matcher::Captures::as_match` (default)**

Returns the overall match from capture group `0` when group `0` is present.
Claim: `conditional` on `h_get`. -/
@[step]
theorem Captures.as_match_default_spec {C : Type} (inst : Captures C)
    (self : C) (m : Match)
    (h_get : inst.get self 0#usize ⦃ (res : Option Match) => res = some m ⦄) :
    Captures.as_match.default inst self ⦃ (res : Match) => res = m ⦄ := by
  unfold Captures.as_match.default
  apply WP.spec_bind h_get
  intro o ho
  subst ho
  simp [core.option.Option.unwrap]

/-- `Captures::as_match` panics when capture group `0` is `none`.
Claim: `conditional` on `h_none`. -/
theorem Captures.as_match_default_panic {C : Type} (inst : Captures C) (self : C)
    (h_none : inst.get self 0#usize = ok none) :
    Captures.as_match.default inst self = fail .panic := by
  unfold Captures.as_match.default
  simp [h_none, core.option.Option.unwrap]

/-- **Spec theorem for `grep_matcher::Captures::is_empty` (default)**

Returns `true` iff `inst.len self` returns `0`.
Claim: `conditional` on `h_len`. -/
@[step]
theorem Captures.is_empty_default_spec {C : Type} (inst : Captures C)
    (self : C) (lenVal : Usize)
    (h_len : inst.len self ⦃ (n : Usize) => n = lenVal ⦄) :
    Captures.is_empty.default inst self ⦃ (b : Bool) => b = decide (lenVal = 0#usize) ⦄ := by
  unfold Captures.is_empty.default
  apply WP.spec_bind h_len
  intro n hn
  subst hn
  simp

private theorem loop_fail_decr_nat {α β : Type}
    (measure : α → Nat) (inv : α → Prop) (err : Aeneas.Std.Error)
    (body : α → Result (ControlFlow α β)) (x : α)
    (hBody : ∀ s, inv s →
      body s = fail err ∨
      ∃ s', body s = ok (.cont s') ∧ inv s' ∧ measure s' < measure s)
    (hInv : inv x) :
    loop body x = fail err := by
  suffices ∀ n s, measure s ≤ n → inv s → loop body s = fail err from
    this (measure x) x (Nat.le_refl _) hInv
  intro n
  induction n
  · intro s hle hs
    unfold loop
    cases hBody s hs
    · rename_i hfail
      rw [hfail, bind_fail]
    · rename_i hcont
      obtain ⟨s', _, _, hlt⟩ := hcont
      scalar_tac
  · rename_i k ih
    intro s hle hs
    unfold loop
    cases hBody s hs
    · rename_i hfail
      rw [hfail, bind_fail]
    · rename_i hcont
      obtain ⟨s', hstep, hs', hlt⟩ := hcont
      rw [hstep, bind_ok]
      exact ih s' (by scalar_tac) hs'
private theorem exists_ok_of_spec {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m
  · rename_i v
    rw [WP.spec_ok] at h
    exact ⟨v, rfl, h⟩
  · rw [WP.spec_vis] at h; exact False.elim h
  · rw [WP.spec_div] at h; exact False.elim h
private theorem match_95_spec (b : U8) :
    (match b with | 95#uscalar => ok true | _ => ok false) ⦃ (r : Bool) => r = (b.val == 95) ⦄ := by
  by_cases h : b.val = 95
  · have hbeq : b = ⟨95#8⟩ := UScalar.eq_of_val_eq h
    subst hbeq
    simp [WP.spec_ok, h]
  · split
    · exact absurd rfl h
    · simp [WP.spec_ok, h]
private theorem is_valid_cap_letter_spec (b : U8) :
    interpolate.is_valid_cap_letter b ⦃ (r : Bool) => r = isValidCapLetterSpec b ⦄ := by
  unfold interpolate.is_valid_cap_letter isValidCapLetterSpec
  have h1 : (48#u8 ≤ b) ↔ (48 ≤ b.val) := by constructor <;> (intro h; scalar_tac)
  have h2 : (b ≤ 57#u8) ↔ (b.val ≤ 57) := by constructor <;> (intro h; scalar_tac)
  have h3 : (97#u8 ≤ b) ↔ (97 ≤ b.val) := by constructor <;> (intro h; scalar_tac)
  have h4 : (b ≤ 122#u8) ↔ (b.val ≤ 122) := by constructor <;> (intro h; scalar_tac)
  have h5 : (65#u8 ≤ b) ↔ (65 ≤ b.val) := by constructor <;> (intro h; scalar_tac)
  have h6 : (b ≤ 90#u8) ↔ (b.val ≤ 90) := by constructor <;> (intro h; scalar_tac)
  by_cases c1 : 48#u8 ≤ b
  · by_cases c2 : b ≤ 57#u8
    · simp [c1, c2, h1.mp c1, h2.mp c2]
    · by_cases c3 : 97#u8 ≤ b
      · by_cases c4 : b ≤ 122#u8
        · simp [c1, c2, c3, c4, h3.mp c3, h4.mp c4]
        · by_cases c5 : 65#u8 ≤ b
          · by_cases c6 : b ≤ 90#u8
            · simp [c1, c2, c3, c4, c5, c6, h5.mp c5, h6.mp c6]
            · simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte,
                show ¬ (b.val ≤ 57) from fun h => c2 (h2.mpr h),
                show ¬ (b.val ≤ 122) from fun h => c4 (h4.mpr h),
                show ¬ (b.val ≤ 90) from fun h => c6 (h6.mpr h),
                decide_false, Bool.and_false, Bool.false_or]
              exact match_95_spec b
          · simp only [c1, c2, c3, c4, c5, ↓reduceIte,
              show ¬ (b.val ≤ 57) from fun h => c2 (h2.mpr h),
              show ¬ (b.val ≤ 122) from fun h => c4 (h4.mpr h),
              show ¬ (65 ≤ b.val) from fun h => c5 (h5.mpr h),
              decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
            exact match_95_spec b
      · by_cases c5 : 65#u8 ≤ b
        · by_cases c6 : b ≤ 90#u8
          · simp [c1, c2, c3, c5, c6, h5.mp c5, h6.mp c6]
          · simp only [c1, c2, c3, c5, c6, ↓reduceIte,
              show ¬ (b.val ≤ 57) from fun h => c2 (h2.mpr h),
              show ¬ (97 ≤ b.val) from fun h => c3 (h3.mpr h),
              show ¬ (b.val ≤ 90) from fun h => c6 (h6.mpr h),
              decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
            exact match_95_spec b
        · simp only [c1, c2, c3, c5, ↓reduceIte,
            show ¬ (b.val ≤ 57) from fun h => c2 (h2.mpr h),
            show ¬ (97 ≤ b.val) from fun h => c3 (h3.mpr h),
            show ¬ (65 ≤ b.val) from fun h => c5 (h5.mpr h),
            decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
          exact match_95_spec b
  · by_cases c3 : 97#u8 ≤ b
    · by_cases c4 : b ≤ 122#u8
      · simp [c1, c3, c4, h3.mp c3, h4.mp c4]
      · by_cases c5 : 65#u8 ≤ b
        · by_cases c6 : b ≤ 90#u8
          · simp [c1, c3, c4, c5, c6, h5.mp c5, h6.mp c6]
          · simp only [c1, c3, c4, c5, c6, ↓reduceIte,
              show ¬ (48 ≤ b.val) from fun h => c1 (h1.mpr h),
              show ¬ (b.val ≤ 122) from fun h => c4 (h4.mpr h),
              show ¬ (b.val ≤ 90) from fun h => c6 (h6.mpr h),
              decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
            exact match_95_spec b
        · simp only [c1, c3, c4, c5, ↓reduceIte,
            show ¬ (48 ≤ b.val) from fun h => c1 (h1.mpr h),
            show ¬ (b.val ≤ 122) from fun h => c4 (h4.mpr h),
            show ¬ (65 ≤ b.val) from fun h => c5 (h5.mpr h),
            decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
          exact match_95_spec b
    · by_cases c5 : 65#u8 ≤ b
      · by_cases c6 : b ≤ 90#u8
        · simp [c1, c3, c5, c6, h5.mp c5, h6.mp c6]
        · simp only [c1, c3, c5, c6, ↓reduceIte,
            show ¬ (48 ≤ b.val) from fun h => c1 (h1.mpr h),
            show ¬ (97 ≤ b.val) from fun h => c3 (h3.mpr h),
            show ¬ (b.val ≤ 90) from fun h => c6 (h6.mpr h),
            decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
          exact match_95_spec b
      · simp only [c1, c3, c5, ↓reduceIte,
          show ¬ (48 ≤ b.val) from fun h => c1 (h1.mpr h),
          show ¬ (97 ≤ b.val) from fun h => c3 (h3.mpr h),
          show ¬ (65 ≤ b.val) from fun h => c5 (h5.mpr h),
          decide_false, Bool.false_and, Bool.false_or]
        exact match_95_spec b
private theorem isValidCapLetterSpec_isAscii (b : U8)
    (h : isValidCapLetterSpec b = true) : isAsciiByte b = true := by
  unfold isValidCapLetterSpec at h
  unfold isAsciiByte
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  cases h
  · rename_i h1
    cases h1
    · rename_i h2
      cases h2
      · rename_i h3; scalar_tac
      · rename_i h3; scalar_tac
    · rename_i h2; scalar_tac
  · rename_i h1; scalar_tac
private theorem drop_eq_cons_getElem {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.drop i = l[i]'h :: l.drop (i + 1) := by
  induction l generalizing i
  · simp at h
  · rename_i a t ih
    cases i
    · rfl
    · rename_i k
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ h)
private theorem find_cap_ref_loop_spec (replacement : Slice U8) (start : Usize)
    (h_le : start.val ≤ replacement.val.length) :
    interpolate.find_cap_ref_loop replacement start ⦃ (cap_end : Usize) =>
      cap_end.val = start.val + ((replacement.val.drop start.val).takeWhile isValidCapLetterSpec).length ∧
      cap_end.val ≤ replacement.val.length ⦄ := by
  unfold interpolate.find_cap_ref_loop
  let target : Nat := start.val + ((replacement.val.drop start.val).takeWhile isValidCapLetterSpec).length
  let meas : Usize → Nat := fun ce => replacement.val.length - ce.val
  let inv : Usize → Prop := fun ce =>
    ce.val ≤ replacement.val.length ∧
    ce.val + ((replacement.val.drop ce.val).takeWhile isValidCapLetterSpec).length = target
  apply loop.spec_decr_nat meas inv _ _ start
  · intro ce ⟨hce_le, hce_eq⟩
    unfold interpolate.find_cap_ref_loop.body
    by_cases hlt : ce < Slice.len replacement
    · have hlt' : ce.val < replacement.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨b, hb⟩
      have hb_eq : b = replacement.val[ce.val]'hlt' := hb
      apply WP.spec_bind (is_valid_cap_letter_spec b)
      intro okB hokB
      subst hokB
      have hdrop := drop_eq_cons_getElem replacement.val ce.val hlt'
      by_cases hv : isValidCapLetterSpec b = true
      · simp only [hv, ↓reduceIte]
        have hadd_le : ce.val + (1#usize).val ≤ Usize.max := by
          have hlen_le := replacement.property
          scalar_tac
        step as ⟨ce1, hce1⟩
        refine ⟨⟨by scalar_tac, ?_⟩, ?_⟩
        · rw [hdrop, ← hb_eq] at hce_eq
          simp only [List.takeWhile_cons, hv, ↓reduceIte, List.length_cons] at hce_eq
          rw [hce1]
          scalar_tac
        · dsimp only [meas]; scalar_tac
      · have hvf : isValidCapLetterSpec b = false := by
          cases h : isValidCapLetterSpec b
          · rfl
          · exact absurd h hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rw [hdrop, ← hb_eq] at hce_eq
        simp only [List.takeWhile_cons, hvf, Bool.false_eq_true, ↓reduceIte, List.length_nil,
          Nat.add_zero] at hce_eq
        exact ⟨hce_eq, hce_le⟩
    · have hge : replacement.val.length ≤ ce.val := by scalar_tac
      have heq_len : ce.val = replacement.val.length := Nat.le_antisymm hce_le hge
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [heq_len, List.drop_length] at hce_eq
      simp only [List.takeWhile_nil, List.length_nil, Nat.add_zero] at hce_eq
      exact ⟨by rw [heq_len]; exact hce_eq, hce_le⟩
  · exact ⟨h_le, rfl⟩
private theorem list_slice_takeWhile_eq (l : List U8) (start : Nat) (p : U8 → Bool) :
    l.slice start (start + ((l.drop start).takeWhile p).length) = (l.drop start).takeWhile p := by
  have hpref : ((l.drop start).takeWhile p) <+: l.drop start := List.takeWhile_prefix p
  unfold List.slice
  rw [show start + ((l.drop start).takeWhile p).length - start = ((l.drop start).takeWhile p).length by scalar_tac]
  generalize htw : (l.drop start).takeWhile p = tw at hpref ⊢
  obtain ⟨rest, hrest⟩ := hpref
  rw [← hrest, List.take_left]
private theorem mem_takeWhile_true {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l
  · simp at hx
  · rename_i a t ih
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hpa
      cases List.mem_cons.mp hx
      · rename_i heq; subst heq; exact hpa
      · rename_i hmem; exact ih hmem
    · simp at hx
private def capRefMatches (cr : interpolate.CaptureRef) (ref : Sum Nat (List U8)) (e : Nat) : Prop :=
  cr.«end».val = e ∧
  match cr.cap, ref with
  | .Number i, .inl n => i.val = n
  | .Named s, .inr bs => s.val = bs ∧ s.val ≠ [] ∧ ∀ b ∈ s.val, isValidCapLetterSpec b = true
  | _, _ => False
private theorem find_cap_ref_spec (replacement : Slice U8) (h_core : GrepMatcherCoreContract) :
    interpolate.find_cap_ref replacement ⦃ (res : Option interpolate.CaptureRef) =>
      match res, findCapRefBytes replacement.val with
      | none, none => True
      | some cr, some (ref, e) => capRefMatches cr ref e ∧ e ≤ replacement.val.length
      | _, _ => False ⦄ := by
  unfold interpolate.find_cap_ref
  by_cases hlen1 : Slice.len replacement ≤ 1#usize
  · have hlen1' : replacement.val.length ≤ 1 := by scalar_tac
    simp only [hlen1, ↓reduceIte, WP.spec_ok]
    unfold findCapRefBytes
    simp only [hlen1', ↓reduceIte]
  · have hlen_gt : 1 < replacement.val.length := by scalar_tac
    have hnot1 : ¬ (replacement.val.length ≤ 1) := by scalar_tac
    simp only [hlen1, ↓reduceIte]
    have h0lt : (0#usize).val < replacement.val.length := by scalar_tac
    have h0lt' : 0 < replacement.val.length := h0lt
    step as ⟨i1, hi1⟩
    have hi1_eq : i1 = replacement.val[0]! := by
      rw [hi1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0lt']; rfl
    by_cases hdollar : (i1 != 36#u8) = true
    · have hdollar_rhs : (replacement.val[0]! != 36#u8) = true := by rw [← hi1_eq]; exact hdollar
      simp only [hdollar, ↓reduceIte, WP.spec_ok]
      unfold findCapRefBytes
      simp only [hnot1, hdollar_rhs, ↓reduceIte]
    · have hnd : (i1 != 36#u8) = false := by
        cases h : (i1 != 36#u8)
        · rfl
        · exact absurd h hdollar
      have hnd_rhs : (replacement.val[0]! != 36#u8) = false := by rw [← hi1_eq]; exact hnd
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      have h01 : (0#usize).val + (1#usize).val ≤ Usize.max := by scalar_tac
      step as ⟨i2, hi2⟩
      have hi2_lt : i2.val < replacement.val.length := by scalar_tac
      step as ⟨i3, hi3⟩
      have hi3_eq : i3 = replacement.val[1]! := by
        have h1 : i2.val = 1 := by scalar_tac
        have h1lt : 1 < replacement.val.length := by scalar_tac
        simp [hi3, h1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1lt]
      have hbrace_step :
          (if i3 = 123#u8 then do let i5 ← i2 + 1#usize; ok (i5, true) else ok (i2, false)) ⦃
            ((i4, brace) : Usize × Bool) =>
            brace = (replacement.val[1]! == 123#u8) ∧
            i4.val = (if brace then 2 else 1) ∧
            i4.val ≤ replacement.val.length ⦄ := by
        by_cases hbr : i3 = 123#u8
        · simp only [hbr, ↓reduceIte]
          have h12 : i2.val + (1#usize).val ≤ Usize.max := by scalar_tac
          step as ⟨i5, hi5⟩
          have hb_true : (replacement.val[1]! == 123#u8) = true := by
            rw [← hi3_eq]; simp [hbr]
          refine ⟨hb_true.symm, by scalar_tac, by scalar_tac⟩
        · simp only [hbr, ↓reduceIte, WP.spec_ok]
          have hb_false : (replacement.val[1]! == 123#u8) = false := by
            rw [← hi3_eq]; simp [hbr]
          refine ⟨hb_false.symm, by scalar_tac, by scalar_tac⟩
      apply WP.spec_bind hbrace_step
      rintro ⟨i4, brace⟩ ⟨hbrace_eq, hi4_eq, hi4_le⟩
      change (do
        let cap_end ← interpolate.find_cap_ref_loop replacement i4
        if cap_end = i4 then ok none
        else do
          let s ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) replacement
            { start := i4, «end» := cap_end }
          let r ← core.str.converts.from_utf8 s
          let cap ← core.result.Result.expect core.str.error.Utf8Error.Insts.CoreFmtDebug
            r (toStr "valid UTF-8 capture name")
          if brace = true then do
            let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) replacement cap_end
            let b ← core.option.Option.map_or
              interpolate.find_cap_ref.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool o false ()
            if b = true then do
              let cap_end1 ← cap_end + 1#usize
              let r1 ← core.str.Str.parse U32.Insts.CoreStrTraitsFromStrParseIntError cap
              match r1 with
              | core.result.Result.Ok i5 => do
                let i6 ← lift (UScalar.cast UScalarTy.Usize i5)
                ok (some ({ cap := interpolate.Ref.Number i6, «end» := cap_end1 } : interpolate.CaptureRef))
              | core.result.Result.Err _ =>
                ok (some ({ cap := interpolate.Ref.Named cap, «end» := cap_end1 } : interpolate.CaptureRef))
            else ok none
          else do
            let r1 ← core.str.Str.parse U32.Insts.CoreStrTraitsFromStrParseIntError cap
            match r1 with
            | core.result.Result.Ok i5 => do
              let i6 ← lift (UScalar.cast UScalarTy.Usize i5)
              ok (some ({ cap := interpolate.Ref.Number i6, «end» := cap_end } : interpolate.CaptureRef))
            | core.result.Result.Err _ =>
              ok (some ({ cap := interpolate.Ref.Named cap, «end» := cap_end } : interpolate.CaptureRef))) ⦃ _ ⦄
      apply WP.spec_bind (find_cap_ref_loop_spec replacement i4 hi4_le)
      rintro cap_end ⟨hce_eq, hce_le⟩
      have hstart_eq : (if (replacement.val[1]! == 123#u8) = true then 2 else 1) = i4.val := by
        rw [← hbrace_eq, hi4_eq]
      let nameBytes := (replacement.val.drop i4.val).takeWhile isValidCapLetterSpec
      split
      · rename_i hempty
        rw [WP.spec_ok]
        have hlen0 : ((replacement.val.drop i4.val).takeWhile isValidCapLetterSpec).length = 0 := by
          have hval : i4.val + ((replacement.val.drop i4.val).takeWhile isValidCapLetterSpec).length = i4.val + 0 := by
            rw [← hce_eq, Nat.add_zero]; exact congrArg (·.val) hempty
          exact Nat.add_left_cancel hval
        have hnb_nil : (replacement.val.drop i4.val).takeWhile isValidCapLetterSpec = [] :=
          List.eq_nil_of_length_eq_zero hlen0
        unfold findCapRefBytes
        simp only [hnot1, hnd_rhs, Bool.false_eq_true, ↓reduceIte, hstart_eq, hnb_nil,
          List.isEmpty_nil]
      · rename_i hempty
        have hce_gt : i4.val < cap_end.val := by
          have hne : cap_end.val ≠ i4.val := fun h => hempty (UScalar.eq_of_val_eq h)
          scalar_tac
        have hnb_ne : nameBytes ≠ [] := by
          intro hnil
          dsimp only [nameBytes] at hnil
          rw [hnil, List.length_nil] at hce_eq
          scalar_tac
        have hnb_not_empty : ((replacement.val.drop i4.val).takeWhile isValidCapLetterSpec).isEmpty = false := by
          cases h : (replacement.val.drop i4.val).takeWhile isValidCapLetterSpec
          · exact absurd h hnb_ne
          · rfl
        have hle_range : i4.val ≤ cap_end.val := Nat.le_of_lt hce_gt
        step as ⟨s, hs_val, hs_len⟩
        have hs_eq : s.val = nameBytes := by
          rw [hs_val, hce_eq]
          exact list_slice_takeWhile_eq replacement.val i4.val isValidCapLetterSpec
        have hs_valid : ∀ b ∈ s.val, isValidCapLetterSpec b = true := by
          intro b hb
          rw [hs_eq] at hb
          exact mem_takeWhile_true hb
        have hs_ascii : ∀ b ∈ s.val, isAsciiByte b = true := fun b hb =>
          isValidCapLetterSpec_isAscii b (hs_valid b hb)
        apply WP.spec_bind (h_core.2.2.2.2.1 s hs_ascii)
        intro r hr
        cases r
        · rename_i cap
          subst hr
          simp only [core.result.Result.expect, bind_ok]
          have hparse_branch : ∀ (endU : Usize), endU.val ≤ replacement.val.length →
              (do
                let r1 ← core.str.Str.parse U32.Insts.CoreStrTraitsFromStrParseIntError cap
                match r1 with
                | core.result.Result.Ok i5 => do
                  let i6 ← lift (UScalar.cast UScalarTy.Usize i5)
                  ok (some ({ cap := interpolate.Ref.Number i6, «end» := endU } : interpolate.CaptureRef))
                | core.result.Result.Err _ =>
                  ok (some ({ cap := interpolate.Ref.Named cap, «end» := endU } : interpolate.CaptureRef))) ⦃
              (res : Option interpolate.CaptureRef) =>
                match res with
                | some cr =>
                  let refVal := match parseAsciiU32Nat nameBytes with
                    | some n => Sum.inl n
                    | none => Sum.inr nameBytes
                  capRefMatches cr refVal endU.val ∧ endU.val ≤ replacement.val.length
                | none => False ⦄ := by
            intro endU hendU
            apply WP.spec_bind (h_core.2.2.2.2.2 cap)
            intro r1 hr1
            cases r1
            · rename_i i5
              simp only [lift, bind_ok, WP.spec_ok]
              rw [hs_eq] at hr1
              simp only [hr1]
              refine ⟨⟨rfl, ?_⟩, hendU⟩
              have hi5_le : i5.val ≤ Usize.max := by scalar_tac
              have hcast : (UScalar.cast UScalarTy.Usize i5).val = i5.val := by scalar_tac
              exact hcast
            · simp only [WP.spec_ok]
              rw [hs_eq] at hr1
              simp only [hr1]
              refine ⟨⟨rfl, hs_eq, by rw [hs_eq]; exact hnb_ne, hs_valid⟩, hendU⟩
          by_cases hbr : brace = true
          · simp only [hbr, ↓reduceIte]
            simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
            have hmap : core.option.Option.map_or
                interpolate.find_cap_ref.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool
                replacement.val[cap_end.val]? false () ⦃
                (b : Bool) => b = (replacement.val[cap_end.val]? == some 125#u8) ⦄ := by
              apply h_core.2.2.1
                interpolate.find_cap_ref.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool
                replacement.val[cap_end.val]? false ()
                (fun b => b = (replacement.val[cap_end.val]? == some 125#u8))
              cases hget : replacement.val[cap_end.val]?
              · rfl
              · rename_i x
                simp only [interpolate.find_cap_ref.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
                  WP.spec_ok]
                by_cases hx : x = 125#u8
                · simp [hx]
                · simp [hx]
            apply WP.spec_bind hmap
            intro b hb
            subst hb
            have hbr_rhs : (replacement.val[1]! == 123#u8) = true := by rw [← hbrace_eq]; exact hbr
            have hi4_2 : i4.val = 2 := by rw [hi4_eq, hbr]; rfl
            by_cases hclose : (replacement.val[cap_end.val]? == some 125#u8) = true
            · simp only [hclose, ↓reduceIte]
              have hsome : replacement.val[cap_end.val]? = some 125#u8 := beq_iff_eq.mp hclose
              have hce_lt : cap_end.val < replacement.val.length := by
                by_contra hge
                have hnone : replacement.val[cap_end.val]? = none :=
                  List.getElem?_eq_none (Nat.le_of_not_lt hge)
                rw [hnone] at hsome
                cases hsome
              have hadd_le : cap_end.val + (1#usize).val ≤ Usize.max := by
                have hlen_le := replacement.property
                scalar_tac
              step as ⟨cap_end1, hce1⟩
              apply WP.spec_mono (hparse_branch cap_end1 (by scalar_tac))
              intro res hres
              unfold findCapRefBytes
              simp only [hnot1, hnd_rhs, Bool.false_eq_true, ↓reduceIte, hbr_rhs]
              rw [← hi4_2, hnb_not_empty]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← hce_eq, hclose]
              simp only [↓reduceIte]
              cases res
              · exact False.elim hres
              · rename_i cr
                have hcr1 : capRefMatches cr
                    (match parseAsciiU32Nat nameBytes with
                     | some n => Sum.inl n | none => Sum.inr nameBytes) (cap_end.val + 1) := by
                  rw [← hce1]; exact hres.1
                exact ⟨hcr1, by scalar_tac⟩
            · have hcf : (replacement.val[cap_end.val]? == some 125#u8) = false := by
                cases h : (replacement.val[cap_end.val]? == some 125#u8)
                · rfl
                · exact absurd h hclose
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              unfold findCapRefBytes
              simp only [hnot1, hnd_rhs, Bool.false_eq_true, ↓reduceIte, hbr_rhs]
              rw [← hi4_2, hnb_not_empty]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← hce_eq, hcf]
              simp only [Bool.false_eq_true, ↓reduceIte]
          · have hbrf : brace = false := by
              cases h : brace
              · rfl
              · exact absurd h hbr
            have hi4_1 : i4.val = 1 := by rw [hi4_eq, hbrf]; rfl
            simp only [hbrf, Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_mono (hparse_branch cap_end hce_le)
            intro res hres
            have hbr_rhs : (replacement.val[1]! == 123#u8) = false := by rw [← hbrace_eq]; exact hbrf
            unfold findCapRefBytes
            simp only [hnot1, hnd_rhs, Bool.false_eq_true, ↓reduceIte, hbr_rhs]
            rw [← hi4_1, hnb_not_empty]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hce_eq]
            cases res
            · exact False.elim hres
            · exact hres
        · exact False.elim hr
private theorem resolve_cap_spec {F : Type}
    (fnInst : FnMut F Str (Option Usize)) (InvF : F → Prop)
    (resolveFn : F → List U8 → Option Nat × F)
    (h_res : NameResolverModel fnInst InvF resolveFn)
    (cr : interpolate.CaptureRef) (ref : Sum Nat (List U8)) (e : Nat) (f : F)
    (h_match : capRefMatches cr ref e) (h_inv : InvF f) :
    resolve_cap fnInst cr.cap f ⦃ ((idx?, f1) : Option Usize × F) =>
      let expected := match ref with | .inl n => (some n, f) | .inr nm => resolveFn f nm
      idx?.map (·.val) = expected.1 ∧ f1 = expected.2 ∧ InvF f1 ⦄ := by
  unfold resolve_cap
  unfold capRefMatches at h_match
  obtain ⟨_, hcap⟩ := h_match
  cases hcc : cr.cap
  · rename_i nm
    rw [hcc] at hcap
    cases ref
    · exact False.elim hcap
    · rename_i bs
      obtain ⟨hval, hne, hvalid⟩ := hcap
      have hcall := h_res f nm h_inv hne hvalid
      apply WP.spec_mono hcall
      rintro ⟨o, f'⟩ ⟨ho, hf', hinv'⟩
      simpa [hval] using And.intro ho (And.intro hf' hinv')
  · rename_i idx
    rw [hcc] at hcap
    cases ref
    · rename_i n
      rw [WP.spec_ok]
      exact ⟨by simp [hcap], rfl, h_inv⟩
    · exact False.elim hcap
private theorem interpolateBytes_none {F : Type}
    (resolve : F → List U8 → Option Nat × F) (getCap : Nat → Option Match)
    (haystack : List U8) (f : F) (rep : List U8)
    (hfind : findByteIdx 36#u8 rep = none) :
    interpolateBytes resolve getCap haystack f rep = some (rep, f) := by
  unfold interpolateBytes
  split
  · rfl
  · rename_i i h; rw [hfind] at h; cases h
private theorem interpolateBytes_some {F : Type}
    (resolve : F → List U8 → Option Nat × F) (getCap : Nat → Option Match)
    (haystack : List U8) (f : F) (rep : List U8) (i : Nat)
    (hfind : findByteIdx 36#u8 rep = some i) :
    interpolateBytes resolve getCap haystack f rep =
      let prefixBytes := rep.take i
      let rest := rep.drop i
      if rest[1]? == some 36#u8 then
        match interpolateBytes resolve getCap haystack f (rest.drop 2) with
        | none => none
        | some (tail, f') => some (prefixBytes ++ [36#u8] ++ tail, f')
      else
        match findCapRefBytes rest with
        | none =>
          match interpolateBytes resolve getCap haystack f (rest.drop 1) with
          | none => none
          | some (tail, f') => some (prefixBytes ++ [36#u8] ++ tail, f')
        | some (ref, endPos) =>
          let (idx?, f1) := match ref with
            | .inl n => (some n, f)
            | .inr capName => resolve f capName
          match idx? with
          | none =>
            match interpolateBytes resolve getCap haystack f1 (rest.drop endPos) with
            | none => none
            | some (tail, f') => some (prefixBytes ++ tail, f')
          | some k =>
            match getCap k with
            | none =>
              match interpolateBytes resolve getCap haystack f1 (rest.drop endPos) with
              | none => none
              | some (tail, f') => some (prefixBytes ++ tail, f')
            | some m =>
              if matchInBoundsBool m haystack.length then
                let expanded := sliceRange haystack m.start.val m.end.val
                match interpolateBytes resolve getCap haystack f1 (rest.drop endPos) with
                | none => none
                | some (tail, f') => some (prefixBytes ++ expanded ++ tail, f')
              else
                none := by
  conv_lhs => unfold interpolateBytes
  split
  · rename_i h; rw [hfind] at h; cases h
  · rename_i j h
    rw [hfind] at h
    injection h with hij
    subst hij
    dsimp only
    by_cases hdd : ((rep.drop i)[1]? == some 36#u8) = true
    · simp only [hdd, ↓reduceIte]
      rfl
    · have hddf : ((rep.drop i)[1]? == some 36#u8) = false := by
        cases h0 : ((rep.drop i)[1]? == some 36#u8)
        · rfl
        · exact absurd h0 hdd
      simp only [hddf, Bool.false_eq_true, ↓reduceIte]
      cases hc : findCapRefBytes (rep.drop i) with
      | none => rfl
      | some p => rfl
private theorem interpolatePrefixLen_some {F : Type}
    (resolve : F → List U8 → Option Nat × F) (getCap : Nat → Option Match)
    (haystack : List U8) (f : F) (rep : List U8) (i : Nat)
    (hfind : findByteIdx 36#u8 rep = some i) :
    interpolatePrefixLen resolve getCap haystack f rep =
      let rest := rep.drop i
      if rest[1]? == some 36#u8 then
        i + 1 + interpolatePrefixLen resolve getCap haystack f (rest.drop 2)
      else
        match findCapRefBytes rest with
        | none =>
          i + 1 + interpolatePrefixLen resolve getCap haystack f (rest.drop 1)
        | some (ref, endPos) =>
          let (idx?, f1) := match ref with
            | .inl n => (some n, f)
            | .inr capName => resolve f capName
          match idx? with
          | none =>
            i + interpolatePrefixLen resolve getCap haystack f1 (rest.drop endPos)
          | some k =>
            match getCap k with
            | none =>
              i + interpolatePrefixLen resolve getCap haystack f1 (rest.drop endPos)
            | some m =>
              if matchInBoundsBool m haystack.length then
                let expandedLen := (sliceRange haystack m.start.val m.end.val).length
                i + expandedLen + interpolatePrefixLen resolve getCap haystack f1 (rest.drop endPos)
              else
                i := by
  conv_lhs => unfold interpolatePrefixLen
  split
  · rename_i h; rw [hfind] at h; cases h
  · rename_i j h
    rw [hfind] at h
    injection h with hij
    subst hij
    dsimp only
    by_cases hdd : ((rep.drop i)[1]? == some 36#u8) = true
    · simp only [hdd, ↓reduceIte]
    · have hddf : ((rep.drop i)[1]? == some 36#u8) = false := by
        cases h0 : ((rep.drop i)[1]? == some 36#u8)
        · rfl
        · exact absurd h0 hdd
      simp only [hddf, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hc; rw [hc]
      · rename_i ref endPos hc; rw [hc]; rfl
private theorem list_slice_zero_eq_take {α : Type} (l : List α) (n : Nat) :
    l.slice 0 n = l.take n := by
  unfold List.slice
  simp
private theorem matchInBoundsBool_iff (m : Match) (n : Nat) :
    matchInBoundsBool m n = true ↔ MatchInBounds m n := by
  unfold matchInBoundsBool MatchInBounds MatchValid
  simp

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
@[step]
theorem Captures.interpolate_default_spec {C F : Type} (inst : Captures C)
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
      (dst' : Vec U8) => dst'.val = dst.val ++ expanded ⦄ := by
  unfold Captures.interpolate.default Captures.interpolate.default_loop
  let meas : F × Slice U8 × Vec U8 → Nat := fun s => s.2.1.val.length
  let inv : F × Slice U8 × Vec U8 → Prop := fun s =>
    InvF s.1 ∧
    ∃ rem, interpolateBytes resolveFn getFn haystack.val s.1 s.2.1.val = some (rem, f') ∧
      s.2.2.val ++ rem = dst.val ++ expanded
  have hloop :
      loop (fun (name_to_index1, replacement1, dst1) =>
        Captures.interpolate.default_loop.body inst fnInst self haystack
          name_to_index1 replacement1 dst1)
        (name_to_index, replacement, dst)
        ⦃ (p : Slice U8 × Vec U8) => p.2.val ++ p.1.val = dst.val ++ expanded ⦄ := by
    apply loop.spec_decr_nat meas inv _ _ (name_to_index, replacement, dst)
    · rintro ⟨f, rep, d⟩ ⟨hfInv, rem, hrem, hcat⟩
      have htot_le : d.val.length + rem.length ≤ Isize.max.toNat := by
        have hlen := congrArg List.length hcat
        simp only [List.length_append] at hlen
        scalar_tac
      unfold Captures.interpolate.default_loop.body
      simp only [core.slice.Slice.is_empty, bind_ok]
      by_cases hempty : rep.length = 0
      · simp only [hempty, decide_true, ↓reduceIte, WP.spec_ok]
        have hnil : rep.val = [] := List.eq_nil_of_length_eq_zero hempty
        rw [hnil] at hrem
        rw [interpolateBytes_none resolveFn getFn haystack.val f [] rfl] at hrem
        injection hrem with hpair
        injection hpair with hrem_eq _
        rw [hnil, hrem_eq]; exact hcat
      · simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (h_memchr 36#u8 rep)
        intro o ho
        cases o
        · simp only [WP.spec_ok]
          have hfind : findByteIdx 36#u8 rep.val = none :=
            (findByteIdx_none_iff 36#u8 rep.val).mpr ho
          rw [interpolateBytes_none resolveFn getFn haystack.val f rep.val hfind] at hrem
          injection hrem with hpair
          injection hpair with hrem_eq _
          rw [hrem_eq]; exact hcat
        · rename_i idx
          have hfind : findByteIdx 36#u8 rep.val = some idx.val :=
            (findByteIdx_some_iff 36#u8 rep.val idx.val).mpr ho
          have hidx_lt : idx.val < rep.val.length := ho.1
          have hidx_le : idx.val ≤ rep.val.length := Nat.le_of_lt hidx_lt
          rw [interpolateBytes_some resolveFn getFn haystack.val f rep.val idx.val hfind] at hrem
          dsimp only at hrem
          have hpref_len_le : (rep.val.take idx.val).length ≤ rem.length := by
            by_cases hdd : ((rep.val.drop idx.val)[1]? == some 36#u8) = true
            · simp only [hdd] at hrem
              cases hrec : interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 2)
              · rw [hrec] at hrem; cases hrem
              · rename_i pr; cases pr; rename_i tail f2
                rw [hrec] at hrem
                injection hrem with hpair; injection hpair with hrem_eq _
                rw [← hrem_eq]; simp
            · simp only [hdd] at hrem
              cases hcap : findCapRefBytes (rep.val.drop idx.val)
              · rw [hcap] at hrem
                dsimp only at hrem
                cases hrec : interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 1)
                · rw [hrec] at hrem; cases hrem
                · rename_i pr; cases pr; rename_i tail f2
                  rw [hrec] at hrem
                  injection hrem with hpair; injection hpair with hrem_eq _
                  rw [← hrem_eq]; simp
              · rename_i crp; cases crp; rename_i ref endPos
                rw [hcap] at hrem
                dsimp only at hrem
                cases hres_eq : (match ref with | .inl n => (some n, f) | .inr nm => resolveFn f nm)
                rename_i idx? f1
                rw [hres_eq] at hrem
                dsimp only at hrem
                cases idx?
                · dsimp only at hrem
                  cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                  · rw [hrec] at hrem; cases hrem
                  · rename_i pr; cases pr; rename_i tail f2
                    rw [hrec] at hrem
                    injection hrem with hpair; injection hpair with hrem_eq _
                    rw [← hrem_eq]; simp
                · rename_i k
                  dsimp only at hrem
                  cases hg : getFn k
                  · rw [hg] at hrem
                    dsimp only at hrem
                    cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                    · rw [hrec] at hrem; cases hrem
                    · rename_i pr; cases pr; rename_i tail f2
                      rw [hrec] at hrem
                      injection hrem with hpair; injection hpair with hrem_eq _
                      rw [← hrem_eq]; simp
                  · rename_i m
                    rw [hg] at hrem
                    dsimp only at hrem
                    by_cases hmb : matchInBoundsBool m haystack.val.length = true
                    · simp only [hmb, ↓reduceIte] at hrem
                      cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                      · rw [hrec] at hrem; cases hrem
                      · rename_i pr; cases pr; rename_i tail f2
                        rw [hrec] at hrem
                        injection hrem with hpair; injection hpair with hrem_eq _
                        rw [← hrem_eq]; simp
                    · simp only [hmb] at hrem; cases hrem
          step as ⟨s, hs_val, hs_len⟩
          have hs_take : s.val = rep.val.take idx.val := by
            rw [hs_val, list_slice_zero_eq_take]
          have hd_ext_le : d.val.length + s.val.length ≤ Isize.max.toNat := by
            rw [hs_take]; scalar_tac
          apply WP.spec_bind (h_extend d s hd_ext_le)
          intro d1 hd1
          rw [hs_take] at hd1
          step as ⟨rep1, hrep1_val, hrep1_len⟩
          simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
          have hmap1 : core.option.Option.map_or
              (Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool C fnInst)
              rep1.val[(1#usize).val]? false () ⦃
              (b1 : Bool) => b1 = (rep1.val[1]? == some 36#u8) ⦄ := by
            apply h_core.2.2.1
              (Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool C fnInst)
              rep1.val[(1#usize).val]? false ()
              (fun b1 => b1 = (rep1.val[1]? == some 36#u8))
            change match rep1.val[1]? with
              | none => false = (rep1.val[1]? == some 36#u8)
              | some x =>
                (Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool C fnInst).call_once () x ⦃
                  (r : Bool) => r = (rep1.val[1]? == some 36#u8) ⦄
            cases hget : rep1.val[1]?
            · rfl
            · rename_i x
              simp only [Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
                WP.spec_ok]
              by_cases hx : x = 36#u8
              · simp [hx]
              · simp [hx]
          apply WP.spec_bind hmap1
          intro b1 hb1
          subst hb1
          by_cases hdd : (rep1.val[1]? == some 36#u8) = true
          · simp only [hdd, ↓reduceIte]
            rw [hrep1_val] at hdd
            simp only [hdd, ↓reduceIte] at hrem
            cases hrec : interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 2)
            · rw [hrec] at hrem; cases hrem
            · rename_i pr; cases pr; rename_i tail f2
              rw [hrec] at hrem
              injection hrem with hpair
              injection hpair with hrem_eq hf2_eq
              subst hf2_eq
              have hd1_lt : d1.val.length < Usize.max := by
                have hlen_rem : rem.length = (rep.val.take idx.val).length + 1 + tail.length := by
                  rw [← hrem_eq]; simp; scalar_tac
                have hlen_d1 : d1.val.length = d.val.length + (rep.val.take idx.val).length := by
                  rw [hd1, List.length_append]
                have hle_us := isize_max_toNat_le_usize_max
                scalar_tac
              step as ⟨d2, hd2⟩
              have h2le : (2#usize).val ≤ rep1.val.length := by
                have hsome : (rep.val.drop idx.val)[1]? = some 36#u8 := beq_iff_eq.mp hdd
                have h1lt : 1 < (rep.val.drop idx.val).length := by
                  by_contra hge
                  have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                  rw [hn] at hsome; cases hsome
                rw [hrep1_val]; scalar_tac
              step as ⟨rep2, hrep2_val, hrep2_len⟩
              refine ⟨⟨hfInv, tail, ?_, ?_⟩, ?_⟩
              · rw [hrep2_val, hrep1_val]; exact hrec
              · rw [hd2, hd1, ← hcat, ← hrem_eq]; simp [List.append_assoc]
              · dsimp only [meas]; rw [hrep2_val, hrep1_val, List.length_drop, List.length_drop]; scalar_tac
          · have hddf : (rep1.val[1]? == some 36#u8) = false := by
              cases h : (rep1.val[1]? == some 36#u8)
              · rfl
              · exact absurd h hdd
            simp only [hddf, Bool.false_eq_true, ↓reduceIte]
            rw [hrep1_val] at hddf
            simp only [hddf, Bool.false_eq_true, ↓reduceIte] at hrem
            apply WP.spec_bind (find_cap_ref_spec rep1 h_core)
            intro o2 ho2
            cases o2
            · cases hcap : findCapRefBytes rep1.val
              · rw [hrep1_val] at hcap
                rw [hcap] at hrem
                cases hrec : interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 1)
                · rw [hrec] at hrem; cases hrem
                · rename_i pr; cases pr; rename_i tail f2
                  rw [hrec] at hrem
                  injection hrem with hpair
                  injection hpair with hrem_eq hf2_eq
                  subst hf2_eq
                  have hd1_lt : d1.val.length < Usize.max := by
                    have hlen_rem : rem.length = (rep.val.take idx.val).length + 1 + tail.length := by
                      rw [← hrem_eq]; simp; scalar_tac
                    have hlen_d1 : d1.val.length = d.val.length + (rep.val.take idx.val).length := by
                      rw [hd1, List.length_append]
                    have hle_us := isize_max_toNat_le_usize_max
                    scalar_tac
                  step as ⟨d2, hd2⟩
                  have h1le : (1#usize).val ≤ rep1.val.length := by
                    rw [hrep1_val, List.length_drop]; scalar_tac
                  step as ⟨rep2, hrep2_val, hrep2_len⟩
                  refine ⟨⟨hfInv, tail, ?_, ?_⟩, ?_⟩
                  · rw [hrep2_val, hrep1_val]; exact hrec
                  · rw [hd2, hd1, ← hcat, ← hrem_eq]; simp [List.append_assoc]
                  · dsimp only [meas]; rw [hrep2_val, hrep1_val, List.length_drop, List.length_drop]; scalar_tac
              · rw [hcap] at ho2; exact False.elim ho2
            · rename_i cr
              dsimp only
              cases hcap : findCapRefBytes rep1.val
              · rw [hcap] at ho2; exact False.elim ho2
              · rename_i crp; cases crp; rename_i ref endPos
                rw [hcap] at ho2
                obtain ⟨hcrMatch, hendLe⟩ := ho2
                have hcrEndEq : cr.«end».val = endPos := hcrMatch.1
                rw [hrep1_val] at hcap
                rw [hcap] at hrem
                dsimp only at hrem
                have hendGe2 : 2 ≤ endPos := findCapRefBytes_end_ge_two (rep.val.drop idx.val) ref endPos hcap
                apply WP.spec_bind (resolve_cap_spec fnInst InvF resolveFn h_res cr ref endPos f hcrMatch hfInv)
                rintro ⟨idx?, f1⟩ ⟨hidxMap, hf1Eq, hf1Inv⟩
                change (do
                  let replacement2 ← core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rep1 { start := cr.«end» }
                  match idx? with
                  | none => ok (ControlFlow.cont (f1, replacement2, d1))
                  | some i1 => do
                    let o3 ← inst.get self i1
                    match o3 with
                    | none => ok (ControlFlow.cont (f1, replacement2, d1))
                    | some range => do
                      let s1 ← CoreOpsIndexIndexMatchSliceU8.index haystack range
                      let dst2 ← alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
                        alloc.alloc.Global core.marker.CopyU8
                        (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) d1 s1
                      ok (ControlFlow.cont (f1, replacement2, dst2))) ⦃ _ ⦄
                have hcre_le : cr.«end».val ≤ rep1.val.length := by rw [hcrEndEq]; exact hendLe
                step as ⟨rep2, hrep2_val, hrep2_len⟩
                cases hres_eq : (match ref with | .inl n => (some n, f) | .inr nm => resolveFn f nm)
                rename_i expIdx? expF1
                rw [hres_eq] at hidxMap hf1Eq hrem
                dsimp only at hidxMap hf1Eq
                subst hf1Eq
                cases idx?
                · simp only [Option.map_none] at hidxMap
                  rw [← hidxMap] at hrem
                  cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                  · rw [hrec] at hrem; cases hrem
                  · rename_i pr; cases pr; rename_i tail f2
                    rw [hrec] at hrem
                    injection hrem with hpair
                    injection hpair with hrem_eq hf2_eq
                    subst hf2_eq
                    simp only [WP.spec_ok]
                    refine ⟨⟨hf1Inv, tail, ?_, ?_⟩, ?_⟩
                    · rw [hrep2_val, hcrEndEq, hrep1_val]; exact hrec
                    · rw [hd1, ← hcat, ← hrem_eq]; simp [List.append_assoc]
                    · dsimp only [meas]; rw [hrep2_val, hcrEndEq, hrep1_val, List.length_drop, List.length_drop]
                      scalar_tac
                · rename_i i1
                  simp only [Option.map_some] at hidxMap
                  rw [← hidxMap] at hrem
                  dsimp only at hrem
                  apply WP.spec_bind (h_caps i1)
                  intro o3 ho3
                  subst ho3
                  cases hget : getFn i1.val
                  · rw [hget] at hrem
                    dsimp only at hrem
                    cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                    · rw [hrec] at hrem; cases hrem
                    · rename_i pr; cases pr; rename_i tail f2
                      rw [hrec] at hrem
                      injection hrem with hpair
                      injection hpair with hrem_eq hf2_eq
                      subst hf2_eq
                      simp only [WP.spec_ok]
                      refine ⟨⟨hf1Inv, tail, ?_, ?_⟩, ?_⟩
                      · rw [hrep2_val, hcrEndEq, hrep1_val]; exact hrec
                      · rw [hd1, ← hcat, ← hrem_eq]; simp [List.append_assoc]
                      · dsimp only [meas]; rw [hrep2_val, hcrEndEq, hrep1_val, List.length_drop, List.length_drop]
                        scalar_tac
                  · rename_i range
                    rw [hget] at hrem
                    dsimp only at hrem
                    by_cases hmb : matchInBoundsBool range haystack.val.length = true
                    · simp only [hmb, ↓reduceIte] at hrem
                      cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                      · rw [hrec] at hrem; cases hrem
                      · rename_i pr; cases pr; rename_i tail f2
                        rw [hrec] at hrem
                        injection hrem with hpair
                        injection hpair with hrem_eq hf2_eq
                        subst hf2_eq
                        have hbounds : MatchInBounds range haystack.val.length :=
                          (matchInBoundsBool_iff range haystack.val.length).mp hmb
                        apply WP.spec_bind (SliceU8.index_match_spec haystack range hbounds)
                        intro s1 hs1
                        have hd1_s1_le : d1.val.length + s1.val.length ≤ Isize.max.toNat := by
                          have hlen_rem : rem.length =
                              (rep.val.take idx.val).length +
                                (sliceRange haystack.val range.start.val range.end.val).length +
                                tail.length := by
                            rw [← hrem_eq]; simp; scalar_tac
                          have hlen_d1 : d1.val.length = d.val.length + (rep.val.take idx.val).length := by
                            rw [hd1, List.length_append]
                          rw [hs1]; scalar_tac
                        apply WP.spec_bind (h_extend d1 s1 hd1_s1_le)
                        intro d2 hd2
                        simp only [WP.spec_ok]
                        refine ⟨⟨hf1Inv, tail, ?_, ?_⟩, ?_⟩
                        · rw [hrep2_val, hcrEndEq, hrep1_val]; exact hrec
                        · rw [hd2, hd1, hs1, ← hcat, ← hrem_eq]; simp [List.append_assoc]
                        · dsimp only [meas]; rw [hrep2_val, hcrEndEq, hrep1_val, List.length_drop, List.length_drop]
                          scalar_tac
                    · simp only [hmb] at hrem; cases hrem
    · exact ⟨h_inv, expanded, h_interp, rfl⟩
  apply WP.spec_bind hloop
  rintro ⟨rep1, dst1⟩ hcat1
  change alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
    alloc.alloc.Global core.marker.CopyU8
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) dst1 rep1 ⦃ _ ⦄
  have hcap_fin : dst1.val.length + rep1.val.length ≤ Isize.max.toNat := by
    have hlen := congrArg List.length hcat1
    simp only [List.length_append] at hlen
    scalar_tac
  apply WP.spec_mono (h_extend dst1 rep1 hcap_fin)
  intro dst' hdst'
  rw [hdst', hcat1]

/-- `Captures::interpolate` panics (`fail .panic`) when an actually-accessed
capture group is out of bounds for `haystack` (signaled by
`interpolateBytes = none`), assuming the exact written output prefix up to
that failing capture (`interpolatePrefixLen`, including all repeated prior
capture expansions and literals) fits within `Isize.max`. Joint returning
witness: `capturesInterpolateModels_witness`.
Claim: `conditional` on `GrepMatcherMemchrContract`,
`GrepMatcherVecExtendU8Contract`, `GrepMatcherCoreContract`,
`CapturesGetModel`, `NameResolverModel`, `h_inv`, `h_oob`, and `h_cap`. -/
theorem Captures.interpolate_default_oob_panic {C F : Type} (inst : Captures C)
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
      fail .panic := by
  unfold Captures.interpolate.default Captures.interpolate.default_loop
  let meas : F × Slice U8 × Vec U8 → Nat := fun s => s.2.1.val.length
  let inv : F × Slice U8 × Vec U8 → Prop := fun s =>
    InvF s.1 ∧
    interpolateBytes resolveFn getFn haystack.val s.1 s.2.1.val = none ∧
    s.2.2.val.length + interpolatePrefixLen resolveFn getFn haystack.val s.1 s.2.1.val ≤
      Isize.max.toNat
  have hloop_fail :
      loop (fun (name_to_index1, replacement1, dst1) =>
        Captures.interpolate.default_loop.body inst fnInst self haystack
          name_to_index1 replacement1 dst1)
        (name_to_index, replacement, dst) = fail .panic := by
    apply loop_fail_decr_nat meas inv .panic _ (name_to_index, replacement, dst)
    · rintro ⟨f, rep, d⟩ ⟨hfInv, hoob, hcapCur⟩
      unfold Captures.interpolate.default_loop.body
      simp only [core.slice.Slice.is_empty, bind_ok]
      by_cases hempty : rep.length = 0
      · have hnil : rep.val = [] := List.eq_nil_of_length_eq_zero hempty
        rw [hnil, interpolateBytes_none resolveFn getFn haystack.val f [] rfl] at hoob
        cases hoob
      · simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨o, hoEq, hoSpec⟩ := exists_ok_of_spec (h_memchr 36#u8 rep)
        rw [hoEq, bind_ok]
        cases o
        · have hfind : findByteIdx 36#u8 rep.val = none :=
            (findByteIdx_none_iff 36#u8 rep.val).mpr hoSpec
          rw [interpolateBytes_none resolveFn getFn haystack.val f rep.val hfind] at hoob
          cases hoob
        · rename_i idx
          dsimp only
          have hfind : findByteIdx 36#u8 rep.val = some idx.val :=
            (findByteIdx_some_iff 36#u8 rep.val idx.val).mpr hoSpec
          have hidx_lt : idx.val < rep.val.length := hoSpec.1
          have hidx_le : idx.val ≤ rep.val.length := Nat.le_of_lt hidx_lt
          rw [interpolateBytes_some resolveFn getFn haystack.val f rep.val idx.val hfind] at hoob
          rw [interpolatePrefixLen_some resolveFn getFn haystack.val f rep.val idx.val hfind] at hcapCur
          dsimp only at hoob hcapCur
          have hpref_ge : idx.val ≤
              (if ((rep.val.drop idx.val)[1]? == some 36#u8) = true then
                idx.val + 1 + interpolatePrefixLen resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 2)
              else
                match findCapRefBytes (rep.val.drop idx.val) with
                | none =>
                  idx.val + 1 + interpolatePrefixLen resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 1)
                | some (ref, endPos) =>
                  let (idx?, f1) := match ref with | .inl n => (some n, f) | .inr nm => resolveFn f nm
                  match idx? with
                  | none => idx.val + interpolatePrefixLen resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                  | some k =>
                    match getFn k with
                    | none => idx.val + interpolatePrefixLen resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                    | some m =>
                      if matchInBoundsBool m haystack.val.length = true then
                        idx.val + (sliceRange haystack.val m.start.val m.end.val).length +
                          interpolatePrefixLen resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                      else idx.val) := by
            split
            · scalar_tac
            · cases hcap : findCapRefBytes (rep.val.drop idx.val)
              · scalar_tac
              · rename_i crp; cases crp; rename_i ref endPos
                dsimp only
                cases hre : (match ref with | .inl n => (some n, f) | .inr nm => resolveFn f nm)
                rename_i idx? f1
                dsimp only
                cases idx?
                · dsimp only; exact Nat.le_add_right _ _
                · rename_i k
                  dsimp only
                  cases getFn k
                  · dsimp only; exact Nat.le_add_right _ _
                  · rename_i m
                    dsimp only
                    split
                    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
                    · exact Nat.le_refl _
          have hs_spec : core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) rep { «end» := idx } ⦃
              (s : Slice U8) => s.val = rep.val.slice 0 idx.val ∧ s.length = idx.val ⦄ := by
            step*
          obtain ⟨s, hsEq, hsVal, hsLen⟩ := exists_ok_of_spec hs_spec
          rw [hsEq, bind_ok]
          have hs_take : s.val = rep.val.take idx.val := by rw [hsVal, list_slice_zero_eq_take]
          have hd_ext_le : d.val.length + s.val.length ≤ Isize.max.toNat := by
            have : s.val.length = idx.val := hsLen
            scalar_tac
          obtain ⟨d1, hd1Eq, hd1Val⟩ := exists_ok_of_spec (h_extend d s hd_ext_le)
          dsimp only at hd1Eq
          rw [hd1Eq, bind_ok]
          have hd1_len : d1.val.length = d.val.length + idx.val := by
            rw [hd1Val, List.length_append, show s.val.length = idx.val from hsLen]
          have hrep1_spec : core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rep { start := idx } ⦃
              (r1 : Slice U8) => r1.val = rep.val.drop idx.val ∧ r1.length = rep.length - idx.val ⦄ := by
            step*
          obtain ⟨rep1, hrep1Eq, hrep1Val, hrep1Len⟩ := exists_ok_of_spec hrep1_spec
          rw [hrep1Eq, bind_ok]
          simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
          have hmap1_spec : core.option.Option.map_or
              (Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool C fnInst)
              rep1.val[(1#usize).val]? false () ⦃
              (b1 : Bool) => b1 = (rep1.val[1]? == some 36#u8) ⦄ := by
            apply h_core.2.2.1
              (Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool C fnInst)
              rep1.val[(1#usize).val]? false ()
              (fun b1 => b1 = (rep1.val[1]? == some 36#u8))
            change match rep1.val[1]? with
              | none => false = (rep1.val[1]? == some 36#u8)
              | some x =>
                (Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool C fnInst).call_once () x ⦃
                  (r : Bool) => r = (rep1.val[1]? == some 36#u8) ⦄
            cases hget : rep1.val[1]?
            · rfl
            · rename_i x
              simp only [Captures.interpolate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
                WP.spec_ok]
              by_cases hx : x = 36#u8
              · simp [hx]
              · simp [hx]
          obtain ⟨b1, hb1Eq, hb1Val⟩ := exists_ok_of_spec hmap1_spec
          rw [hb1Eq, bind_ok]
          subst hb1Val
          by_cases hdd : (rep1.val[1]? == some 36#u8) = true
          · simp only [hdd, ↓reduceIte]
            rw [hrep1Val] at hdd
            simp only [hdd, ↓reduceIte] at hoob hcapCur
            have hrec_none :
                interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 2) = none := by
              cases hrec : interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 2)
              · rfl
              · rw [hrec] at hoob; cases hoob
            have hd1_lt : d1.val.length < Usize.max := by
              have hle_us := isize_max_toNat_le_usize_max
              scalar_tac
            obtain ⟨d2, hd2Eq, hd2Val⟩ := exists_ok_of_spec (Vec.push_spec d1 36#u8 hd1_lt)
            rw [hd2Eq, bind_ok]
            have h2le : (2#usize).val ≤ rep1.val.length := by
              have hsome : (rep.val.drop idx.val)[1]? = some 36#u8 := beq_iff_eq.mp hdd
              have h1lt : 1 < (rep.val.drop idx.val).length := by
                by_contra hge
                have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                rw [hn] at hsome; cases hsome
              rw [hrep1Val]; scalar_tac
            have hrep2_spec : core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rep1 { start := 2#usize } ⦃
                (r2 : Slice U8) => r2.val = rep1.val.drop 2 ∧ r2.length = rep1.length - 2 ⦄ := by
              step*
            obtain ⟨rep2, hrep2Eq, hrep2Val, hrep2Len⟩ := exists_ok_of_spec hrep2_spec
            rw [hrep2Eq, bind_ok]
            right
            refine ⟨(f, rep2, d2), rfl, ⟨hfInv, ?_, ?_⟩, ?_⟩
            · rw [hrep2Val, hrep1Val]; exact hrec_none
            · rw [hd2Val, List.length_append, List.length_singleton, hd1_len, hrep2Val, hrep1Val]
              scalar_tac
            · dsimp only [meas]; rw [hrep2Val, hrep1Val, List.length_drop, List.length_drop]; scalar_tac
          · have hddf : (rep1.val[1]? == some 36#u8) = false := by
              cases h : (rep1.val[1]? == some 36#u8)
              · rfl
              · exact absurd h hdd
            simp only [hddf, Bool.false_eq_true, ↓reduceIte]
            rw [hrep1Val] at hddf
            simp only [hddf, Bool.false_eq_true, ↓reduceIte] at hoob hcapCur
            obtain ⟨o2, ho2Eq, ho2Spec⟩ := exists_ok_of_spec (find_cap_ref_spec rep1 h_core)
            rw [ho2Eq, bind_ok]
            cases o2
            · cases hcap : findCapRefBytes rep1.val
              · rw [hrep1Val] at hcap
                rw [hcap] at hoob hcapCur
                have hrec_none :
                    interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 1) = none := by
                  cases hrec : interpolateBytes resolveFn getFn haystack.val f ((rep.val.drop idx.val).drop 1)
                  · rfl
                  · rw [hrec] at hoob; cases hoob
                have hd1_lt : d1.val.length < Usize.max := by
                  have hle_us := isize_max_toNat_le_usize_max
                  scalar_tac
                obtain ⟨d2, hd2Eq, hd2Val⟩ := exists_ok_of_spec (Vec.push_spec d1 36#u8 hd1_lt)
                rw [hd2Eq, bind_ok]
                have h1le : (1#usize).val ≤ rep1.val.length := by
                  rw [hrep1Val, List.length_drop]; scalar_tac
                have hrep2_spec : core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rep1 { start := 1#usize } ⦃
                    (r2 : Slice U8) => r2.val = rep1.val.drop 1 ∧ r2.length = rep1.length - 1 ⦄ := by
                  step*
                obtain ⟨rep2, hrep2Eq, hrep2Val, hrep2Len⟩ := exists_ok_of_spec hrep2_spec
                simp only [hrep2Eq, bind_ok]
                right
                refine ⟨(f, rep2, d2), rfl, ⟨hfInv, ?_, ?_⟩, ?_⟩
                · rw [hrep2Val, hrep1Val]; exact hrec_none
                · rw [hd2Val, List.length_append, List.length_singleton, hd1_len, hrep2Val, hrep1Val]
                  scalar_tac
                · dsimp only [meas]; rw [hrep2Val, hrep1Val, List.length_drop, List.length_drop]; scalar_tac
              · rw [hcap] at ho2Spec; exact False.elim ho2Spec
            · rename_i cr
              dsimp only
              cases hcap : findCapRefBytes rep1.val
              · rw [hcap] at ho2Spec; exact False.elim ho2Spec
              · rename_i crp; cases crp; rename_i ref endPos
                rw [hcap] at ho2Spec
                obtain ⟨hcrMatch, hendLe⟩ := ho2Spec
                have hcrEndEq : cr.«end».val = endPos := hcrMatch.1
                rw [hrep1Val] at hcap
                rw [hcap] at hoob hcapCur
                dsimp only at hoob hcapCur
                have hendGe2 : 2 ≤ endPos := findCapRefBytes_end_ge_two (rep.val.drop idx.val) ref endPos hcap
                obtain ⟨⟨idx?, f1⟩, hresEq, hidxMap, hf1Eq, hf1Inv⟩ :=
                  exists_ok_of_spec (resolve_cap_spec fnInst InvF resolveFn h_res cr ref endPos f hcrMatch hfInv)
                rw [hresEq, bind_ok]
                have hcre_le : cr.«end».val ≤ rep1.val.length := by rw [hcrEndEq]; exact hendLe
                have hrep2_spec : core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rep1 { start := cr.«end» } ⦃
                    (r2 : Slice U8) => r2.val = rep1.val.drop cr.«end».val ∧
                      r2.length = rep1.length - cr.«end».val ⦄ := by
                  step*
                obtain ⟨rep2, hrep2Eq, hrep2Val, hrep2Len⟩ := exists_ok_of_spec hrep2_spec
                simp only [hrep2Eq, bind_ok]
                have hre : ∃ expIdx? expF1,
                    (match ref with | .inl n => (some n, f) | .inr nm => resolveFn f nm) =
                      (expIdx?, expF1) := ⟨_, _, rfl⟩
                rcases hre with ⟨expIdx?, expF1, hre⟩
                rw [hre] at hidxMap hf1Eq hoob hcapCur
                dsimp only at hidxMap hf1Eq
                subst hf1Eq
                cases idx? with
                | none =>
                  simp only [Option.map_none] at hidxMap
                  rw [← hidxMap] at hoob hcapCur
                  have hrec_none :
                      interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos) = none := by
                    cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                    · rfl
                    · rw [hrec] at hoob; cases hoob
                  right
                  refine ⟨(f1, rep2, d1), rfl, ⟨hf1Inv, ?_, ?_⟩, ?_⟩
                  · rw [hrep2Val, hcrEndEq, hrep1Val]; exact hrec_none
                  · rw [hd1_len, hrep2Val, hcrEndEq, hrep1Val]; scalar_tac
                  · dsimp only [meas]; rw [hrep2Val, hcrEndEq, hrep1Val, List.length_drop, List.length_drop]
                    scalar_tac
                | some i1 =>
                  simp only [Option.map_some] at hidxMap
                  rw [← hidxMap] at hoob hcapCur
                  dsimp only at hoob hcapCur
                  obtain ⟨o3, ho3Eq, ho3Val⟩ := exists_ok_of_spec (h_caps i1)
                  change (do
                    let o3 ← inst.get self i1
                    match o3 with
                    | none => ok (ControlFlow.cont (f1, rep2, d1))
                    | some range => do
                      let s1 ← CoreOpsIndexIndexMatchSliceU8.index haystack range
                      let dst2 ← alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
                        alloc.alloc.Global core.marker.CopyU8
                        (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) d1 s1
                      ok (ControlFlow.cont (f1, rep2, dst2))) = fail .panic ∨
                    ∃ s',
                      (do
                        let o3 ← inst.get self i1
                        match o3 with
                        | none => ok (ControlFlow.cont (f1, rep2, d1))
                        | some range => do
                          let s1 ← CoreOpsIndexIndexMatchSliceU8.index haystack range
                          let dst2 ← alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
                            alloc.alloc.Global core.marker.CopyU8
                            (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) d1 s1
                          ok (ControlFlow.cont (f1, rep2, dst2))) = ok (ControlFlow.cont s') ∧
                      inv s' ∧ meas s' < meas (f, rep, d)
                  rw [ho3Eq, bind_ok]
                  subst ho3Val
                  cases hget : getFn i1.val
                  · simp only [hget] at hoob hcapCur ⊢
                    have hrec_none :
                        interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos) = none := by
                      cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                      · rfl
                      · rw [hrec] at hoob; cases hoob
                    right
                    refine ⟨(f1, rep2, d1), rfl, ⟨hf1Inv, ?_, ?_⟩, ?_⟩
                    · rw [hrep2Val, hcrEndEq, hrep1Val]; exact hrec_none
                    · rw [hd1_len, hrep2Val, hcrEndEq, hrep1Val]
                      simpa only [Nat.add_assoc] using hcapCur
                    · dsimp only [meas]; rw [hrep2Val, hcrEndEq, hrep1Val, List.length_drop, List.length_drop]
                      scalar_tac
                  · rename_i range
                    simp only [hget] at hoob hcapCur ⊢
                    by_cases hmb : matchInBoundsBool range haystack.val.length = true
                    · simp only [hmb, ↓reduceIte] at hoob hcapCur
                      have hrec_none :
                          interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos) = none := by
                        cases hrec : interpolateBytes resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)
                        · rfl
                        · rw [hrec] at hoob; cases hoob
                      have hbounds : MatchInBounds range haystack.val.length :=
                        (matchInBoundsBool_iff range haystack.val.length).mp hmb
                      obtain ⟨s1, hs1Eq, hs1Val⟩ :=
                        exists_ok_of_spec (SliceU8.index_match_spec haystack range hbounds)
                      rw [hs1Eq, bind_ok]
                      have hd1_s1_le : d1.val.length + s1.val.length ≤ Isize.max.toNat := by
                        rw [hd1_len, hs1Val]
                        have hle : d.val.length + idx.val + (sliceRange haystack.val range.start.val range.end.val).length ≤
                            d.val.length + (idx.val + (sliceRange haystack.val range.start.val range.end.val).length +
                              interpolatePrefixLen resolveFn getFn haystack.val f1 ((rep.val.drop idx.val).drop endPos)) := by
                          scalar_tac
                        exact Nat.le_trans hle hcapCur
                      obtain ⟨d2, hd2Eq, hd2Val⟩ := exists_ok_of_spec (h_extend d1 s1 hd1_s1_le)
                      dsimp only at hd2Eq
                      rw [hd2Eq, bind_ok]
                      right
                      refine ⟨(f1, rep2, d2), rfl, ⟨hf1Inv, ?_, ?_⟩, ?_⟩
                      · rw [hrep2Val, hcrEndEq, hrep1Val]; exact hrec_none
                      · rw [hd2Val, List.length_append, hd1_len, hs1Val, hrep2Val, hcrEndEq, hrep1Val]
                        simpa only [Nat.add_assoc] using hcapCur
                      · dsimp only [meas]; rw [hrep2Val, hcrEndEq, hrep1Val, List.length_drop, List.length_drop]
                        scalar_tac
                    · have hbad : ¬ MatchInBounds range haystack.val.length := fun hb =>
                        hmb ((matchInBoundsBool_iff range haystack.val.length).mpr hb)
                      rw [SliceU8.index_match_panic haystack range hbad, bind_fail]
                      left; rfl
    · exact ⟨h_inv, h_oob, h_cap⟩
  rw [hloop_fail, bind_fail]

/-! ## `NoError` -/

/-- **Spec theorem for `<NoError as Error>::description`**

Always returns the static string `"no error"`.
Claim: `exact`. -/
@[step]
theorem NoError.description_spec (self : NoError) :
    CoreErrorError.description self ⦃ (s : Str) => s = toStr "no error" ⦄ := by
  unfold CoreErrorError.description
  simp

/-- **Spec theorem for `<NoError as PartialEq>::eq`**

Always returns `true` for any two `NoError` values.
Claim: `exact`. -/
@[step]
theorem NoError.eq_spec (self other : NoError) :
    CoreCmpPartialEqNoError.eq self other ⦃ (b : Bool) => b = true ⦄ := by
  unfold CoreCmpPartialEqNoError.eq
  simp [core.cmp.impls.PartialEqUnit.eq]

/-- `<NoError as Display>::fmt` always panics (`panic!("BUG for NoError: ...")`).
Claim: `exact`. -/
theorem NoError.display_panic (self : NoError) (f : core.fmt.Formatter) :
    CoreFmtDisplay.fmt self f = fail .panic := by
  rfl

/-- `<io::Error as From<NoError>>::from` always panics (`panic!("BUG for NoError: ...")`),
converting `NoError` into `io::Error`.
Claim: `exact`. -/
theorem NoError.into_io_error_panic (ne : NoError) :
    CoreConvertFromNoError.from ne = fail .panic := by
  rfl

/-! ## `Matcher` trait defaults -/

/-- **Spec theorem for `grep_matcher::Matcher::capture_count` (default)**

Defaults to `0` capture groups.
Claim: `exact`. -/
@[step]
theorem Matcher.capture_count_default_spec {M : Type} (C E : Type) (self : M) :
    Matcher.capture_count.default C E self ⦃ (n : Usize) => n = 0#usize ⦄ := by
  unfold Matcher.capture_count.default
  simp

/-- **Spec theorem for `grep_matcher::Matcher::capture_index` (default)**

Defaults to `none` for every capture name.
Claim: `exact`. -/
@[step]
theorem Matcher.capture_index_default_spec {M : Type} (C E : Type)
    (self : M) (capName : Str) :
    Matcher.capture_index.default C E self capName ⦃ (res : Option Usize) => res = none ⦄ := by
  unfold Matcher.capture_index.default
  simp

/-- **Spec theorem for `grep_matcher::Matcher::captures_at` (default)**

Defaults to `Ok false` leaving `caps` unchanged.
Claim: `exact`. -/
@[step]
theorem Matcher.captures_at_default_spec {M C : Type} (E : Type)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) :
    Matcher.captures_at.default E self haystack pos caps ⦃
      ((res, caps') : core.result.Result Bool E × C) =>
      match res with
      | .Ok b => b = false ∧ caps' = caps
      | .Err _ => False ⦄ := by
  unfold Matcher.captures_at.default
  simp

/-- **Spec theorem for `grep_matcher::Matcher::non_matching_bytes` (default)**

Defaults to `none` (no non-matching byte set optimization).
Claim: `exact`. -/
@[step]
theorem Matcher.non_matching_bytes_default_spec {M : Type} (C E : Type) (self : M) :
    Matcher.non_matching_bytes.default C E self ⦃ (res : Option ByteSet) => res = none ⦄ := by
  unfold Matcher.non_matching_bytes.default
  simp

/-- **Spec theorem for `grep_matcher::Matcher::line_terminator` (default)**

Defaults to `none` (no fixed line terminator).
Claim: `exact`. -/
@[step]
theorem Matcher.line_terminator_default_spec {M : Type} (C E : Type) (self : M) :
    Matcher.line_terminator.default C E self ⦃ (res : Option LineTerminator) => res = none ⦄ := by
  unfold Matcher.line_terminator.default
  simp

/-- **Spec theorem for `grep_matcher::Matcher::find` (default)**

Delegates to `find_at` with initial search cursor `0` (does not anchor the match
at `0`).
Claim: `conditional` on `h_find_at`. -/
@[step]
theorem Matcher.find_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8)
    (P : core.result.Result (Option Match) E → Prop)
    (h_find_at : inst.find_at self haystack 0#usize ⦃ (r : core.result.Result (Option Match) E) =>
      P r ⦄) :
    Matcher.find.default inst self haystack ⦃ (r : core.result.Result (Option Match) E) =>
      P r ⦄ := by
  unfold Matcher.find.default
  exact h_find_at

/-- **Spec theorem for `grep_matcher::Matcher::captures` (default)**

Delegates to `captures_at` with initial search cursor `0`.
Claim: `conditional` on `h_cap_at`. -/
@[step]
theorem Matcher.captures_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (caps : C)
    (P : core.result.Result Bool E → C → Prop)
    (h_cap_at : inst.captures_at self haystack 0#usize caps ⦃
      ((r, c) : core.result.Result Bool E × C) => P r c ⦄) :
    Matcher.captures.default inst self haystack caps ⦃
      ((r, c) : core.result.Result Bool E × C) => P r c ⦄ := by
  unfold Matcher.captures.default
  exact h_cap_at

/-- **Spec theorem for `grep_matcher::Matcher::shortest_match_at` (default)**

Returns the end offset of the match returned by `find_at` (or `none` if no
match), propagating matcher errors (no minimality claim beyond `find_at`).
Claim: `conditional` on `h_find_at`. -/
@[step]
theorem Matcher.shortest_match_at_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize)
    (findRes : core.result.Result (Option Match) E)
    (h_find_at : inst.find_at self haystack pos ⦃
      (r : core.result.Result (Option Match) E) => r = findRes ⦄) :
    Matcher.shortest_match_at.default inst self haystack pos ⦃
      (res : core.result.Result (Option Usize) E) =>
      match res with
      | .Ok none => findRes = .Ok none
      | .Ok (some endPos) => ∃ m, findRes = .Ok (some m) ∧ m.end = endPos
      | .Err err => findRes = .Err err ⦄ := by
  unfold Matcher.shortest_match_at.default
  apply WP.spec_bind h_find_at
  intro r hr
  subst hr
  cases r
  · rename_i o
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    cases o
    · simp [core.option.Option.map]
    · rename_i m
      simp [core.option.Option.map,
        Matcher.shortest_match_at.closure.Insts.CoreOpsFunctionFnOnceTupleMatchUsize.call_once]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- **Spec theorem for `grep_matcher::Matcher::shortest_match` (default)**

Delegates to `shortest_match_at` with initial search cursor `0`.
Claim: `conditional` on `h_short_at`. -/
@[step]
theorem Matcher.shortest_match_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8)
    (P : core.result.Result (Option Usize) E → Prop)
    (h_short_at : inst.shortest_match_at self haystack 0#usize ⦃
      (r : core.result.Result (Option Usize) E) => P r ⦄) :
    Matcher.shortest_match.default inst self haystack ⦃
      (r : core.result.Result (Option Usize) E) => P r ⦄ := by
  unfold Matcher.shortest_match.default
  exact h_short_at

/-- **Spec theorem for `grep_matcher::Matcher::is_match_at` (default)**

Returns `Ok true` iff `shortest_match_at` returns `Ok (some _)`, propagating
matcher errors.
Claim: `conditional` on `h_short_at`. -/
@[step]
theorem Matcher.is_match_at_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize)
    (shortRes : core.result.Result (Option Usize) E)
    (h_short_at : inst.shortest_match_at self haystack pos ⦃
      (r : core.result.Result (Option Usize) E) => r = shortRes ⦄) :
    Matcher.is_match_at.default inst self haystack pos ⦃
      (res : core.result.Result Bool E) =>
      match res with
      | .Ok b => ∃ o, shortRes = .Ok o ∧ b = o.isSome
      | .Err err => shortRes = .Err err ⦄ := by
  unfold Matcher.is_match_at.default
  apply WP.spec_bind h_short_at
  intro r hr
  subst hr
  cases r
  · rename_i o
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- **Spec theorem for `grep_matcher::Matcher::is_match` (default)**

Delegates to `is_match_at` with initial search cursor `0`.
Claim: `conditional` on `h_is_match_at`. -/
@[step]
theorem Matcher.is_match_default_spec {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8)
    (P : core.result.Result Bool E → Prop)
    (h_is_match_at : inst.is_match_at self haystack 0#usize ⦃
      (r : core.result.Result Bool E) => P r ⦄) :
    Matcher.is_match.default inst self haystack ⦃
      (r : core.result.Result Bool E) => P r ⦄ := by
  unfold Matcher.is_match.default
  exact h_is_match_at

/-- **Spec theorem for `grep_matcher::Matcher::find_candidate_line` (default)**

Wraps any `shortest_match` offset as `LineMatchKind.Confirmed`, never returning
`LineMatchKind.Candidate`, and propagates matcher errors.
Claim: `conditional` on `h_short`. -/
@[step]
theorem Matcher.find_candidate_line_default_spec {M C E : Type} (inst : Matcher M C E)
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
      | .Err err => shortRes = .Err err ⦄ := by
  unfold Matcher.find_candidate_line.default
  apply WP.spec_bind h_short
  intro r hr
  subst hr
  cases r
  · rename_i o
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    cases o
    · simp [core.option.Option.map]
    · simp [core.option.Option.map,
        P.Insts.CoreOpsFunctionFnOnceTupleUsizeLineMatchKind.call_once,
        LineMatchKind.Confirmed.constructor]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem optUsize_eq_iff_map_val (a : Usize) (b : Option Usize) :
    (some a = b) ↔ (some a.val = b.map (·.val)) := by
  cases b
  · simp
  · rename_i u
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h; subst h; rfl
    · intro h; exact UScalar.eq_of_val_eq h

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
@[step]
theorem Matcher.try_find_iter_at_default_spec {M F C E E2 : Type}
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
        tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none = .Err e ⦄ := by
  unfold Matcher.try_find_iter_at.default Matcher.try_find_iter_at.default_loop
  let target := tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none
  let meas : F × Usize × Option Usize → Nat := fun s => haystack.val.length + 1 - s.2.1.val
  let inv : F × Usize × Option Usize → Prop := fun s =>
    (∃ c, c ≤ s.2.1.val ∧ Inv c s.1) ∧
    tryFindIterSpec haystack.val.length findFn cbFn s.1 s.2.1.val (s.2.2.map (·.val)) = target
  have hloop :
      loop
        (fun (matched1, last_end1, last_match1) =>
          Matcher.try_find_iter_at.default_loop.body inst fnInst self haystack
            matched1 last_end1 last_match1)
        (matched, pos, none)
        ⦃ (res : core.result.Result (core.result.Result Unit E2) E) => res = target ⦄ := by
    apply loop.spec_decr_nat meas inv (fun res => res = target) _ (matched, pos, none)
    · rintro ⟨f, lastEnd, lastMatch⟩ ⟨⟨c, hcLe, hcInv⟩, hspec⟩
      unfold Matcher.try_find_iter_at.default_loop.body
      by_cases hgt : lastEnd > Slice.len haystack
      · have hgt' : lastEnd.val > haystack.val.length := by scalar_tac
        simp only [hgt, ↓reduceIte, WP.spec_ok]
        unfold tryFindIterSpec at hspec
        simp only [hgt', ↓reduceIte] at hspec
        exact hspec
      · have hle : lastEnd.val ≤ haystack.val.length := by scalar_tac
        have hnotgt : ¬ (lastEnd.val > haystack.val.length) := by scalar_tac
        simp only [hgt, ↓reduceIte]
        apply WP.spec_bind (h_find.1 lastEnd hle)
        intro r hr
        subst hr
        unfold tryFindIterSpec at hspec
        simp only [hnotgt, ↓reduceIte] at hspec
        cases hf : findFn lastEnd.val
        · rename_i optM
          rw [hf] at hspec
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          cases optM
          · simp only [WP.spec_ok]
            exact hspec
          · rename_i m
            have ⟨hmStart, hmBounds⟩ := h_find.2 lastEnd.val m hle hf
            have hmValid : m.start.val ≤ m.end.val := hmBounds.1
            have hmEndLe : m.end.val ≤ haystack.val.length := hmBounds.2
            by_cases hempty : m.start = m.end
            · simp only [hempty, ↓reduceIte] at hspec ⊢
              have hadd_le : m.end.val + (1#usize).val ≤ Usize.max := by scalar_tac
              have hinc : lastEnd.val < m.end.val + 1 := by
                have hse : m.start.val = m.end.val := congrArg (·.val) hempty
                scalar_tac
              simp only [hinc, ↓reduceIte] at hspec
              step as ⟨lastEnd1, hle1⟩
              apply WP.spec_bind (h_core.2.2.2.1 (some m.end) lastMatch)
              intro b hb
              subst hb
              by_cases hskip : some m.end = lastMatch
              · have hskip' : some m.end.val = lastMatch.map (·.val) :=
                  (optUsize_eq_iff_map_val m.end lastMatch).mp hskip
                simp only [hskip, decide_true, ↓reduceIte, WP.spec_ok]
                simp only [hskip', ↓reduceIte] at hspec
                refine ⟨⟨⟨c, by scalar_tac, hcInv⟩, ?_⟩, ?_⟩
                · simpa [hle1] using hspec
                · dsimp only [meas]; scalar_tac
              · have hskip' : ¬ (some m.end.val = lastMatch.map (·.val)) := fun h =>
                  hskip ((optUsize_eq_iff_map_val m.end lastMatch).mpr h)
                simp only [hskip, decide_false, Bool.false_eq_true, ↓reduceIte]
                simp only [hskip', ↓reduceIte] at hspec
                have hcall := h_cb c f m m hcInv ⟨rfl, Nat.le_trans hcLe hmStart, hmBounds⟩
                apply WP.spec_bind hcall
                rintro ⟨r1, f1⟩ ⟨hpair, hcont⟩
                change (match r1 with
                  | core.result.Result.Ok b1 =>
                    if b1 = true then ok (ControlFlow.cont (f1, lastEnd1, some m.end))
                    else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ())))
                  | core.result.Result.Err err =>
                    ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err)))) ⦃ _ ⦄
                cases hcb_eq : cbFn f m
                rename_i cbR cbF
                rw [hcb_eq] at hpair hspec
                injection hpair with hr1 hf1
                subst hr1; subst hf1
                cases r1
                · rename_i contB
                  cases contB
                  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    exact hspec
                  · simp only [↓reduceIte, WP.spec_ok]
                    have hinvNext : Inv (iterNextEnd m) f1 := hcont rfl
                    have hnextEq : iterNextEnd m = lastEnd1.val := by
                      unfold iterNextEnd
                      simp [hempty, hle1]
                    rw [hnextEq] at hinvNext
                    refine ⟨⟨⟨lastEnd1.val, Nat.le_refl _, hinvNext⟩, ?_⟩, ?_⟩
                    · simpa [hle1] using hspec
                    · dsimp only [meas]; scalar_tac
                · rw [WP.spec_ok]
                  exact hspec
            · simp only [hempty, ↓reduceIte] at hspec ⊢
              have hlt_se : m.start.val < m.end.val := by
                by_contra hge
                exact hempty (UScalar.eq_of_val_eq (Nat.le_antisymm hmValid (Nat.le_of_not_lt hge)))
              have hinc : lastEnd.val < m.end.val := by scalar_tac
              simp only [hinc, ↓reduceIte] at hspec
              have hcall := h_cb c f m m hcInv ⟨rfl, Nat.le_trans hcLe hmStart, hmBounds⟩
              apply WP.spec_bind hcall
              rintro ⟨r1, f1⟩ ⟨hpair, hcont⟩
              change (match r1 with
                | core.result.Result.Ok b =>
                  if b = true then ok (ControlFlow.cont (f1, m.end, some m.end))
                  else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ())))
                | core.result.Result.Err err =>
                  ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err)))) ⦃ _ ⦄
              cases hcb_eq : cbFn f m
              rename_i cbR cbF
              rw [hcb_eq] at hpair hspec
              injection hpair with hr1 hf1
              subst hr1; subst hf1
              cases r1
              · rename_i contB
                cases contB
                · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                  exact hspec
                · simp only [↓reduceIte, WP.spec_ok]
                  have hinvNext : Inv (iterNextEnd m) f1 := hcont rfl
                  have hnextEq : iterNextEnd m = m.end.val := by
                    unfold iterNextEnd
                    simp [hempty]
                  rw [hnextEq] at hinvNext
                  refine ⟨⟨⟨m.end.val, Nat.le_refl _, hinvNext⟩, ?_⟩, ?_⟩
                  · simpa using hspec
                  · dsimp only [meas]; scalar_tac
              · rw [WP.spec_ok]
                exact hspec
        · rename_i err
          rw [hf] at hspec
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
          exact hspec
    · exact ⟨⟨pos.val, Nat.le_refl _, h_inv⟩, rfl⟩
  apply WP.spec_mono hloop
  intro res hres
  subst hres
  cases ht : target
  · rename_i inner
    cases inner
    · rename_i u; cases u; exact ht
    · exact ht
  · exact ht

/-- **Spec theorem for `grep_matcher::Matcher::try_find_iter` (default)**

Delegates to `try_find_iter_at` with initial search cursor `0`.
Claim: `conditional` on `h_iter_at`. -/
@[step]
theorem Matcher.try_find_iter_default_spec {M F C E E2 : Type}
    (inst : Matcher M C E)
    (fnInst : FnMut F Match (core.result.Result Bool E2))
    (self : M) (haystack : Slice U8) (matched : F)
    (P : core.result.Result (core.result.Result Unit E2) E → Prop)
    (h_iter_at : inst.try_find_iter_at fnInst self haystack 0#usize matched ⦃
      (r : core.result.Result (core.result.Result Unit E2) E) => P r ⦄) :
    Matcher.try_find_iter.default inst fnInst self haystack matched ⦃
      (r : core.result.Result (core.result.Result Unit E2) E) => P r ⦄ := by
  unfold Matcher.try_find_iter.default
  exact h_iter_at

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
@[step]
theorem Matcher.try_captures_iter_at_default_spec {M F C E E2 : Type}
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
      res = st ∧ outCaps = caps' ⦄ := by
  unfold Matcher.try_captures_iter_at.default Matcher.try_captures_iter_at.default_loop
  let meas : C × F × Usize × Option Usize → Nat := fun s => haystack.val.length + 1 - s.2.2.1.val
  let inv : C × F × Usize × Option Usize → Prop := fun s =>
    CapInv s.1 ∧
    (∃ c, c ≤ s.2.2.1.val ∧ Inv c s.2.1) ∧
    tryCapturesIterOutcome haystack.val.length capFn firstMatchFn cbFn
      s.1 s.2.1 s.2.2.1.val (s.2.2.2.map (·.val)) = .Done st caps'
  have hloop :
      loop (fun x => match x with
        | (caps1, matched1, last_end1, last_match1) =>
          Matcher.try_captures_iter_at.default_loop.body inst fnInst self haystack
            caps1 matched1 last_end1 last_match1)
        (caps, matched, pos, none)
        ⦃ (p : core.result.Result (core.result.Result Unit E2) E × C) =>
          p.1 = st ∧ p.2 = caps' ⦄ := by
    apply loop.spec_decr_nat meas inv _ _ (caps, matched, pos, none)
    · rintro ⟨cs, f, lastEnd, lastMatch⟩ ⟨hcsInv, ⟨c, hcLe, hcInv⟩, hspec⟩
      unfold Matcher.try_captures_iter_at.default_loop.body
      by_cases hgt : lastEnd > Slice.len haystack
      · have hgt' : lastEnd.val > haystack.val.length := by scalar_tac
        simp only [hgt, ↓reduceIte, WP.spec_ok]
        unfold tryCapturesIterOutcome at hspec
        simp only [hgt', ↓reduceIte, CapturesIterOutcome.Done.injEq] at hspec
        exact ⟨hspec.1, hspec.2⟩
      · have hle : lastEnd.val ≤ haystack.val.length := by scalar_tac
        have hnotgt : ¬ (lastEnd.val > haystack.val.length) := by scalar_tac
        simp only [hgt, ↓reduceIte]
        apply WP.spec_bind (h_cap.1 lastEnd cs hle hcsInv)
        rintro ⟨r, cs1⟩ ⟨hpair, hcs1Inv⟩
        change (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            if val = true then do
              let o ← inst.CapturesInst.get cs1 0#usize
              let m ← core.option.Option.unwrap o
              if m.start = m.end then do
                let last_end1 ← m.end + 1#usize
                let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
                  core.cmp.PartialEqUsize (some m.end) lastMatch
                if b = true then ok (ControlFlow.cont (cs1, f, last_end1, lastMatch))
                else do
                  let (r1, matched1) ← fnInst.call_mut f cs1
                  match r1 with
                  | core.result.Result.Ok b1 =>
                    if b1 = true then ok (ControlFlow.cont (cs1, matched1, last_end1, some m.end))
                    else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                  | core.result.Result.Err err =>
                    ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))
              else do
                let (r1, matched1) ← fnInst.call_mut f cs1
                match r1 with
                | core.result.Result.Ok b =>
                  if b = true then ok (ControlFlow.cont (cs1, matched1, m.end, some m.end))
                  else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                | core.result.Result.Err err =>
                  ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))
            else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (core.result.Result Unit E2) (core.convert.FromSame E) residual
            ok (ControlFlow.done (r1, cs1))) ⦃ _ ⦄
        unfold tryCapturesIterOutcome at hspec
        simp only [hnotgt, ↓reduceIte] at hspec
        cases hcf : capFn lastEnd.val cs
        rename_i r0 cs0
        rw [hcf] at hpair hspec
        injection hpair with hr0 hcs0
        subst hr0; subst hcs0
        cases r
        · rename_i found
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          cases found
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            simp only [CapturesIterOutcome.Done.injEq] at hspec
            exact ⟨hspec.1, hspec.2⟩
          · simp only [↓reduceIte]
            have hget := h_cap.2 lastEnd.val cs cs1 hle hcsInv hcf
            apply WP.spec_bind hget
            rintro o ⟨hoEq, hoBounds⟩
            subst hoEq
            cases hfm : firstMatchFn cs1
            · rw [hfm] at hspec
              cases hspec
            · rename_i m
              rw [hfm] at hspec hoBounds
              have ⟨hmStart, hmBounds⟩ := hoBounds
              have hmValid : m.start.val ≤ m.end.val := hmBounds.1
              have hmEndLe : m.end.val ≤ haystack.val.length := hmBounds.2
              simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
              by_cases hempty : m.start = m.end
              · simp only [hempty, ↓reduceIte] at hspec ⊢
                have hadd_le : m.end.val + (1#usize).val ≤ Usize.max := by scalar_tac
                have hinc : lastEnd.val < m.end.val + 1 := by
                  have hse : m.start.val = m.end.val := congrArg (·.val) hempty
                  scalar_tac
                simp only [hinc, ↓reduceIte] at hspec
                step as ⟨lastEnd1, hle1⟩
                apply WP.spec_bind (h_core.2.2.2.1 (some m.end) lastMatch)
                intro b hb
                subst hb
                by_cases hskip : some m.end = lastMatch
                · have hskip' : some m.end.val = lastMatch.map (·.val) :=
                    (optUsize_eq_iff_map_val m.end lastMatch).mp hskip
                  simp only [hskip, decide_true, ↓reduceIte, WP.spec_ok]
                  simp only [hskip', ↓reduceIte] at hspec
                  refine ⟨⟨hcs1Inv, ⟨c, by scalar_tac, hcInv⟩, ?_⟩, ?_⟩
                  · simpa [hle1] using hspec
                  · dsimp only [meas]; scalar_tac
                · have hskip' : ¬ (some m.end.val = lastMatch.map (·.val)) := fun h =>
                    hskip ((optUsize_eq_iff_map_val m.end lastMatch).mpr h)
                  simp only [hskip, decide_false, Bool.false_eq_true, ↓reduceIte]
                  simp only [hskip', ↓reduceIte] at hspec
                  have hcall := h_cb c f cs1 m hcInv
                    ⟨hcs1Inv, hfm, Nat.le_trans hcLe hmStart, hmBounds⟩
                  apply WP.spec_bind hcall
                  rintro ⟨r1, f1⟩ ⟨hpair1, hcont⟩
                  change (match r1 with
                    | core.result.Result.Ok b1 =>
                      if b1 = true then ok (ControlFlow.cont (cs1, f1, lastEnd1, some m.end))
                      else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                    | core.result.Result.Err err =>
                      ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))) ⦃ _ ⦄
                  cases hcb_eq : cbFn f cs1
                  rename_i cbR cbF
                  rw [hcb_eq] at hpair1 hspec
                  injection hpair1 with hr1 hf1
                  subst hr1; subst hf1
                  cases r1
                  · rename_i contB
                    cases contB
                    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                      simp only [CapturesIterOutcome.Done.injEq] at hspec
                      exact ⟨hspec.1, hspec.2⟩
                    · simp only [↓reduceIte, WP.spec_ok]
                      have hinvNext : Inv (iterNextEnd m) f1 := hcont rfl
                      have hnextEq : iterNextEnd m = lastEnd1.val := by
                        unfold iterNextEnd
                        simp [hempty, hle1]
                      rw [hnextEq] at hinvNext
                      refine ⟨⟨hcs1Inv, ⟨lastEnd1.val, Nat.le_refl _, hinvNext⟩, ?_⟩, ?_⟩
                      · simpa [hle1] using hspec
                      · dsimp only [meas]; scalar_tac
                  · rw [WP.spec_ok]
                    simp only [CapturesIterOutcome.Done.injEq] at hspec
                    exact ⟨hspec.1, hspec.2⟩
              · simp only [hempty, ↓reduceIte] at hspec ⊢
                have hlt_se : m.start.val < m.end.val := by
                  by_contra hge
                  exact hempty (UScalar.eq_of_val_eq (Nat.le_antisymm hmValid (Nat.le_of_not_lt hge)))
                have hinc : lastEnd.val < m.end.val := by scalar_tac
                simp only [hinc, ↓reduceIte] at hspec
                have hcall := h_cb c f cs1 m hcInv
                  ⟨hcs1Inv, hfm, Nat.le_trans hcLe hmStart, hmBounds⟩
                apply WP.spec_bind hcall
                rintro ⟨r1, f1⟩ ⟨hpair1, hcont⟩
                change (match r1 with
                  | core.result.Result.Ok b =>
                    if b = true then ok (ControlFlow.cont (cs1, f1, m.end, some m.end))
                    else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                  | core.result.Result.Err err =>
                    ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))) ⦃ _ ⦄
                cases hcb_eq : cbFn f cs1
                rename_i cbR cbF
                rw [hcb_eq] at hpair1 hspec
                injection hpair1 with hr1 hf1
                subst hr1; subst hf1
                cases r1
                · rename_i contB
                  cases contB
                  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    simp only [CapturesIterOutcome.Done.injEq] at hspec
                    exact ⟨hspec.1, hspec.2⟩
                  · simp only [↓reduceIte, WP.spec_ok]
                    have hinvNext : Inv (iterNextEnd m) f1 := hcont rfl
                    have hnextEq : iterNextEnd m = m.end.val := by
                      unfold iterNextEnd
                      simp [hempty]
                    rw [hnextEq] at hinvNext
                    refine ⟨⟨hcs1Inv, ⟨m.end.val, Nat.le_refl _, hinvNext⟩, ?_⟩, ?_⟩
                    · simpa using hspec
                    · dsimp only [meas]; scalar_tac
                · rw [WP.spec_ok]
                  simp only [CapturesIterOutcome.Done.injEq] at hspec
                  exact ⟨hspec.1, hspec.2⟩
        · simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
          simp only [CapturesIterOutcome.Done.injEq] at hspec
          exact ⟨hspec.1, hspec.2⟩
    · exact ⟨h_cap_inv, ⟨pos.val, Nat.le_refl _, h_inv⟩, h_done⟩
  exact WP.spec_mono hloop (fun ⟨a, b⟩ h => h)

/-- `Matcher::try_captures_iter_at` panics (`fail .panic`) whenever any
reachable iteration (either the initial call or after any finite successful
prefix) reports `Ok true` with capture group `0` equal to `none`, as captured
by `tryCapturesIterOutcome = .MissingGroup0`. Joint returning witness:
`matcherIterationModels_witness` and `grepMatcherCoreContract_witness`.
Claim: `conditional` on `GrepMatcherCoreContract`, `h_len`, `h_cap_inv`,
`h_inv`, `CapturesAtModel`, `CallbackModel`, and `h_miss`. -/
theorem Matcher.try_captures_iter_at_default_missing_group0_panic {M F C E E2 : Type}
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
      fail .panic := by
  have spec_eq_ok : ∀ {α : Type} {m : Result α} {v : α},
      (m ⦃ (x : α) => x = v ⦄) → m = ok v := by
    intro α m v h
    cases m
    · rename_i r
      simp only [WP.spec_ok] at h
      rw [h]
    · simp only [WP.spec_vis] at h
    · simp only [WP.spec_div] at h
  unfold Matcher.try_captures_iter_at.default Matcher.try_captures_iter_at.default_loop
  let meas : C × F × Usize × Option Usize → Nat := fun s => haystack.val.length + 1 - s.2.2.1.val
  let inv : C × F × Usize × Option Usize → Prop := fun s =>
    CapInv s.1 ∧
    (∃ c, c ≤ s.2.2.1.val ∧ Inv c s.2.1) ∧
    tryCapturesIterOutcome haystack.val.length capFn firstMatchFn cbFn
      s.1 s.2.1 s.2.2.1.val (s.2.2.2.map (·.val)) = .MissingGroup0
  apply loop_fail_decr_nat meas inv .panic _ (caps, matched, pos, none)
  · rintro ⟨cs, f, lastEnd, lastMatch⟩ ⟨hcsInv, ⟨c, hcLe, hcInv⟩, hspec⟩
    unfold Matcher.try_captures_iter_at.default_loop.body
    by_cases hgt : lastEnd > Slice.len haystack
    · have hgt' : lastEnd.val > haystack.val.length := by scalar_tac
      unfold tryCapturesIterOutcome at hspec
      simp only [hgt', ↓reduceIte] at hspec
      cases hspec
    · have hle : lastEnd.val ≤ haystack.val.length := by scalar_tac
      have hnotgt : ¬ (lastEnd.val > haystack.val.length) := by scalar_tac
      simp only [hgt, ↓reduceIte]
      unfold tryCapturesIterOutcome at hspec
      simp only [hnotgt, ↓reduceIte] at hspec
      have hcapRes := h_cap.1 lastEnd cs hle hcsInv
      cases hcf : capFn lastEnd.val cs
      rename_i r cs1
      rw [hcf] at hspec
      have hcapOk : inst.captures_at self haystack lastEnd cs = ok (r, cs1) :=
        spec_eq_ok (WP.spec_mono hcapRes (fun ⟨res, caps'⟩ hp => by rw [hp.1, hcf]))
      rw [hcapOk, WP.spec_ok] at hcapRes
      rw [hcapOk, bind_ok]
      cases r
      · rename_i found
        have hstep :
            (do
              let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok found : core.result.Result Bool E)
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                if val = true then do
                  let o ← inst.CapturesInst.get cs1 0#usize
                  let m ← core.option.Option.unwrap o
                  if m.start = m.end then do
                    let last_end1 ← m.end + 1#usize
                    let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
                      core.cmp.PartialEqUsize (some m.end) lastMatch
                    if b = true then ok (ControlFlow.cont (cs1, f, last_end1, lastMatch))
                    else do
                      let (r1, matched1) ← fnInst.call_mut f cs1
                      match r1 with
                      | core.result.Result.Ok b1 =>
                        if b1 = true then ok (ControlFlow.cont (cs1, matched1, last_end1, some m.end))
                        else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                      | core.result.Result.Err err =>
                        ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))
                  else do
                    let (r1, matched1) ← fnInst.call_mut f cs1
                    match r1 with
                    | core.result.Result.Ok b =>
                      if b = true then ok (ControlFlow.cont (cs1, matched1, m.end, some m.end))
                      else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                    | core.result.Result.Err err =>
                      ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))
                else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
              | core.ops.control_flow.ControlFlow.Break residual => do
                let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (core.result.Result Unit E2) (core.convert.FromSame E) residual
                ok (ControlFlow.done (r1, cs1))) = fail .panic ∨
            ∃ s',
              (do
                let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok found : core.result.Result Bool E)
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  if val = true then do
                    let o ← inst.CapturesInst.get cs1 0#usize
                    let m ← core.option.Option.unwrap o
                    if m.start = m.end then do
                      let last_end1 ← m.end + 1#usize
                      let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
                        core.cmp.PartialEqUsize (some m.end) lastMatch
                      if b = true then ok (ControlFlow.cont (cs1, f, last_end1, lastMatch))
                      else do
                        let (r1, matched1) ← fnInst.call_mut f cs1
                        match r1 with
                        | core.result.Result.Ok b1 =>
                          if b1 = true then ok (ControlFlow.cont (cs1, matched1, last_end1, some m.end))
                          else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                        | core.result.Result.Err err =>
                          ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))
                    else do
                      let (r1, matched1) ← fnInst.call_mut f cs1
                      match r1 with
                      | core.result.Result.Ok b =>
                        if b = true then ok (ControlFlow.cont (cs1, matched1, m.end, some m.end))
                        else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                      | core.result.Result.Err err =>
                        ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Err err), cs1))
                  else ok (ControlFlow.done (core.result.Result.Ok (core.result.Result.Ok ()), cs1))
                | core.ops.control_flow.ControlFlow.Break residual => do
                  let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (core.result.Result Unit E2) (core.convert.FromSame E) residual
                  ok (ControlFlow.done (r1, cs1))) = ok (ControlFlow.cont s') ∧
              inv s' ∧ meas s' < meas (cs, f, lastEnd, lastMatch) := by
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          cases found
          · cases hspec
          · simp only [↓reduceIte]
            have hcs1Inv : CapInv cs1 := hcapRes.2
            have hgetRes := h_cap.2 lastEnd.val cs cs1 hle hcsInv hcf
            have hgetOk : inst.CapturesInst.get cs1 0#usize = ok (firstMatchFn cs1) :=
              spec_eq_ok (WP.spec_mono hgetRes (fun o ho => ho.1))
            rw [hgetOk, bind_ok]
            cases hfm : firstMatchFn cs1
            · left
              simp [core.option.Option.unwrap, bind_fail]
            · rename_i m
              rw [hfm] at hspec
              have hoBounds : lastEnd.val ≤ m.start.val ∧ MatchInBounds m haystack.val.length := by
                rw [hgetOk, WP.spec_ok] at hgetRes
                simpa [hfm] using hgetRes.2
              have ⟨hmStart, hmBounds⟩ := hoBounds
              have hmValid : m.start.val ≤ m.end.val := hmBounds.1
              have hmEndLe : m.end.val ≤ haystack.val.length := hmBounds.2
              simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
              by_cases hempty : m.start = m.end
              · simp only [hempty, ↓reduceIte] at hspec ⊢
                have hadd_le : m.end.val + (1#usize).val ≤ Usize.max := by scalar_tac
                have hinc : lastEnd.val < m.end.val + 1 := by
                  have hse : m.start.val = m.end.val := congrArg (·.val) hempty
                  scalar_tac
                simp only [hinc, ↓reduceIte] at hspec
                have haddOk : ∃ lastEnd1 : Usize,
                    (m.end + 1#usize) = ok lastEnd1 ∧ lastEnd1.val = m.end.val + 1 := by
                  have hadd : (m.end + 1#usize) ⦃ (x : Usize) => x.val = m.end.val + 1 ⦄ := by
                    step*
                  cases h : (m.end + 1#usize)
                  · rename_i v; rw [h, WP.spec_ok] at hadd; exact ⟨v, rfl, hadd⟩
                  · rw [h, WP.spec_vis] at hadd; exact False.elim hadd
                  · rw [h, WP.spec_div] at hadd; exact False.elim hadd
                obtain ⟨lastEnd1, haddEq, hle1⟩ := haddOk
                rw [haddEq, bind_ok]
                have heqOk := spec_eq_ok (h_core.2.2.2.1 (some m.end) lastMatch)
                rw [heqOk, bind_ok]
                by_cases hskip : some m.end = lastMatch
                · have hskip' : some m.end.val = lastMatch.map (·.val) :=
                    (optUsize_eq_iff_map_val m.end lastMatch).mp hskip
                  simp only [hskip, decide_true, ↓reduceIte]
                  simp only [hskip', ↓reduceIte] at hspec
                  right
                  refine ⟨(cs1, f, lastEnd1, lastMatch), rfl, ⟨hcs1Inv, ⟨c, by scalar_tac, hcInv⟩, ?_⟩, ?_⟩
                  · simpa [hle1] using hspec
                  · dsimp only [meas]; scalar_tac
                · have hskip' : ¬ (some m.end.val = lastMatch.map (·.val)) := fun h =>
                    hskip ((optUsize_eq_iff_map_val m.end lastMatch).mpr h)
                  simp only [hskip, decide_false, Bool.false_eq_true, ↓reduceIte]
                  simp only [hskip', ↓reduceIte] at hspec
                  have hcall := h_cb c f cs1 m hcInv
                    ⟨hcs1Inv, hfm, Nat.le_trans hcLe hmStart, hmBounds⟩
                  cases hcb_eq : cbFn f cs1
                  rename_i cbR cbF
                  rw [hcb_eq] at hspec
                  have hcallOk : fnInst.call_mut f cs1 = ok (cbR, cbF) :=
                    spec_eq_ok (WP.spec_mono hcall (fun ⟨r', f'⟩ hp => by rw [hp.1, hcb_eq]))
                  have hcont : resBoolContinue cbR = true → Inv (iterNextEnd m) cbF := by
                    rw [hcallOk, WP.spec_ok] at hcall
                    exact hcall.2
                  rw [hcallOk, bind_ok]
                  cases cbR
                  · rename_i contB
                    cases contB
                    · cases hspec
                    · have hinvNext : Inv (iterNextEnd m) cbF := hcont rfl
                      have hnextEq : iterNextEnd m = lastEnd1.val := by
                        unfold iterNextEnd
                        simp [hempty, hle1]
                      rw [hnextEq] at hinvNext
                      right
                      refine ⟨(cs1, cbF, lastEnd1, some m.end), rfl,
                        ⟨hcs1Inv, ⟨lastEnd1.val, Nat.le_refl _, hinvNext⟩, ?_⟩, ?_⟩
                      · simpa [hle1] using hspec
                      · dsimp only [meas]; scalar_tac
                  · cases hspec
              · simp only [hempty, ↓reduceIte] at hspec ⊢
                have hlt_se : m.start.val < m.end.val := by
                  by_contra hge
                  exact hempty (UScalar.eq_of_val_eq (Nat.le_antisymm hmValid (Nat.le_of_not_lt hge)))
                have hinc : lastEnd.val < m.end.val := by scalar_tac
                simp only [hinc, ↓reduceIte] at hspec
                have hcall := h_cb c f cs1 m hcInv
                  ⟨hcs1Inv, hfm, Nat.le_trans hcLe hmStart, hmBounds⟩
                cases hcb_eq : cbFn f cs1
                rename_i cbR cbF
                rw [hcb_eq] at hspec
                have hcallOk : fnInst.call_mut f cs1 = ok (cbR, cbF) :=
                  spec_eq_ok (WP.spec_mono hcall (fun ⟨r', f'⟩ hp => by rw [hp.1, hcb_eq]))
                have hcont : resBoolContinue cbR = true → Inv (iterNextEnd m) cbF := by
                  rw [hcallOk, WP.spec_ok] at hcall
                  exact hcall.2
                rw [hcallOk, bind_ok]
                cases cbR
                · rename_i contB
                  cases contB
                  · cases hspec
                  · have hinvNext : Inv (iterNextEnd m) cbF := hcont rfl
                    have hnextEq : iterNextEnd m = m.end.val := by
                      unfold iterNextEnd
                      simp [hempty]
                    rw [hnextEq] at hinvNext
                    right
                    refine ⟨(cs1, cbF, m.end, some m.end), rfl,
                      ⟨hcs1Inv, ⟨m.end.val, Nat.le_refl _, hinvNext⟩, ?_⟩, ?_⟩
                    · simpa using hspec
                    · dsimp only [meas]; scalar_tac
                · cases hspec
        exact hstep
      · cases hspec
  · exact ⟨h_cap_inv, ⟨pos.val, Nat.le_refl _, h_inv⟩, h_miss⟩

/-- **Spec theorem for `grep_matcher::Matcher::try_captures_iter` (default)**

Delegates to `try_captures_iter_at` with initial search cursor `0`.
Claim: `conditional` on `h_iter_at`. -/
@[step]
theorem Matcher.try_captures_iter_default_spec {M F C E E2 : Type}
    (inst : Matcher M C E)
    (fnInst : FnMut F C (core.result.Result Bool E2))
    (self : M) (haystack : Slice U8) (caps : C) (matched : F)
    (P : core.result.Result (core.result.Result Unit E2) E → C → Prop)
    (h_iter_at :
      inst.try_captures_iter_at fnInst self haystack 0#usize caps matched ⦃
        ((r, c) : core.result.Result (core.result.Result Unit E2) E × C) => P r c ⦄) :
    Matcher.try_captures_iter.default inst fnInst self haystack caps matched ⦃
      ((r, c) : core.result.Result (core.result.Result Unit E2) E × C) => P r c ⦄ := by
  unfold Matcher.try_captures_iter.default
  exact h_iter_at

/-- **Spec theorem for `grep_matcher::Matcher::find_iter_at` (default)**

`opaque-passthrough`: forwards directly to the opaque extraction declaration
`Matcher.find_iter_at.default` (`opaque-014-grep_matcher-matcher-find_iter_at`),
assuming `MatcherFindIterAtContract` (conditioned on `TryFindIterAtDispatchModel`
at Rust's `E2 := Unit` specialization so overriding `try_find_iter_at`
implementations are respected); no additional translated glue exists.
Returning implementation witness: `matcherFindIterAtModel_witness`.
Claim: `conditional` on `MatcherFindIterAtContract`, `h_len`, `h_inv`,
`TryFindIterAtDispatchModel`, and `CallbackModel`. -/
@[step]
theorem Matcher.find_iter_at_default_spec {M F C E : Type}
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
      | .Err e => findIterSpec haystack.val.length findFn cbFn matched pos.val none = .Err e ⦄ := by
  exact h_opaque inst fnInst Inv self haystack pos matched findFn cbFn h_len h_inv h_disp h_cb

/-- **Spec theorem for `grep_matcher::Matcher::find_iter` (default)**

Delegates to `find_iter_at` with initial search cursor `0` (inherits
`opaque-014-grep_matcher-matcher-find_iter_at` when `inst.find_iter_at` uses
the trait default).
Claim: `conditional` on `h_iter_at`. -/
@[step]
theorem Matcher.find_iter_default_spec {M F C E : Type}
    (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
    (self : M) (haystack : Slice U8) (matched : F)
    (P : core.result.Result Unit E → Prop)
    (h_iter_at : inst.find_iter_at fnInst self haystack 0#usize matched ⦃
      (r : core.result.Result Unit E) => P r ⦄) :
    Matcher.find_iter.default inst fnInst self haystack matched ⦃
      (r : core.result.Result Unit E) => P r ⦄ := by
  unfold Matcher.find_iter.default
  exact h_iter_at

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
@[step]
theorem Matcher.captures_iter_at_default_spec {M F C E : Type}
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
      | .Err e => expected = (.Err e, caps') ⦄ := by
  exact h_opaque inst fnInst CapInv Inv self haystack pos caps matched capFn firstMatchFn cbFn
    expected h_len h_cap_inv h_inv h_disp h_cb h_exp

/-- **Spec theorem for `grep_matcher::Matcher::captures_iter` (default)**

Delegates to `captures_iter_at` with initial search cursor `0` (inherits
`opaque-015-grep_matcher-matcher-captures_iter_at` when `inst.captures_iter_at`
uses the trait default).
Claim: `conditional` on `h_iter_at`. -/
@[step]
theorem Matcher.captures_iter_default_spec {M F C E : Type}
    (inst : Matcher M C E) (fnInst : FnMut F C Bool)
    (self : M) (haystack : Slice U8) (caps : C) (matched : F)
    (P : core.result.Result Unit E → C → Prop)
    (h_iter_at :
      inst.captures_iter_at fnInst self haystack 0#usize caps matched ⦃
        ((r, c) : core.result.Result Unit E × C) => P r c ⦄) :
    Matcher.captures_iter.default inst fnInst self haystack caps matched ⦃
      ((r, c) : core.result.Result Unit E × C) => P r c ⦄ := by
  unfold Matcher.captures_iter.default
  exact h_iter_at

end grep_matcher
