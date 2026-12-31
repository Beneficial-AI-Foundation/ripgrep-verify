import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher

open Aeneas Aeneas.Std Result
open Specs.Defs.GrepSearcher

namespace grep_searcher.lines
open LineIter.Insts

/-- **Spec theorem for `grep_searcher::LineStep::new`**

Constructs a `LineStep` cursor over byte range `[start, end)` with line
terminator `line_term`. Note (upstream doc-vs-code quirk): upstream
`lines.rs` documents a panic for `start > end`, whereas the implementation
stores both values unchanged and validates bounds lazily in `LineStep::next`
(allowing `advance_to` to repair the cursor first).
Claim: `exact`. -/
@[step]
theorem LineStep.new_spec (line_term : U8) (start endPos : Usize) :
    LineStep.new line_term start endPos ⦃ (result : LineStep) =>
      result.line_term = line_term ∧
      result.pos = start ∧
      result.end = endPos ⦄ := by
  unfold LineStep.new
  simp

private theorem slice_take_drop_eq {α : Type} (l : List α) (s e : Nat) :
    (l.slice 0 e).drop s = l.slice s e := by
  unfold List.slice
  simp [List.drop_take]
private theorem exists_ok_of_spec {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h

/-- **Spec theorem for `grep_searcher::LineStep::next`**

Yields the next non-empty line span `(s, e)` within `[self.pos, self.end)`
(including trailing `self.line_term` if present) matching `nextLineRange` and
advances `pos` to `e`, or yields `none` when `self.pos = self.end`.
Claim: `conditional` on `h_pos`, `h_end`, and `h_memchr` (`MemchrForwardClause`
from `ext-grep_searcher-memchr_1`). -/
@[step]
theorem LineStep.next_spec (self : LineStep) (bytes : Slice U8)
    (h_pos : self.pos.val ≤ self.end.val)
    (h_end : self.end.val ≤ bytes.length)
    (h_memchr : MemchrForwardClause) :
    LineStep.next self bytes
      ⦃ (res : Option (Usize × Usize)) (nextStep : LineStep) =>
        nextStep.line_term = self.line_term ∧
        nextStep.end = self.end ∧
        match nextLineRange self.line_term self.pos.val self.end.val bytes.val, res with
        | none, none => nextStep.pos = self.pos
        | some (s, e), some (rs, re) =>
          rs.val = s ∧ re.val = e ∧ s < e ∧ nextStep.pos = re
        | _, _ => False ⦄ := by
  unfold LineStep.next LineStep.next_impl
  have hbytes1_spec : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := self.end } ⦃
      (bytes1 : Slice U8) => bytes1.val = bytes.val.slice 0 self.end.val ∧
        bytes1.length = self.end.val ⦄ := by
    step*
  apply WP.spec_bind hbytes1_spec
  rintro bytes1 ⟨hb1_val, hb1_len⟩
  have hs_spec : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes1 { start := self.pos } ⦃
      (s : Slice U8) => s.val = bytes1.val.drop self.pos.val ∧
        s.length = bytes1.length - self.pos.val ⦄ := by
    step*
  apply WP.spec_bind hs_spec
  rintro s ⟨hs_val, hs_len⟩
  have hs_sub : s.val = List.slice self.pos.val self.end.val bytes.val := by
    rw [hs_val, hb1_val, slice_take_drop_eq]
  apply WP.spec_bind (h_memchr self.line_term s)
  intro o ho
  rw [hs_sub] at ho
  unfold nextLineRange
  cases hfind : Specs.Memchr.findByteIdx self.line_term
      (List.slice self.pos.val self.end.val bytes.val) with
  | none =>
    cases o with
    | some _ => rw [hfind] at ho; exact False.elim ho
    | none =>
      dsimp only
      have hlen_eq : (Slice.len bytes1).val = self.end.val := by
        simpa [Slice.len] using hb1_len
      have hassert : ((¬ (self.pos < Slice.len bytes1)) || (self.pos ≤ Slice.len bytes1)) = true := by
        by_cases hlt : self.pos < Slice.len bytes1
        · have hle : self.pos ≤ Slice.len bytes1 := by
            have : self.pos.val < (Slice.len bytes1).val := hlt
            scalar_tac
          simp [hlt, hle]
        · simp [hlt]
      simp only [hassert, massert, ↓reduceIte, bind_ok]
      by_cases hlt : self.pos < Slice.len bytes1
      · have hltv : self.pos.val < self.end.val := by
          have : self.pos.val < (Slice.len bytes1).val := hlt
          scalar_tac
        simp only [hlt, hltv, ↓reduceIte, WP.spec_ok]
        rw [hfind]
        exact ⟨rfl, rfl, rfl, hlen_eq, hltv, rfl⟩
      · have hnotlt : ¬ self.pos.val < self.end.val := by
          intro hltv
          have hlt2 : self.pos < Slice.len bytes1 := by
            change self.pos.val < (Slice.len bytes1).val
            scalar_tac
          exact hlt hlt2
        simp only [hlt, hnotlt, ↓reduceIte, WP.spec_ok]
        exact ⟨rfl, rfl, rfl⟩
  | some k =>
    cases o with
    | none => rw [hfind] at ho; exact False.elim ho
    | some line_end =>
      rw [hfind] at ho
      have hk_lt : k < (List.slice self.pos.val self.end.val bytes.val).length :=
        ((Specs.Memchr.findByteIdx_some_iff _ _ _).mp hfind).1
      have hk_lt2 : k < self.end.val - self.pos.val := by
        have hlen_sl : (List.slice self.pos.val self.end.val bytes.val).length ≤
            self.end.val - self.pos.val := by
          unfold List.slice
          exact List.length_take_le _ _
        scalar_tac
      have hltv : self.pos.val < self.end.val := by scalar_tac
      have hadd1_le : self.pos.val + line_end.val ≤ Usize.max := by
        have := bytes.property; scalar_tac
      have hadd1_spec : (self.pos + line_end) ⦃ (i : Usize) => i.val = self.pos.val + line_end.val ⦄ := by
        step*
      apply WP.spec_bind hadd1_spec
      intro i hi
      have hadd2_le : i.val + (1#usize).val ≤ Usize.max := by
        have := bytes.property; scalar_tac
      have hadd2_spec : (i + 1#usize) ⦃ (i1 : Usize) => i1.val = i.val + 1 ⦄ := by
        step*
      apply WP.spec_bind hadd2_spec
      intro i1 hi1
      have hle_assert : self.pos ≤ i1 := by scalar_tac
      simp only [hle_assert, massert, ↓reduceIte, bind_ok, WP.spec_ok, hltv]
      rw [hfind]
      exact ⟨rfl, rfl, rfl, by scalar_tac, by scalar_tac, rfl⟩

/-- **Out-of-bounds panic path for `grep_searcher::LineStep::next` (`end > len`)**

When `bytes.length < self.end.val`, the prefix slice `bytes[..self.end]`
fails with `fail.panic`.
Claim: `conditional` on `h_oob`. -/
theorem LineStep.next_end_oob_panic (self : LineStep) (bytes : Slice U8)
    (h_oob : bytes.length < self.end.val) :
    LineStep.next self bytes = fail .panic := by
  unfold LineStep.next LineStep.next_impl
  have hfail : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := self.end } = fail .panic := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hnot : ¬ self.end.val ≤ bytes.length := by scalar_tac
    simp [hnot]
  rw [hfail, bind_fail]

/-- **Out-of-bounds failure path for `grep_searcher::LineStep::next` (`pos > end`)**

When `self.end.val ≤ bytes.length` and `self.end.val < self.pos.val`, the
prefix slice succeeds and the suffix slice `bytes1[self.pos..]` returns
`fail.undef` in the pinned Aeneas `SliceIndexRangeFromUsizeSlice` model
(modeling gap vs Rust's panic on out-of-bounds `RangeFrom` slice indexing).
Claim: `conditional` on `h_end` and `h_oob`. -/
theorem LineStep.next_pos_oob_undef (self : LineStep) (bytes : Slice U8)
    (h_end : self.end.val ≤ bytes.length)
    (h_oob : self.end.val < self.pos.val) :
    LineStep.next self bytes = fail .undef := by
  unfold LineStep.next LineStep.next_impl
  have hbytes1_spec : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := self.end } ⦃
      (bytes1 : Slice U8) => bytes1.val = bytes.val.slice 0 self.end.val ∧
        bytes1.length = self.end.val ⦄ := by
    step*
  obtain ⟨bytes1, hb1_eq, _, hb1_len⟩ := exists_ok_of_spec hbytes1_spec
  rw [hb1_eq, bind_ok]
  have hfail : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes1 { start := self.pos } =
      fail .undef := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    have hnot : ¬ self.pos.val ≤ bytes1.length := by scalar_tac
    simp [hnot]
  rw [hfail, bind_fail]

/-- **Spec theorem for `grep_searcher::LineStep::advance_to`**

Repositions the cursor to `pos` when `pos ≤ self.end`, preserving `line_term`
and `end`.
Claim: `conditional` on `h_le` (`pos.val ≤ self.end.val`). -/
@[step]
theorem LineStep.advance_to_spec (self : LineStep) (pos : Usize)
    (h_le : pos.val ≤ self.end.val) :
    LineStep.advance_to self pos ⦃ (result : LineStep) =>
      result.line_term = self.line_term ∧
      result.pos = pos ∧
      result.end = self.end ⦄ := by
  unfold LineStep.advance_to
  have hle : pos ≤ self.end := by scalar_tac
  simp [hle]

/-- **Panic path for `grep_searcher::LineStep::advance_to`**

Panics when `pos > self.end`.
Claim: `conditional` on `h_gt` (`self.end.val < pos.val`). -/
theorem LineStep.advance_to_panic (self : LineStep) (pos : Usize)
    (h_gt : self.end.val < pos.val) :
    LineStep.advance_to self pos = fail .panic := by
  unfold LineStep.advance_to
  have hnotle : ¬ pos ≤ self.end := by
    intro hle; have : pos.val ≤ self.end.val := hle; scalar_tac
  simp only [hnotle, ↓reduceIte]
  unfold core.fmt.rt.Argument.new_display core.fmt.Arguments.new core.fmt.rt.Argument core.fmt.Arguments
  simp

/-- **Spec theorem for `grep_searcher::LineIter::new`**

Creates a line iterator over the full slice `bytes` starting at offset `0`.
Claim: `exact`. -/
@[step]
theorem LineIter.new_spec (line_term : U8) (bytes : Slice U8) :
    LineIter.new line_term bytes ⦃ (result : LineIter) =>
      result.bytes = bytes ∧
      result.stepper.line_term = line_term ∧
      result.stepper.pos = 0#usize ∧
      iterEnd result = bytes.length ⦄ := by
  unfold LineIter.new LineStep.new iterEnd
  simp [Slice.len]

private theorem LineStep.next_match_spec (env : GsEnv) (self : LineStep) (bytes : Slice U8)
    (h_pos : self.pos.val ≤ self.end.val)
    (h_end : self.end.val ≤ bytes.length)
    (h_memchr : MemchrForwardClause)
    (h_match : SearcherMatchNewClause env) :
    LineStep.next_match self bytes
      ⦃ (res : Option grep_searcher.grep_matcher.Match) (nextStep : LineStep) =>
        nextStep.line_term = self.line_term ∧
        nextStep.end = self.end ∧
        match nextLineRange self.line_term self.pos.val self.end.val bytes.val, res with
        | none, none => nextStep.pos = self.pos
        | some (s, e), some m =>
          (env.matchBounds m).1.val = s ∧ (env.matchBounds m).2.val = e ∧
          s < e ∧ e ≤ bytes.length ∧ nextStep.pos.val = e
        | _, _ => False ⦄ := by
  unfold LineStep.next_match
  have hstep := LineStep.next_spec self bytes h_pos h_end h_memchr
  unfold LineStep.next at hstep
  apply WP.spec_bind hstep
  rintro ⟨o, ls⟩ ⟨hlt, hend, hmatch_res⟩
  cases hnlr : nextLineRange self.line_term self.pos.val self.end.val bytes.val with
  | none =>
    cases o with
    | some _ => rw [hnlr] at hmatch_res; exact False.elim hmatch_res
    | none =>
      rw [hnlr] at hmatch_res
      simp [core.option.Option.map, hlt, hend, hmatch_res]
  | some p =>
    rcases p with ⟨s, e⟩
    cases o with
    | none => rw [hnlr] at hmatch_res; exact False.elim hmatch_res
    | some pr =>
      rcases pr with ⟨rs, re⟩
      rw [hnlr] at hmatch_res
      rcases hmatch_res with ⟨hrs, hre, hlt_se, hls_pos⟩
      have hle_rs_re : rs.val ≤ re.val := by scalar_tac
      have hle_e_len : e ≤ bytes.length := by
        unfold nextLineRange at hnlr
        dsimp only at hnlr
        split at hnlr
        · cases hfind : Specs.Memchr.findByteIdx self.line_term
              (List.slice self.pos.val self.end.val bytes.val) with
          | none =>
            rw [hfind] at hnlr
            injection hnlr with hpair; injection hpair with _ he_eq
            scalar_tac
          | some k =>
            rw [hfind] at hnlr
            injection hnlr with hpair; injection hpair with _ he_eq
            have hk_lt : k < (List.slice self.pos.val self.end.val bytes.val).length :=
              ((Specs.Memchr.findByteIdx_some_iff _ _ _).mp hfind).1
            have hk_le : (List.slice self.pos.val self.end.val bytes.val).length ≤
                self.end.val - self.pos.val := by
              unfold List.slice; exact List.length_take_le _ _
            scalar_tac
        · cases hnlr
      simp only [core.option.Option.map,
        LineStep.next_match.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeMatch.call_once]
      have hmap_spec : (do
          let m ← grep_matcher.Match.new rs re
          ok (some m)) ⦃ (o1 : Option grep_matcher.Match) =>
          ∃ m, o1 = some m ∧ env.matchBounds m = (rs, re) ⦄ := by
        apply WP.spec_bind (h_match rs re hle_rs_re)
        intro m hmb
        simp only [WP.spec_ok]
        exact ⟨m, rfl, hmb⟩
      apply WP.spec_bind hmap_spec
      rintro o1 ⟨m, rfl, hmb⟩
      simp only [WP.spec_ok]
      exact ⟨hlt, hend, by rw [hmb]; exact hrs, by rw [hmb]; exact hre, hlt_se, hle_e_len,
        by rw [hls_pos, hre]⟩

/-- **Spec theorem for `<grep_searcher::LineIter as Iterator>::next`**

Yields the next non-empty line slice `bytes[s..e]` matching `nextLineRange`
(via `LineStep::next_match`, `Match::new`, and `<[u8] as Index<Match>>::index`)
and advances `stepper.pos` to `e`, or yields `none` when exhausted.
Claim: `conditional` on `h_pos`, `h_end`, `h_memchr`, `h_match`, and `h_idx`. -/
@[step]
theorem LineIter.next_spec (env : GsEnv) (self : LineIter)
    (h_pos : iterPos self ≤ iterEnd self)
    (h_end : iterEnd self ≤ self.bytes.length)
    (h_memchr : MemchrForwardClause)
    (h_match : SearcherMatchNewClause env)
    (h_idx : SearcherSliceU8Contract env) :
    CoreIterTraitsIteratorIteratorSharedBSliceU8.next self
      ⦃ (res : Option (Slice U8)) (nextIter : LineIter) =>
        nextIter.bytes = self.bytes ∧
        nextIter.stepper.line_term = self.stepper.line_term ∧
        nextIter.stepper.end = self.stepper.end ∧
        match nextLineRange self.stepper.line_term (iterPos self)
            (iterEnd self) self.bytes.val, res with
        | none, none => nextIter.stepper.pos = self.stepper.pos
        | some (s, e), some line =>
          line.val = byteSubslice self.bytes s e ∧
          0 < line.length ∧
          iterPos nextIter = e
        | _, _ => False ⦄ := by
  unfold CoreIterTraitsIteratorIteratorSharedBSliceU8.next
  apply WP.spec_bind (LineStep.next_match_spec env self.stepper self.bytes h_pos h_end h_memchr h_match)
  rintro ⟨o, ls⟩ ⟨hlt, hend, hmatch_res⟩
  unfold iterPos iterEnd
  dsimp only
  cases hnlr : nextLineRange self.stepper.line_term self.stepper.pos.val self.stepper.end.val self.bytes.val with
  | none =>
    cases o with
    | some _ => rw [hnlr] at hmatch_res; exact False.elim hmatch_res
    | none =>
      rw [hnlr] at hmatch_res
      simp [core.option.Option.map, hlt, hend, hmatch_res]
  | some p =>
    rcases p with ⟨s, e⟩
    cases o with
    | none => rw [hnlr] at hmatch_res; exact False.elim hmatch_res
    | some m =>
      rw [hnlr] at hmatch_res
      rcases hmatch_res with ⟨hms, hme, hlt_se, hle_e_len, hls_pos⟩
      have hm_len : (env.matchBounds m).2.val ≤ self.bytes.length := by rw [hme]; exact hle_e_len
      have hidx_m := h_idx self.bytes m hm_len
      simp only [core.option.Option.map,
        IteratorLineIterSharedBSliceU8.next.closure.Insts.CoreOpsFunctionFnOnceTupleMatchShared1SliceU8.call_once]
      have hmap_spec : (do
          let line ← sliceMatchIndex self.bytes m
          ok (some line)) ⦃ (o1 : Option (Slice U8)) =>
          ∃ line, o1 = some line ∧
            line.val = byteSubslice self.bytes (env.matchBounds m).1.val (env.matchBounds m).2.val ⦄ := by
        apply WP.spec_bind hidx_m
        intro line hline
        simp only [WP.spec_ok]
        exact ⟨line, rfl, hline⟩
      apply WP.spec_bind hmap_spec
      rintro o1 ⟨line, rfl, hline⟩
      simp only [WP.spec_ok]
      refine ⟨rfl, hlt, hend, ?_, ?_, ?_⟩
      · rw [hline, hms, hme]
      · rw [Slice.length, hline, hms, hme]
        unfold byteSubslice List.slice
        have hlen_drop : (self.bytes.val.drop s).length = self.bytes.val.length - s :=
          List.length_drop
        rw [List.length_take, hlen_drop]
        scalar_tac
      · exact hls_pos

end grep_searcher.lines
