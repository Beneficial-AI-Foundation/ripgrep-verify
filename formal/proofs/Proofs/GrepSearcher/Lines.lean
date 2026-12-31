import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher

open Aeneas Aeneas.Std Result
open Specs.Defs.GrepSearcher

namespace grep_searcher.lines
open LineIter.Insts

/-- **Spec theorem for `grep_searcher::LineStep::new`**

Constructs a `LineStep` cursor over byte range `[start, end)` with line
terminator `line_term`. Note: matches actual implementation (`lines.rs:62`),
which does not assert `start ≤ end` in `new` (out-of-order bounds panic in
`LineStep::next`).
Claim: `exact`. -/
@[step]
theorem LineStep.new_spec (line_term : U8) (start endPos : Usize) :
    LineStep.new line_term start endPos ⦃ (result : LineStep) =>
      result.line_term = line_term ∧
      result.pos = start ∧
      result.end = endPos ⦄ := by
  sorry

/-- **Spec theorem for `grep_searcher::LineStep::next`**

Yields the next non-empty line span `(s, e)` within `[self.pos, self.end)`
(including trailing `self.line_term` if present) and advances `pos` to `e`, or
yields `none` when `self.pos = self.end`.
Claim: `conditional` on `h_pos`, `h_end`, and `h_memchr` (`MemchrContract` /
`ext-grep_searcher-memchr_1`). -/
@[step]
theorem LineStep.next_spec (self : LineStep) (bytes : Slice U8)
    (h_pos : self.pos.val ≤ self.end.val)
    (h_end : self.end.val ≤ bytes.length)
    (h_memchr : MemchrContract) :
    LineStep.next self bytes
      ⦃ (res : Option (Usize × Usize)) (nextStep : LineStep) =>
        nextStep.line_term = self.line_term ∧
        nextStep.end = self.end ∧
        match nextLineRange self.line_term self.pos.val self.end.val bytes.val, res with
        | none, none => nextStep.pos = self.pos
        | some (s, e), some (rs, re) =>
          rs.val = s ∧ re.val = e ∧ s < e ∧ nextStep.pos = re
        | _, _ => False ⦄ := by
  sorry

/-- **Panic path for `grep_searcher::LineStep::next`**

Panics when slicing `bytes[..self.end]` or `bytes[self.pos..]` fails because
`bytes.length < self.end` or `self.end < self.pos`.
Claim: `conditional` on `h_oob`. -/
theorem LineStep.next_oob_panic (self : LineStep) (bytes : Slice U8)
    (h_oob : bytes.length < self.end.val ∨ self.end.val < self.pos.val) :
    LineStep.next self bytes = fail .panic := by
  sorry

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
  sorry

/-- **Panic path for `grep_searcher::LineStep::advance_to`**

Panics when `pos > self.end`.
Claim: `conditional` on `h_gt` (`self.end.val < pos.val`). -/
theorem LineStep.advance_to_panic (self : LineStep) (pos : Usize)
    (h_gt : self.end.val < pos.val) :
    LineStep.advance_to self pos = fail .panic := by
  sorry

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
  sorry

/-- **Spec theorem for `<grep_searcher::LineIter as Iterator>::next`**

Yields the next non-empty line slice `bytes[s..e]` matching `nextLineRange` and
advances `stepper.pos` to `e`, or yields `none` when exhausted.
Claim: `conditional` on cursor bounds and `h_memchr` (`MemchrContract`). -/
@[step]
theorem LineIter.next_spec (self : LineIter)
    (h_pos : iterPos self ≤ iterEnd self)
    (h_end : iterEnd self ≤ self.bytes.length)
    (h_memchr : MemchrContract) :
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
  sorry

end grep_searcher.lines
