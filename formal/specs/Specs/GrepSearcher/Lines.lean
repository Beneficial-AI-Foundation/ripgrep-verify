import Proofs.GrepSearcher.Lines

open Aeneas Aeneas.Std Result
open grep_searcher.lines
open Specs.Defs.GrepSearcher
open LineIter.Insts

namespace Specs.GrepSearcher.Lines

recall LineStep.new_spec (line_term : U8) (start endPos : Usize) :
    LineStep.new line_term start endPos ⦃ (result : LineStep) =>
      result.line_term = line_term ∧
      result.pos = start ∧
      result.end = endPos ⦄

recall LineStep.next_spec (self : LineStep) (bytes : Slice U8)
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
        | _, _ => False ⦄

recall LineStep.next_end_oob_panic (self : LineStep) (bytes : Slice U8)
    (h_oob : bytes.length < self.end.val) :
    LineStep.next self bytes = fail .panic

recall LineStep.next_pos_oob_undef (self : LineStep) (bytes : Slice U8)
    (h_end : self.end.val ≤ bytes.length)
    (h_oob : self.end.val < self.pos.val) :
    LineStep.next self bytes = fail .undef

recall LineStep.advance_to_spec (self : LineStep) (pos : Usize)
    (h_le : pos.val ≤ self.end.val) :
    LineStep.advance_to self pos ⦃ (result : LineStep) =>
      result.line_term = self.line_term ∧
      result.pos = pos ∧
      result.end = self.end ⦄

recall LineStep.advance_to_panic (self : LineStep) (pos : Usize)
    (h_gt : self.end.val < pos.val) :
    LineStep.advance_to self pos = fail .panic

recall LineIter.new_spec (line_term : U8) (bytes : Slice U8) :
    LineIter.new line_term bytes ⦃ (result : LineIter) =>
      result.bytes = bytes ∧
      result.stepper.line_term = line_term ∧
      result.stepper.pos = 0#usize ∧
      iterEnd result = bytes.length ⦄

recall LineIter.next_spec (env : GsEnv) (self : LineIter)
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
        | _, _ => False ⦄

end Specs.GrepSearcher.Lines
