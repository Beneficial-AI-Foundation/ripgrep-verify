import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::color`

Stage 2 specification statements for `default_color_specs`, `UserColorSpec`, `ColorSpecs`,
and `ColorError::fmt`.

## Source Behavior & Coverage Notes

- `UserColorSpec::from_str` (`crates/printer/src/color.rs:314-396`) matches the exact pure parser
  `parseUserColorSpecStr`: arity (`2` or `3` colon-separated fields), Unicode case-folded
  `OutType` / `SpecType` / `Style` (including Kelvin sign `'K'` → `'k'`), pinned `termcolor 1.4.1`
  ANSI-256 and RGB parsing (including optional leading `'+'` per `u8::from_str_radix`), and exact
  `ColorError` variant and message payloads. When `{attribute}` parses as `none`, Rust accepts
  both 2-field (`type:none`) and 3-field (`type:none:ignored`) inputs, ignoring the third field.
- `ColorError::fmt` (`Display`) is specified under Aeneas's erased `core.fmt.Formatter` stub
  (`printerAeneasFmtStubPost`), documenting the exact 5 Rust error-message templates.
- Joint returning witness: `grepPrinter_master_joint_witness`.
-/

namespace Proofs.GrepPrinter.Color

open Aeneas Aeneas.Std Result
open Specs.Utf8
open grep_printer grep_printer.color
open Specs.Defs.GrepPrinter

private theorem spec_bind_ok_unit {α β : Type} (x : α) (k : α → Result β) (P : β → Prop)
    (h : k x ⦃ P ⦄) : (do let a ← ok x; k a) ⦃ P ⦄ := by
  apply WP.spec_bind (by simp : ok x ⦃ a => a = x ⦄)
  intro a ha
  subst ha
  exact h

private theorem usizePairVecCap_lt_usize_max : usizePairVecCap < Usize.max := by
  unfold usizePairVecCap
  cases System.Platform.numBits_eq
  · rename_i h32
    have h1 : Isize.max = 2147483647 := by simp [Isize.max, Isize.numBits, h32]
    have h2 : Usize.max = 4294967295 := by simp [Usize.max, Usize.numBits, h32]
    rw [h32, h1, h2]
    decide
  · rename_i h64
    have h1 : Isize.max = 9223372036854775807 := by simp [Isize.max, Isize.numBits, h64]
    have h2 : Usize.max = 18446744073709551615 := by simp [Usize.max, Usize.numBits, h64]
    rw [h64, h1, h2]
    decide

private theorem charUtf8Bytes_head_not_cont (c : Char) :
    ∀ b rest, charUtf8Bytes c = b :: rest → isUtf8ContByte b = false := by
  intro b rest h
  have hle : c.toNat ≤ 0x10FFFF := by
    have hv := c.valid
    change c.val.toNat ≤ 0x10FFFF
    cases hv
    · rename_i h1; scalar_tac
    · rename_i h2; scalar_tac
  unfold charUtf8Bytes at h
  by_cases h1 : c.toNat ≤ 0x7F
  · simp only [h1, ↓reduceDIte, List.cons.injEq] at h
    rcases h with ⟨hb, _⟩
    subst hb
    unfold isUtf8ContByte
    simp only [UScalar.ofNatCore_val_eq]
    have : ¬ (128 ≤ c.toNat) := by scalar_tac
    simp [this]
  · by_cases h2 : c.toNat ≤ 0x7FF
    · simp only [h1, h2, ↓reduceDIte, List.cons.injEq] at h
      rcases h with ⟨hb, _⟩
      subst hb
      unfold isUtf8ContByte
      simp only [UScalar.ofNatCore_val_eq]
      have : ¬ (0xC0 + c.toNat / 64 ≤ 191) := by scalar_tac
      simp [this]
    · by_cases h3 : c.toNat ≤ 0xFFFF
      · simp only [h1, h2, h3, ↓reduceDIte, List.cons.injEq] at h
        rcases h with ⟨hb, _⟩
        subst hb
        unfold isUtf8ContByte
        simp only [UScalar.ofNatCore_val_eq]
        have : ¬ (0xE0 + c.toNat / 4096 ≤ 191) := by scalar_tac
        simp [this]
      · simp only [h1, h2, h3, hle, ↓reduceDIte, List.cons.injEq] at h
        rcases h with ⟨hb, _⟩
        subst hb
        unfold isUtf8ContByte
        simp only [UScalar.ofNatCore_val_eq]
        have : ¬ (0xF0 + c.toNat / 262144 ≤ 191) := by scalar_tac
        simp [this]

private theorem charUtf8Bytes_colon_eq (c : Char) :
    (c = ':' → charUtf8Bytes c = [58#u8]) ∧
    (c ≠ ':' → ∀ b ∈ charUtf8Bytes c, b ≠ 58#u8) := by
  constructor
  · intro hc; subst hc; decide +kernel
  · intro hne b hmem
    have hle : c.toNat ≤ 0x10FFFF := by
      have hv := c.valid
      change c.val.toNat ≤ 0x10FFFF
      cases hv
      · rename_i h1; scalar_tac
      · rename_i h2; scalar_tac
    unfold charUtf8Bytes at hmem
    by_cases h1 : c.toNat ≤ 0x7F
    · simp only [h1, ↓reduceDIte, List.mem_singleton] at hmem
      subst hmem
      intro heq
      have hval : c.toNat = 58 := by
        have := congrArg UScalar.val heq
        simpa [UScalar.ofNatCore_val_eq] using this
      have hc : c = ':' := by
        apply Char.ext
        apply UInt32.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        exact hval
      exact hne hc
    · by_cases h2 : c.toNat ≤ 0x7FF
      · simp only [h1, h2, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        intro heq
        have hval := congrArg UScalar.val heq
        rcases hmem with rfl | rfl <;> (simp only [UScalar.ofNatCore_val_eq] at hval; scalar_tac)
      · by_cases h3 : c.toNat ≤ 0xFFFF
        · simp only [h1, h2, h3, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
          intro heq
          have hval := congrArg UScalar.val heq
          rcases hmem with rfl | rfl | rfl <;> (simp only [UScalar.ofNatCore_val_eq] at hval; scalar_tac)
        · simp only [h1, h2, h3, hle, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
          intro heq
          have hval := congrArg UScalar.val heq
          rcases hmem with rfl | rfl | rfl | rfl <;>
            (simp only [UScalar.ofNatCore_val_eq] at hval; scalar_tac)

private theorem flatMap_utf8_boundary_zero (cs : List Char) :
    Specs.Utf8.IsUtf8CharBoundary (cs.flatMap charUtf8Bytes) 0 := by
  cases cs
  · left; rfl
  · rename_i c rest
    cases hcb : charUtf8Bytes c
    · have hpos := charUtf8Bytes_length_pos c
      rw [hcb] at hpos
      cases hpos
    · rename_i b bs
      right
      have hlt : 0 < ((c :: rest).flatMap charUtf8Bytes).length := by
        simp [List.flatMap_cons, hcb]
      refine ⟨hlt, ?_⟩
      have h0 : ((c :: rest).flatMap charUtf8Bytes)[0] = b := by
        simp [List.flatMap_cons, hcb]
      rw [h0]
      exact charUtf8Bytes_head_not_cont c b bs hcb

private theorem flatMap_utf8_boundary_after_colon (cs : List Char) :
    ∀ (i : Nat) (h : i < (cs.flatMap charUtf8Bytes).length),
      (cs.flatMap charUtf8Bytes)[i] = 58#u8 →
      Specs.Utf8.IsUtf8CharBoundary (cs.flatMap charUtf8Bytes) (i + 1) := by
  induction cs
  · intro i h; cases h
  · rename_i c rest ih
    intro i h hcol
    simp only [List.flatMap_cons] at h hcol ⊢
    by_cases hlt : i < (charUtf8Bytes c).length
    · have hget : (charUtf8Bytes c ++ rest.flatMap charUtf8Bytes)[i] = (charUtf8Bytes c)[i] :=
        List.getElem_append_left hlt
      rw [hget] at hcol
      have hmem : (charUtf8Bytes c)[i] ∈ charUtf8Bytes c := List.getElem_mem hlt
      have hc : c = ':' := by
        by_cases heq : c = ':'
        · exact heq
        · exact absurd hcol ((charUtf8Bytes_colon_eq c).2 heq _ hmem)
      have hcb : charUtf8Bytes c = [58#u8] := (charUtf8Bytes_colon_eq c).1 hc
      have hi0 : i = 0 := by rw [hcb] at hlt; scalar_tac
      subst hi0
      simp only [hcb, List.singleton_append]
      rcases flatMap_utf8_boundary_zero rest with hzero | ⟨hpos, hnc⟩
      · left; simp [hzero.symm]
      · right
        refine ⟨by simpa [List.length_cons] using Nat.succ_lt_succ hpos, ?_⟩
        simpa using hnc
    · have hge : (charUtf8Bytes c).length ≤ i := by scalar_tac
      have hget : (charUtf8Bytes c ++ rest.flatMap charUtf8Bytes)[i] =
          (rest.flatMap charUtf8Bytes)[i - (charUtf8Bytes c).length]'(by
            simp only [List.length_append] at h; scalar_tac) :=
        List.getElem_append_right hge
      rw [hget] at hcol
      have hsub := ih (i - (charUtf8Bytes c).length)
        (by simp only [List.length_append] at h; scalar_tac) hcol
      rcases hsub with hend | ⟨hpos, hnc⟩
      · left
        simp only [List.length_append]
        scalar_tac
      · right
        have hlt1 : i + 1 < (charUtf8Bytes c ++ rest.flatMap charUtf8Bytes).length := by
          simp only [List.length_append]; scalar_tac
        have hge1 : (charUtf8Bytes c).length ≤ i + 1 := by scalar_tac
        refine ⟨hlt1, ?_⟩
        have hget1 : (charUtf8Bytes c ++ rest.flatMap charUtf8Bytes)[i + 1] =
            (rest.flatMap charUtf8Bytes)[(i + 1) - (charUtf8Bytes c).length]'(by scalar_tac) :=
          List.getElem_append_right hge1
        rw [hget1]
        have hidx : (i + 1) - (charUtf8Bytes c).length = (i - (charUtf8Bytes c).length) + 1 := by
          scalar_tac
        simpa [hidx] using hnc

private theorem splitOnPPrepend_length_pos (p : Std.U8 → Bool) (xs acc : List Std.U8) :
    1 ≤ (List.splitOnPPrepend p xs acc).length := by
  induction xs generalizing acc
  · simp [List.splitOnPPrepend]
  · rename_i x rest ih
    simp only [List.splitOnPPrepend]
    split
    · simp
    · exact ih (x :: acc)

private theorem splitOnP_prepend_no_delim (xs ys : List Std.U8)
    (hno : ∀ b ∈ xs, b ≠ 58#u8) :
    splitByteOn 58#u8 (xs ++ ys) =
      match splitByteOn 58#u8 ys with
      | [] => [xs]
      | h :: t => (xs ++ h) :: t := by
  induction xs
  · simp only [List.nil_append]
    cases hsp : splitByteOn 58#u8 ys
    · have hpos := splitOnPPrepend_length_pos (fun b => b == 58#u8) ys []
      have hlen : (splitByteOn 58#u8 ys).length = 0 := by rw [hsp]; rfl
      unfold splitByteOn List.splitOnP at hlen
      scalar_tac
    · simp
  · rename_i a rest ih
    have ha : (a == 58#u8) = false := by
      have hne := hno a (List.mem_cons_self ..)
      simp [hne]
    have ih' := ih (fun b hm => hno b (List.mem_cons_of_mem a hm))
    unfold splitByteOn at ih' ⊢
    rw [List.cons_append, List.splitOnP_cons_eq_ite_modifyHead, ha]
    simp only [Bool.false_eq_true, ↓reduceIte, ih']
    cases List.splitOnP (fun b => b == 58#u8) ys
    · simp [List.modifyHead]
    · simp [List.modifyHead]

private theorem splitByteOn_utf8_all_valid (cs : List Char) :
    ∀ seg ∈ splitByteOn 58#u8 (cs.flatMap charUtf8Bytes),
      ∃ segStr : String, seg = stringUtf8Bytes segStr := by
  induction cs
  · intro seg hmem
    simp only [List.flatMap_nil, splitByteOn, List.splitOnP_nil, List.mem_singleton] at hmem
    subst hmem
    exact ⟨"", by simp [stringUtf8Bytes]⟩
  · rename_i c rest ih
    intro seg hmem
    rw [List.flatMap_cons] at hmem
    by_cases hc : c = ':'
    · have hcb : charUtf8Bytes c = [58#u8] := (charUtf8Bytes_colon_eq c).1 hc
      rw [hcb, List.singleton_append] at hmem
      unfold splitByteOn at hmem
      rw [List.splitOnP_cons_eq_ite_modifyHead] at hmem
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact ⟨"", by simp [stringUtf8Bytes]⟩
      · exact ih seg htail
    · have hno := (charUtf8Bytes_colon_eq c).2 hc
      rw [splitOnP_prepend_no_delim (charUtf8Bytes c) (rest.flatMap charUtf8Bytes) hno] at hmem
      cases hsp : splitByteOn 58#u8 (rest.flatMap charUtf8Bytes)
      · rw [hsp] at hmem
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact ⟨String.ofList [c], by simp [stringUtf8Bytes]⟩
      · rename_i h t
        rw [hsp] at hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · rcases ih h (by rw [hsp]; exact List.mem_cons_self ..) with ⟨sH, hsH⟩
          refine ⟨String.ofList (c :: sH.toList), ?_⟩
          simp [stringUtf8Bytes, List.flatMap_cons, hsH]
        · exact ih seg (by rw [hsp]; exact List.mem_cons_of_mem h htail)

private theorem decodeSeg_of_utf8 (seg : List Std.U8) (segStr : String)
    (h : seg = stringUtf8Bytes segStr) :
    (match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "") = segStr := by
  rw [h, decodeUtf8Chars_stringUtf8Bytes]
  simp [String.ofList_toList]

private theorem sliceRange_self_empty (bs : List Std.U8) (i : Nat) :
    Specs.External.sliceRange bs i i = [] := by
  simp [Specs.External.sliceRange, List.slice]

private theorem sliceRange_succ (bs : List Std.U8) (s i : Nat)
    (hle : s ≤ i) (hlt : i < bs.length) :
    Specs.External.sliceRange bs s (i + 1) =
      Specs.External.sliceRange bs s i ++ [bs[i]] := by
  simp only [Specs.External.sliceRange, List.slice]
  have hdrop : bs.drop s = (bs.drop s).take (i - s) ++ (bs.drop s).drop (i - s) :=
    (List.take_append_drop (i - s) (bs.drop s)).symm
  have hlen : i - s < (bs.drop s).length := by
    rw [List.length_drop]; scalar_tac
  have hsub : i + 1 - s = (i - s) + 1 := by scalar_tac
  rw [hsub, List.take_succ_eq_append_getElem hlen]
  have hget : (bs.drop s)[i - s] = bs[i] := by
    rw [List.getElem_drop]
    have hi : s + (i - s) = i := by scalar_tac
    simp [hi]
  rw [hget]

private theorem from_str_loop_spec
    (b : Slice Std.U8) (orig : String)
    (hUtf8 : b.val = stringUtf8Bytes orig)
    (hSpanCap : (splitByteOn 58#u8 b.val).length ≤ usizePairVecCap) :
    color.UserColorSpec.Insts.CoreStrTraitsFromStrColorError.from_str_loop
      b (alloc.vec.Vec.new (Std.Usize × Std.Usize)) 0#usize 0#usize
      ⦃ ((spans, start) : alloc.vec.Vec (Std.Usize × Std.Usize) × Std.Usize) =>
        start.val ≤ b.val.length ∧
        Specs.Utf8.IsUtf8CharBoundary b.val start.val ∧
        (∀ p ∈ spans.val,
          p.1.val ≤ p.2.val ∧ p.2.val ≤ b.val.length ∧
          Specs.Utf8.IsUtf8CharBoundary b.val p.1.val ∧
          Specs.Utf8.IsUtf8CharBoundary b.val p.2.val) ∧
        spans.val.map (fun p => Specs.External.sliceRange b.val p.1.val p.2.val) ++
          [Specs.External.sliceRange b.val start.val b.val.length] =
            splitByteOn 58#u8 b.val ⦄ := by
  have hcapLt := usizePairVecCap_lt_usize_max
  unfold color.UserColorSpec.Insts.CoreStrTraitsFromStrColorError.from_str_loop
  apply loop.spec_decr_nat
    (measure := fun st => b.val.length - st.2.2.val)
    (inv := fun st =>
      st.2.1.val ≤ st.2.2.val ∧
      st.2.2.val ≤ b.val.length ∧
      Specs.Utf8.IsUtf8CharBoundary b.val st.2.1.val ∧
      (∀ p ∈ st.1.val,
        p.1.val ≤ p.2.val ∧ p.2.val ≤ b.val.length ∧
        Specs.Utf8.IsUtf8CharBoundary b.val p.1.val ∧
        Specs.Utf8.IsUtf8CharBoundary b.val p.2.val) ∧
      st.1.val.map (fun p => Specs.External.sliceRange b.val p.1.val p.2.val) ++
        List.splitOnPPrepend (fun x => x == 58#u8) (b.val.drop st.2.2.val)
          (Specs.External.sliceRange b.val st.2.1.val st.2.2.val).reverse =
          splitByteOn 58#u8 b.val)
  · intro st hInv
    rcases st with ⟨spans, start, i⟩
    rcases hInv with ⟨hsi, hib, hsb, hspAll, hsplit⟩
    simp only at hsi hib hsb hspAll hsplit
    unfold color.UserColorSpec.Insts.CoreStrTraitsFromStrColorError.from_str_loop.body
    by_cases hlt : i < Slice.len b
    · simp only [hlt, ↓reduceIte]
      have hlt_val : i.val < b.val.length := by simpa [Slice.len, Slice.length] using hlt
      have hdrop : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hlt_val
      have hi_add : i.val + 1 ≤ Usize.max := by
        have := b.property
        scalar_tac
      step as ⟨byte, hbyte⟩
      by_cases hcol : byte = 58#u8
      · simp only [hcol, ↓reduceIte]
        have hbi : b.val[i.val] = 58#u8 := by rw [← hbyte, hcol]
        have hsp_lt : spans.length < Usize.max := by
          have hlen := congrArg List.length hsplit
          simp only [List.length_append, List.length_map] at hlen
          have hpos := splitOnPPrepend_length_pos (fun x => x == 58#u8)
            (b.val.drop i.val) (Specs.External.sliceRange b.val start.val i.val).reverse
          have hvlen : spans.length = spans.val.length := rfl
          scalar_tac
        apply WP.spec_bind
          (Pₘ := fun p => p.1.val = spans.val ++ [(start, i)] ∧ p.2.val = i.val + 1)
        · step as ⟨spans2, hspans2⟩
          step as ⟨start2, hstart2⟩
          exact ⟨hspans2, hstart2⟩
        intro p1 hp1
        rcases p1 with ⟨spans2, start2⟩
        rcases hp1 with ⟨hspans2, hstart2⟩
        step as ⟨i3, hi3⟩
        have hbi_bound : Specs.Utf8.IsUtf8CharBoundary b.val i.val := by
          right
          refine ⟨hlt_val, ?_⟩
          rw [hbi]
          decide
        have hnext_bound : Specs.Utf8.IsUtf8CharBoundary b.val (i.val + 1) := by
          rw [hUtf8]
          exact flatMap_utf8_boundary_after_colon orig.toList i.val
            (by simpa [hUtf8, stringUtf8Bytes] using hlt_val)
            (by simpa [hUtf8, stringUtf8Bytes] using hbi)
        refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · simpa [hstart2] using hnext_bound
        · intro p hmem
          rw [hspans2] at hmem
          rcases List.mem_append.mp hmem with hm1 | hm2
          · exact hspAll p hm1
          · simp only [List.mem_singleton] at hm2
            subst hm2
            exact ⟨hsi, hib, hsb, hbi_bound⟩
        · rw [hspans2, hstart2, hi3, List.map_append, List.map_singleton,
            sliceRange_self_empty]
          rw [hdrop] at hsplit
          simp only [List.splitOnPPrepend, hbi, beq_self_eq_true, ↓reduceIte,
            List.reverse_reverse] at hsplit
          simpa [List.append_assoc] using hsplit
      · simp only [hcol, ↓reduceIte]
        apply spec_bind_ok_unit
        step as ⟨i3, hi3⟩
        have hbi_ne : (b.val[i.val] == 58#u8) = false := by
          have hne : b.val[i.val] ≠ 58#u8 := by rw [← hbyte]; exact hcol
          simp [hne]
        refine ⟨by scalar_tac, by scalar_tac, hsb, hspAll, ?_, by scalar_tac⟩
        rw [hi3, sliceRange_succ b.val start.val i.val hsi hlt_val, List.reverse_append]
        simp only [List.reverse_singleton, List.singleton_append]
        rw [hdrop] at hsplit
        simp only [List.splitOnPPrepend, hbi_ne, Bool.false_eq_true, ↓reduceIte] at hsplit
        exact hsplit
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hieq : i.val = b.val.length := by
        simp only [Slice.len] at hlt
        scalar_tac
      have hdrop_nil : b.val.drop i.val = [] := by rw [hieq]; exact List.drop_length
      rw [hdrop_nil] at hsplit
      simp only [List.splitOnPPrepend, List.reverse_reverse, hieq] at hsplit
      exact ⟨by scalar_tac, hsb, hspAll, hsplit⟩
  · refine ⟨Nat.le_refl 0, Nat.zero_le _, ?_, (fun _ h => by cases h), ?_⟩
    · rw [hUtf8]; exact flatMap_utf8_boundary_zero orig.toList
    · have hnil : (alloc.vec.Vec.new (Std.Usize × Std.Usize)).val = [] := by
        simp [alloc.vec.Vec.new]
      simp only [hnil, splitByteOn, Specs.External.sliceRange, List.slice, List.splitOnP,
        List.drop_zero, List.take_zero, List.reverse_nil, List.map_nil, List.nil_append,
        UScalar.ofNatCore_val_eq, Nat.sub_zero]

private theorem str_eq_lower_kw_iff {lowerFn : String → String}
    (hLowerAgree : ∀ (s kw : String), isAsciiLowerKeyword kw →
      (lowerFn s = kw ↔ unicodeLowerKeywordStr s = kw))
    {s kwStr : Str} {seg kw : String}
    (hs : s.val = stringUtf8Bytes (lowerFn seg))
    (hkw : kwStr.val = stringUtf8Bytes kw)
    (hAscii : isAsciiLowerKeyword kw) :
    decide (s.val = kwStr.val) = decide (unicodeLowerKeywordStr seg = kw) := by
  rw [hs, hkw]
  by_cases h : unicodeLowerKeywordStr seg = kw
  · have hl : lowerFn seg = kw := (hLowerAgree seg kw hAscii).mpr h
    simp [h, hl]
  · have hl : lowerFn seg ≠ kw := fun h' => h ((hLowerAgree seg kw hAscii).mp h')
    have hne : stringUtf8Bytes (lowerFn seg) ≠ stringUtf8Bytes kw := fun h' =>
      hl (stringUtf8Bytes_injective h')
    simp [h, hne]

private theorem isAsciiLowerKeyword_of_all {kw : String}
    (h : kw.toList.all (fun c => decide (97 ≤ c.toNat) && decide (c.toNat ≤ 122)) = true) :
    isAsciiLowerKeyword kw := by
  intro c hmem
  have h1 := List.all_eq_true.mp h c hmem
  simpa [Bool.and_eq_true] using h1

private theorem toStr_outType_bytes :
    (toStr "path").val = stringUtf8Bytes "path" ∧
    (toStr "line").val = stringUtf8Bytes "line" ∧
    (toStr "column").val = stringUtf8Bytes "column" ∧
    (toStr "match").val = stringUtf8Bytes "match" ∧
    (toStr "highlight").val = stringUtf8Bytes "highlight" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [toStr_val_eq_byteArrayToU8List "path"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "line"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "column"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "match"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "highlight"]; decide +kernel

private theorem outType_from_str_spec
    (s : Str) (seg : String) (lowerFn : String → String)
    (hSeg : s.val = stringUtf8Bytes seg)
    (hCap : 2 * s.val.length ≤ Isize.max.toNat)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn) :
    color.OutType.Insts.CoreStrTraitsFromStrColorError.from_str s
      ⦃ (r : PrinterRes color.OutType color.ColorError) =>
        match r, parseOutTypeStr seg with
        | .Ok ty, some expected => ty = expected
        | .Err e, none => e = color.ColorError.UnrecognizedOutType seg
        | _, _ => False ⦄ := by
  have hrep : StringRepresentable (lowerFn seg) := by
    unfold StringRepresentable
    have h1 := hStrOps.1 seg
    rw [← hSeg] at h1
    scalar_tac
  have hkw := toStr_outType_bytes
  have hAgree := hStrOps.2.1
  unfold color.OutType.Insts.CoreStrTraitsFromStrColorError.from_str
  step with hStrOps.2.2.2.2.2.2.2.2.2.1 s seg hSeg hrep as ⟨s1, hs1⟩
  subst hs1
  step with hStrOps.2.2.2.2.2.1 (lowerFn seg) hrep as ⟨s2, hs2⟩
  step with hStr.1 s2 (toStr "path") as ⟨b0, hb0⟩
  rw [str_eq_lower_kw_iff hAgree hs2 hkw.1 (isAsciiLowerKeyword_of_all (by decide))] at hb0
  subst hb0
  by_cases h0 : unicodeLowerKeywordStr seg = "path"
  · simp [h0, parseOutTypeStr]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with hStr.1 s2 (toStr "line") as ⟨b1, hb1⟩
    rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb1
    subst hb1
    by_cases h1 : unicodeLowerKeywordStr seg = "line"
    · simp [h1, parseOutTypeStr]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with hStr.1 s2 (toStr "column") as ⟨b2, hb2⟩
      rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb2
      subst hb2
      by_cases h2 : unicodeLowerKeywordStr seg = "column"
      · simp [h2, parseOutTypeStr]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        step with hStr.1 s2 (toStr "match") as ⟨b3, hb3⟩
        rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb3
        subst hb3
        by_cases h3 : unicodeLowerKeywordStr seg = "match"
        · simp [h3, parseOutTypeStr]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          step with hStr.1 s2 (toStr "highlight") as ⟨b4, hb4⟩
          rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2.2 (isAsciiLowerKeyword_of_all (by decide))] at hb4
          subst hb4
          by_cases h4 : unicodeLowerKeywordStr seg = "highlight"
          · simp [h4, parseOutTypeStr]
          · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s seg hSeg as ⟨s3, hs3⟩
            have hnone : parseOutTypeStr seg = none := by
              unfold parseOutTypeStr
              split
              · rename_i h; exact absurd h h0
              · rename_i h; exact absurd h h1
              · rename_i h; exact absurd h h2
              · rename_i h; exact absurd h h3
              · rename_i h; exact absurd h h4
              · rfl
            rw [hnone, hs3]

private theorem toStr_specType_bytes :
    (toStr "fg").val = stringUtf8Bytes "fg" ∧
    (toStr "bg").val = stringUtf8Bytes "bg" ∧
    (toStr "style").val = stringUtf8Bytes "style" ∧
    (toStr "none").val = stringUtf8Bytes "none" := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toStr_val_eq_byteArrayToU8List "fg"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "bg"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "style"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "none"]; decide +kernel

private theorem specType_from_str_spec
    (s : Str) (seg : String) (lowerFn : String → String)
    (hSeg : s.val = stringUtf8Bytes seg)
    (hCap : 2 * s.val.length ≤ Isize.max.toNat)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn) :
    color.SpecType.Insts.CoreStrTraitsFromStrColorError.from_str s
      ⦃ (r : PrinterRes color.SpecType color.ColorError) =>
        match r, parseSpecTypeStr seg with
        | .Ok st, some expected => st = expected
        | .Err e, none => e = color.ColorError.UnrecognizedSpecType seg
        | _, _ => False ⦄ := by
  have hrep : StringRepresentable (lowerFn seg) := by
    unfold StringRepresentable
    have h1 := hStrOps.1 seg
    rw [← hSeg] at h1
    scalar_tac
  have hkw := toStr_specType_bytes
  have hAgree := hStrOps.2.1
  unfold color.SpecType.Insts.CoreStrTraitsFromStrColorError.from_str
  step with hStrOps.2.2.2.2.2.2.2.2.2.1 s seg hSeg hrep as ⟨s1, hs1⟩
  subst hs1
  step with hStrOps.2.2.2.2.2.1 (lowerFn seg) hrep as ⟨s2, hs2⟩
  step with hStr.1 s2 (toStr "fg") as ⟨b0, hb0⟩
  rw [str_eq_lower_kw_iff hAgree hs2 hkw.1 (isAsciiLowerKeyword_of_all (by decide))] at hb0
  subst hb0
  by_cases h0 : unicodeLowerKeywordStr seg = "fg"
  · simp [h0, parseSpecTypeStr]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with hStr.1 s2 (toStr "bg") as ⟨b1, hb1⟩
    rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb1
    subst hb1
    by_cases h1 : unicodeLowerKeywordStr seg = "bg"
    · simp [h1, parseSpecTypeStr]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with hStr.1 s2 (toStr "style") as ⟨b2, hb2⟩
      rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb2
      subst hb2
      by_cases h2 : unicodeLowerKeywordStr seg = "style"
      · simp [h2, parseSpecTypeStr]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        step with hStr.1 s2 (toStr "none") as ⟨b3, hb3⟩
        rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2 (isAsciiLowerKeyword_of_all (by decide))] at hb3
        subst hb3
        by_cases h3 : unicodeLowerKeywordStr seg = "none"
        · simp [h3, parseSpecTypeStr]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s seg hSeg as ⟨s3, hs3⟩
          have hnone : parseSpecTypeStr seg = none := by
            unfold parseSpecTypeStr
            split
            · rename_i h; exact absurd h h0
            · rename_i h; exact absurd h h1
            · rename_i h; exact absurd h h2
            · rename_i h; exact absurd h h3
            · rfl
          rw [hnone, hs3]

private theorem toStr_style_bytes :
    (toStr "bold").val = stringUtf8Bytes "bold" ∧
    (toStr "nobold").val = stringUtf8Bytes "nobold" ∧
    (toStr "intense").val = stringUtf8Bytes "intense" ∧
    (toStr "nointense").val = stringUtf8Bytes "nointense" ∧
    (toStr "underline").val = stringUtf8Bytes "underline" ∧
    (toStr "nounderline").val = stringUtf8Bytes "nounderline" ∧
    (toStr "italic").val = stringUtf8Bytes "italic" ∧
    (toStr "noitalic").val = stringUtf8Bytes "noitalic" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toStr_val_eq_byteArrayToU8List "bold"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "nobold"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "intense"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "nointense"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "underline"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "nounderline"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "italic"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "noitalic"]; decide +kernel

private theorem style_from_str_spec
    (s : Str) (seg : String) (lowerFn : String → String)
    (hSeg : s.val = stringUtf8Bytes seg)
    (hCap : 2 * s.val.length ≤ Isize.max.toNat)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn) :
    color.Style.Insts.CoreStrTraitsFromStrColorError.from_str s
      ⦃ (r : PrinterRes color.Style color.ColorError) =>
        match r, parseStyleStr seg with
        | .Ok st, some expected => st = expected
        | .Err e, none => e = color.ColorError.UnrecognizedStyle seg
        | _, _ => False ⦄ := by
  have hrep : StringRepresentable (lowerFn seg) := by
    unfold StringRepresentable
    have h1 := hStrOps.1 seg
    rw [← hSeg] at h1
    scalar_tac
  have hkw := toStr_style_bytes
  have hAgree := hStrOps.2.1
  unfold color.Style.Insts.CoreStrTraitsFromStrColorError.from_str
  step with hStrOps.2.2.2.2.2.2.2.2.2.1 s seg hSeg hrep as ⟨s1, hs1⟩
  subst hs1
  step with hStrOps.2.2.2.2.2.1 (lowerFn seg) hrep as ⟨s2, hs2⟩
  step with hStr.1 s2 (toStr "bold") as ⟨b0, hb0⟩
  rw [str_eq_lower_kw_iff hAgree hs2 hkw.1 (isAsciiLowerKeyword_of_all (by decide))] at hb0
  subst hb0
  by_cases h0 : unicodeLowerKeywordStr seg = "bold"
  · simp [h0, parseStyleStr]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with hStr.1 s2 (toStr "nobold") as ⟨b1, hb1⟩
    rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb1
    subst hb1
    by_cases h1 : unicodeLowerKeywordStr seg = "nobold"
    · simp [h1, parseStyleStr]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with hStr.1 s2 (toStr "intense") as ⟨b2, hb2⟩
      rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb2
      subst hb2
      by_cases h2 : unicodeLowerKeywordStr seg = "intense"
      · simp [h2, parseStyleStr]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        step with hStr.1 s2 (toStr "nointense") as ⟨b3, hb3⟩
        rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb3
        subst hb3
        by_cases h3 : unicodeLowerKeywordStr seg = "nointense"
        · simp [h3, parseStyleStr]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          step with hStr.1 s2 (toStr "underline") as ⟨b4, hb4⟩
          rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb4
          subst hb4
          by_cases h4 : unicodeLowerKeywordStr seg = "underline"
          · simp [h4, parseStyleStr]
          · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with hStr.1 s2 (toStr "nounderline") as ⟨b5, hb5⟩
            rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb5
            subst hb5
            by_cases h5 : unicodeLowerKeywordStr seg = "nounderline"
            · simp [h5, parseStyleStr]
            · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte]
              step with hStr.1 s2 (toStr "italic") as ⟨b6, hb6⟩
              rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2.2.2.2.1 (isAsciiLowerKeyword_of_all (by decide))] at hb6
              subst hb6
              by_cases h6 : unicodeLowerKeywordStr seg = "italic"
              · simp [h6, parseStyleStr]
              · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
                step with hStr.1 s2 (toStr "noitalic") as ⟨b7, hb7⟩
                rw [str_eq_lower_kw_iff hAgree hs2 hkw.2.2.2.2.2.2.2 (isAsciiLowerKeyword_of_all (by decide))] at hb7
                subst hb7
                by_cases h7 : unicodeLowerKeywordStr seg = "noitalic"
                · simp [h7, parseStyleStr]
                · simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte]
                  step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s seg hSeg as ⟨s3, hs3⟩
                  have hnone : parseStyleStr seg = none := by
                    unfold parseStyleStr
                    split
                    · rename_i h; exact absurd h h0
                    · rename_i h; exact absurd h h1
                    · rename_i h; exact absurd h h2
                    · rename_i h; exact absurd h h3
                    · rename_i h; exact absurd h h4
                    · rename_i h; exact absurd h h5
                    · rename_i h; exact absurd h h6
                    · rename_i h; exact absurd h h7
                    · rfl
                  rw [hnone, hs3]

private theorem from_parse_error_spec
    (err : termcolor.ParseColorError) (seg : String)
    (lowerFn : String → String) (errGiven : PrinterParseColorErr → String)
    (hGiven : errGiven err = seg)
    (hRep : StringRepresentable seg)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven) :
    color.ColorError.from_parse_error err
      ⦃ (ce : color.ColorError) =>
        ce = color.ColorError.UnrecognizedColor seg (termcolorParseErrorMsg seg) ⦄ := by
  unfold color.ColorError.from_parse_error
  have hrep' : StringRepresentable (errGiven err) := by rw [hGiven]; exact hRep
  step with hParseCol.2.1 err hrep' as ⟨st, hst⟩
  rw [hGiven] at hst
  step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 st seg hst as ⟨s1, hs1⟩
  step with hParseCol.2.2 err as ⟨s2, hs2⟩
  rw [hGiven] at hs2
  simp [hs1, hs2]

private theorem sliceRange_length_le (bs : List Std.U8) (a b : Nat) :
    (Specs.External.sliceRange bs a b).length ≤ bs.length := by
  simp only [Specs.External.sliceRange, List.slice, List.length_take, List.length_drop]
  scalar_tac

/-- Conditional specification for `UserColorSpec::from_str`:
exact input-to-output agreement with `parseUserColorSpecStr` on valid UTF-8 inputs whose
lowercased segments fit within Rust's `isize::MAX` byte ceiling (`2 * s.val.length ≤ Isize.max`)
and whose colon-span vector fits within `Vec<(usize, usize)>` capacity (`usizePairVecCap`).
Note: when `{attribute}` parses as `none`, an optional third colon-separated field is accepted
and ignored by the implementation.
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem UserColorSpec.from_str_spec
    (s : Str) (orig : String)
    (lowerFn : String → String)
    (errGiven : PrinterParseColorErr → String)
    (hUtf8 : s.val = stringUtf8Bytes orig)
    (hLowerCap : 2 * s.val.length ≤ Isize.max.toNat)
    (hSpanCap : (splitByteOn 58#u8 s.val).length ≤ usizePairVecCap)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven) :
    userColorFromStr s ⦃ (res : PrinterRes color.UserColorSpec color.ColorError) =>
      match res, parseUserColorSpecStr orig with
      | .Ok spec, .Ok expected => spec = expected
      | .Err err, .Err expected => err = expected
      | _, _ => False ⦄ := by
  have hcapLt := usizePairVecCap_lt_usize_max
  unfold userColorFromStr color.UserColorSpec.Insts.CoreStrTraitsFromStrColorError.from_str
  step with hCore.2.2.2.2.2.2.2.2.2.1 s as ⟨b, hb⟩
  have hbUtf8 : b.val = stringUtf8Bytes orig := by rw [hb, hUtf8]
  have hbCap : (splitByteOn 58#u8 b.val).length ≤ usizePairVecCap := by rw [hb]; exact hSpanCap
  step with from_str_loop_spec b orig hbUtf8 hbCap as ⟨spans, start, hloop⟩
  rcases hloop with ⟨hstart_le, hstart_bd, hspans_all, hsplit⟩
  have hpush_lt : spans.length < Usize.max := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_map, List.length_singleton] at hlen
    have hvlen : spans.length = spans.val.length := rfl
    scalar_tac
  step as ⟨spans1, hspans1⟩
  have hspans1_split :
      spans1.val.map (fun p => Specs.External.sliceRange s.val p.1.val p.2.val) =
        splitByteOn 58#u8 s.val := by
    rw [hspans1, List.map_append, List.map_singleton]
    have hlen_b : (Slice.len b).val = b.val.length := by simp [Slice.len]
    simpa [hb, hlen_b] using hsplit
  have hspans1_all : ∀ p ∈ spans1.val,
      p.1.val ≤ p.2.val ∧ p.2.val ≤ s.val.length ∧
      Specs.Utf8.IsUtf8CharBoundary s.val p.1.val ∧
      Specs.Utf8.IsUtf8CharBoundary s.val p.2.val := by
    intro p hmem
    rw [hspans1] at hmem
    rcases List.mem_append.mp hmem with hm1 | hm2
    · simpa [hb] using hspans_all p hm1
    · simp only [List.mem_singleton] at hm2
      subst hm2
      have hlen_b : (Slice.len b).val = b.val.length := by simp [Slice.len]
      rw [hb] at hstart_le hstart_bd hlen_b
      refine ⟨by simpa [hlen_b] using hstart_le, by simp [hlen_b], hstart_bd, ?_⟩
      left
      exact hlen_b
  have hlen_eq : spans1.val.length = (splitByteOn 58#u8 s.val).length := by
    have := congrArg List.length hspans1_split
    simpa [List.length_map] using this
  have hparse_eq : ∀ (segs : List String),
      (splitByteOn 58#u8 (stringUtf8Bytes orig)).map
        (fun seg => match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "") =
        segs →
      parseUserColorSpecStr orig =
        match segs with
        | [p0, p1] =>
          match parseOutTypeStr p0 with
          | none => .Err (.UnrecognizedOutType p0)
          | some ty =>
            match parseSpecTypeStr p1 with
            | none => .Err (.UnrecognizedSpecType p1)
            | some .None => .Ok { ty := ty, value := .None }
            | some _ => .Err (.InvalidFormat orig)
        | [p0, p1, p2] =>
          match parseOutTypeStr p0 with
          | none => .Err (.UnrecognizedOutType p0)
          | some ty =>
            match parseSpecTypeStr p1 with
            | none => .Err (.UnrecognizedSpecType p1)
            | some .None => .Ok { ty := ty, value := .None }
            | some .Fg =>
              match parseTermcolorColorVal p2 with
              | some col => .Ok { ty := ty, value := .Fg col }
              | none => .Err (.UnrecognizedColor p2 (termcolorParseErrorMsg p2))
            | some .Bg =>
              match parseTermcolorColorVal p2 with
              | some col => .Ok { ty := ty, value := .Bg col }
              | none => .Err (.UnrecognizedColor p2 (termcolorParseErrorMsg p2))
            | some .Style =>
              match parseStyleStr p2 with
              | some st => .Ok { ty := ty, value := .Style st }
              | none => .Err (.UnrecognizedStyle p2)
        | _ => .Err (.InvalidFormat orig) := by
    intro segs hsegs
    unfold parseUserColorSpecStr
    have hmap :
        List.map (fun seg => match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "")
          (splitByteOn 58#u8 (stringUtf8Bytes orig)) = segs := hsegs
    change (match List.map (fun seg => match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "")
        (splitByteOn 58#u8 (stringUtf8Bytes orig)) with
      | [p0, p1] => _
      | [p0, p1, p2] => _
      | _ => _) = _
    rw [hmap]
    rfl
  by_cases hlt2 : alloc.vec.Vec.len spans1 < 2#usize
  · simp only [hlt2, ↓reduceIte]
    step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s orig hUtf8 as ⟨s1, hs1⟩
    have hsp_lt2 : (splitByteOn 58#u8 (stringUtf8Bytes orig)).length < 2 := by
      have : spans1.val.length < 2 := by simpa [alloc.vec.Vec.len] using hlt2
      rw [← hUtf8, ← hlen_eq]; exact this
    cases hpieces : (splitByteOn 58#u8 (stringUtf8Bytes orig)).map
        (fun seg => match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "")
    · rw [hparse_eq [] hpieces, hs1]
    · rename_i a t1
      cases t1
      · rw [hparse_eq [a] hpieces, hs1]
      · rename_i c t2
        have hlen_p := congrArg List.length hpieces
        simp only [List.length_map, List.length_cons] at hlen_p
        scalar_tac
  · simp only [hlt2, ↓reduceIte]
    by_cases hgt3 : alloc.vec.Vec.len spans1 > 3#usize
    · simp only [hgt3, ↓reduceIte]
      step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s orig hUtf8 as ⟨s1, hs1⟩
      have hsp_gt3 : 3 < (splitByteOn 58#u8 (stringUtf8Bytes orig)).length := by
        have : 3 < spans1.val.length := by
          simpa [alloc.vec.Vec.len] using hgt3
        rw [← hUtf8, ← hlen_eq]; exact this
      cases hpieces : (splitByteOn 58#u8 (stringUtf8Bytes orig)).map
          (fun seg => match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "")
      · rw [hparse_eq [] hpieces, hs1]
      · rename_i a t1
        cases t1
        · rw [hparse_eq [a] hpieces, hs1]
        · rename_i b1 t2
          cases t2
          · have hlen_p := congrArg List.length hpieces
            simp only [List.length_map, List.length_cons, List.length_nil] at hlen_p
            scalar_tac
          · rename_i c1 t3
            cases t3
            · have hlen_p := congrArg List.length hpieces
              simp only [List.length_map, List.length_cons, List.length_nil] at hlen_p
              scalar_tac
            · rename_i d1 t4
              rw [hparse_eq (a :: b1 :: c1 :: d1 :: t4) hpieces, hs1]
    · simp only [hgt3, ↓reduceIte]
      have hlen_ge2 : 2 ≤ spans1.val.length := by
        simp only [alloc.vec.Vec.len] at hlt2
        scalar_tac
      have hlen_le3 : spans1.val.length ≤ 3 := by
        simp only [alloc.vec.Vec.len] at hgt3
        scalar_tac
      have h0_lt : 0 < spans1.length := by
        have : spans1.length = spans1.val.length := rfl
        scalar_tac
      have h1_lt : 1 < spans1.length := by
        have : spans1.length = spans1.val.length := rfl
        scalar_tac
      step as ⟨pair0, hpair0⟩
      step as ⟨pair1, hpair1⟩
      rcases pair0 with ⟨s0, e0⟩
      rcases pair1 with ⟨s1, e1⟩
      have hp0_mem : (s0, e0) ∈ spans1.val := by rw [hpair0]; exact List.getElem_mem _
      have hp1_mem : (s1, e1) ∈ spans1.val := by rw [hpair1]; exact List.getElem_mem _
      rcases hspans1_all (s0, e0) hp0_mem with ⟨hs0e0, he0le, hs0b, he0b⟩
      rcases hspans1_all (s1, e1) hp1_mem with ⟨hs1e1, he1le, hs1b, he1b⟩
      step with hStr.2.1 s { start := s0, «end» := e0 } hs0e0 he0le hs0b he0b as ⟨p0, hp0⟩
      step with hStr.2.1 s { start := s1, «end» := e1 } hs1e1 he1le hs1b he1b as ⟨p1, hp1⟩
      have hseg_valid : ∀ (sub : Str) (a e : Std.Usize),
          (a, e) ∈ spans1.val → sub.val = Specs.External.sliceRange s.val a.val e.val →
          ∃ segStr : String, sub.val = stringUtf8Bytes segStr ∧
            2 * sub.val.length ≤ Isize.max.toNat := by
        intro sub a e hmem hsub
        have hin : Specs.External.sliceRange s.val a.val e.val ∈ splitByteOn 58#u8 s.val := by
          rw [← hspans1_split]
          exact List.mem_map_of_mem hmem
        rw [hUtf8] at hin
        unfold stringUtf8Bytes at hin
        rcases splitByteOn_utf8_all_valid orig.toList _ hin with ⟨segStr, hsegStr⟩
        refine ⟨segStr, by rw [hsub, hUtf8]; exact hsegStr, ?_⟩
        have hle := sliceRange_length_le s.val a.val e.val
        rw [hsub]
        scalar_tac
      rcases hseg_valid p0 s0 e0 hp0_mem hp0 with ⟨seg0, hseg0, hcap0⟩
      rcases hseg_valid p1 s1 e1 hp1_mem hp1 with ⟨seg1, hseg1, hcap1⟩
      by_cases heq3 : alloc.vec.Vec.len spans1 = 3#usize
      · -- 3 fields
        simp only [heq3, ↓reduceIte]
        have hlen3 : spans1.val.length = 3 := by
          have := congrArg UScalar.val heq3
          simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using this
        have h2_lt : 2 < spans1.length := by
          simp only [alloc.vec.Vec.length, hlen3]; scalar_tac
        apply WP.spec_bind
          (Pₘ := fun o =>
            ∃ (s2 e2 : Std.Usize) (p2 : Str),
              (s2, e2) = spans1.val[2] ∧
              o = some p2 ∧
              p2.val = Specs.External.sliceRange s.val s2.val e2.val)
        · step as ⟨s2, e2, hpair2⟩
          have hp2_mem : (s2, e2) ∈ spans1.val := by rw [hpair2]; exact List.getElem_mem _
          rcases hspans1_all (s2, e2) hp2_mem with ⟨hs2e2, he2le, hs2b, he2b⟩
          step with hStr.2.1 s { start := s2, «end» := e2 } hs2e2 he2le hs2b he2b as ⟨p2, hp2⟩
          exact ⟨s2, e2, p2, hpair2, rfl, hp2⟩
        intro o2 ho2
        rcases ho2 with ⟨s2, e2, p2, hpair2, ho2eq, hp2⟩
        subst ho2eq
        have hp2_mem : (s2, e2) ∈ spans1.val := by rw [hpair2]; exact List.getElem_mem _
        rcases hseg_valid p2 s2 e2 hp2_mem hp2 with ⟨seg2, hseg2, hcap2⟩
        have hsp_list : spans1.val = [(s0, e0), (s1, e1), (s2, e2)] := by
          cases hvs : spans1.val
          · rw [hvs] at hlen3; cases hlen3
          · rename_i x0 r1
            cases r1
            · rw [hvs] at hlen3; cases hlen3
            · rename_i x1 r2
              cases r2
              · rw [hvs] at hlen3; cases hlen3
              · rename_i x2 r3
                cases r3
                · simp only [hvs, List.getElem_cons_zero, List.getElem_cons_succ] at hpair0 hpair1 hpair2
                  rw [hpair0, hpair1, hpair2]
                · rw [hvs] at hlen3; cases hlen3
        have hpieces3 :
            (splitByteOn 58#u8 (stringUtf8Bytes orig)).map
              (fun seg => match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "") =
              [seg0, seg1, seg2] := by
          rw [← hUtf8, ← hspans1_split, hsp_list]
          simp only [List.map_cons, List.map_nil]
          rw [← hp0, ← hp1, ← hp2]
          rw [decodeSeg_of_utf8 p0.val seg0 hseg0, decodeSeg_of_utf8 p1.val seg1 hseg1,
            decodeSeg_of_utf8 p2.val seg2 hseg2]
        rw [hparse_eq [seg0, seg1, seg2] hpieces3]
        step with hCore.2.2.2.2.2.2.2.2.2.2.2.1
          color.OutType.Insts.CoreStrTraitsFromStrColorError p0 _
          (outType_from_str_spec p0 seg0 lowerFn hseg0 hcap0 hStr hStrOps) as ⟨r0, hr0⟩
        cases r0
        · rename_i ty
          cases hot : parseOutTypeStr seg0
          · rw [hot] at hr0; cases hr0
          · rename_i tyExp
            rw [hot] at hr0; subst hr0
            apply spec_bind_ok_unit
            step with hCore.2.2.2.2.2.2.2.2.2.2.2.1
              color.SpecType.Insts.CoreStrTraitsFromStrColorError p1 _
              (specType_from_str_spec p1 seg1 lowerFn hseg1 hcap1 hStr hStrOps) as ⟨r1, hr1⟩
            cases r1
            · rename_i st
              cases hst : parseSpecTypeStr seg1
              · rw [hst] at hr1; cases hr1
              · rename_i stExp
                rw [hst] at hr1; subst hr1
                apply spec_bind_ok_unit
                cases st
                · -- Fg
                  step with hCore.2.2.2.2.2.2.2.2.2.2.2.1
                    termcolor.Color.Insts.CoreStrTraitsFromStrParseColorError p2 _
                    (hParseCol.1 p2 seg2 hseg2) as ⟨r2, hr2⟩
                  cases r2
                  · rename_i col
                    rw [hr2]
                    unfold core.result.Result.map_err
                    apply spec_bind_ok_unit
                    apply spec_bind_ok_unit
                    simp
                  · rename_i perr
                    rcases hr2 with ⟨hcol_none, hgiven⟩
                    rw [hcol_none]
                    have hrep2 : StringRepresentable seg2 := by
                      unfold StringRepresentable
                      rw [← hseg2]
                      exact Nat.le_trans (Nat.le_mul_of_pos_left p2.val.length (by decide)) hcap2
                    apply WP.spec_bind
                      (Pₘ := fun r3 => r3 = core.result.Result.Err
                        (color.ColorError.UnrecognizedColor seg2 (termcolorParseErrorMsg seg2)))
                    · unfold core.result.Result.map_err
                      dsimp only
                      unfold color.FromStrUserColorSpecColorError.from_str.closure.Insts.CoreOpsFunctionFnOnceTupleParseColorErrorColorError.call_once
                      step with from_parse_error_spec perr seg2 lowerFn errGiven hgiven hrep2
                        hStrOps hParseCol as ⟨ce, hce⟩
                      rw [hce]
                    intro r3 hr3
                    subst hr3
                    apply spec_bind_ok_unit
                    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      core.convert.FromSame core.convert.FromSame.from
                    apply spec_bind_ok_unit
                    simp
                · -- Bg
                  step with hCore.2.2.2.2.2.2.2.2.2.2.2.1
                    termcolor.Color.Insts.CoreStrTraitsFromStrParseColorError p2 _
                    (hParseCol.1 p2 seg2 hseg2) as ⟨r2, hr2⟩
                  cases r2
                  · rename_i col
                    rw [hr2]
                    unfold core.result.Result.map_err
                    apply spec_bind_ok_unit
                    apply spec_bind_ok_unit
                    simp
                  · rename_i perr
                    rcases hr2 with ⟨hcol_none, hgiven⟩
                    rw [hcol_none]
                    have hrep2 : StringRepresentable seg2 := by
                      unfold StringRepresentable
                      rw [← hseg2]
                      exact Nat.le_trans (Nat.le_mul_of_pos_left p2.val.length (by decide)) hcap2
                    apply WP.spec_bind
                      (Pₘ := fun r3 => r3 = core.result.Result.Err
                        (color.ColorError.UnrecognizedColor seg2 (termcolorParseErrorMsg seg2)))
                    · unfold core.result.Result.map_err
                      dsimp only
                      unfold color.FromStrUserColorSpecColorError.from_str.closure_1.Insts.CoreOpsFunctionFnOnceTupleParseColorErrorColorError.call_once
                      step with from_parse_error_spec perr seg2 lowerFn errGiven hgiven hrep2
                        hStrOps hParseCol as ⟨ce, hce⟩
                      rw [hce]
                    intro r3 hr3
                    subst hr3
                    apply spec_bind_ok_unit
                    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      core.convert.FromSame core.convert.FromSame.from
                    apply spec_bind_ok_unit
                    simp
                · -- Style
                  step with hCore.2.2.2.2.2.2.2.2.2.2.2.1
                    color.Style.Insts.CoreStrTraitsFromStrColorError p2 _
                    (style_from_str_spec p2 seg2 lowerFn hseg2 hcap2 hStr hStrOps) as ⟨r2, hr2⟩
                  cases r2
                  · rename_i sty
                    cases hsty : parseStyleStr seg2
                    · rw [hsty] at hr2; cases hr2
                    · rename_i styExp
                      rw [hsty] at hr2; subst hr2
                      apply spec_bind_ok_unit
                      simp
                  · rename_i cerr
                    cases hsty : parseStyleStr seg2
                    · rw [hsty] at hr2; subst hr2
                      apply spec_bind_ok_unit
                      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        core.convert.FromSame core.convert.FromSame.from
                      apply spec_bind_ok_unit
                      simp
                    · rw [hsty] at hr2; cases hr2
                · -- None
                  simp
            · rename_i cerr
              cases hst : parseSpecTypeStr seg1
              · rw [hst] at hr1; subst hr1
                apply spec_bind_ok_unit
                unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  core.convert.FromSame core.convert.FromSame.from
                apply spec_bind_ok_unit
                simp
              · rw [hst] at hr1; cases hr1
        · rename_i cerr
          cases hot : parseOutTypeStr seg0
          · rw [hot] at hr0; subst hr0
            apply spec_bind_ok_unit
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              core.convert.FromSame core.convert.FromSame.from
            apply spec_bind_ok_unit
            simp
          · rw [hot] at hr0; cases hr0
      · -- 2 fields
        simp only [heq3, ↓reduceIte]
        apply spec_bind_ok_unit
        have hlen2 : spans1.val.length = 2 := by
          have hne3 : spans1.val.length ≠ 3 := by
            intro h3
            apply heq3
            apply UScalar.eq_of_val_eq
            simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using h3
          scalar_tac
        have hsp_list : spans1.val = [(s0, e0), (s1, e1)] := by
          cases hvs : spans1.val
          · rw [hvs] at hlen2; cases hlen2
          · rename_i x0 r1
            cases r1
            · rw [hvs] at hlen2; cases hlen2
            · rename_i x1 r2
              cases r2
              · simp only [hvs, List.getElem_cons_zero, List.getElem_cons_succ] at hpair0 hpair1
                rw [hpair0, hpair1]
              · rw [hvs] at hlen2; cases hlen2
        have hpieces2 :
            (splitByteOn 58#u8 (stringUtf8Bytes orig)).map
              (fun seg => match decodeUtf8Chars seg with | some cs => String.ofList cs | none => "") =
              [seg0, seg1] := by
          rw [← hUtf8, ← hspans1_split, hsp_list]
          simp only [List.map_cons, List.map_nil]
          rw [← hp0, ← hp1]
          rw [decodeSeg_of_utf8 p0.val seg0 hseg0, decodeSeg_of_utf8 p1.val seg1 hseg1]
        rw [hparse_eq [seg0, seg1] hpieces2]
        step with hCore.2.2.2.2.2.2.2.2.2.2.2.1
          color.OutType.Insts.CoreStrTraitsFromStrColorError p0 _
          (outType_from_str_spec p0 seg0 lowerFn hseg0 hcap0 hStr hStrOps) as ⟨r0, hr0⟩
        cases r0
        · rename_i ty
          cases hot : parseOutTypeStr seg0
          · rw [hot] at hr0; cases hr0
          · rename_i tyExp
            rw [hot] at hr0; subst hr0
            apply spec_bind_ok_unit
            step with hCore.2.2.2.2.2.2.2.2.2.2.2.1
              color.SpecType.Insts.CoreStrTraitsFromStrColorError p1 _
              (specType_from_str_spec p1 seg1 lowerFn hseg1 hcap1 hStr hStrOps) as ⟨r1, hr1⟩
            cases r1
            · rename_i st
              cases hst : parseSpecTypeStr seg1
              · rw [hst] at hr1; cases hr1
              · rename_i stExp
                rw [hst] at hr1; subst hr1
                apply spec_bind_ok_unit
                cases st
                · step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s orig hUtf8 as ⟨s2, hs2⟩
                  simp [hs2]
                · step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s orig hUtf8 as ⟨s2, hs2⟩
                  simp [hs2]
                · step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 s orig hUtf8 as ⟨s2, hs2⟩
                  simp [hs2]
                · simp
            · rename_i cerr
              cases hst : parseSpecTypeStr seg1
              · rw [hst] at hr1; subst hr1
                apply spec_bind_ok_unit
                unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  core.convert.FromSame core.convert.FromSame.from
                apply spec_bind_ok_unit
                simp
              · rw [hst] at hr1; cases hr1
        · rename_i cerr
          cases hot : parseOutTypeStr seg0
          · rw [hot] at hr0; subst hr0
            apply spec_bind_ok_unit
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              core.convert.FromSame core.convert.FromSame.from
            apply spec_bind_ok_unit
            simp
          · rw [hot] at hr0; cases hr0

private theorem small_nat_le_isize_max (n : Nat) (hn : n ≤ 100) : n ≤ Isize.max.toNat := by
  have h100 : (100 : Int) ≤ Isize.max := by scalar_tac
  scalar_tac

private theorem small_nat_le_usizePairVecCap (n : Nat) (hn : n ≤ 10) : n ≤ usizePairVecCap := by
  unfold usizePairVecCap
  cases System.Platform.numBits_eq
  · rename_i h32
    have hmax : (2147483647 : Int) ≤ Isize.max := by scalar_tac
    rw [h32]
    scalar_tac
  · rename_i h64
    have hmax : (2147483647 : Int) ≤ Isize.max := by scalar_tac
    rw [h64]
    scalar_tac

private theorem parse_default_literal
    (orig : String) (expected : color.UserColorSpec)
    (lowerFn : String → String)
    (errGiven : PrinterParseColorErr → String)
    (st : Str)
    (hparse : parseUserColorSpecStr orig = .Ok expected)
    (hval : st.val = byteArrayToU8List orig.toByteArray)
    (hlen : 2 * (byteArrayToU8List orig.toByteArray).length ≤ 100)
    (hsp : (splitByteOn 58#u8 (byteArrayToU8List orig.toByteArray)).length ≤ 10)
    (hutf8 : byteArrayToU8List orig.toByteArray = stringUtf8Bytes orig)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven) :
    core.str.Str.parse color.UserColorSpec.Insts.CoreStrTraitsFromStrColorError st
      ⦃ (r : PrinterRes color.UserColorSpec color.ColorError) => r = .Ok expected ⦄ := by
  have hparse_fn := hCore.2.2.2.2.2.2.2.2.2.2.2.1
    color.UserColorSpec.Insts.CoreStrTraitsFromStrColorError st
    (fun r => r = .Ok expected)
  apply hparse_fn
  have hfs := UserColorSpec.from_str_spec st orig lowerFn errGiven (hval.trans hutf8)
    (small_nat_le_isize_max _ (by rw [hval]; exact hlen))
    (small_nat_le_usizePairVecCap _ (by rw [hval]; exact hsp))
    hCore hStr hStrOps hParseCol
  apply WP.spec_mono hfs
  intro r hr
  rw [hparse] at hr
  cases r
  · rename_i spec
    exact congrArg core.result.Result.Ok hr
  · exact False.elim hr

private theorem do_ok_eq {α β : Type u} (x : α) (f : α → Result β) :
    (do let a ← ok x; f a) = f x :=
  bind_tc_ok x f

/-- Conditional specification for `default_color_specs`:
derives the exact 4 Unix default specifications (`path:fg:magenta`, `line:fg:green`,
`match:fg:red`, `match:style:bold`) from `UserColorSpec::from_str` without panicking.
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem default_color_specs_spec
    (lowerFn : String → String)
    (errGiven : PrinterParseColorErr → String)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven) :
    color.default_color_specs ⦃ (specs : alloc.vec.Vec color.UserColorSpec) =>
      specs.val = unixDefaultColorSpecs ⦄ := by
  unfold color.default_color_specs
  step with parse_default_literal "path:fg:magenta" { ty := .Path, value := .Fg .Magenta }
    lowerFn errGiven _ rfl (toStr_val_eq_byteArrayToU8List _ _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hCore hStr hStrOps hParseCol as ⟨r, hr⟩
  subst hr
  simp only [core.result.Result.unwrap, do_ok_eq]
  step with parse_default_literal "line:fg:green" { ty := .Line, value := .Fg .Green }
    lowerFn errGiven _ rfl (toStr_val_eq_byteArrayToU8List _ _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hCore hStr hStrOps hParseCol as ⟨r1, hr1⟩
  subst hr1
  simp only [do_ok_eq]
  step with parse_default_literal "match:fg:red" { ty := .Match, value := .Fg .Red }
    lowerFn errGiven _ rfl (toStr_val_eq_byteArrayToU8List _ _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hCore hStr hStrOps hParseCol as ⟨r2, hr2⟩
  subst hr2
  simp only [do_ok_eq]
  step with parse_default_literal "match:style:bold" { ty := .Match, value := .Style .Bold }
    lowerFn errGiven _ rfl (toStr_val_eq_byteArrayToU8List _ _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hCore hStr hStrOps hParseCol as ⟨r3, hr3⟩
  subst hr3
  simp only [lift, do_ok_eq, WP.spec_ok]
  rfl

private theorem specValue_merge_into_spec
    (v : color.SpecValue) (cspec : PrinterColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.SpecValue.merge_into v cspec ⦃ (cs : PrinterColorSpec) =>
      view cs = applySpecValue v (view cspec) ⦄ := by
  unfold color.SpecValue.merge_into applySpecValue
  cases v
  · step with hSpec.2.2.2.2.1 cspec
    agrind
  · rename_i c
    step with hSpec.2.2.2.2.2.1 cspec (some c)
    agrind
  · rename_i c
    step with hSpec.2.2.2.2.2.2.2.1 cspec (some c)
    agrind
  · rename_i st
    cases st
    · step with hSpec.2.2.2.2.2.2.2.2.1 cspec true
      agrind
    · step with hSpec.2.2.2.2.2.2.2.2.1 cspec false
      agrind
    · step with hSpec.2.2.2.2.2.2.2.2.2.1 cspec true
      agrind
    · step with hSpec.2.2.2.2.2.2.2.2.2.1 cspec false
      agrind
    · step with hSpec.2.2.2.2.2.2.2.2.2.2.1 cspec true
      agrind
    · step with hSpec.2.2.2.2.2.2.2.2.2.2.1 cspec false
      agrind
    · step with hSpec.2.2.2.2.2.2.2.2.2.2.2 cspec true
      agrind
    · step with hSpec.2.2.2.2.2.2.2.2.2.2.2 cspec false
      agrind

/-- Conditional specification for `UserColorSpec::to_color_spec` over the full 9-field
`ColorSpecView` (`termcolor 1.4.1`, including `reset := true` default preserved by `clear`).
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem UserColorSpec.to_color_spec_spec
    (self : color.UserColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.UserColorSpec.to_color_spec self ⦃ (cs : PrinterColorSpec) =>
      view cs = applySpecValue self.value {} ⦄ := by
  unfold color.UserColorSpec.to_color_spec
  step with hSpec.1 as ⟨spec, hsp⟩
  step with specValue_merge_into_spec self.value spec view hSpec as ⟨cs, hcs⟩
  rw [hcs, hsp]

/-- `opaque-passthrough` (conditional): `ColorSpecs::default` invokes opaque `ColorSpec::default`
once under `ColorSpecOpsContract view` and reuses that single default spec across all five slots
(`path`, `line`, `column`, `matched`, `highlight`).
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem ColorSpecs.default_spec
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    colorSpecsDefault ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = {} ⦄ := by
  unfold colorSpecsDefault color.ColorSpecs.Insts.CoreDefaultDefault.default colorSpecsViewOf
  step with hSpec.1 as ⟨c, hc⟩
  agrind

private theorem slice_iter_next_spec {T : Type _} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it
      ⦃ ((o, it') : Option T × core.slice.iter.Iter T) =>
        if h : it.i < it.slice.val.length then
          o = some it.slice.val[it.i] ∧ it' = { slice := it.slice, i := it.i + 1 }
        else
          o = none ∧ it' = it ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases hlt : it.i < it.slice.val.length
  · simp [hlt]
    rfl
  · simp [hlt]

/-- Conditional specification for `ColorSpecs::new`: folds `specs` left-to-right into the 5
`ColorSpec` slots so later specifications override earlier ones.
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem ColorSpecs.new_spec
    (specs : Slice color.UserColorSpec)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    color.ColorSpecs.new specs ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = applyUserColorSpecs specs.val ⦄ := by
  unfold color.ColorSpecs.new
  step with ColorSpecs.default_spec view hSpec as ⟨merged0, hm0⟩
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    color.ColorSpecs.new_loop
  apply spec_bind_ok_unit
  apply loop.spec_decr_nat
    (measure := fun st => st.1.slice.val.length - st.1.i)
    (inv := fun st =>
      st.1.slice = specs ∧
      st.1.i ≤ specs.val.length ∧
      (specs.val.drop st.1.i).foldl (fun acc sp => applyUserColorSpec sp acc)
        (colorSpecsViewOf view st.2) = applyUserColorSpecs specs.val)
  · intro st hInv
    rcases st with ⟨⟨sl, idx⟩, merged⟩
    rcases hInv with ⟨hsl, hle, hfold⟩
    simp only at hsl hle hfold
    cases hsl
    unfold color.ColorSpecs.new_loop.body
    step with slice_iter_next_spec { slice := specs, i := idx } as ⟨o, iter1, hnext⟩
    by_cases hlt : idx < specs.val.length
    · simp only [hlt, ↓reduceDIte] at hnext
      rcases hnext with ⟨ho, hiter1⟩
      subst ho
      subst hiter1
      have hdrop : specs.val.drop idx =
          specs.val[idx] :: specs.val.drop (idx + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, List.foldl_cons] at hfold
      unfold color.UserColorSpec.merge_into
      rcases hsp : specs.val[idx] with ⟨ty, val⟩
      rw [hsp] at hfold
      cases ty
      · step with specValue_merge_into_spec val merged.path view hSpec as ⟨cs, hcs⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        unfold applyUserColorSpec colorSpecsViewOf at hfold ⊢
        simpa [hcs] using hfold
      · step with specValue_merge_into_spec val merged.line view hSpec as ⟨cs, hcs⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        unfold applyUserColorSpec colorSpecsViewOf at hfold ⊢
        simpa [hcs] using hfold
      · step with specValue_merge_into_spec val merged.column view hSpec as ⟨cs, hcs⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        unfold applyUserColorSpec colorSpecsViewOf at hfold ⊢
        simpa [hcs] using hfold
      · step with specValue_merge_into_spec val merged.matched view hSpec as ⟨cs, hcs⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        unfold applyUserColorSpec colorSpecsViewOf at hfold ⊢
        simpa [hcs] using hfold
      · step with specValue_merge_into_spec val merged.highlight view hSpec as ⟨cs, hcs⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        unfold applyUserColorSpec colorSpecsViewOf at hfold ⊢
        simpa [hcs] using hfold
    · simp only [hlt, ↓reduceDIte] at hnext
      rcases hnext with ⟨ho, _⟩
      subst ho
      have hge : specs.val.length ≤ idx := by scalar_tac
      have hnil : specs.val.drop idx = [] := List.drop_eq_nil_iff.mpr hge
      rw [hnil] at hfold
      simpa using hfold
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    simp only [List.drop_zero, hm0, applyUserColorSpecs]

/-- Conditional specification for `ColorSpecs::default_with_color`: combines `default_color_specs`
with `ColorSpecs::new` to yield the merged Unix default palette.
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem ColorSpecs.default_with_color_spec
    (view : PrinterColorSpec → ColorSpecView)
    (lowerFn : String → String)
    (errGiven : PrinterParseColorErr → String)
    (hCore : GrepPrinterCoreContract)
    (hStr : GrepPrinterStrContract)
    (hStrOps : StringAllocOpsContract lowerFn)
    (hParseCol : TermcolorParseColorContract errGiven)
    (hSpec : ColorSpecOpsContract view) :
    color.ColorSpecs.default_with_color ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = unixDefaultColorSpecsView ⦄ := by
  unfold color.ColorSpecs.default_with_color
  step with default_color_specs_spec lowerFn errGiven hCore hStr hStrOps hParseCol as ⟨v, hv⟩
  step with ColorSpecs.new_spec (alloc.vec.Vec.deref v) view hSpec as ⟨cs, hcs⟩
  rw [hcs]
  have hdv : (alloc.vec.Vec.deref v).val = unixDefaultColorSpecs := by
    simpa [alloc.vec.Vec.deref] using hv
  rw [hdv]
  rfl

/-- Conditional specification for `ColorSpecs::clone`: preserves all 5 `ColorSpecView` slots via
`ColorSpec::clone` in `ColorSpecOpsContract view`. -/
@[step]
theorem ColorSpecs.clone_spec
    (self : color.ColorSpecs)
    (view : PrinterColorSpec → ColorSpecView)
    (hSpec : ColorSpecOpsContract view) :
    colorSpecsClone self ⦃ (cs : color.ColorSpecs) =>
      colorSpecsViewOf view cs = colorSpecsViewOf view self ⦄ := by
  unfold colorSpecsClone color.ColorSpecs.Insts.CoreCloneClone.clone colorSpecsViewOf
  step with hSpec.2.1 self.path as ⟨c0, hc0⟩
  step with hSpec.2.1 self.line as ⟨c1, hc1⟩
  step with hSpec.2.1 self.column as ⟨c2, hc2⟩
  step with hSpec.2.1 self.matched as ⟨c3, hc3⟩
  step with hSpec.2.1 self.highlight as ⟨c4, hc4⟩
  agrind

/-- Exact specification for `<ColorError as core::fmt::Display>::fmt` under Aeneas's erased
`core.fmt.Formatter` stub (`write_fmt` returns `(.Ok (), f)` across all 5 error variants:
`UnrecognizedOutType`, `UnrecognizedSpecType`, `UnrecognizedColor`, `UnrecognizedStyle`, and
`InvalidFormat`). -/
@[step]
theorem ColorError.fmt_spec (self : color.ColorError) (f : core.fmt.Formatter) :
    colorErrorFmt self f
      ⦃ (res : PrinterRes Unit core.fmt.Error × core.fmt.Formatter) =>
        printerAeneasFmtStubPost f res ⦄ := by
  unfold colorErrorFmt color.ColorError.Insts.CoreFmtDisplay.fmt printerAeneasFmtStubPost
  cases self
  · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))
  · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))
  · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))
  · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))
  · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))

@[step]
theorem ColorSpecs.path_spec (self : ColorSpecs) :
    ColorSpecs.impl.path self ⦃ (c : PrinterColorSpec) => c = self.path ⦄ := by
  unfold ColorSpecs.impl.path
  simp

@[step]
theorem ColorSpecs.line_spec (self : ColorSpecs) :
    ColorSpecs.impl.line self ⦃ (c : PrinterColorSpec) => c = self.line ⦄ := by
  unfold ColorSpecs.impl.line
  simp

@[step]
theorem ColorSpecs.column_spec (self : ColorSpecs) :
    ColorSpecs.impl.column self ⦃ (c : PrinterColorSpec) => c = self.column ⦄ := by
  unfold ColorSpecs.impl.column
  simp

@[step]
theorem ColorSpecs.matched_spec (self : ColorSpecs) :
    ColorSpecs.impl.matched self ⦃ (c : PrinterColorSpec) => c = self.matched ⦄ := by
  unfold ColorSpecs.impl.matched
  simp

@[step]
theorem ColorSpecs.highlight_spec (self : ColorSpecs) :
    ColorSpecs.impl.highlight self ⦃ (c : PrinterColorSpec) => c = self.highlight ⦄ := by
  unfold ColorSpecs.impl.highlight
  simp

end Proofs.GrepPrinter.Color
