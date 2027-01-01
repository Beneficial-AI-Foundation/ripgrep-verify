import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::util` and `grep_printer::counter`

Stage 2 specification statements for `util::replace_controls` (reusing the single-source-of-truth
`Specs.PureCodecs.{hasControlUnit, replaceControlsBytes}` model and its Rust `isize::MAX` /
Aeneas `Usize.max` capacity boundaries) and `counter::CounterWriter` (`new`, `count`,
`total_count`, `reset_count`, `get_mut`, `into_inner`, and `io::Write` methods `write`, `flush`,
`write_all` + checked-arithmetic overflow companions).
-/

namespace Proofs.GrepPrinter.Util

open Aeneas Aeneas.Std Result
open Specs.PureCodecs
open grep_printer grep_printer.counter
open Specs.Defs.GrepPrinter

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m
  · exact ⟨_, rfl, by simpa [hm, WP.spec_ok] using h⟩
  · simp [hm, WP.spec_vis] at h
  · simp [hm, WP.spec_div] at h

private theorem u64_add_overflow (a b : Std.U64) (hOv : U64.max < a.val + b.val) :
    a + b = fail .integerOverflow := by
  change UScalar.add a b = fail .integerOverflow
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hnot : ¬ a.val + b.val < 18446744073709551616 := by scalar_tac
  simp [UScalar.check_bounds, hnot]

private theorem isControlUnitAt_pos_le (bs : List Std.U8) (hne : bs ≠ []) :
    1 ≤ (isControlUnitAt bs).2 ∧ (isControlUnitAt bs).2 ≤ bs.length := by
  cases bs
  · exact absurd rfl hne
  · rename_i b rest
    simp only [isControlUnitAt]
    cases hdec : Specs.Utf8.decodeUtf8HeadChar (b :: rest)
    · simp only
      have hinv := utf8InvalidSubpartLen_pos_le (b :: rest) (List.cons_ne_nil _ _)
      by_cases h1 : (Specs.Utf8.utf8InvalidSubpartLen (b :: rest) == 1) = true
      · simp only [h1, ↓reduceIte]
        have hlen : 1 ≤ (b :: rest).length := by simp
        exact ⟨Nat.le_refl 1, hlen⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact hinv
    · rename_i p
      rcases p with ⟨ch, sz⟩
      have hspec := Specs.Utf8.decodeUtf8HeadChar_spec (b :: rest) ch sz hdec
      exact ⟨hspec.1, hspec.2.1⟩

private theorem isControlUnitAt_eq_decodeUtf8Step_aux (b : Std.U8) (rest : List Std.U8)
    (dec : Option (Char × Nat)) :
    let u := match dec with
      | some (ch, sz) => (isUnicodeControl ch, sz)
      | none =>
        let sz := Specs.Utf8.utf8InvalidSubpartLen (b :: rest)
        if sz == 1 then (decide (b.val < 160), 1) else (false, sz)
    let d := match dec with
      | some (c, n) => (some c, n)
      | none => (none, Specs.Utf8.utf8InvalidSubpartLen (b :: rest))
    u.2 = d.2 ∧
    u.1 =
      match d.1 with
      | none => if d.2 = 1 then decide ((b :: rest)[0]!.val < 160) else false
      | some ch => isUnicodeControl ch := by
  cases dec
  · simp only
    by_cases h1 : Specs.Utf8.utf8InvalidSubpartLen (b :: rest) = 1
    · simp [h1]
    · simp [h1]
  · rename_i p
    rcases p with ⟨ch, sz⟩
    simp

private theorem isControlUnitAt_eq_decodeUtf8Step (bs : List Std.U8) (hne : bs ≠ []) :
    let d := decodeUtf8Step bs
    (isControlUnitAt bs).2 = d.2 ∧
    (isControlUnitAt bs).1 =
      match d.1 with
      | none => if d.2 = 1 then decide (bs[0]!.val < 160) else false
      | some ch => isUnicodeControl ch := by
  cases bs
  · exact absurd rfl hne
  · rename_i b rest
    exact isControlUnitAt_eq_decodeUtf8Step_aux b rest (Specs.Utf8.decodeUtf8HeadChar (b :: rest))

private theorem hasControlUnit_go_eq_of_le :
    ∀ (n m : Nat) (l : List Std.U8), l.length ≤ n → l.length ≤ m →
      hasControlUnit.go n l = hasControlUnit.go m l
  | 0, m, l, hn, _ => by
    cases l
    · cases m
      · rfl
      · rfl
    · exact absurd hn (Nat.not_succ_le_zero _)
  | n + 1, 0, l, _, hm => by
    cases l
    · rfl
    · exact absurd hm (Nat.not_succ_le_zero _)
  | n + 1, m + 1, l, hn, hm => by
    cases l
    · rfl
    · rename_i b rest
      simp only [hasControlUnit.go]
      have hpos := isControlUnitAt_pos_le (b :: rest) (List.cons_ne_nil _ _)
      cases hcu : isControlUnitAt (b :: rest)
      rename_i ctrl sz
      simp only [hcu] at hpos
      cases ctrl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : (if (sz == 0) = true then 1 else sz) = sz := by
          have hne : (sz == 0) = false := by
            simp only [beq_eq_false_iff_ne]
            scalar_tac
          simp [hne]
        rw [hstep]
        apply hasControlUnit_go_eq_of_le
        · simp only [List.length_drop, List.length_cons] at hn ⊢
          scalar_tac
        · simp only [List.length_drop, List.length_cons] at hm ⊢
          scalar_tac
      · rfl

private theorem replaceControlsBytes_go_eq_of_le :
    ∀ (n m : Nat) (l : List Std.U8), l.length ≤ n → l.length ≤ m →
      replaceControlsBytes.go n l = replaceControlsBytes.go m l
  | 0, m, l, hn, _ => by
    cases l
    · cases m
      · rfl
      · rfl
    · exact absurd hn (Nat.not_succ_le_zero _)
  | n + 1, 0, l, _, hm => by
    cases l
    · rfl
    · exact absurd hm (Nat.not_succ_le_zero _)
  | n + 1, m + 1, l, hn, hm => by
    cases l
    · rfl
    · rename_i b rest
      simp only [replaceControlsBytes.go]
      have hpos := isControlUnitAt_pos_le (b :: rest) (List.cons_ne_nil _ _)
      cases hcu : isControlUnitAt (b :: rest)
      rename_i ctrl sz
      simp only [hcu] at hpos
      have hstep : (if (sz == 0) = true then 1 else sz) = sz := by
        have hne : (sz == 0) = false := by
          simp only [beq_eq_false_iff_ne]
          scalar_tac
        simp [hne]
      simp only [hstep]
      fcongr 1
      apply replaceControlsBytes_go_eq_of_le
      · simp only [List.length_drop, List.length_cons] at hn ⊢
        scalar_tac
      · simp only [List.length_drop, List.length_cons] at hm ⊢
        scalar_tac

private theorem hasControlUnit_step (l : List Std.U8) (hne : l ≠ []) :
    let (ctrl, sz) := isControlUnitAt l
    hasControlUnit l = if ctrl then true else hasControlUnit (l.drop sz) := by
  cases l
  · exact absurd rfl hne
  · rename_i b rest
    unfold hasControlUnit
    simp only [List.length_cons, hasControlUnit.go]
    have hpos := isControlUnitAt_pos_le (b :: rest) (List.cons_ne_nil _ _)
    cases hcu : isControlUnitAt (b :: rest)
    rename_i ctrl sz
    simp only [hcu] at hpos ⊢
    cases ctrl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep : (if (sz == 0) = true then 1 else sz) = sz := by
        have hnz : (sz == 0) = false := by
          simp only [beq_eq_false_iff_ne]
          scalar_tac
        simp [hnz]
      rw [hstep]
      apply hasControlUnit_go_eq_of_le
      · simp only [List.length_drop, List.length_cons]
        scalar_tac
      · exact Nat.le_refl _
    · rfl

private theorem replaceControlsBytes_step (l : List Std.U8) (hne : l ≠ []) :
    let (ctrl, sz) := isControlUnitAt l
    replaceControlsBytes l =
      (if ctrl then utf8ReplacementBytes else l.take sz) ++
        replaceControlsBytes (l.drop sz) := by
  cases l
  · exact absurd rfl hne
  · rename_i b rest
    unfold replaceControlsBytes
    simp only [List.length_cons, replaceControlsBytes.go]
    have hpos := isControlUnitAt_pos_le (b :: rest) (List.cons_ne_nil _ _)
    cases hcu : isControlUnitAt (b :: rest)
    rename_i ctrl sz
    simp only [hcu] at hpos ⊢
    have hstep : (if (sz == 0) = true then 1 else sz) = sz := by
      have hnz : (sz == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        scalar_tac
      simp [hnz]
    simp only [hstep]
    fcongr 1
    apply replaceControlsBytes_go_eq_of_le
    · simp only [List.length_drop, List.length_cons]
      scalar_tac
    · exact Nat.le_refl _

private theorem vec_extend_from_slice_u8_ok (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (hcap : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      ⦃ (v' : alloc.vec.Vec Std.U8) => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hle : v.length + s.length ≤ Usize.max := by
    simpa [alloc.vec.Vec.length, Slice.length] using hcap
  simp only [hle, ↓reduceDIte]
  apply WP.spec_bind (List.clone_spec (fun _ _ => rfl))
  intro s' hs'
  simp [hs'.1]

private theorem vec_extend_from_slice_u8_panic (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (hov : Usize.max < v.val.length + s.val.length) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice
  have hnot : ¬ v.length + s.length ≤ Usize.max := by
    simp only [alloc.vec.Vec.length, Slice.length]
    scalar_tac
  simp only [hnot, ↓reduceDIte]

private theorem slice_take_append_next (bs : List Std.U8) (last i sz : Nat)
    (hle : last ≤ i) :
    (bs.drop last).take (i - last) ++ (bs.drop i).take sz =
      (bs.drop last).take (i + sz - last) := by
  have h1 : bs.drop i = (bs.drop last).drop (i - last) := by
    rw [List.drop_drop]
    fcongr 1
    scalar_tac
  rw [h1]
  have h2 : i + sz - last = (i - last) + sz := by scalar_tac
  rw [h2, List.take_add]

private def rcLoopInv (bytes : Slice Std.U8)
    (st : alloc.vec.Vec Std.U8 × Std.Usize × Std.Usize) : Prop :=
  let (out, last, i) := st
  last.val ≤ i.val ∧
  i.val ≤ bytes.val.length ∧
  out.val ++ (bytes.val.drop last.val).take (i.val - last.val) ++
    replaceControlsBytes (bytes.val.drop i.val) = replaceControlsBytes bytes.val ∧
  (out.val = [] → last.val = 0 ∧ hasControlUnit bytes.val = hasControlUnit (bytes.val.drop i.val)) ∧
  (out.val ≠ [] → hasControlUnit bytes.val = true)

private theorem replace_controls_loop_spec
    (bytes : Slice Std.U8)
    (hCore : GrepPrinterCoreContract)
    (hBstr : GrepPrinterBstrContract)
    (hCap : (replaceControlsBytes bytes.val).length ≤ Usize.max) :
    util.replace_controls_loop bytes (alloc.vec.Vec.new Std.U8) 0#usize 0#usize
      ⦃ ((out, last) : alloc.vec.Vec Std.U8 × Std.Usize) =>
        last.val ≤ bytes.val.length ∧
        out.val ++ bytes.val.drop last.val = replaceControlsBytes bytes.val ∧
        (out.val = [] → last.val = 0 ∧ hasControlUnit bytes.val = false) ∧
        (out.val ≠ [] → hasControlUnit bytes.val = true) ⦄ := by
  unfold util.replace_controls_loop
  apply loop.spec_decr_nat
    (measure := fun st => bytes.val.length - st.2.2.val)
    (inv := rcLoopInv bytes)
  · intro st hInv
    rcases st with ⟨out, last, i⟩
    rcases hInv with ⟨hli, hib, heq, hempty, hnonempty⟩
    unfold util.replace_controls_loop.body
    simp only [Slice.len]
    by_cases hlt : i.val < bytes.val.length
    · have hlt' : i < Usize.ofNatCore bytes.val.length (by scalar_tac) := by
        simp [UScalar.lt_equiv]
        exact hlt
      simp only [hlt', ↓reduceIte]
      have hne : bytes.val.drop i.val ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at hlen
        scalar_tac
      step as ⟨s, hs⟩
      have hsval : s.val = bytes.val.drop i.val := by
        simpa [List.slice] using hs
      step with hBstr s as ⟨ch_opt, size, hdec⟩
      rcases hdec with ⟨hch, hsz, hsz_rng⟩
      have hsz_b := hsz_rng (by rw [hsval]; exact hne)
      rw [hsval] at hch hsz hsz_b
      have hcu_step := isControlUnitAt_eq_decodeUtf8Step (bytes.val.drop i.val) hne
      have he_le : i.val + size.val ≤ bytes.val.length := by
        have := hsz_b.2
        simp only [List.length_drop] at this
        scalar_tac
      step as ⟨e, he⟩
      have hb_spec : (match ch_opt with
        | none =>
          if size = 1#usize then do
            let i2 ← Slice.index_usize bytes i
            ok (decide (i2 < 160#u8))
          else ok false
        | some ch => core.char.methods.Char.is_control ch)
          ⦃ (b : Bool) => b = (isControlUnitAt (bytes.val.drop i.val)).1 ⦄ := by
        cases hco : ch_opt
        · simp only
          by_cases hsz1 : size = 1#usize
          · simp only [hsz1, ↓reduceIte]
            step as ⟨i2, hi2⟩
            have hsz1_nat : (decodeUtf8Step (bytes.val.drop i.val)).2 = 1 := by
              rw [← hsz, hsz1]; rfl
            have hhead : (bytes.val.drop i.val)[0]! = bytes.val[i.val]! := by
              simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
            have hcu1 := hcu_step.2
            rw [← hch, hco, hsz1_nat] at hcu1
            simp only [↓reduceIte, hhead] at hcu1
            rw [hcu1]
            have hi2_eq : i2 = bytes.val[i.val]! := by
              rw [hi2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              rfl
            rw [hi2_eq]
            simp [UScalar.lt_equiv]
          · simp only [hsz1, ↓reduceIte, WP.spec_ok]
            have hszne1 : (decodeUtf8Step (bytes.val.drop i.val)).2 ≠ 1 := by
              intro h1
              apply hsz1
              apply UScalar.eq_of_val_eq
              rw [hsz, h1]; rfl
            have hcu1 := hcu_step.2
            rw [← hch, hco] at hcu1
            simp only [hszne1, ↓reduceIte] at hcu1
            exact hcu1.symm
        · rename_i ch
          simp only
          have hctrl := hCore.2.2.2.2.2.1 ch
          apply WP.spec_mono hctrl
          intro b hb
          have hcu1 := hcu_step.2
          rw [← hch, hco] at hcu1
          rw [hb, hcu1]
      apply WP.spec_bind hb_spec
      intro b hb
      have hrc_step := replaceControlsBytes_step (bytes.val.drop i.val) hne
      have hhc_step := hasControlUnit_step (bytes.val.drop i.val) hne
      have hsz_cu : (isControlUnitAt (bytes.val.drop i.val)).2 = size.val := by
        rw [hcu_step.1, hsz]
      have hdrop_e : (bytes.val.drop i.val).drop size.val = bytes.val.drop e.val := by
        rw [List.drop_drop, he]
      have he_le' : e.val ≤ bytes.val.length := by rw [he]; exact he_le
      have hli_e : last.val ≤ e.val := Nat.le_trans hli (by rw [he]; exact Nat.le_add_right _ _)
      have hdecr : bytes.val.length - e.val < bytes.val.length - i.val := by
        have hgt : i.val < e.val := by rw [he]; exact Nat.lt_add_of_pos_right hsz_b.1
        exact Nat.sub_lt_sub_left hlt hgt
      cases hb_val : b
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have hcu_f : (isControlUnitAt (bytes.val.drop i.val)).1 = false := by
          rw [← hb, hb_val]
        simp only [hcu_f, hsz_cu, Bool.false_eq_true, ↓reduceIte, hdrop_e] at hrc_step hhc_step
        refine ⟨⟨hli_e, he_le', ?_, ?_, hnonempty⟩, hdecr⟩
        · rw [hrc_step] at heq
          rw [← List.append_assoc, List.append_assoc out.val,
            slice_take_append_next bytes.val last.val i.val size.val hli, ← he] at heq
          simpa [List.append_assoc] using heq
        · intro hout0
          rcases hempty hout0 with ⟨hl0, hhc0⟩
          exact ⟨hl0, by rw [hhc0, hhc_step]⟩
      · simp only [↓reduceIte]
        have hcu_t : (isControlUnitAt (bytes.val.drop i.val)).1 = true := by
          rw [← hb, hb_val]
        simp only [hcu_t, hsz_cu, ↓reduceIte, hdrop_e] at hrc_step hhc_step
        step as ⟨s1, hs1⟩
        have hs1val : s1.val = (bytes.val.drop last.val).take (i.val - last.val) := by
          simpa [List.slice] using hs1
        have hlen_bound :
            out.val.length + s1.val.length + 3 ≤ (replaceControlsBytes bytes.val).length := by
          have hlen_eq := congrArg List.length heq
          rw [hrc_step] at hlen_eq
          simp only [List.length_append, utf8ReplacementBytes, List.length_cons,
            List.length_nil] at hlen_eq
          rw [hs1val]
          scalar_tac
        step with vec_extend_from_slice_u8_ok out s1 (by scalar_tac) as ⟨out1, hout1⟩
        simp only [lift]
        step with vec_extend_from_slice_u8_ok out1
          (Array.to_slice (Array.make 3#usize [239#u8, 191#u8, 189#u8])) (by
          rw [hout1]
          have hlen3 : (Array.to_slice (Array.make 3#usize [239#u8, 191#u8, 189#u8])).val.length =
              3 := rfl
          rw [hlen3, List.length_append]
          scalar_tac) as ⟨out2, hout2⟩
        have hout2_val : out2.val = out.val ++ (bytes.val.drop last.val).take (i.val - last.val) ++
            utf8ReplacementBytes := by
          rw [hout2, hout1, hs1val]
          rfl
        have hout2_ne : out2.val ≠ [] := by
          rw [hout2_val]
          intro hnil
          have hl := congrArg List.length hnil
          simp only [List.length_append, utf8ReplacementBytes, List.length_cons,
            List.length_nil] at hl
          scalar_tac
        have hhc_true : hasControlUnit bytes.val = true := by
          by_cases ho0 : out.val = []
          · exact (hempty ho0).2.trans hhc_step
          · exact hnonempty ho0
        refine ⟨⟨Nat.le_refl _, he_le', ?_, ?_, fun _ => hhc_true⟩, hdecr⟩
        · simp only [Nat.sub_self, List.take_zero, List.append_nil]
          rw [hout2_val]
          rw [hrc_step] at heq
          simpa [List.append_assoc] using heq
        · intro h0
          exact absurd h0 hout2_ne
    · have hge : ¬ i < Usize.ofNatCore bytes.val.length (by scalar_tac) := by
        simp [UScalar.lt_equiv]
        scalar_tac
      simp only [hge, ↓reduceIte]
      simp only [WP.spec_ok]
      have hieq : i.val = bytes.val.length := by scalar_tac
      have hdrop_nil : bytes.val.drop i.val = [] := by
        rw [List.drop_eq_nil_iff]
        scalar_tac
      have htake_all : (bytes.val.drop last.val).take (i.val - last.val) =
          bytes.val.drop last.val := by
        rw [List.take_of_length_le]
        simp only [List.length_drop]
        scalar_tac
      rw [hdrop_nil, htake_all] at heq
      have hrc_nil : replaceControlsBytes [] = [] := rfl
      have hhc_nil : hasControlUnit [] = false := rfl
      rw [hrc_nil, List.append_nil] at heq
      refine ⟨by scalar_tac, heq, ?_, hnonempty⟩
      intro ho0
      rcases hempty ho0 with ⟨hl0, hhc0⟩
      rw [hdrop_nil, hhc_nil] at hhc0
      exact ⟨hl0, hhc0⟩
  · refine ⟨Nat.le_refl 0, Nat.zero_le _, ?_, ?_, fun h => absurd rfl h⟩
    · simp [alloc.vec.Vec.new]
    · intro _
      exact ⟨rfl, by simp⟩

private theorem replace_controls_loop_unfold (bytes : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (last i : Std.Usize) :
    util.replace_controls_loop bytes out last i = (do
      let r ← util.replace_controls_loop.body bytes out last i
      match r with
      | ControlFlow.cont (out1, last1, i1) => util.replace_controls_loop bytes out1 last1 i1
      | ControlFlow.done x => ok x) := by
  unfold util.replace_controls_loop
  conv_lhs => unfold loop
  fcongr 1
  funext r
  cases r
  · rename_i x
    rcases x with ⟨o, l, j⟩
    rfl
  · rfl

private theorem replace_controls_loop_panic_aux
    (bytes : Slice Std.U8)
    (hCore : GrepPrinterCoreContract)
    (hBstr : GrepPrinterBstrContract) :
    ∀ (k : Nat) (out : alloc.vec.Vec Std.U8) (last i : Std.Usize),
      bytes.val.length - i.val ≤ k →
      rcLoopInv bytes (out, last, i) →
      util.replace_controls_loop bytes out last i = fail .panic ∨
      ∃ (out' : alloc.vec.Vec Std.U8) (last' : Std.Usize),
        util.replace_controls_loop bytes out last i = ok (out', last') ∧
        last'.val ≤ bytes.val.length ∧
        out'.val ++ bytes.val.drop last'.val = replaceControlsBytes bytes.val ∧
        (out'.val = [] → last'.val = 0 ∧ hasControlUnit bytes.val = false) ∧
        (out'.val ≠ [] → hasControlUnit bytes.val = true)
  | k, out, last, i, hk, hInv => by
    rcases hInv with ⟨hli, hib, heq, hempty, hnonempty⟩
    rw [replace_controls_loop_unfold]
    by_cases hlt : i.val < bytes.val.length
    · have hne : bytes.val.drop i.val ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at hlen
        scalar_tac
      have hs_spec : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes { start := i }
          ⦃ (s : Slice Std.U8) => s.val = bytes.val.drop i.val ⦄ := by
        step as ⟨s, hs⟩
        simpa [List.slice] using hs
      rcases exists_ok_of_spec hs_spec with ⟨s, hs_eq, hsval⟩
      rcases exists_ok_of_spec (hBstr s) with ⟨⟨ch_opt, size⟩, hdec_eq, hch, hsz, hsz_rng⟩
      have hsz_b := hsz_rng (by rw [hsval]; exact hne)
      rw [hsval] at hch hsz hsz_b
      have hcu_step := isControlUnitAt_eq_decodeUtf8Step (bytes.val.drop i.val) hne
      have he_le : i.val + size.val ≤ bytes.val.length := by
        have := hsz_b.2
        simp only [List.length_drop] at this
        scalar_tac
      have he_spec : (i + size) ⦃ (e : Std.Usize) => e.val = i.val + size.val ⦄ := by
        step
        agrind
      rcases exists_ok_of_spec he_spec with ⟨e, he_eq, he⟩
      have hb_spec : (match ch_opt with
        | none =>
          if size = 1#usize then do
            let i2 ← Slice.index_usize bytes i
            ok (decide (i2 < 160#u8))
          else ok false
        | some ch => core.char.methods.Char.is_control ch)
          ⦃ (b : Bool) => b = (isControlUnitAt (bytes.val.drop i.val)).1 ⦄ := by
        cases hco : ch_opt
        · simp only
          by_cases hsz1 : size = 1#usize
          · simp only [hsz1, ↓reduceIte]
            step as ⟨i2, hi2⟩
            have hsz1_nat : (decodeUtf8Step (bytes.val.drop i.val)).2 = 1 := by
              rw [← hsz, hsz1]; rfl
            have hhead : (bytes.val.drop i.val)[0]! = bytes.val[i.val]! := by
              simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
            have hcu1 := hcu_step.2
            rw [← hch, hco, hsz1_nat] at hcu1
            simp only [↓reduceIte, hhead] at hcu1
            rw [hcu1]
            have hi2_eq : i2 = bytes.val[i.val]! := by
              rw [hi2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              rfl
            rw [hi2_eq]
            simp [UScalar.lt_equiv]
          · simp only [hsz1, ↓reduceIte, WP.spec_ok]
            have hszne1 : (decodeUtf8Step (bytes.val.drop i.val)).2 ≠ 1 := by
              intro h1
              apply hsz1
              apply UScalar.eq_of_val_eq
              rw [hsz, h1]; rfl
            have hcu1 := hcu_step.2
            rw [← hch, hco] at hcu1
            simp only [hszne1, ↓reduceIte] at hcu1
            exact hcu1.symm
        · rename_i ch
          simp only
          have hctrl := hCore.2.2.2.2.2.1 ch
          apply WP.spec_mono hctrl
          intro b hb
          have hcu1 := hcu_step.2
          rw [← hch, hco] at hcu1
          rw [hb, hcu1]
      rcases exists_ok_of_spec hb_spec with ⟨b, hb_eq, hb⟩
      have hbody_eq : util.replace_controls_loop.body bytes out last i =
          (if b = true then do
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := last, «end» := i }
            let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
            let s2 ←
              lift (Array.to_slice (Array.make 3#usize [239#u8, 191#u8, 189#u8]))
            let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
            ok (ControlFlow.cont (out2, e, e))
          else ok (ControlFlow.cont (out, last, e))) := by
        unfold util.replace_controls_loop.body
        simp only [Slice.len]
        have hlt' : i < Usize.ofNatCore bytes.val.length (by scalar_tac) := by
          simp [UScalar.lt_equiv]
          exact hlt
        simp only [hlt', ↓reduceIte]
        rw [hs_eq, bind_ok, hdec_eq, bind_ok]
        change (do
          let e' ← i + size
          let b' ←
            (match ch_opt with
            | none =>
              if size = 1#usize then do
                let i2 ← Slice.index_usize bytes i
                ok (decide (i2 < 160#u8))
              else ok false
            | some ch => core.char.methods.Char.is_control ch)
          if b' = true then do
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := last, «end» := i }
            let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
            let s2 ←
              lift (Array.to_slice (Array.make 3#usize [239#u8, 191#u8, 189#u8]))
            let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
            ok (ControlFlow.cont (out2, e', e'))
          else ok (ControlFlow.cont (out, last, e'))) = _
        simp only [he_eq, hb_eq, bind_tc_ok]
        rfl
      rw [hbody_eq]
      have hrc_step := replaceControlsBytes_step (bytes.val.drop i.val) hne
      have hhc_step := hasControlUnit_step (bytes.val.drop i.val) hne
      have hsz_cu : (isControlUnitAt (bytes.val.drop i.val)).2 = size.val := by
        rw [hcu_step.1, hsz]
      have hdrop_e : (bytes.val.drop i.val).drop size.val = bytes.val.drop e.val := by
        rw [List.drop_drop, he]
      have he_le' : e.val ≤ bytes.val.length := by rw [he]; exact he_le
      have hli_e : last.val ≤ e.val := Nat.le_trans hli (by rw [he]; exact Nat.le_add_right _ _)
      have hdecr_k : ∀ k', bytes.val.length - i.val ≤ k' + 1 → bytes.val.length - e.val ≤ k' := by
        intro k' hk'
        have hgt : i.val < e.val := by rw [he]; exact Nat.lt_add_of_pos_right hsz_b.1
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left hlt hgt) hk')
      cases k
      · scalar_tac
      · rename_i k'
        cases hb_val : b
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          have hcu_f : (isControlUnitAt (bytes.val.drop i.val)).1 = false := by
            rw [← hb, hb_val]
          simp only [hcu_f, hsz_cu, Bool.false_eq_true, ↓reduceIte, hdrop_e] at hrc_step hhc_step
          apply replace_controls_loop_panic_aux bytes hCore hBstr k' out last e (hdecr_k k' hk)
          refine ⟨hli_e, he_le', ?_, ?_, hnonempty⟩
          · rw [hrc_step] at heq
            rw [← List.append_assoc, List.append_assoc out.val,
              slice_take_append_next bytes.val last.val i.val size.val hli, ← he] at heq
            simpa [List.append_assoc] using heq
          · intro hout0
            rcases hempty hout0 with ⟨hl0, hhc0⟩
            exact ⟨hl0, by rw [hhc0, hhc_step]⟩
        · simp only [↓reduceIte]
          have hcu_t : (isControlUnitAt (bytes.val.drop i.val)).1 = true := by
            rw [← hb, hb_val]
          simp only [hcu_t, hsz_cu, ↓reduceIte, hdrop_e] at hrc_step hhc_step
          have hs1_spec : core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
              { start := last, «end» := i }
              ⦃ (s1 : Slice Std.U8) =>
                s1.val = (bytes.val.drop last.val).take (i.val - last.val) ⦄ := by
            step as ⟨s1, hs1⟩
            simpa [List.slice] using hs1
          rcases exists_ok_of_spec hs1_spec with ⟨s1, hs1_eq, hs1val⟩
          rw [hs1_eq, bind_ok]
          by_cases hcap1 : out.val.length + s1.val.length ≤ Usize.max
          · rcases exists_ok_of_spec (vec_extend_from_slice_u8_ok out s1 hcap1) with
              ⟨out1, hout1_eq, hout1⟩
            rw [hout1_eq, bind_ok]
            simp only [lift, bind_ok]
            let s2 : Slice Std.U8 :=
              Array.to_slice (Array.make 3#usize [239#u8, 191#u8, 189#u8])
            by_cases hcap2 : out1.val.length + s2.val.length ≤ Usize.max
            · rcases exists_ok_of_spec (vec_extend_from_slice_u8_ok out1 s2 hcap2) with
                ⟨out2, hout2_eq, hout2⟩
              rw [hout2_eq, bind_ok, bind_ok]
              have hout2_val : out2.val =
                  out.val ++ (bytes.val.drop last.val).take (i.val - last.val) ++
                    utf8ReplacementBytes := by
                rw [hout2, hout1, hs1val]
                rfl
              have hout2_ne : out2.val ≠ [] := by
                rw [hout2_val]
                intro hnil
                have hl := congrArg List.length hnil
                simp only [List.length_append, utf8ReplacementBytes, List.length_cons,
                  List.length_nil] at hl
                scalar_tac
              have hhc_true : hasControlUnit bytes.val = true := by
                by_cases ho0 : out.val = []
                · exact (hempty ho0).2.trans hhc_step
                · exact hnonempty ho0
              apply replace_controls_loop_panic_aux bytes hCore hBstr k' out2 e e (hdecr_k k' hk)
              refine ⟨Nat.le_refl _, he_le', ?_, fun h0 => absurd h0 hout2_ne, fun _ => hhc_true⟩
              simp only [Nat.sub_self, List.take_zero, List.append_nil]
              rw [hout2_val]
              rw [hrc_step] at heq
              simpa [List.append_assoc] using heq
            · have hov2 : Usize.max < out1.val.length + s2.val.length := by scalar_tac
              rw [vec_extend_from_slice_u8_panic out1 s2 hov2, bind_fail, bind_fail]
              exact Or.inl rfl
          · have hov1 : Usize.max < out.val.length + s1.val.length := by scalar_tac
            rw [vec_extend_from_slice_u8_panic out s1 hov1, bind_fail, bind_fail]
            exact Or.inl rfl
    · have hbody_done : util.replace_controls_loop.body bytes out last i =
          ok (ControlFlow.done (out, last)) := by
        unfold util.replace_controls_loop.body
        simp only [Slice.len]
        have hge : ¬ i < Usize.ofNatCore bytes.val.length (by scalar_tac) := by
          simp [UScalar.lt_equiv]
          scalar_tac
        simp only [hge, ↓reduceIte]
      rw [hbody_done, bind_ok]
      have hdrop_nil : bytes.val.drop i.val = [] := by
        rw [List.drop_eq_nil_iff]
        scalar_tac
      have htake_all : (bytes.val.drop last.val).take (i.val - last.val) =
          bytes.val.drop last.val := by
        rw [List.take_of_length_le]
        simp only [List.length_drop]
        scalar_tac
      rw [hdrop_nil, htake_all] at heq
      have hrc_nil : replaceControlsBytes [] = [] := rfl
      have hhc_nil : hasControlUnit [] = false := rfl
      rw [hrc_nil, List.append_nil] at heq
      refine Or.inr ⟨out, last, rfl, by scalar_tac, heq, ?_, hnonempty⟩
      intro ho0
      rcases hempty ho0 with ⟨hl0, hhc0⟩
      rw [hdrop_nil, hhc_nil] at hhc0
      exact ⟨hl0, hhc0⟩

/-- Conditional specification for `util::replace_controls`:
returns `Cow::Borrowed(bytes)` zero-copy iff `hasControlUnit bytes.val = false`, and
`Cow::Owned(out)` with `out.val = replaceControlsBytes bytes.val` iff
`hasControlUnit bytes.val = true`, under Rust's `isize::MAX` byte-allocation ceiling
`(replaceControlsBytes bytes.val).length ≤ Isize.max.toNat` (which also implies Aeneas's
`Usize.max` element ceiling via `isize_max_toNat_le_usize_max`).
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem replace_controls_spec
    (bytes : Slice Std.U8)
    (hCore : GrepPrinterCoreContract)
    (hBstr : GrepPrinterBstrContract)
    (hCap : (replaceControlsBytes bytes.val).length ≤ Isize.max.toNat) :
    util.replace_controls bytes ⦃ (res : PrinterCowBytes) =>
      match res with
      | .Borrowed s =>
        hasControlUnit bytes.val = false ∧
        s = bytes ∧
        replaceControlsBytes bytes.val = bytes.val
      | .Owned v =>
        hasControlUnit bytes.val = true ∧
        v.val = replaceControlsBytes bytes.val ⦄ := by
  unfold util.replace_controls
  have hCapU : (replaceControlsBytes bytes.val).length ≤ Usize.max := by
    have hIU : Isize.max.toNat ≤ Usize.max := by
      simp only [Isize.max, Usize.max, Isize.numBits, Usize.numBits]
      have hpow : 2 ^ (System.Platform.numBits - 1) ≤ 2 ^ System.Platform.numBits :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      scalar_tac
    exact Nat.le_trans hCap hIU
  step with replace_controls_loop_spec bytes hCore hBstr hCapU as ⟨out, last, hpost⟩
  rcases hpost with ⟨hlast, heq, hempty, hnonempty⟩
  step as ⟨b, hb⟩
  cases hb_val : b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : out.val ≠ [] := by
      intro h0
      have hlen0 : out.length = 0 := by simp [alloc.vec.Vec.length, h0]
      have : b = true := by rw [hb]; exact hlen0
      rw [hb_val] at this
      cases this
    step as ⟨s, hs⟩
    have hsval : s.val = bytes.val.drop last.val := by
      simpa [List.slice] using hs
    have hcap_end : out.val.length + s.val.length ≤ Usize.max := by
      have hlen := congrArg List.length heq
      simp only [List.length_append] at hlen
      rw [hsval]
      scalar_tac
    step with vec_extend_from_slice_u8_ok out s hcap_end as ⟨out1, hout1⟩
    exact ⟨hnonempty hne, by rw [hout1, hsval, heq]⟩
  · simp only [↓reduceIte, WP.spec_ok]
    have h0 : out.val = [] := by
      have hlen0 : out.length = 0 := Eq.mp hb hb_val
      have hvlen : out.val.length = 0 := by simpa [alloc.vec.Vec.length] using hlen0
      exact List.eq_nil_of_length_eq_zero hvlen
    rcases hempty h0 with ⟨hl0, hhc⟩
    exact ⟨hhc, by simp, replaceControlsBytes_eq_self_of_no_ctrl bytes.val hhc⟩

/-- Complementary Aeneas capacity-overflow failure equation for `util::replace_controls`:
when replacing C0/DEL/C1 controls expands the byte buffer beyond `Usize.max`, Aeneas
`Vec::extend_from_slice` returns `fail .panic`. -/
theorem replace_controls_capacity_panic
    (bytes : Slice Std.U8)
    (hCore : GrepPrinterCoreContract)
    (hBstr : GrepPrinterBstrContract)
    (hOv : Usize.max < (replaceControlsBytes bytes.val).length) :
    util.replace_controls bytes = fail .panic := by
  unfold util.replace_controls
  have hInit : rcLoopInv bytes (alloc.vec.Vec.new Std.U8, 0#usize, 0#usize) := by
    refine ⟨Nat.le_refl 0, Nat.zero_le _, ?_, ?_, fun h => absurd rfl h⟩
    · simp [alloc.vec.Vec.new]
    · intro _
      exact ⟨rfl, by simp⟩
  rcases replace_controls_loop_panic_aux bytes hCore hBstr bytes.val.length
      (alloc.vec.Vec.new Std.U8) 0#usize 0#usize (by scalar_tac) hInit with
    hfail | ⟨out, last, hok, hlast, heq, hempty, _⟩
  · rw [hfail, bind_fail]
  · rw [hok, bind_ok]
    have hne : out.val ≠ [] := by
      intro h0
      rcases hempty h0 with ⟨_, hhc⟩
      have hself := replaceControlsBytes_eq_self_of_no_ctrl bytes.val hhc
      rw [hself] at hOv
      have hblen : bytes.val.length ≤ Usize.max := bytes.property
      scalar_tac
    have hisemp : alloc.vec.Vec.is_empty out = ok false := by
      unfold alloc.vec.Vec.is_empty
      simp [hne]
    change (do
      let b ← alloc.vec.Vec.is_empty out
      if b = true then ok (alloc.borrow.Cow.Borrowed bytes)
      else do
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
            { start := last }
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (alloc.borrow.Cow.Owned out1)) = fail .panic
    rw [hisemp, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs_spec : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes { start := last }
        ⦃ (s : Slice Std.U8) => s.val = bytes.val.drop last.val ⦄ := by
      step as ⟨s, hs⟩
      simpa [List.slice] using hs
    rcases exists_ok_of_spec hs_spec with ⟨s, hs_eq, hsval⟩
    rw [hs_eq, bind_ok]
    have hov_end : Usize.max < out.val.length + s.val.length := by
      have hlen := congrArg List.length heq
      simp only [List.length_append] at hlen
      rw [hsval]
      scalar_tac
    rw [vec_extend_from_slice_u8_panic out s hov_end, bind_fail]

/-! ## `counter::CounterWriter` Specifications -/

/-- Exact specification for `CounterWriter::new`: initializes `count = 0` and `total_count = 0`. -/
@[step]
theorem CounterWriter.new_spec {W : Type _} (wtr : W) :
    CounterWriter.new wtr ⦃ (cw : PrinterCounterWriter W) =>
      cw.wtr = wtr ∧ cw.count = 0#u64 ∧ cw.total_count = 0#u64 ⦄ := by
  unfold CounterWriter.new
  simp

/-- Exact specification for `CounterWriter::count`. -/
@[step]
theorem CounterWriter.count_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.impl.count self ⦃ (n : Std.U64) => n = self.count ⦄ := by
  unfold CounterWriter.impl.count
  simp

/-- Bounded specification for `CounterWriter::total_count`: returns `self.total_count + self.count`
under checked-arithmetic representability (`CounterTotalFits self`). -/
@[step]
theorem CounterWriter.total_count_spec
    {W : Type _} (self : PrinterCounterWriter W)
    (hNoOv : CounterTotalFits self) :
    CounterWriter.impl.total_count self ⦃ (n : Std.U64) =>
      n.val = self.total_count.val + self.count.val ⦄ := by
  unfold CounterWriter.impl.total_count
  unfold CounterTotalFits at hNoOv
  step
  scalar_tac

/-- Checked-arithmetic overflow equation for `CounterWriter::total_count`. -/
theorem CounterWriter.total_count_overflow
    {W : Type _} (self : PrinterCounterWriter W)
    (hOv : U64.max < self.total_count.val + self.count.val) :
    CounterWriter.impl.total_count self = fail .integerOverflow := by
  unfold CounterWriter.impl.total_count
  exact u64_add_overflow self.total_count self.count hOv

/-- Bounded specification for `CounterWriter::reset_count`: folds `count` into `total_count` and
resets `count` to `0`, preserving `wtr`, under `CounterTotalFits self`. -/
@[step]
theorem CounterWriter.reset_count_spec
    {W : Type _} (self : PrinterCounterWriter W)
    (hNoOv : CounterTotalFits self) :
    CounterWriter.reset_count self ⦃ (cw : PrinterCounterWriter W) =>
      cw.wtr = self.wtr ∧
      cw.count = 0#u64 ∧
      cw.total_count.val = self.total_count.val + self.count.val ⦄ := by
  unfold CounterWriter.reset_count
  unfold CounterTotalFits at hNoOv
  step
  agrind

/-- Checked-arithmetic overflow equation for `CounterWriter::reset_count`. -/
theorem CounterWriter.reset_count_overflow
    {W : Type _} (self : PrinterCounterWriter W)
    (hOv : U64.max < self.total_count.val + self.count.val) :
    CounterWriter.reset_count self = fail .integerOverflow := by
  unfold CounterWriter.reset_count
  rw [u64_add_overflow self.total_count self.count hOv, bind_fail]

/-- Exact specification for `CounterWriter::get_mut`: borrows `self.wtr` and writes back only
`wtr`, preserving both `count` and `total_count`. -/
@[step]
theorem CounterWriter.get_mut_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.get_mut self ⦃ ((w, back) : W × (W → PrinterCounterWriter W)) =>
      w = self.wtr ∧ ∀ (w' : W), back w' = { self with wtr := w' } ⦄ := by
  unfold CounterWriter.get_mut
  simp

/-- Exact specification for `CounterWriter::into_inner`. -/
@[step]
theorem CounterWriter.into_inner_spec {W : Type _} (self : PrinterCounterWriter W) :
    CounterWriter.into_inner self ⦃ (w : W) => w = self.wtr ⦄ := by
  unfold CounterWriter.into_inner
  simp

/-- Conditional specification for `<CounterWriter<W> as io::Write>::write`:
delegates to `wInst.write self.wtr buf` yielding `(innerRes, innerW')`; forwards the exact
result `innerRes` and updated inner writer `innerW'`, incrementing ONLY `count` by `n` on
`Ok n` (under `self.count.val + n.val ≤ U64.max`) and leaving `count` unchanged on `Err e`. -/
@[step]
theorem CounterWriter.write_spec
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (innerRes : PrinterRes Std.Usize PrinterIoErr) (innerW' : W)
    (hWrite : wInst.write self.wtr buf ⦃ ((r, w') : PrinterRes Std.Usize PrinterIoErr × W) =>
      r = innerRes ∧ w' = innerW' ⦄)
    (hNoOv : match innerRes with | .Ok n => self.count.val + n.val ≤ U64.max | .Err _ => True) :
    counterWrite wInst self buf ⦃ ((res, cw') : PrinterRes Std.Usize PrinterIoErr ×
        PrinterCounterWriter W) =>
      res = innerRes ∧
      cw'.wtr = innerW' ∧
      cw'.total_count = self.total_count ∧
      match res with
      | .Ok n => cw'.count.val = self.count.val + n.val
      | .Err _ => cw'.count = self.count ⦄ := by
  unfold counterWrite counter.CounterWriter.Insts.CoreIoWriteWrite.write
  step with hWrite as ⟨r, t, hrt⟩
  rcases hrt with ⟨hr, ht⟩
  subst hr
  subst ht
  cases r
  · rename_i n
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift]
    have hcast : (UScalar.cast .U64 n).val = n.val := by
      simp_scalar
    step as ⟨i1, hi1⟩
    agrind
  · rename_i e
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]

/-- Checked-arithmetic overflow equation for `<CounterWriter<W> as io::Write>::write`:
if `wInst.write` succeeds with `n` bytes such that `self.count + n > U64.max`, the counter
update fails with `.integerOverflow`. -/
theorem CounterWriter.write_overflow
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (n : Std.Usize) (w' : W)
    (hWrite : wInst.write self.wtr buf = ok (.Ok n, w'))
    (hOv : U64.max < self.count.val + n.val) :
    counterWrite wInst self buf = fail .integerOverflow := by
  unfold counterWrite counter.CounterWriter.Insts.CoreIoWriteWrite.write
  rw [hWrite, bind_ok]
  change (do
    let cf ← core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok n : core.result.Result Std.Usize core.io.error.Error)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← lift (UScalar.cast .U64 val)
      let i1 ← self.count + i
      ok (core.result.Result.Ok val, { self with wtr := w', count := i1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Std.Usize (core.convert.FromSame core.io.error.Error) residual
      ok (r1, { self with wtr := w' })) = fail .integerOverflow
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
  have hcast : (UScalar.cast .U64 n).val = n.val := by
    have hn : n.val < 2 ^ 64 := by
      cases System.Platform.numBits_eq
      · rename_i h32
        have hb := n.hBounds
        simp [h32] at hb
        scalar_tac
      · rename_i h64
        have hb := n.hBounds
        simp [h64] at hb
        scalar_tac
    simp_scalar
  rw [u64_add_overflow self.count (UScalar.cast .U64 n) (by scalar_tac), bind_fail]

/-- Conditional specification for `<CounterWriter<W> as io::Write>::flush`:
delegates to `wInst.flush self.wtr` and forwards the exact result `innerRes` and updated
inner writer `innerW'`, preserving both `count` and `total_count`. -/
@[step]
theorem CounterWriter.flush_spec
    {W : Type _} (wInst : PrinterWrite W) (self : PrinterCounterWriter W)
    (innerRes : PrinterRes Unit PrinterIoErr) (innerW' : W)
    (hFlush : wInst.flush self.wtr ⦃ ((r, w') : PrinterRes Unit PrinterIoErr × W) =>
      r = innerRes ∧ w' = innerW' ⦄) :
    counterFlush wInst self ⦃ ((res, cw') : PrinterRes Unit PrinterIoErr ×
        PrinterCounterWriter W) =>
      res = innerRes ∧
      cw' = { self with wtr := innerW' } ⦄ := by
  unfold counterFlush counter.CounterWriter.Insts.CoreIoWriteWrite.flush
  step with hFlush
  agrind

/-- `opaque-passthrough` (conditional): `<CounterWriter<W> as io::Write>::write_all` delegates
directly to opaque callee `counter.counter_write_all`
(`opaque-050-grep_printer-counter-counter_write_all`). Guarded by a finite terminating
`WriteAllRun` execution trace of `wInst.write` (bounded `Interrupted` retries, partial writes,
`WriteZero`, non-overflowing counter), forwards the exact result `res` and inner writer `w'`,
advances `count` by `written`, and preserves `total_count`.
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem CounterWriter.write_all_spec
    {W : Type} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (isInt : PrinterIoErr → Bool) (wzErr : PrinterIoErr)
    (written : Nat) (innerRes : PrinterRes Unit PrinterIoErr) (innerW' : W)
    (hCw : GrepPrinterCounterWriteAllContract)
    (hRun : WriteAllRun W wInst isInt wzErr self.wtr buf.val written innerRes innerW')
    (hNoOv : self.count.val + written ≤ U64.max) :
    counterWriteAll wInst self buf ⦃ ((res, cw') : PrinterRes Unit PrinterIoErr ×
        PrinterCounterWriter W) =>
      res = innerRes ∧
      cw'.wtr = innerW' ∧
      cw'.count.val = self.count.val + written ∧
      cw'.total_count = self.total_count ⦄ := by
  sorry

/-- Checked-arithmetic overflow equation for `<CounterWriter<W> as io::Write>::write_all`:
if a terminating inner `WriteAllRun` writes `written` bytes with `U64.max < self.count + written`,
`counter_write_all` fails with `.integerOverflow`. -/
theorem CounterWriter.write_all_overflow
    {W : Type} (wInst : PrinterWrite W) (self : PrinterCounterWriter W) (buf : Slice Std.U8)
    (isInt : PrinterIoErr → Bool) (wzErr : PrinterIoErr)
    (written : Nat) (innerRes : PrinterRes Unit PrinterIoErr) (innerW' : W)
    (hCw : GrepPrinterCounterWriteAllContract)
    (hRun : WriteAllRun W wInst isInt wzErr self.wtr buf.val written innerRes innerW')
    (hOv : U64.max < self.count.val + written) :
    counterWriteAll wInst self buf = fail .integerOverflow := by
  sorry

end Proofs.GrepPrinter.Util
