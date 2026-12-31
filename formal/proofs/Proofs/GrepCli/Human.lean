import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::human` (`Proofs.GrepCli.Human`)

Covers the public API of `crates/cli/src/human.rs`:
- `parse_human_readable_size`
- `<io::Error as From<ParseSizeError>>::from`
-/

open Aeneas Aeneas.Std Result
open Specs.Utf8 Specs.GrepCli

namespace grep_cli

open core.io.error.Error.Insts core.num core.str core.option U64.Insts

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  unfold ByteArray.toList.loop
  by_cases hlt : i < bs.size
  · simp only [hlt, ↓reduceIte]
    have hstep := byteArray_toList_loop_eq bs (i + 1) (bs.get! i :: r)
    rw [hstep, List.reverse_cons, List.append_assoc]
    have hget : bs.get! i = bs.data[i] := by
      show bs.data[i]! = bs.data[i]
      exact getElem!_pos bs.data i hlt
    have hdrop : bs.data.toList.drop i = bs.data[i] :: bs.data.toList.drop (i + 1) := by
      have hlen : i < bs.data.toList.length := hlt
      rw [List.drop_eq_getElem_cons hlen]
      rfl
    rw [hget, hdrop]
    simp
  · simp only [hlt, ↓reduceIte]
    have hge : bs.data.toList.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by bs.size - i
private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  change ByteArray.toList.loop bs 0 [] = bs.data.toList
  rw [byteArray_toList_loop_eq]
  simp
private theorem toStr_K_val (h) : (toStr "K" h).val = [75#u8] := by
  unfold toStr; simp only [Slice.from_val]; rw [byteArray_toList_eq_data_toList]; decide
private theorem toStr_M_val (h) : (toStr "M" h).val = [77#u8] := by
  unfold toStr; simp only [Slice.from_val]; rw [byteArray_toList_eq_data_toList]; decide
private theorem toStr_G_val (h) : (toStr "G" h).val = [71#u8] := by
  unfold toStr; simp only [Slice.from_val]; rw [byteArray_toList_eq_data_toList]; decide
private theorem list_take_takeWhile {α : Type} (p : α → Bool) :
    ∀ l : List α, l.take (l.takeWhile p).length = l.takeWhile p
  | [] => rfl
  | x :: xs => by
    simp only [List.takeWhile_cons]
    cases hp : p x with
    | true =>
      simp only [↓reduceIte, List.length_cons, List.take_succ_cons]
      rw [list_take_takeWhile p xs]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.take_zero]
private theorem mem_takeWhile_true {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l.takeWhile p → p x = true
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.takeWhile_cons] at h
    cases hp : p y with
    | true =>
      simp only [hp, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact hp
      · exact mem_takeWhile_true p ys x hmem
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases h
private theorem parse_digits_loop_spec (bytes : Slice U8)
    (h_digit : ∀ b : U8, U8.is_ascii_digit b ⦃ (r : Bool) => r = isAsciiDigitByte b ⦄)
    (k : Nat) :
    ∀ (idx : Usize), idx.val ≤ bytes.length → bytes.length - idx.val = k →
    human.parse_human_readable_size_loop bytes idx ⦃ (res : Usize) =>
      res.val = idx.val + ((bytes.val.drop idx.val).takeWhile isAsciiDigitByte).length ⦄ := by
  induction k with
  | zero =>
    intro idx hle hk
    have heq : idx.val = bytes.length := by scalar_tac
    unfold human.parse_human_readable_size_loop
    rw [loop]
    have hbody : human.parse_human_readable_size_loop.body bytes idx ⦃
        (cf : Aeneas.Std.ControlFlow Usize Usize) => cf = .done idx ⦄ := by
      unfold human.parse_human_readable_size_loop.body
      have hnotlt : ¬ idx < Slice.len bytes := by
        intro hlt
        have : idx.val < (Slice.len bytes).val := hlt
        simp only [Slice.len] at this
        scalar_tac
      simp [hnotlt]
    apply WP.spec_bind hbody
    intro cf hcf
    rw [hcf]
    simp only [WP.spec_ok]
    have hdrop : bytes.val.drop idx.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [hdrop]
  | succ k ih =>
    intro idx hle hk
    have hlt_nat : idx.val < bytes.length := by scalar_tac
    have hlt : idx < Slice.len bytes := by
      change idx.val < (Slice.len bytes).val
      simpa [Slice.len] using hlt_nat
    have hdrop : bytes.val.drop idx.val = bytes.val[idx.val] :: bytes.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hlt_nat
    unfold human.parse_human_readable_size_loop
    rw [loop]
    have hbody : human.parse_human_readable_size_loop.body bytes idx ⦃
        (cf : Aeneas.Std.ControlFlow Usize Usize) =>
        if isAsciiDigitByte bytes.val[idx.val] then
          ∃ idx1 : Usize, cf = .cont idx1 ∧ idx1.val = idx.val + 1
        else cf = .done idx ⦄ := by
      unfold human.parse_human_readable_size_loop.body
      dsimp only
      simp only [hlt, ↓reduceIte]
      have hidx_spec : Slice.index_usize bytes idx ⦃ (b : U8) => b = bytes.val[idx.val] ⦄ := by
        step*
      apply WP.spec_bind hidx_spec
      intro b hb
      rw [hb]
      apply WP.spec_bind (h_digit bytes.val[idx.val])
      intro isd hisd
      rw [hisd]
      cases hdig : isAsciiDigitByte bytes.val[idx.val] with
      | true =>
        simp only [↓reduceIte]
        have hadd_le : idx.val + (1#usize).val ≤ Usize.max := by
          have := bytes.property; scalar_tac
        have hadd : (idx + 1#usize) ⦃ (idx1 : Usize) => idx1.val = idx.val + 1 ⦄ := by
          step*
        apply WP.spec_bind hadd
        intro idx1 hidx1
        simp only [WP.spec_ok]
        exact ⟨idx1, rfl, hidx1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    apply WP.spec_bind hbody
    intro cf hcf
    cases hdig : isAsciiDigitByte bytes.val[idx.val] with
    | true =>
      simp only [hdig, ↓reduceIte] at hcf
      rcases hcf with ⟨idx1, rfl, hidx1⟩
      have hrec := ih idx1 (by scalar_tac) (by scalar_tac)
      unfold human.parse_human_readable_size_loop at hrec
      apply WP.spec_mono hrec
      intro res hres
      rw [hdrop, List.takeWhile_cons, hdig]
      simp only [↓reduceIte, List.length_cons]
      rw [hres, hidx1]
      scalar_tac
    | false =>
      simp only [hdig, Bool.false_eq_true, ↓reduceIte] at hcf
      rw [hcf]
      simp only [WP.spec_ok]
      rw [hdrop, List.takeWhile_cons, hdig]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
      scalar_tac
private theorem parseRustU64Nat_eq_parseAsciiU64Nat_of_digits (bs : List U8)
    (hall : ∀ b ∈ bs, isAsciiDigitByte b = true) :
    parseRustU64Nat bs = parseAsciiU64Nat bs := by
  unfold parseRustU64Nat
  cases bs with
  | nil => rfl
  | cons b rest =>
    have hb : isAsciiDigitByte b = true := hall b (List.mem_cons_self ..)
    unfold isAsciiDigitByte at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hne : b ≠ 43#u8 := by
      intro heq; rw [heq] at hb; scalar_tac
    simp [hne]
private theorem checked_mul_spec_eq (val mult : U64) :
    match val.checked_mul mult with
    | some p => val.val * mult.val ≤ U64.max ∧ p.val = val.val * mult.val
    | none => U64.max < val.val * mult.val := by
  unfold U64.checked_mul core.num.checked_mul_UScalar UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  by_cases h : val.val * mult.val < 2 ^ UScalarTy.U64.numBits
  · simp only [UScalar.check_bounds, h, decide_true, ↓reduceDIte, Option.ofResult, ofOption]
    refine ⟨by scalar_tac, ?_⟩
    rfl
  · have hfail : Option.ofResult (fail (α := U64) .integerOverflow) = none := rfl
    simp only [UScalar.check_bounds, h, decide_false, Bool.false_eq_true, ↓reduceDIte,
      ofOption, hfail]
    scalar_tac
private theorem ParseSizeError.format_spec (size : Str)
    (h_tostr : alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay size ⦃
      (st : String) => stringUtf8Bytes st = size.val ⦄) :
    human.ParseSizeError.format size ⦃ (pse : human.ParseSizeError) =>
      stringUtf8Bytes pse.original = size.val ∧ pse.kind = .InvalidFormat ⦄ := by
  unfold human.ParseSizeError.format
  apply WP.spec_bind h_tostr
  intro st hst
  apply (WP.spec_ok _).mpr
  exact ⟨hst, rfl⟩
private theorem ParseSizeError.overflow_spec (size : Str)
    (h_tostr : alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay size ⦃
      (st : String) => stringUtf8Bytes st = size.val ⦄) :
    human.ParseSizeError.overflow size ⦃ (pse : human.ParseSizeError) =>
      stringUtf8Bytes pse.original = size.val ∧ pse.kind = .Overflow ⦄ := by
  unfold human.ParseSizeError.overflow
  apply WP.spec_bind h_tostr
  intro st hst
  apply (WP.spec_ok _).mpr
  exact ⟨hst, rfl⟩
private theorem ParseSizeError.int_spec (size : Str) (pie : core.num.error.ParseIntError)
    (h_tostr : alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay size ⦃
      (st : String) => stringUtf8Bytes st = size.val ⦄) :
    human.ParseSizeError.int size pie ⦃ (pse : human.ParseSizeError) =>
      stringUtf8Bytes pse.original = size.val ∧ pse.kind = .InvalidInt pie ⦄ := by
  unfold human.ParseSizeError.int
  apply WP.spec_bind h_tostr
  intro st hst
  apply (WP.spec_ok _).mpr
  exact ⟨hst, rfl⟩
private theorem u64_val_le_max (v : U64) : v.val ≤ U64.max := by scalar_tac
private theorem shift_1_10_spec : (1#u64 <<< 10#i32) ⦃ (m : U64) => m.val = 1 <<< 10 ⦄ := by
  step as ⟨m, hm⟩
  rw [hm]
  exact Nat.mod_eq_of_lt (by scalar_tac)
private theorem shift_1_20_spec : (1#u64 <<< 20#i32) ⦃ (m : U64) => m.val = 1 <<< 20 ⦄ := by
  step as ⟨m, hm⟩
  rw [hm]
  exact Nat.mod_eq_of_lt (by scalar_tac)
private theorem shift_1_30_spec : (1#u64 <<< 30#i32) ⦃ (m : U64) => m.val = 1 <<< 30 ⦄ := by
  step as ⟨m, hm⟩
  rw [hm]
  exact Nat.mod_eq_of_lt (by scalar_tac)
private theorem mul_branch_helper (size : Str) (val : U64) (bytes1 : Option U64) (multNat : Nat)
    (hcm : match bytes1 with
      | some p => val.val * multNat ≤ U64.max ∧ p.val = val.val * multNat
      | none => U64.max < val.val * multNat)
    (h_tostr : alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay size ⦃
      (st : String) => stringUtf8Bytes st = size.val ⦄)
    (h_ok_or : ∀ {T E F : Type} (fnInst : core.ops.function.FnOnce F Unit E) (o : Option T)
      (cb : F) (P : core.result.Result T E → Prop),
      (match o with
       | some x => P (.Ok x)
       | none => fnInst.call_once cb () ⦃ (e : E) => P (.Err e) ⦄) →
      Option.ok_or_else fnInst o cb ⦃ (r : core.result.Result T E) => P r ⦄)
    (h_spec : parseHumanSizeSpec size.val =
      if val.val * multNat ≤ U64.max then .okVal (val.val * multNat) else .overflow) :
    (do
      let b1 ← lift bytes1
      Option.ok_or_else
        human.parse_human_readable_size.closure_1.Insts.CoreOpsFunctionFnOnceTupleParseSizeError
        b1 size) ⦃
      (res : core.result.Result U64 human.ParseSizeError) =>
      match res with
      | .Ok v => parseHumanSizeSpec size.val = .okVal v.val
      | .Err err =>
        stringUtf8Bytes err.original = size.val ∧
        match parseHumanSizeSpec size.val with
        | .okVal _ => False
        | .invalidFormat => err.kind = .InvalidFormat
        | .invalidInt => ∃ pie, err.kind = .InvalidInt pie
        | .overflow => err.kind = .Overflow ⦄ := by
  have hlift : lift bytes1 ⦃ (o : Option U64) => o = bytes1 ⦄ := by
    unfold lift; simp only [WP.spec_ok]
  apply WP.spec_bind hlift
  intro b1 hb1
  rw [hb1]
  apply h_ok_or
  cases bytes1 with
  | some prod =>
    dsimp only
    rcases hcm with ⟨hle, hpval⟩
    rw [h_spec]
    simp only [hle, ↓reduceIte, hpval]
  | none =>
    dsimp only
    have hnotle : ¬ val.val * multNat ≤ U64.max := Nat.not_le_of_gt hcm
    unfold human.parse_human_readable_size.closure_1.Insts.CoreOpsFunctionFnOnceTupleParseSizeError.call_once
    apply WP.spec_mono (ParseSizeError.overflow_spec size h_tostr)
    intro err ⟨horig, hkind⟩
    rw [h_spec]
    simp only [hnotle, ↓reduceIte]
    exact ⟨horig, hkind⟩

/-- **Spec theorem for `grep_cli::parse_human_readable_size`**

For any valid UTF-8 `size : Str`, splits leading ASCII digits (at a proved
UTF-8 character boundary via `isUtf8CharBoundary_after_ascii_prefix`) from the
optional suffix `K` (`2^10`), `M` (`2^20`), or `G` (`2^30`), matching
`parseHumanSizeSpec size.val` and preserving the original input bytes in
`err.original` on every error variant (`InvalidFormat`, `InvalidInt`,
`Overflow`).
Claim: `conditional` on `h_utf8`, `HumanCoreModel` (projected from
`GrepCliCoreContract`), `GrepCliStrContract`, and `GrepCliAllocContract`. -/
@[step]
theorem human.parse_human_readable_size_spec (size : Str)
    (h_utf8 : ValidUtf8Bytes size.val)
    (h_core : HumanCoreModel U8.is_ascii_digit Str.as_bytes Str.split_at
      Str.is_empty (Str.parse CoreStrTraitsFromStrParseIntError) Option.ok_or_else)
    (h_str : GrepCliStrContract)
    (h_alloc : GrepCliAllocContract) :
    human.parse_human_readable_size size ⦃
      (res : core.result.Result U64 human.ParseSizeError) =>
      match res with
      | .Ok v => parseHumanSizeSpec size.val = .okVal v.val
      | .Err err =>
        stringUtf8Bytes err.original = size.val ∧
        match parseHumanSizeSpec size.val with
        | .okVal _ => False
        | .invalidFormat => err.kind = .InvalidFormat
        | .invalidInt => ∃ pie, err.kind = .InvalidInt pie
        | .overflow => err.kind = .Overflow ⦄ := by
  rcases h_core with ⟨h_digit, h_as_bytes, h_split, h_empty, h_parse, h_ok_or⟩
  have h_tostr : alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay size ⦃
      (st : String) => stringUtf8Bytes st = size.val ⦄ := h_alloc.2.2.2.2.2 size h_utf8
  unfold human.parse_human_readable_size
  apply WP.spec_bind (h_as_bytes size)
  intro bytes hbytes
  have hloop := parse_digits_loop_spec bytes h_digit bytes.length 0#usize (by scalar_tac) (by scalar_tac)
  apply WP.spec_bind hloop
  intro digits_end hde
  have hde_eq : digits_end.val = (size.val.takeWhile isAsciiDigitByte).length := by
    simpa [hbytes] using hde
  have hbnd : IsUtf8CharBoundary size.val digits_end.val := by
    rw [hde_eq]
    exact isUtf8CharBoundary_after_ascii_prefix size.val h_utf8
  apply WP.spec_bind (h_split size digits_end hbnd)
  rintro ⟨digits, suffix⟩ ⟨hdig_val, hsuf_val⟩
  have hdig_eq : digits.val = size.val.takeWhile isAsciiDigitByte := by
    rw [hdig_val, hde_eq, list_take_takeWhile]
  have hsuf_eq : suffix.val = size.val.drop (size.val.takeWhile isAsciiDigitByte).length := by
    rw [hsuf_val, hde_eq]
  apply WP.spec_bind (h_empty digits)
  intro b_emp hb_emp
  rw [hb_emp, hdig_eq]
  cases hemp : (size.val.takeWhile isAsciiDigitByte).isEmpty with
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (ParseSizeError.format_spec size h_tostr)
    intro pse ⟨horig, hkind⟩
    apply (WP.spec_ok _).mpr
    unfold parseHumanSizeSpec
    dsimp only
    rw [hemp]
    simp only [↓reduceIte]
    exact ⟨horig, hkind⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (h_parse digits)
    intro r hr
    have hall_dig : ∀ b ∈ digits.val, isAsciiDigitByte b = true := by
      rw [hdig_eq]
      exact fun b hb => mem_takeWhile_true isAsciiDigitByte size.val b hb
    have hparse_eq : parseRustU64Nat digits.val = parseAsciiU64Nat (size.val.takeWhile isAsciiDigitByte) := by
      rw [parseRustU64Nat_eq_parseAsciiU64Nat_of_digits _ hall_dig, hdig_eq]
    cases r with
    | Err pie =>
      rw [hparse_eq] at hr
      simp only [core.result.Result.map_err,
        human.parse_human_readable_size.closure.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorParseSizeError.call_once]
      have hmap : (do
          let e ← human.ParseSizeError.int size pie
          ok (core.result.Result.Err e : core.result.Result U64 human.ParseSizeError)) ⦃
          (r1 : core.result.Result U64 human.ParseSizeError) =>
          ∃ err, r1 = .Err err ∧ stringUtf8Bytes err.original = size.val ∧
            err.kind = .InvalidInt pie ⦄ := by
        apply WP.spec_bind (ParseSizeError.int_spec size pie h_tostr)
        intro err ⟨horig, hkind⟩
        apply (WP.spec_ok _).mpr
        exact ⟨err, rfl, horig, hkind⟩
      apply WP.spec_bind hmap
      rintro r1 ⟨err, rfl, horig, hkind⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok]
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = err) err).mpr rfl)
      intro pse hpse
      rw [hpse]
      apply (WP.spec_ok _).mpr
      unfold parseHumanSizeSpec
      dsimp only
      rw [hemp, hr]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨horig, pie, hkind⟩
    | Ok val =>
      rw [hparse_eq] at hr
      simp only [core.result.Result.map_err, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      apply WP.spec_bind (h_empty suffix)
      intro b1 hb1
      rw [hb1, hsuf_eq]
      cases hs_emp : (size.val.drop (size.val.takeWhile isAsciiDigitByte).length).isEmpty with
      | true =>
        have hs_nil : size.val.drop (size.val.takeWhile isAsciiDigitByte).length = [] := by
          cases hdrop : size.val.drop (size.val.takeWhile isAsciiDigitByte).length with
          | nil => rfl
          | cons _ _ => rw [hdrop] at hs_emp; cases hs_emp
        simp only [↓reduceIte]
        apply (WP.spec_ok _).mpr
        have hle : val.val ≤ U64.max := u64_val_le_max val
        unfold parseHumanSizeSpec
        dsimp only
        rw [hemp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hr]
        dsimp only
        rw [hs_nil]
        simp only [↓reduceIte, Nat.mul_one]
        simp only [hle, ↓reduceIte]
      | false =>
        have hs_nenil : size.val.drop (size.val.takeWhile isAsciiDigitByte).length ≠ [] := by
          intro hnil; rw [hnil] at hs_emp; simp at hs_emp
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (h_str.1 suffix _)
        intro b2 hb2
        rw [hb2, hsuf_eq, toStr_K_val]
        by_cases hK : size.val.drop (size.val.takeWhile isAsciiDigitByte).length = [75#u8]
        · simp only [hK, decide_true, ↓reduceIte]
          apply WP.spec_bind shift_1_10_spec
          intro m hm
          have hcm := checked_mul_spec_eq val m
          rw [hm] at hcm
          apply mul_branch_helper size val (val.checked_mul m) (1 <<< 10) hcm h_tostr h_ok_or
          unfold parseHumanSizeSpec
          dsimp only
          rw [hemp, hr, hK]
          simp
        · simp only [hK, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (h_str.1 suffix _)
          intro b3 hb3
          rw [hb3, hsuf_eq, toStr_M_val]
          by_cases hM : size.val.drop (size.val.takeWhile isAsciiDigitByte).length = [77#u8]
          · simp only [hM, decide_true, ↓reduceIte]
            apply WP.spec_bind shift_1_20_spec
            intro m hm
            have hcm := checked_mul_spec_eq val m
            rw [hm] at hcm
            apply mul_branch_helper size val (val.checked_mul m) (1 <<< 20) hcm h_tostr h_ok_or
            unfold parseHumanSizeSpec
            dsimp only
            rw [hemp, hr, hM]
            simp
          · simp only [hM, decide_false, Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (h_str.1 suffix _)
            intro b4 hb4
            rw [hb4, hsuf_eq, toStr_G_val]
            by_cases hG : size.val.drop (size.val.takeWhile isAsciiDigitByte).length = [71#u8]
            · simp only [hG, decide_true, ↓reduceIte]
              apply WP.spec_bind shift_1_30_spec
              intro m hm
              have hcm := checked_mul_spec_eq val m
              rw [hm] at hcm
              apply mul_branch_helper size val (val.checked_mul m) (1 <<< 30) hcm h_tostr h_ok_or
              unfold parseHumanSizeSpec
              dsimp only
              rw [hemp, hr, hG]
              simp
            · simp only [hG, decide_false, Bool.false_eq_true, ↓reduceIte]
              apply WP.spec_bind (ParseSizeError.format_spec size h_tostr)
              intro pse ⟨horig, hkind⟩
              apply (WP.spec_ok _).mpr
              unfold parseHumanSizeSpec
              dsimp only
              rw [hemp, hr]
              simp only [Bool.false_eq_true, ↓reduceIte, hs_nenil, hK, hM, hG]
              exact ⟨horig, hkind⟩

/-- **Spec theorem for `<io::Error as From<ParseSizeError>>::from`**

`opaque-passthrough`: forwards directly to `io_err_other`
(`opaque-016-grep_cli-io_err_other`), assuming `IoErrOtherModel`; preserves
`ErrorKind::Other` and the original `ParseSizeError` payload.
Claim: `conditional` on `IoErrOtherModel`. -/
@[step]
theorem human.ParseSizeError.from_io_error_spec (iv : IoErrView)
    (size_err : human.ParseSizeError)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    CoreConvertFromParseSizeError.from size_err ⦃ (e : IoErr) =>
      iv.kind e = .other ∧ iv.fromParseSize e = some size_err ⦄ := by
  unfold CoreConvertFromParseSizeError.from
  exact h_io.2.1 size_err

end grep_cli
