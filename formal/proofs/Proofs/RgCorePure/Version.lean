import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Version Specifications for `RgCorePure` (`rg::flags::doc::version`)

Covers the formatting-independent version helpers (`sign`, `join_comma`,
`generate_pcre2`). The six `format!`-dependent functions (`generate_digits`,
`generate_short`, `features`, `compile_cpu_features`, `runtime_cpu_features`,
`generate_long`) are intentionally deferred because pinned Aeneas erases
`core::fmt::Arguments` to `Unit`.
-/

open Aeneas Aeneas.Std Result
open rg rg.flags.doc.version
open Specs.Utf8 Specs.Defs.RgCorePure

namespace rg.flags.doc.version

/-- **Spec theorem for `rg::flags::doc::version::sign`**

Returns `"+"` when `enabled = true` and `"-"` when `enabled = false`.
Claim: `exact`. -/
@[step]
theorem sign_spec (enabled : Bool) :
    sign enabled ⦃ (result : Str) =>
      result = if enabled then toStr "+" else toStr "-" ⦄ := by
  unfold sign
  cases enabled <;> simp

private theorem stringUtf8Bytes_append (a b : String) :
    stringUtf8Bytes (a ++ b) = stringUtf8Bytes a ++ stringUtf8Bytes b := by
  unfold stringUtf8Bytes
  simp [String.toList_append, List.flatMap_append]
private theorem stringUtf8Bytes_push (s : String) (c : Char) :
    stringUtf8Bytes (s.push c) = stringUtf8Bytes s ++ charUtf8Bytes c := by
  unfold stringUtf8Bytes
  simp [String.toList_push, List.flatMap_append]
private theorem string_push_eq_append (s : String) (c : Char) :
    s.push c = s ++ String.singleton c := by
  apply String.ext
  simp [String.toList_push]
private theorem joinCommaModel_take_succ (xs : List String) (k : Nat) (hk : k < xs.length) :
    joinCommaModel (xs.take (k + 1)) =
      (if k > 0 then (joinCommaModel (xs.take k)).push ',' else joinCommaModel (xs.take k)) ++
        xs[k] := by
  unfold joinCommaModel
  rw [List.take_succ_eq_append_getElem hk]
  cases k with
  | zero =>
    simp [String.intercalate_singleton]
  | succ m =>
    have hne : xs.take (m + 1) ≠ [] := by
      intro hnil
      have hlen : (xs.take (m + 1)).length = 0 := by rw [hnil]; rfl
      rw [List.length_take] at hlen
      scalar_tac
    simp only [Nat.succ_pos, ↓reduceIte, string_push_eq_append]
    rw [String.intercalate_append_of_ne_nil hne (List.cons_ne_nil _ _),
      String.intercalate_singleton]
    rfl
private theorem stringUtf8Bytes_joinComma_mono (xs : List String) (k : Nat) (hk : k ≤ xs.length) :
    (stringUtf8Bytes (joinCommaModel (xs.take k))).length ≤
      (stringUtf8Bytes (joinCommaModel xs)).length := by
  have hstep : ∀ m, m < xs.length →
      (stringUtf8Bytes (joinCommaModel (xs.take m))).length ≤
        (stringUtf8Bytes (joinCommaModel (xs.take (m + 1)))).length := by
    intro m hm
    rw [joinCommaModel_take_succ xs m hm, stringUtf8Bytes_append, List.length_append]
    split
    · rw [stringUtf8Bytes_push, List.length_append]; scalar_tac
    · scalar_tac
  have hle : ∀ d, k + d ≤ xs.length →
      (stringUtf8Bytes (joinCommaModel (xs.take k))).length ≤
        (stringUtf8Bytes (joinCommaModel (xs.take (k + d)))).length := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hkd
      have h1 := ih (by scalar_tac)
      have h2 := hstep (k + d) (by scalar_tac)
      exact Nat.le_trans h1 h2
  have hfin := hle (xs.length - k) (by scalar_tac)
  have heq : k + (xs.length - k) = xs.length := by scalar_tac
  rw [heq, List.take_length] at hfin
  exact hfin
private theorem stringGrowFits_mono {a b : String}
    (hle : (stringUtf8Bytes a).length ≤ (stringUtf8Bytes b).length)
    (hb : StringGrowFitsIsize b) : StringGrowFitsIsize a := by
  rcases hb with ⟨hpos, hbound⟩
  exact ⟨hpos, by scalar_tac⟩

/-- **Spec theorem for `rg::flags::doc::version::join_comma`**

Joins a slice of representable Rust strings (`StringFitsUsize`) with `","`
whenever the joined UTF-8 byte length satisfies amortized Rust `String` growth
(`StringGrowFitsIsize`), returning `joinCommaModel xs.val`.
Claim: `conditional` on `h_elem`, `h_out`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem join_comma_spec (xs : Slice String)
    (h_elem : ∀ s ∈ xs.val, StringFitsUsize s)
    (h_out : StringGrowFitsIsize (joinCommaModel xs.val))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    join_comma xs ⦃ (result : String) =>
      result = joinCommaModel xs.val ⦄ := by
  unfold join_comma
  apply WP.spec_bind h_str.1
  intro out hout
  subst hout
  unfold join_comma_loop
  let inv : String × Usize → Prop := fun p =>
    p.2.val ≤ xs.val.length ∧ p.1 = joinCommaModel (xs.val.take p.2.val)
  let meas : String × Usize → Nat := fun p => xs.val.length - p.2.val
  have hloop : ∀ n (p : String × Usize), meas p ≤ n → inv p →
      loop (fun x => join_comma_loop.body xs x.1 x.2) p ⦃ (r : String) =>
        r = joinCommaModel xs.val ⦄ := by
    intro n
    induction n with
    | zero =>
      intro ⟨s, i⟩ hmeas ⟨hi_le, hs_eq⟩
      dsimp only [meas] at hmeas
      dsimp only at hi_le hs_eq
      have hi_eq : i.val = xs.val.length := by scalar_tac
      rw [loop]
      have hbody : join_comma_loop.body xs s i ⦃ (cf : ControlFlow (String × Usize) String) =>
          cf = .done (joinCommaModel xs.val) ⦄ := by
        unfold join_comma_loop.body
        have hnotlt : ¬ i < Slice.len xs := by
          intro hlt
          have : i.val < xs.val.length := by simpa [Slice.len] using hlt
          scalar_tac
        simp only [hnotlt, ↓reduceIte, WP.spec_ok]
        rw [hs_eq, hi_eq, List.take_length]
      apply WP.spec_bind hbody
      intro cf hcf
      rw [hcf]
      simp
    | succ n ih =>
      intro ⟨s, i⟩ hmeas ⟨hi_le, hs_eq⟩
      dsimp only [meas] at hmeas
      dsimp only at hi_le hs_eq
      rw [loop]
      by_cases hlt : i < Slice.len xs
      · have hi_lt : i.val < xs.val.length := by simpa [Slice.len] using hlt
        have hstep_grow : StringGrowFitsIsize (joinCommaModel (xs.val.take (i.val + 1))) :=
          stringGrowFits_mono (stringUtf8Bytes_joinComma_mono xs.val (i.val + 1) (by scalar_tac)) h_out
        have hbody : join_comma_loop.body xs s i ⦃ (cf : ControlFlow (String × Usize) String) =>
            ∃ out2 i2, cf = .cont (out2, i2) ∧
              i2.val = i.val + 1 ∧ out2 = joinCommaModel (xs.val.take (i.val + 1)) ⦄ := by
          unfold join_comma_loop.body
          simp only [hlt, ↓reduceIte]
          have hpush_spec :
              (if i > 0#usize then alloc.string.String.push s ',' else ok s) ⦃ (out1 : String) =>
                out1 = if i.val > 0 then s.push ',' else s ⦄ := by
            by_cases hgt : i > 0#usize
            · have hgtv : i.val > 0 := by simpa using hgt
              simp only [hgt, hgtv, ↓reduceIte]
              have hgrow1 : StringGrowFitsIsize (s.push ',') := by
                have hle1 : (stringUtf8Bytes (s.push ',')).length ≤
                    (stringUtf8Bytes (joinCommaModel (xs.val.take (i.val + 1)))).length := by
                  rw [joinCommaModel_take_succ xs.val i.val hi_lt, stringUtf8Bytes_append,
                    List.length_append]
                  simp only [hgtv, ↓reduceIte, hs_eq]
                  scalar_tac
                exact stringGrowFits_mono hle1 hstep_grow
              exact h_str.2.2.2.1 s ',' hgrow1
            · have hnotgtv : ¬ i.val > 0 := by intro hv; exact hgt (by simpa using hv)
              simp only [hgt, hnotgtv, ↓reduceIte, WP.spec_ok]
          apply WP.spec_bind hpush_spec
          intro out1 hout1
          have hidx_spec : Slice.index_usize xs i ⦃ (el : String) => el = xs.val[i.val] ⦄ := by
            step*
          apply WP.spec_bind hidx_spec
          intro el hel
          subst hel
          have hfit_el : StringFitsUsize xs.val[i.val] := h_elem _ (List.getElem_mem hi_lt)
          apply WP.spec_bind (h_str.2.1 xs.val[i.val] hfit_el)
          intro s1 hs1
          have hvalid_s1 : ValidUtf8 s1 xs.val[i.val] := hs1.symm
          have hout2_eq : out1 ++ xs.val[i.val] = joinCommaModel (xs.val.take (i.val + 1)) := by
            rw [hout1, hs_eq, joinCommaModel_take_succ xs.val i.val hi_lt]
          have hgrow2 : StringGrowFitsIsize (out1 ++ xs.val[i.val]) := by
            rw [hout2_eq]; exact hstep_grow
          apply WP.spec_bind (h_str.2.2.2.2 out1 s1 xs.val[i.val] hvalid_s1 hgrow2)
          intro out2 hout2
          have hadd_le : i.val + (1#usize).val ≤ Usize.max := by
            have := xs.property; scalar_tac
          have hadd_spec : (i + 1#usize) ⦃ (i2 : Usize) => i2.val = i.val + 1 ⦄ := by
            step*
          apply WP.spec_bind hadd_spec
          intro i2 hi2
          rw [WP.spec_ok]
          exact ⟨out2, i2, rfl, hi2, by rw [hout2, hout2_eq]⟩
        apply WP.spec_bind hbody
        rintro cf ⟨out2, i2, hcf, hi2, hout2⟩
        rw [hcf]
        dsimp only
        apply ih (out2, i2)
        · dsimp only [meas]; scalar_tac
        · exact ⟨by scalar_tac, by rw [hout2, hi2]⟩
      · have hbody : join_comma_loop.body xs s i ⦃ (cf : ControlFlow (String × Usize) String) =>
            cf = .done (joinCommaModel xs.val) ⦄ := by
          unfold join_comma_loop.body
          simp only [hlt, ↓reduceIte, WP.spec_ok]
          have hi_eq : i.val = xs.val.length := by
            have hge : xs.val.length ≤ i.val := by
              by_contra hltv
              exact hlt (by simpa [Slice.len] using Nat.lt_of_not_ge hltv)
            scalar_tac
          rw [hs_eq, hi_eq, List.take_length]
        apply WP.spec_bind hbody
        intro cf hcf
        rw [hcf]
        simp
  exact hloop xs.val.length ("", 0#usize) (by dsimp only [meas]; scalar_tac)
    ⟨Nat.zero_le _, by simp [joinCommaModel]⟩

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  have hloop : ∀ k i r, bs.size - i ≤ k → i ≤ bs.size →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hle hi
      have hnotlt : ¬ i < bs.size := by scalar_tac
      rw [ByteArray.toList.loop]
      split
      · rename_i hlt; exact absurd hlt hnotlt
      · have hdrop : bs.data.toList.drop i = [] :=
          List.drop_eq_nil_of_le (Nat.le_of_not_lt hnotlt)
        rw [hdrop, List.append_nil]
    | succ k ih =>
      intro i r hle hi
      rw [ByteArray.toList.loop]
      split
      · rename_i hlt
        rw [ih (i + 1) (bs.get! i :: r) (by scalar_tac) (by scalar_tac)]
        have hlt' : i < bs.data.toList.length := hlt
        have hget : bs.get! i = bs.data.toList[i]'hlt' := by
          change bs.data[i]! = bs.data[i]'hlt
          exact getElem!_pos bs.data i hlt
        rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
          List.getElem_cons_drop]
      · rename_i hnotlt
        have hdrop : bs.data.toList.drop i = [] :=
          List.drop_eq_nil_of_le (Nat.le_of_not_lt hnotlt)
        rw [hdrop, List.append_nil]
  simpa [ByteArray.toList] using hloop bs.size 0 [] (Nat.le_refl _) (Nat.zero_le _)
private theorem validUtf8_ascii_toStr (s : String)
    (hs : s.toByteArray.size ≤ U32.max)
    (h : s.toList.all (fun c => c.toNat ≤ 0x7F) = true) :
    ValidUtf8 (toStr s hs) s := by
  unfold ValidUtf8 toStr
  rw [Slice.from_val, byteArray_toList_eq_data_toList,
    ← String.ofList_toList (s := s), String.toByteArray_ofList]
  have hgo : ∀ cs : List Char, cs.all (fun c => c.toNat ≤ 0x7F) = true →
      cs.flatMap charUtf8Bytes =
        (cs.flatMap String.utf8EncodeChar).map
          (fun x => ({ bv := x.toBitVec } : U8)) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c tl ih =>
      intro hall
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨hc, htl⟩
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih htl]
      have hch : charUtf8Bytes c =
          (String.utf8EncodeChar c).map (fun x => ({ bv := x.toBitVec } : U8)) := by
        unfold charUtf8Bytes String.utf8EncodeChar
        have hc' : c.val.toNat ≤ 127 := hc
        simp only [hc, hc', ↓reduceDIte, ↓reduceIte, List.map_cons, List.map_nil]
        refine (List.cons.injEq _ _ _ _).mpr ⟨?_, rfl⟩
        apply UScalar.eq_of_val_eq
        change c.toNat = (UInt8.ofNat c.val.toNat).toNat
        simp only [UInt8.toNat_ofNat']
        exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
      rw [hch]
  have hba : (List.utf8Encode s.toList).data.toList = s.toList.flatMap String.utf8EncodeChar := by
    simp [List.utf8Encode]
  rw [hba]
  simpa [stringUtf8Bytes, String.toList_ofList] using hgo s.toList h

/-- **Spec theorem for `rg::flags::doc::version::generate_pcre2`**

In this default (non-PCRE2) build, allocates and returns the exact
unavailability message `pcre2UnavailableMsg` paired with `false`.
Claim: `conditional` on `h_str` (`StringOpsModel` from `ext-rg-alloc`). -/
@[step]
theorem generate_pcre2_spec
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    generate_pcre2 ⦃ (out : String) (avail : Bool) =>
      out = pcre2UnavailableMsg ∧ avail = false ⦄ := by
  unfold generate_pcre2
  apply WP.spec_bind h_str.1
  intro out hout
  subst hout
  have hvalid : ValidUtf8 (toStr "PCRE2 is not available in this build of ripgrep.\n")
      pcre2UnavailableMsg :=
    validUtf8_ascii_toStr pcre2UnavailableMsg _ (by decide)
  have hgrow : StringGrowFitsIsize ("" ++ pcre2UnavailableMsg) := by
    unfold StringGrowFitsIsize NativeGrowFitsIsize isizeMaxNat pcre2UnavailableMsg
    refine ⟨by scalar_tac, ?_⟩
    have hlen : (stringUtf8Bytes ("" ++ "PCRE2 is not available in this build of ripgrep.\n")).length = 49 := by
      decide
    rw [hlen]
    have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
      cases System.Platform.numBits_eq <;> simp_all
    scalar_tac
  apply WP.spec_bind (h_str.2.2.2.2 "" _ pcre2UnavailableMsg hvalid hgrow)
  intro out1 hout1
  simp [hout1]

end rg.flags.doc.version
