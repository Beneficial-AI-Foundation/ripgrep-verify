import Aeneas
import Ripgrep.Extraction.Globset.Globset
import Specs.Defs.Globset
import Proofs.Globset.Glob

open Aeneas Aeneas.Std Result
open globset alloc.vec core.convert core.iter.traits.collect std.path
open core.iter.adapters.peekable core.iter.traits.iterator
open Specs.Defs.Globset

namespace globset
open GlobSet.Insts
open Peekable.Insts

/-- **Spec theorem for `globset::Error::glob`**

Returns `some s` with the exact UTF-8 bytes of the stored glob pattern when
present (and representable), or `none` otherwise.
Claim: `conditional` on `h_fit` and `h_alloc` (`AllocOpsContract` / `ext-globset-alloc`). -/
@[step]
theorem Error.glob_spec (self : globset.Error)
    (h_fit : ∀ g : String, self.glob = some g → StringFitsUsize g)
    (h_alloc : AllocOpsContract) :
    Error.impl.glob self ⦃ (result : Option Str) =>
      match self.glob, result with
      | none, none => True
      | some g, some s => s.val = stringBytes g
      | _, _ => False ⦄ := by
  unfold Error.impl.glob
  cases hg : self.glob with
  | none => simp
  | some g =>
    have hAsStr := h_alloc.1.1 g (h_fit g hg)
    unfold stringAsStr at hAsStr
    step with hAsStr as ⟨s1, hs1⟩
    exact hs1

/-- **Spec theorem for `globset::Error::kind`**

Returns the structured `ErrorKind` of this `Error` (matching every variant).
Claim: `exact`. -/
@[step]
theorem Error.kind_spec (self : globset.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) =>
      match self.kind with
      | .Regex s => result = .Regex s
      | .UnclosedClass => result = .UnclosedClass
      | .InvalidRange s e => result = .InvalidRange s e
      | .UnopenedAlternates => result = .UnopenedAlternates
      | .UnclosedAlternates => result = .UnclosedAlternates
      | .TooManyNestedAlternates => result = .TooManyNestedAlternates
      | .DanglingEscape => result = .DanglingEscape
      | .InvalidRecursive => result = .InvalidRecursive
      | .NestedAlternates => result = .NestedAlternates ⦄ := by
  unfold Error.impl.kind
  cases self.kind <;> simp

private theorem lastIndexOf_nil (needle : U8) : lastIndexOf needle [] = none := rfl

private theorem findSomeRev?_snoc {α β : Type _} (f : α → Option β) (xs : List α) (x : α) :
    (xs ++ [x]).findSomeRev? f =
      match f x with
      | some v => some v
      | none => xs.findSomeRev? f := by
  induction xs with
  | nil => cases h : f x <;> simp [List.findSomeRev?, h]
  | cons a t ih =>
    simp only [List.cons_append, List.findSomeRev?, ih]
    cases f x <;> rfl

private theorem lastIndexOf_snoc (needle b : U8) (xs : List U8) :
    lastIndexOf needle (xs ++ [b]) =
      if b = needle then some xs.length else lastIndexOf needle xs := by
  unfold lastIndexOf
  rw [List.zipIdx_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
  rw [findSomeRev?_snoc]
  by_cases h : b = needle <;> simp [h]

private theorem rfind_byte_loop_exact (bytes : Slice U8) (needle : U8) (i : Usize)
    (hi : i.val ≤ bytes.val.length) :
    pathutil.rfind_byte_loop bytes needle i ⦃ (o : Option Usize) =>
      match lastIndexOf needle (bytes.val.take i.val), o with
      | none, none => True
      | some k, some j => j.val = k ∧ k < i.val
      | _, _ => False ⦄ := by
  unfold pathutil.rfind_byte_loop
  rw [loop.eq_def]
  unfold pathutil.rfind_byte_loop.body
  by_cases hpos : i > 0#usize
  · simp only [hpos, ↓reduceIte]
    have hgt : 0 < i.val := by simpa using hpos
    step as ⟨i1, hi1⟩
    have hi1lt : i1.val < bytes.val.length := by scalar_tac
    step as ⟨b, hb⟩
    have htake : bytes.val.take i.val = bytes.val.take i1.val ++ [b] := by
      have hsucc : i.val = i1.val + 1 := by scalar_tac
      rw [hsucc, List.take_add_one, List.getElem?_eq_getElem hi1lt, Option.toList_some, hb]
    have hlen : (bytes.val.take i1.val).length = i1.val := by
      simp [Nat.min_eq_left (Nat.le_of_lt hi1lt)]
    by_cases heq : b = needle
    · simp only [heq, ↓reduceIte, bind_ok, WP.spec_ok]
      rw [htake, lastIndexOf_snoc]
      simp only [heq, ↓reduceIte, hlen, true_and]
      scalar_tac
    · simp only [heq, ↓reduceIte, bind_ok]
      rw [htake, lastIndexOf_snoc]
      simp only [heq, ↓reduceIte]
      have hrec := rfind_byte_loop_exact bytes needle i1 (Nat.le_of_lt hi1lt)
      refine WP.spec_mono hrec ?_
      intro o ho
      cases hlast : lastIndexOf needle (bytes.val.take i1.val) with
      | none =>
        rw [hlast] at ho
        cases o with
        | none => trivial
        | some _ => exact ho
      | some k =>
        rw [hlast] at ho
        cases o with
        | none => exact ho
        | some j => exact ⟨ho.1, by scalar_tac⟩
  · simp only [hpos, ↓reduceIte, bind_ok, WP.spec_ok]
    have hi0 : i.val = 0 := by
      have hle : i.val ≤ 0 := Nat.not_lt.mp (by simpa using hpos)
      scalar_tac
    simp [hi0, lastIndexOf_nil]
termination_by i.val
decreasing_by scalar_tac

private theorem rfind_byte_exact (bytes : Slice U8) (needle : U8) :
    pathutil.rfind_byte bytes needle ⦃ (o : Option Usize) =>
      match lastIndexOf needle bytes.val, o with
      | none, none => True
      | some k, some j => j.val = k ∧ k < bytes.val.length
      | _, _ => False ⦄ := by
  unfold pathutil.rfind_byte
  have h := rfind_byte_loop_exact bytes needle (Slice.len bytes) (by simp [Slice.len])
  have htake : bytes.val.take (Slice.len bytes).val = bytes.val := by
    simp [Slice.len]
  rw [htake] at h
  simpa [Slice.len] using h

open core.slice.index in
private theorem file_name_start_exact (s : Slice U8) :
    pathutil.file_name_start s ⦃ (o : Option Usize) =>
      match o with
      | none => expectedBasename s.val = []
      | some idx => idx.val ≤ s.val.length ∧ s.val.drop idx.val = expectedBasename s.val ⦄ := by
  unfold pathutil.file_name_start
  step as ⟨bEmpty, hbEmpty⟩
  have hEmptyIff : bEmpty = true ↔ s.val = [] := by simpa using hbEmpty
  by_cases he : bEmpty = true
  · simp only [he, ↓reduceIte, WP.spec_ok]
    have hnil : s.val = [] := hEmptyIff.mp he
    simp [expectedBasename, hnil]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hne : s.val.isEmpty = false := by
      cases h : s.val with
      | nil => exact False.elim (he (hEmptyIff.mpr h))
      | cons _ _ => rfl
    step with rfind_byte_exact s 47#u8 as ⟨o, ho⟩
    have htail_spec : ∀ (ls : Usize),
        ls.val = (match lastIndexOf 47#u8 s.val with | none => 0 | some i => i + 1) →
        ls.val ≤ s.val.length →
        (do
          let tail ← SliceIndexRangeFromUsizeSlice.index { start := ls } s
          if Slice.len tail = 2#usize then do
            let i1 ← Slice.index_usize tail 0#usize
            if i1 = 46#u8 then do
              let i2 ← Slice.index_usize tail 1#usize
              if i2 = 46#u8 then ok none else ok (some ls)
            else ok (some ls)
          else ok (some ls))
        ⦃ (r : Option Usize) =>
          match r with
          | none => expectedBasename s.val = []
          | some idx => idx.val ≤ s.val.length ∧
              s.val.drop idx.val = expectedBasename s.val ⦄ := by
      intro ls hls_eq hls_le
      step as ⟨tail, htail⟩
      have hdrop : s.val.drop
          (match lastIndexOf 47#u8 s.val with | none => 0 | some i => i + 1) = tail.val := by
        rw [← hls_eq, ← htail]
      have hexp : expectedBasename s.val =
          if tail.val = [46#u8, 46#u8] then [] else tail.val := by
        unfold expectedBasename
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hcongr : ∀ x : List U8, x = tail.val →
            (if x = [46#u8, 46#u8] then [] else x) =
            (if tail.val = [46#u8, 46#u8] then [] else tail.val) := by
          rintro _ rfl; rfl
        exact hcongr _ hdrop
      by_cases hlen2 : Slice.len tail = 2#usize
      · simp only [hlen2, ↓reduceIte]
        have ht2 : tail.val.length = 2 := by
          have := congrArg UScalar.val hlen2; simpa [Slice.len] using this
        step as ⟨i1, hi1⟩
        by_cases h46a : i1 = 46#u8
        · simp only [h46a, ↓reduceIte]
          step as ⟨i2, hi2⟩
          by_cases h46b : i2 = 46#u8
          · simp only [h46b, ↓reduceIte, WP.spec_ok]
            rw [hexp]
            have htd : tail.val = [46#u8, 46#u8] := by
              cases htv : tail.val with
              | nil => simp [htv] at ht2
              | cons a r1 =>
                cases r1 with
                | nil => simp [htv] at ht2
                | cons b r2 =>
                  cases r2 with
                  | nil =>
                    simp only [htv, List.getElem_cons_zero] at hi1
                    simp only [htv, List.getElem_cons_succ, List.getElem_cons_zero] at hi2
                    rw [← hi1, h46a, ← hi2, h46b]
                  | cons _ _ => simp [htv] at ht2
            simp [htd]
          · simp only [h46b, ↓reduceIte, WP.spec_ok]
            refine ⟨hls_le, ?_⟩
            rw [hexp, ← htail]
            have hneq : tail.val ≠ [46#u8, 46#u8] := by
              intro h; apply h46b; rw [hi2]; simp [h]
            simp [hneq]
        · simp only [h46a, ↓reduceIte, WP.spec_ok]
          refine ⟨hls_le, ?_⟩
          rw [hexp, ← htail]
          have hneq : tail.val ≠ [46#u8, 46#u8] := by
            intro h; apply h46a; rw [hi1]; simp [h]
          simp [hneq]
      · simp only [hlen2, ↓reduceIte, WP.spec_ok]
        refine ⟨hls_le, ?_⟩
        rw [hexp, ← htail]
        have hneq : tail.val ≠ [46#u8, 46#u8] := by
          intro h; apply hlen2; apply UScalar.eq_of_val_eq; simp [Slice.len, h]
        simp [hneq]
    cases hlast : lastIndexOf 47#u8 s.val with
    | none =>
      rw [hlast] at ho
      cases o with
      | some _ => exact False.elim ho
      | none =>
        simp only [bind_ok]
        exact htail_spec 0#usize (by simp [hlast]) (Nat.zero_le _)
    | some k =>
      rw [hlast] at ho
      cases o with
      | none => exact False.elim ho
      | some j =>
        rcases ho with ⟨hjk, hklt⟩
        have hmax : j.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨ls, hls⟩
        exact htail_spec ls (by simp [hlast]; scalar_tac) (by scalar_tac)

private theorem file_name_ext_start_exact (s : Slice U8) :
    pathutil.file_name_ext_start s ⦃ (o : Option Usize) =>
      match o with
      | none => expectedExt s.val = []
      | some idx => idx.val ≤ s.val.length ∧ s.val.drop idx.val = expectedExt s.val ⦄ := by
  unfold pathutil.file_name_ext_start
  step as ⟨bEmpty, hbEmpty⟩
  have hEmptyIff : bEmpty = true ↔ s.val = [] := by simpa using hbEmpty
  by_cases he : bEmpty = true
  · simp only [he, ↓reduceIte, WP.spec_ok]
    have hnil : s.val = [] := hEmptyIff.mp he
    simp [expectedExt, hnil]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hne : s.val.isEmpty = false := by
      cases h : s.val with
      | nil => exact False.elim (he (hEmptyIff.mpr h))
      | cons _ _ => rfl
    step with rfind_byte_exact s 46#u8 as ⟨o, ho⟩
    cases hlast : lastIndexOf 46#u8 s.val with
    | none =>
      rw [hlast] at ho
      cases o with
      | some _ => exact False.elim ho
      | none => simp [expectedExt, hne, hlast]
    | some k =>
      rw [hlast] at ho
      cases o with
      | none => exact False.elim ho
      | some j =>
        rcases ho with ⟨hjk, hklt⟩
        refine ⟨by scalar_tac, ?_⟩
        simp [expectedExt, hne, hlast, hjk]

open alloc.borrow alloc.slice core.slice.index in
private theorem candidate_from_cow_spec (raw : ByteCow)
    (h_alloc : AllocOpsContract) (h_bstr : BstrEmptyContract) :
    Candidate.from_cow raw ⦃ (cand : Candidate) => preparedCandidate raw cand ⦄ := by
  unfold Candidate.from_cow pathutil.normalize_path
  unfold BstrEmptyContract at h_bstr
  have hCowDeref := h_alloc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  step with hCowDeref raw as ⟨s, hs⟩
  step with file_name_start_exact s as ⟨bnStart, hbnStart⟩
  have hExt : ∀ (bn : ByteCow), cowBytes bn = expectedBasename (cowBytes raw) →
      (do
        let s1 ← cowDerefBytes bn
        let ext_start ← pathutil.file_name_ext_start s1
        match ext_start with
        | none => do
          let s2 ← bstr.ext_slice.B Str.Insts.CoreConvertAsRefSliceU8 (toStr "")
          ok ({ path := raw, basename := bn, ext := Cow.Borrowed s2 } : Candidate)
        | some i =>
          match bn with
          | Cow.Borrowed b => do
            let s2 ← SliceIndexRangeFromUsizeSlice.index { start := i } b
            ok ({ path := raw, basename := bn, ext := Cow.Borrowed s2 } : Candidate)
          | Cow.Owned b => do
            let s2 ← Vec.index (SliceIndexRangeFromUsizeSlice U8) b { start := i }
            let v ← Slice.to_vec core.clone.CloneU8 s2
            ok ({ path := raw, basename := bn, ext := Cow.Owned v } : Candidate))
      ⦃ (cand : Candidate) => preparedCandidate raw cand ⦄ := by
    intro bn hbn
    step with hCowDeref bn as ⟨s1, hs1⟩
    step with file_name_ext_start_exact s1 as ⟨extStart, hextStart⟩
    cases extStart with
    | none =>
      step with h_bstr as ⟨s2, hs2⟩
      refine ⟨rfl, hbn, ?_⟩
      change cowBytes (Cow.Borrowed s2) = expectedExt (cowBytes bn)
      rw [← hs1]
      simp only [cowBytes, hs2]
      exact hextStart.symm
    | some j =>
      rcases hextStart with ⟨hjle, hjdrop⟩
      have hj : j.val ≤ (cowBytes bn).length := by rw [← hs1]; exact hjle
      cases bn with
      | Borrowed b =>
        simp only [cowBytes] at hj hs1
        step as ⟨s2, hs2⟩
        refine ⟨rfl, hbn, ?_⟩
        simp only [cowBytes, hs2, ← hs1]
        exact hjdrop
      | Owned b =>
        simp only [cowBytes] at hj hs1
        step as ⟨s2, hs2⟩
        step as ⟨v, hv⟩
        refine ⟨rfl, hbn, ?_⟩
        simp only [cowBytes]
        have hv' : v.val = s2.val := by
          have := congrArg Slice.val hv
          simpa [Vec.val] using this.symm
        rw [hv', hs2, ← hs1]
        exact hjdrop
  cases bnStart with
  | none =>
    step with h_bstr as ⟨s1, hs1⟩
    apply hExt (Cow.Borrowed s1)
    rw [← hs]
    simp only [cowBytes, hs1]
    exact hbnStart.symm
  | some idx =>
    rcases hbnStart with ⟨hile, hidrop⟩
    have hidx : idx.val ≤ (cowBytes raw).length := by rw [← hs]; exact hile
    cases raw with
    | Borrowed b =>
      simp only [cowBytes] at hidx hs
      step as ⟨s1, hs1⟩
      apply hExt (Cow.Borrowed s1)
      simp only [cowBytes, hs1, ← hs]
      exact hidrop
    | Owned b =>
      simp only [cowBytes] at hidx hs
      step as ⟨s1, hs1⟩
      step as ⟨v, hv⟩
      apply hExt (Cow.Owned v)
      simp only [cowBytes]
      have hv' : v.val = s1.val := by
        have := congrArg Slice.val hv
        simpa [Vec.val] using this.symm
      rw [hv', hs1, ← hs]
      exact hidrop

/-- **Spec theorem for `globset::Candidate::from_bytes`**

Constructs a well-formed `Candidate` from arbitrary bytes (including empty,
non-UTF-8, trailing `'/'`, `".."`, and dotfiles like `".rs"`), setting `path`,
`basename`, and `ext` to `expectedBasename` and `expectedExt`.
Claim: `conditional` on `h_as_ref`, `h_alloc` (`Cow::deref`), and `h_bstr`. -/
@[step]
theorem Candidate.from_bytes_spec {P : Type _}
    (inst : AsRef P (Slice U8)) (path : P) (bs : Slice U8)
    (h_as_ref : asRefReturns inst path bs)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.from_bytes inst path ⦃ (result : Candidate) =>
      preparedCandidate (.Borrowed bs) result ⦄ := by
  unfold Candidate.from_bytes
  unfold asRefReturns at h_as_ref
  step with h_as_ref as ⟨s, hs⟩
  rw [hs]
  exact candidate_from_cow_spec (.Borrowed bs) h_alloc h_bstr

/-- **Spec theorem for `globset::Candidate::new`**

Converts `path` via `AsRef<Path>` and `path_to_bytes_lossy` (grounded by the
Unix path byte view `pathBytes`), returning a well-formed `Candidate` whose
`path`, `basename`, and `ext` match `pathBytes p`.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_alloc` (`Cow::deref`), and
`h_bstr`. -/
@[step]
theorem Candidate.new_spec {P : Type _}
    (inst : AsRef P Path) (path : P) (p : Path) (pathBytes : Path → List U8)
    (h_as_ref : asRefReturns inst path p)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      preparedCandidateBytes (pathBytes p) result ⦄ := by
  unfold Candidate.new
  unfold asRefReturns at h_as_ref
  step with h_as_ref as ⟨p1, hp1⟩
  rw [hp1]
  step with h_lossy p as ⟨c, hc⟩
  step with candidate_from_cow_spec c h_alloc h_bstr as ⟨cand, hcand⟩
  unfold preparedCandidate at hcand
  rw [hc] at hcand
  exact hcand

private theorem escapeChars_len_ge (cs : List Char) :
    (escapeChars cs).length ≥ cs.length := by
  induction cs with
  | nil => simp [escapeChars]
  | cons c rest ih =>
    have hc : (escapeChar c).length ≥ 1 := by
      unfold escapeChar
      by_cases h : isGlobMeta c = true
      · simp [h]
      · simp [h]
    simp only [escapeChars, List.flatMap_cons, List.length_append, List.length_cons] at *
    scalar_tac

private theorem stringBytes_ofList (cs : List Char) :
    stringBytes (String.ofList cs) = cs.flatMap charUtf8Bytes := by
  simp [stringBytes]

private theorem stringBytes_push (cs : List Char) (c : Char) :
    (String.ofList cs).push c = String.ofList (cs ++ [c]) := by
  simp [String.push, String.ofList]

private theorem charUtf8Bytes_escapeChar_ge (c : Char) :
    ((escapeChar c).flatMap charUtf8Bytes).length ≥ (charUtf8Bytes c).length := by
  unfold escapeChar
  by_cases h : isGlobMeta c = true
  · simp only [h, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    scalar_tac
  · simp [h]

private theorem escapeChars_bytes_ge (cs : List Char) :
    (stringBytes (String.ofList (escapeChars cs))).length ≥
      (stringBytes (String.ofList cs)).length := by
  simp only [stringBytes_ofList]
  induction cs with
  | nil => simp [escapeChars]
  | cons c rest ih =>
    simp only [escapeChars, List.flatMap_cons, List.flatMap_append, List.length_append] at *
    have hc := charUtf8Bytes_escapeChar_ge c
    scalar_tac

private theorem stringBytes_prefix_le (a b : List Char) :
    (stringBytes (String.ofList a)).length ≤ (stringBytes (String.ofList (a ++ b))).length := by
  simp only [stringBytes_ofList, List.flatMap_append, List.length_append]
  scalar_tac

private theorem u32_eq_char_iff (u : U32) (c : Char) (n : Nat) (hn : n < 256)
    (hu : u.val = c.toNat) (ch : Char) (hch : ch.toNat = n) :
    (u = UScalar.ofNatCore n (by scalar_tac)) ↔ c = ch := by
  constructor
  · intro h
    have hval : c.toNat = n := by
      have := congrArg UScalar.val h
      simpa [hu] using this
    have hnat : c.val.toNat = ch.val.toNat := hval.trans hch.symm
    exact Char.ext (UInt32.ext hnat)
  · intro h
    subst h
    apply UScalar.eq_of_val_eq
    simp [hu, hch]

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h

private theorem ok_inj {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by
  have hspec : ok a ⦃ (x : α) => x = a ⦄ := by simp
  rw [h] at hspec
  exact (by simpa using hspec : b = a).symm

open core.str.iter (Chars) in
open U32.Insts in
private theorem escape_loop_spec (rem acc : List Char)
    (iter : Chars) (escaped : String)
    (hyield : iterYields IteratorChars iter rem)
    (hacc : escaped = String.ofList acc)
    (hcap : StringFitsIsize (String.ofList (acc ++ escapeChars rem)))
    (h_alloc : AllocOpsContract)
    (h_u32 : U32FromCharContract) :
    escape_loop iter escaped ⦃ (res : String) =>
      res = String.ofList (acc ++ escapeChars rem) ⦄ := by
  induction rem generalizing acc iter escaped with
  | nil =>
    unfold escape_loop
    rw [loop.eq_def]
    dsimp only
    cases hyield with
    | nil _ it' hnext =>
      obtain ⟨⟨o, iter1⟩, hnext_eq, ho, _⟩ := exists_ok_of_spec hnext
      subst ho
      have hbody : escape_loop.body iter escaped = ok (ControlFlow.done escaped) := by
        unfold escape_loop.body
        change (do let (o, iter1) ← IteratorChars.next iter; _) = _
        rw [hnext_eq, bind_tc_ok]
        rfl
      rw [hbody, bind_ok]
      simp only [WP.spec_ok, escapeChars, List.flatMap_nil, List.append_nil, hacc]
  | cons c rest ih =>
    unfold escape_loop
    rw [loop.eq_def]
    dsimp only
    cases hyield with
    | cons _ it' _ _ hnext hyield' =>
      obtain ⟨⟨o, iter1⟩, hnext_eq, ho, hit⟩ := exists_ok_of_spec hnext
      subst ho; subst hit
      have hbody : escape_loop.body iter escaped =
          (do
            let u ← CoreConvertFromChar.from c
            if u = 63#u32 then do
              let escaped1 ← stringPush escaped '['
              let escaped2 ← stringPush escaped1 c
              let escaped3 ← stringPush escaped2 ']'
              ok (ControlFlow.cont (iter1, escaped3))
            else if u = 42#u32 then do
              let escaped1 ← stringPush escaped '['
              let escaped2 ← stringPush escaped1 c
              let escaped3 ← stringPush escaped2 ']'
              ok (ControlFlow.cont (iter1, escaped3))
            else if u = 91#u32 then do
              let escaped1 ← stringPush escaped '['
              let escaped2 ← stringPush escaped1 c
              let escaped3 ← stringPush escaped2 ']'
              ok (ControlFlow.cont (iter1, escaped3))
            else if u = 93#u32 then do
              let escaped1 ← stringPush escaped '['
              let escaped2 ← stringPush escaped1 c
              let escaped3 ← stringPush escaped2 ']'
              ok (ControlFlow.cont (iter1, escaped3))
            else if u = 123#u32 then do
              let escaped1 ← stringPush escaped '['
              let escaped2 ← stringPush escaped1 c
              let escaped3 ← stringPush escaped2 ']'
              ok (ControlFlow.cont (iter1, escaped3))
            else if u = 125#u32 then do
              let escaped1 ← stringPush escaped '['
              let escaped2 ← stringPush escaped1 c
              let escaped3 ← stringPush escaped2 ']'
              ok (ControlFlow.cont (iter1, escaped3))
            else do
              let escaped1 ← stringPush escaped c
              ok (ControlFlow.cont (iter1, escaped1))) := by
        unfold escape_loop.body
        change (do let (o, iter1) ← IteratorChars.next iter; _) = _
        rw [hnext_eq, bind_tc_ok]
        rfl
      rw [hbody]
      step with h_u32 c as ⟨u, hu⟩
      have hPush := h_alloc.1.2.2.2.2.2.2.2.1
      have hmeta_inner : ∀ (hmeta : isGlobMeta c = true),
          (do
            let escaped1 ← stringPush escaped '['
            let escaped2 ← stringPush escaped1 c
            let escaped3 ← stringPush escaped2 ']'
            ok (ControlFlow.cont (iter1, escaped3)))
          ⦃ (r : ControlFlow (Chars × String) String) =>
            r = ControlFlow.cont (iter1, String.ofList (acc ++ ['[', c, ']'])) ⦄ := by
        intro hmeta
        have heq_list : acc ++ escapeChars (c :: rest) =
            (acc ++ ['[', c, ']']) ++ escapeChars rest := by
          simp [escapeChars, escapeChar, hmeta, List.append_assoc]
        have hcap' : StringFitsIsize
            (String.ofList ((acc ++ ['[', c, ']']) ++ escapeChars rest)) := by
          rw [← heq_list]; exact hcap
        have hcap1 : (stringBytes (escaped.push '[')).length ≤ isizeMaxNat := by
          rw [hacc, stringBytes_push]
          have h1 := stringBytes_prefix_le (acc ++ ['[']) ([c, ']'] ++ escapeChars rest)
          have h2 : (acc ++ ['[']) ++ ([c, ']'] ++ escapeChars rest) =
              (acc ++ ['[', c, ']']) ++ escapeChars rest := by simp [List.append_assoc]
          rw [h2] at h1
          exact Nat.le_trans h1 hcap'
        step with hPush escaped '[' hcap1 as ⟨e1, he1⟩
        have he1' : e1 = String.ofList (acc ++ ['[']) := by rw [he1, hacc, stringBytes_push]
        have hcap2 : (stringBytes (e1.push c)).length ≤ isizeMaxNat := by
          rw [he1', stringBytes_push]
          have h1 := stringBytes_prefix_le ((acc ++ ['[']) ++ [c]) ([']'] ++ escapeChars rest)
          have h2 : ((acc ++ ['[']) ++ [c]) ++ ([']'] ++ escapeChars rest) =
              (acc ++ ['[', c, ']']) ++ escapeChars rest := by simp [List.append_assoc]
          rw [h2] at h1
          exact Nat.le_trans h1 hcap'
        step with hPush e1 c hcap2 as ⟨e2, he2⟩
        have he2' : e2 = String.ofList (acc ++ ['[', c]) := by
          rw [he2, he1', stringBytes_push]; simp [List.append_assoc]
        have hcap3 : (stringBytes (e2.push ']')).length ≤ isizeMaxNat := by
          rw [he2', stringBytes_push]
          have h1 := stringBytes_prefix_le ((acc ++ ['[', c]) ++ [']']) (escapeChars rest)
          have h2 : ((acc ++ ['[', c]) ++ [']']) ++ escapeChars rest =
              (acc ++ ['[', c, ']']) ++ escapeChars rest := by simp [List.append_assoc]
          rw [h2] at h1
          exact Nat.le_trans h1 hcap'
        step with hPush e2 ']' hcap3 as ⟨e3, he3⟩
        have he3' : e3 = String.ofList (acc ++ ['[', c, ']']) := by
          rw [he3, he2', stringBytes_push]; simp [List.append_assoc]
        rw [he3']
      have hmeta_cont : ∀ (hmeta : isGlobMeta c = true),
          loop (fun x => escape_loop.body x.1 x.2)
            (iter1, String.ofList (acc ++ ['[', c, ']']))
          ⦃ (res : String) => res = String.ofList (acc ++ escapeChars (c :: rest)) ⦄ := by
        intro hmeta
        have heq_list : acc ++ escapeChars (c :: rest) =
            (acc ++ ['[', c, ']']) ++ escapeChars rest := by
          simp [escapeChars, escapeChar, hmeta, List.append_assoc]
        have hcap' : StringFitsIsize
            (String.ofList ((acc ++ ['[', c, ']']) ++ escapeChars rest)) := by
          rw [← heq_list]; exact hcap
        rw [heq_list]
        exact ih (acc ++ ['[', c, ']']) iter1 (String.ofList (acc ++ ['[', c, ']']))
          hyield' rfl hcap'
      by_cases h63 : u = 63#u32
      · simp only [h63, ↓reduceIte]
        have hc : c = '?' := (u32_eq_char_iff u c 63 (by decide) hu '?' rfl).mp h63
        have hm : isGlobMeta c = true := by simp [isGlobMeta, hc]
        refine WP.spec_bind (hmeta_inner hm) ?_
        rintro _ rfl
        exact hmeta_cont hm
      · simp only [h63, ↓reduceIte]
        by_cases h42 : u = 42#u32
        · simp only [h42, ↓reduceIte]
          have hc : c = '*' := (u32_eq_char_iff u c 42 (by decide) hu '*' rfl).mp h42
          have hm : isGlobMeta c = true := by simp [isGlobMeta, hc]
          refine WP.spec_bind (hmeta_inner hm) ?_
          rintro _ rfl
          exact hmeta_cont hm
        · simp only [h42, ↓reduceIte]
          by_cases h91 : u = 91#u32
          · simp only [h91, ↓reduceIte]
            have hc : c = '[' := (u32_eq_char_iff u c 91 (by decide) hu '[' rfl).mp h91
            have hm : isGlobMeta c = true := by simp [isGlobMeta, hc]
            refine WP.spec_bind (hmeta_inner hm) ?_
            rintro _ rfl
            exact hmeta_cont hm
          · simp only [h91, ↓reduceIte]
            by_cases h93 : u = 93#u32
            · simp only [h93, ↓reduceIte]
              have hc : c = ']' := (u32_eq_char_iff u c 93 (by decide) hu ']' rfl).mp h93
              have hm : isGlobMeta c = true := by simp [isGlobMeta, hc]
              refine WP.spec_bind (hmeta_inner hm) ?_
              rintro _ rfl
              exact hmeta_cont hm
            · simp only [h93, ↓reduceIte]
              by_cases h123 : u = 123#u32
              · simp only [h123, ↓reduceIte]
                have hc : c = '{' := (u32_eq_char_iff u c 123 (by decide) hu '{' rfl).mp h123
                have hm : isGlobMeta c = true := by simp [isGlobMeta, hc]
                refine WP.spec_bind (hmeta_inner hm) ?_
                rintro _ rfl
                exact hmeta_cont hm
              · simp only [h123, ↓reduceIte]
                by_cases h125 : u = 125#u32
                · simp only [h125, ↓reduceIte]
                  have hc : c = '}' := (u32_eq_char_iff u c 125 (by decide) hu '}' rfl).mp h125
                  have hm : isGlobMeta c = true := by simp [isGlobMeta, hc]
                  refine WP.spec_bind (hmeta_inner hm) ?_
                  rintro _ rfl
                  exact hmeta_cont hm
                · simp only [h125, ↓reduceIte]
                  have hnotmeta : isGlobMeta c = false := by
                    have hn1 : c ≠ '?' := fun h => h63
                      ((u32_eq_char_iff u c 63 (by decide) hu '?' rfl).mpr h)
                    have hn2 : c ≠ '*' := fun h => h42
                      ((u32_eq_char_iff u c 42 (by decide) hu '*' rfl).mpr h)
                    have hn3 : c ≠ '[' := fun h => h91
                      ((u32_eq_char_iff u c 91 (by decide) hu '[' rfl).mpr h)
                    have hn4 : c ≠ ']' := fun h => h93
                      ((u32_eq_char_iff u c 93 (by decide) hu ']' rfl).mpr h)
                    have hn5 : c ≠ '{' := fun h => h123
                      ((u32_eq_char_iff u c 123 (by decide) hu '{' rfl).mpr h)
                    have hn6 : c ≠ '}' := fun h => h125
                      ((u32_eq_char_iff u c 125 (by decide) hu '}' rfl).mpr h)
                    simp [isGlobMeta, hn1, hn2, hn3, hn4, hn5, hn6]
                  have heq_list : acc ++ escapeChars (c :: rest) =
                      (acc ++ [c]) ++ escapeChars rest := by
                    simp [escapeChars, escapeChar, hnotmeta, List.append_assoc]
                  have hcap' : StringFitsIsize
                      (String.ofList ((acc ++ [c]) ++ escapeChars rest)) := by
                    rw [← heq_list]; exact hcap
                  have hcap1 : (stringBytes (escaped.push c)).length ≤ isizeMaxNat := by
                    rw [hacc, stringBytes_push]
                    exact Nat.le_trans (stringBytes_prefix_le (acc ++ [c]) (escapeChars rest)) hcap'
                  step with hPush escaped c hcap1 as ⟨e1, he1⟩
                  have he1' : e1 = String.ofList (acc ++ [c]) := by
                    rw [he1, hacc, stringBytes_push]
                  rw [heq_list]
                  exact ih (acc ++ [c]) iter1 e1 hyield' he1' hcap'

/-- **Spec theorem for `globset::escape`**

Wraps every `?`, `*`, `[`, `]`, `{`, `}` in `[...]` and preserves all other
Unicode scalar values (including `!` and `\`) verbatim. Requires only that the
actual escaped output fits `isize::MAX`.
See `escape_roundtrip_exact` in `Specs.Defs.Globset` for the proved general
escape-to-parser-to-matcher consequence (matching `bs` iff `bs = stringBytes cs`
when `backslash_escape = false`, `isSep '\\' = false`, `case_insensitive = false`;
upstream `escape` intentionally does not escape `\`).
Claim: `conditional` on `h_utf8`, `h_cap`, `h_alloc`, `h_core`, and `h_u32`. -/
@[step]
theorem escape_spec (s : Str) (cs : List Char)
    (h_utf8 : ValidUtf8 s cs)
    (h_cap : StringFitsIsize (String.ofList (escapeChars cs)))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_u32 : U32FromCharContract) :
    escape s ⦃ (result : String) =>
      result = String.ofList (escapeChars cs) ∧
      (escapeChars cs).length ≥ cs.length ⦄ := by
  unfold escape
  have hStr := h_core.1 s cs h_utf8
  step with hStr.1 as ⟨n, hn⟩
  have hn_le : n.val ≤ isizeMaxNat := by
    rw [hn, ← h_utf8]
    exact Nat.le_trans (escapeChars_bytes_ge cs) h_cap
  have hWithCap := h_alloc.1.2.2.2.2.2.2.1 n hn_le
  unfold stringWithCap at hWithCap
  step with hWithCap as ⟨escaped, hescaped⟩
  step with hStr.2.2 as ⟨iter, hiter⟩
  have hcap0 : StringFitsIsize (String.ofList ([] ++ escapeChars cs)) := by simpa using h_cap
  step with escape_loop_spec cs [] iter escaped hiter (by simpa using hescaped) hcap0
    h_alloc h_u32 as ⟨res, hres⟩
  refine ⟨by simpa using hres, escapeChars_len_ge cs⟩

/-- **Spec theorem for `globset::GlobSet::empty`**

Returns an empty `GlobSet` with `len = 0`, empty strategies, and empty patterns.
Claim: `exact`. -/
@[step]
theorem GlobSet.empty_spec :
    GlobSet.empty ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄ := by
  unfold GlobSet.empty
  simp

/-- **Spec theorem for `<globset::GlobSet as core::default::Default>::default`**

Returns an empty `GlobSet` with `len = 0`, empty strategies, and empty patterns.
Claim: `exact`. -/
@[step]
theorem GlobSet.default_spec :
    CoreDefaultDefault.default ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄ := by
  unfold CoreDefaultDefault.default
  exact GlobSet.empty_spec

/-- **Spec theorem for `globset::GlobSet::builder`**

Returns a fresh empty `GlobSetBuilder`.
Claim: `exact`. -/
@[step]
theorem GlobSet.builder_spec :
    GlobSet.builder ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄ := by
  unfold GlobSet.builder GlobSetBuilder.new
  simp

/-- **Spec theorem for `globset::GlobSet::is_empty`**

Returns `true` if and only if `self.len` is zero.
Claim: `exact`. -/
@[step]
theorem GlobSet.is_empty_spec (self : GlobSet) :
    GlobSet.is_empty self ⦃ (result : Bool) =>
      result = true ↔ self.len.val = 0 ⦄ := by
  unfold GlobSet.is_empty
  simp only [WP.spec_ok, decide_eq_true_eq]
  constructor
  · intro h; simp [h]
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- **Spec theorem for `globset::GlobSet::len`**

Returns the number of globs compiled into this `GlobSet`.
Claim: `exact`. -/
@[step]
theorem GlobSet.len_spec (self : GlobSet) :
    GlobSet.impl.len self ⦃ (result : Usize) => result = self.len ⦄ := by
  unfold GlobSet.impl.len
  simp

/-- **Spec theorem for `globset::GlobSet::is_match_candidate` (empty set)**

An empty `GlobSet` (`self.len = 0`) exits immediately before strategy traversal
and returns `false`.
Claim: `conditional` on `h_empty` (`self.len = 0#usize`). -/
theorem GlobSet.is_match_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.len = 0#usize) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = false ⦄ := by
  unfold GlobSet.is_match_candidate GlobSet.is_empty
  simp [h_empty]

private theorem is_match_rec_spec (n : Nat) (strats : Slice GlobSetMatchStrategy)
    (path : Candidate)
    (hlen : strats.val.length ≤ n)
    (h_core : CoreOpsContract)
    (h_wf : ∀ s ∈ strats.val, GlobSetMatchStrategy.is_match s path ⦃ (_ : Bool) => True ⦄) :
    GlobSet.is_match_candidate.rec strats path ⦃ (result : Bool) =>
      result = true ↔ ∃ s ∈ strats.val, strategyMatches s path ⦄ := by
  induction n generalizing strats with
  | zero =>
    have hnil : strats.val = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    unfold GlobSet.is_match_candidate.rec
    have hsf := h_core.2.2.2.2.2.1 strats
    step with hsf as ⟨o, ho⟩
    rw [hnil] at ho
    cases o with
    | some _ => exact False.elim ho
    | none => simp [hnil]
  | succ k ih =>
    unfold GlobSet.is_match_candidate.rec
    have hsf := h_core.2.2.2.2.2.1 strats
    step with hsf as ⟨o, ho⟩
    cases hs : strats.val with
    | nil =>
      rw [hs] at ho
      cases o with
      | some _ => exact False.elim ho
      | none => simp
    | cons hd tl =>
      rw [hs] at ho
      cases o with
      | none => exact False.elim ho
      | some p =>
        rcases p with ⟨s, rest⟩
        rcases ho with ⟨hs_eq, hrest⟩
        subst hs_eq
        have hhd_wf : GlobSetMatchStrategy.is_match s path ⦃ (_ : Bool) => True ⦄ :=
          h_wf s (by rw [hs]; exact List.mem_cons_self)
        obtain ⟨b, hb_eq, _⟩ := exists_ok_of_spec hhd_wf
        change (do
          let b ← GlobSetMatchStrategy.is_match s path
          if b then ok true else GlobSet.is_match_candidate.rec rest path) ⦃ _ ⦄
        rw [hb_eq, bind_ok]
        cases b with
        | true =>
          simp only [↓reduceIte, WP.spec_ok, true_iff]
          exact ⟨s, List.mem_cons_self, hb_eq⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have htl_len : rest.val.length ≤ k := by
            rw [hrest]; rw [hs] at hlen; simp at hlen; scalar_tac
          have htl_wf : ∀ s' ∈ rest.val,
              GlobSetMatchStrategy.is_match s' path ⦃ (_ : Bool) => True ⦄ := by
            intro s' hs'
            rw [hrest] at hs'
            exact h_wf s' (by rw [hs]; exact List.mem_cons_of_mem s hs')
          step with ih rest htl_len htl_wf as ⟨r, hr⟩
          rw [hr, hrest]
          constructor
          · rintro ⟨s', hs', hm⟩
            exact ⟨s', List.mem_cons_of_mem s hs', hm⟩
          · rintro ⟨s', hs', hm⟩
            rcases List.mem_cons.mp hs' with rfl | hmem
            · unfold strategyMatches at hm
              rw [hb_eq] at hm
              exact Bool.noConfusion (ok_inj hm)
            · exact ⟨s', hmem, hm⟩

/-- **Spec theorem for `globset::GlobSet::is_match_candidate`**

For a compiled `GlobSet` (`globSetCompiledFrom self items specs`) and a
well-formed `Candidate`, returns `true` iff at least one constituent glob in
`specs` matches `path` under the independent upstream strategy-dispatched
relation `globStrategyMatchPure` (capturing `ExtensionStrategy` rejecting
`".."` / `"a/.."` for `"*."` because `expectedExt (expectedBasename "..") = []`).
Claim: `conditional` on `h_core` (`Slice::split_first`), `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.is_match_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        ∃ (i : Nat) (h : i < specs.length), globStrategyMatchPure (specs[i]'h) path = true ⦄ := by
  rcases h_gs with ⟨hlen, _, hwf, _, _, hcand_all⟩
  rcases hcand_all path h_cand with ⟨hbool, _, hmatch_iff, _, _⟩
  unfold GlobSet.is_match_candidate
  step with GlobSet.is_empty_spec self as ⟨b, hb⟩
  by_cases hempty : b = true
  · simp only [hempty, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    have h0 : items.length = 0 := by rw [← hlen]; exact hb.mp hempty
    have hs0 : specs.length = 0 := by rw [← hwf.length_eq, h0]
    rintro ⟨i, hi, _⟩
    rw [hs0] at hi
    exact Nat.not_lt_zero i hi
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    have hwf' : ∀ s ∈ (Vec.deref self.strats).val,
        GlobSetMatchStrategy.is_match s path ⦃ (_ : Bool) => True ⦄ := by
      intro s hs
      have hs' : s ∈ self.strats.val := by simpa [Vec.deref] using hs
      exact (hbool s hs').1
    step with is_match_rec_spec (Vec.deref self.strats).val.length (Vec.deref self.strats)
      path (Nat.le_refl _) h_core hwf' as ⟨res, hres⟩
    rw [hres]
    have hmem_eq : (Vec.deref self.strats).val = self.strats.val := by simp [Vec.deref]
    rw [hmem_eq]
    exact hmatch_iff

/-- **Spec theorem for `globset::GlobSet::is_match`**

Converts `path` to a well-formed Unix `Candidate` (using `pathBytes`) and
returns `true` iff at least one constituent glob in `specs` matches that
candidate under `globStrategyMatchPure`.
Note on generic destructors: Aeneas extraction omits implicit Rust `Drop` on
generic `P`, so source correspondence assumes non-panicking / effect-free `Drop`.
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.is_match inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        (result = true ↔
          ∃ (i : Nat) (h : i < specs.length),
            globStrategyMatchPure (specs[i]'h) cand = true) ⦄ := by
  unfold GlobSet.is_match
  unfold asRefReturns at h_as_ref
  step with h_as_ref as ⟨p1, hp1⟩
  rw [hp1]
  have hSelfRef : asRefReturns Path.Insts.CoreConvertAsRefPath p p := h_std.2.1 p
  step with Candidate.new_spec Path.Insts.CoreConvertAsRefPath p p pathBytes
    hSelfRef h_lossy h_alloc h_bstr as ⟨cand, hcand⟩
  step with GlobSet.is_match_candidate_spec self cand items specs h_core hcand.2 h_gs as ⟨r, hr⟩
  exact ⟨cand, hcand, hr⟩

/-- **Spec theorem for `globset::GlobSet::matches_all_candidate` (empty strategies)**

Vacuous truth: when `self.strats` is empty (as in `GlobSet::empty()`),
`matches_all_candidate` calls `Slice::split_first` on `[]` and returns `true`.
Claim: `conditional` on `h_empty` (`self.strats.val = []`) and `h_core`
(`Slice::split_first`). -/
theorem GlobSet.matches_all_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.strats.val = [])
    (h_core : CoreOpsContract) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ⦄ := by
  unfold GlobSet.matches_all_candidate GlobSet.matches_all_candidate.rec
  have hsf := h_core.2.2.2.2.2.1 (Vec.deref self.strats)
  step with hsf as ⟨o, ho⟩
  have hnil : (Vec.deref self.strats).val = [] := by simp [Vec.deref, h_empty]
  rw [hnil] at ho
  cases o with
  | some _ => exact False.elim ho
  | none => simp

private theorem matches_all_rec_spec (n : Nat) (strats : Slice GlobSetMatchStrategy)
    (path : Candidate)
    (hlen : strats.val.length ≤ n)
    (h_core : CoreOpsContract)
    (h_wf : ∀ s ∈ strats.val, GlobSetMatchStrategy.matches_all s path ⦃ (_ : Bool) => True ⦄) :
    GlobSet.matches_all_candidate.rec strats path ⦃ (result : Bool) =>
      result = true ↔ ∀ s ∈ strats.val, strategyMatchesAll s path ⦄ := by
  induction n generalizing strats with
  | zero =>
    have hnil : strats.val = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    unfold GlobSet.matches_all_candidate.rec
    have hsf := h_core.2.2.2.2.2.1 strats
    step with hsf as ⟨o, ho⟩
    rw [hnil] at ho
    cases o with
    | some _ => exact False.elim ho
    | none => simp [hnil]
  | succ k ih =>
    unfold GlobSet.matches_all_candidate.rec
    have hsf := h_core.2.2.2.2.2.1 strats
    step with hsf as ⟨o, ho⟩
    cases hs : strats.val with
    | nil =>
      rw [hs] at ho
      cases o with
      | some _ => exact False.elim ho
      | none => simp
    | cons hd tl =>
      rw [hs] at ho
      cases o with
      | none => exact False.elim ho
      | some p =>
        rcases p with ⟨s, rest⟩
        rcases ho with ⟨hs_eq, hrest⟩
        subst hs_eq
        have hhd_wf : GlobSetMatchStrategy.matches_all s path ⦃ (_ : Bool) => True ⦄ :=
          h_wf s (by rw [hs]; exact List.mem_cons_self)
        obtain ⟨b, hb_eq, _⟩ := exists_ok_of_spec hhd_wf
        change (do
          let b ← GlobSetMatchStrategy.matches_all s path
          if b then GlobSet.matches_all_candidate.rec rest path else ok false) ⦃ _ ⦄
        rw [hb_eq, bind_ok]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
          intro hall
          have hm := hall s List.mem_cons_self
          unfold strategyMatchesAll at hm
          rw [hb_eq] at hm
          exact Bool.noConfusion (ok_inj hm)
        | true =>
          simp only [↓reduceIte]
          have htl_len : rest.val.length ≤ k := by
            rw [hrest]; rw [hs] at hlen; simp at hlen; scalar_tac
          have htl_wf : ∀ s' ∈ rest.val,
              GlobSetMatchStrategy.matches_all s' path ⦃ (_ : Bool) => True ⦄ := by
            intro s' hs'
            rw [hrest] at hs'
            exact h_wf s' (by rw [hs]; exact List.mem_cons_of_mem s hs')
          step with ih rest htl_len htl_wf as ⟨r, hr⟩
          rw [hr, hrest]
          constructor
          · intro hall s' hs'
            rcases List.mem_cons.mp hs' with rfl | hmem
            · exact hb_eq
            · exact hall s' hmem
          · intro hall s' hs'
            exact hall s' (List.mem_cons_of_mem s hs')

/-- **Spec theorem for `globset::GlobSet::matches_all_candidate`**

Returns `true` iff every populated strategy bucket in `self` reports
`matches_all` on `path`, agreeing with the independent pure relation
`globSetMatchesAllPure specs path` (vacuously `true` when `specs = []`).
Upstream implementation note: when a component suffix such as `**/foo/bar` is
split into both `LiteralStrategy` (`foo/bar`) and `SuffixStrategy` (`/foo/bar`),
upstream `matches_all_candidate` requires BOTH strategies to match, returning
`false` on `foo/bar` and `baz/foo/bar` even though the single glob matches both.
Similarly, `ExtensionStrategy` evaluates against `cand.ext` (empty on `..`).
Claim: `conditional` on `h_core` (`Slice::split_first`), `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = globSetMatchesAllPure specs path ⦄ := by
  rcases h_gs with ⟨_, _, _, _, _, hcand_all⟩
  rcases hcand_all path h_cand with ⟨hbool, _, _, hall_iff, _⟩
  unfold GlobSet.matches_all_candidate
  have hwf' : ∀ s ∈ (Vec.deref self.strats).val,
      GlobSetMatchStrategy.matches_all s path ⦃ (_ : Bool) => True ⦄ := by
    intro s hs
    have hs' : s ∈ self.strats.val := by simpa [Vec.deref] using hs
    exact (hbool s hs').2
  step with matches_all_rec_spec (Vec.deref self.strats).val.length (Vec.deref self.strats)
    path (Nat.le_refl _) h_core hwf' as ⟨res, hres⟩
  have hmem_eq : (Vec.deref self.strats).val = self.strats.val := by simp [Vec.deref]
  rw [hmem_eq] at hres
  exact Bool.eq_iff_iff.mpr (hres.trans hall_iff)

/-- **Spec theorem for `globset::GlobSet::matches_all`**

Converts `path` to a well-formed Unix `Candidate` (using `pathBytes`) and
returns `globSetMatchesAllPure specs cand` (preserving upstream multi-strategy
component-suffix and extension-strategy semantics; assumes non-panicking /
effect-free `Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_all_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_all inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        result = globSetMatchesAllPure specs cand ⦄ := by
  unfold GlobSet.matches_all
  unfold asRefReturns at h_as_ref
  step with h_as_ref as ⟨p1, hp1⟩
  rw [hp1]
  have hSelfRef : asRefReturns Path.Insts.CoreConvertAsRefPath p p := h_std.2.1 p
  step with Candidate.new_spec Path.Insts.CoreConvertAsRefPath p p pathBytes
    hSelfRef h_lossy h_alloc h_bstr as ⟨cand, hcand⟩
  step with GlobSet.matches_all_candidate_spec self cand items specs h_core hcand.2 h_gs as ⟨r, hr⟩
  exact ⟨cand, hcand, hr⟩

/-- **Spec theorem for `globset::GlobSet::matches_candidate_into` (empty set)**

Always clears `into` and returns an empty vector when `self.len = 0`.
Claim: `conditional` on `h_empty` (`self.len = 0#usize`) and `h_alloc`
(`Vec::clear`). -/
theorem GlobSet.matches_candidate_into_empty_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_empty : self.len = 0#usize) (h_alloc : AllocOpsContract) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) => result.val = [] ⦄ := by
  unfold GlobSet.matches_candidate_into
  rcases h_alloc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hClear, _⟩
  step with hClear into as ⟨into1, hinto1⟩
  unfold GlobSet.is_empty
  simp [h_empty, hinto1]

private theorem matches_into_rec_spec (n : Nat) (self : GlobSet)
    (strats : Slice GlobSetMatchStrategy) (path : Candidate) (acc : Vec Usize)
    (perStrat : GlobSetMatchStrategy → Nat)
    (hlen : strats.val.length ≤ n)
    (h_core : CoreOpsContract)
    (h_bound : acc.val.length + (strats.val.map perStrat).sum ≤ isizeMaxNat)
    (h_step : ∀ s ∈ strats.val, ∀ v : Vec Usize,
      v.val.length + perStrat s ≤ isizeMaxNat →
      GlobSetMatchStrategy.matches_into s path v ⦃ (out : Vec Usize) =>
        out.val.length ≤ v.val.length + perStrat s ∧
        (∀ x ∈ v.val, x ∈ out.val) ∧
        (∀ x ∈ out.val, x ∈ v.val ∨ (x.val < self.len.val ∧ strategyReportsIndex s path x)) ∧
        (∀ idx : Usize, strategyReportsIndex s path idx → idx ∈ out.val) ⦄) :
    GlobSet.matches_candidate_into.rec strats path acc ⦃ (out : Vec Usize) =>
      (∀ x ∈ acc.val, x ∈ out.val) ∧
      (∀ x ∈ out.val, x ∈ acc.val ∨
        (x.val < self.len.val ∧ ∃ s ∈ strats.val, strategyReportsIndex s path x)) ∧
      (∀ s ∈ strats.val, ∀ idx : Usize, strategyReportsIndex s path idx → idx ∈ out.val) ⦄ := by
  induction n generalizing strats acc with
  | zero =>
    have hnil : strats.val = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    unfold GlobSet.matches_candidate_into.rec
    have hsf := h_core.2.2.2.2.2.1 strats
    step with hsf as ⟨o, ho⟩
    rw [hnil] at ho
    cases o with
    | some _ => exact False.elim ho
    | none => simp [hnil]
  | succ k ih =>
    unfold GlobSet.matches_candidate_into.rec
    have hsf := h_core.2.2.2.2.2.1 strats
    step with hsf as ⟨o, ho⟩
    cases hs : strats.val with
    | nil =>
      rw [hs] at ho
      cases o with
      | some _ => exact False.elim ho
      | none => simp
    | cons hd tl =>
      rw [hs] at ho
      cases o with
      | none => exact False.elim ho
      | some p =>
        rcases p with ⟨s, rest⟩
        rcases ho with ⟨hs_eq, hrest⟩
        subst hs_eq
        have hhd_bound : acc.val.length + perStrat s ≤ isizeMaxNat := by
          rw [hs] at h_bound; simp only [List.map_cons, List.sum_cons] at h_bound; scalar_tac
        have hhd_step := h_step s (by rw [hs]; exact List.mem_cons_self) acc hhd_bound
        step with hhd_step as ⟨acc1, hlen1, hsub1, hmem1, hrep1⟩
        have htl_len : rest.val.length ≤ k := by
          rw [hrest]; rw [hs] at hlen; simp at hlen; scalar_tac
        have htl_bound : acc1.val.length + (rest.val.map perStrat).sum ≤ isizeMaxNat := by
          rw [hrest]
          rw [hs] at h_bound
          simp only [List.map_cons, List.sum_cons] at h_bound
          scalar_tac
        have htl_step : ∀ s' ∈ rest.val, ∀ v : Vec Usize,
            v.val.length + perStrat s' ≤ isizeMaxNat →
            GlobSetMatchStrategy.matches_into s' path v ⦃ (out : Vec Usize) =>
              out.val.length ≤ v.val.length + perStrat s' ∧
              (∀ x ∈ v.val, x ∈ out.val) ∧
              (∀ x ∈ out.val, x ∈ v.val ∨
                (x.val < self.len.val ∧ strategyReportsIndex s' path x)) ∧
              (∀ idx : Usize, strategyReportsIndex s' path idx → idx ∈ out.val) ⦄ := by
          intro s' hs'
          rw [hrest] at hs'
          exact h_step s' (by rw [hs]; exact List.mem_cons_of_mem s hs')
        step with ih rest acc1 htl_len htl_bound htl_step as ⟨out, hsub2, hmem2, hrep2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          exact hsub2 x (hsub1 x hx)
        · intro x hx
          rcases hmem2 x hx with hx1 | ⟨hlt, s', hs', hrep⟩
          · rcases hmem1 x hx1 with hx0 | ⟨hlt, hrep⟩
            · exact Or.inl hx0
            · exact Or.inr ⟨hlt, s, List.mem_cons_self, hrep⟩
          · rw [hrest] at hs'
            exact Or.inr ⟨hlt, s', List.mem_cons_of_mem s hs', hrep⟩
        · intro s' hs' idx hrep
          rcases List.mem_cons.mp hs' with rfl | hmem
          · exact hsub2 idx (hrep1 idx hrep)
          · exact hrep2 s' (by rw [hrest]; exact hmem) idx hrep

/-- **Spec theorem for `globset::GlobSet::matches_candidate_into`**

Clears `into`, collects all 0-based matching indices across `self.strats` (using
the exact `bucketsRawReportBound ≤ isizeMaxNat` capacity invariant already
established by `globSetCompiledFrom` at construction time), and sorts +
deduplicates them so the output satisfies `globSetIndicesPost`.
Claim: `conditional` on `h_alloc`, `h_core`, `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        globSetIndicesPost specs path result.val ⦄ := by
  rcases h_gs with ⟨hlen, _, hwf, _, _, hcand_all⟩
  rcases hcand_all path h_cand with ⟨_, hcol, _, _, hrep_iff⟩
  unfold GlobSet.matches_candidate_into
  rcases h_alloc.1 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hClear, hSort, hDedup, _⟩
  step with hClear into as ⟨into1, hinto1⟩
  step with GlobSet.is_empty_spec self as ⟨b, hb⟩
  by_cases hempty : b = true
  · simp only [hempty, ↓reduceIte, WP.spec_ok]
    have h0 : items.length = 0 := by rw [← hlen]; exact hb.mp hempty
    have hs0 : specs.length = 0 := by rw [← hwf.length_eq, h0]
    refine ⟨?_, ?_, ?_⟩
    · simp [strictlyAscending, hinto1]
    · intro i hi; rw [hinto1] at hi; exact False.elim (List.not_mem_nil hi)
    · intro idx
      rw [hinto1]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨h, _⟩
      rw [hs0] at h
      exact Nat.not_lt_zero _ h
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    rcases hcol with ⟨hraw_le, perStrat, hsum_le, hstrat_step⟩
    have hderef_val : (Vec.deref self.strats).val = self.strats.val := by simp [Vec.deref]
    have hbound0 : into1.val.length + ((Vec.deref self.strats).val.map perStrat).sum ≤
        isizeMaxNat := by
      rw [hinto1, hderef_val]
      simp only [List.length_nil, Nat.zero_add]
      exact Nat.le_trans hsum_le hraw_le
    have hstep' : ∀ s ∈ (Vec.deref self.strats).val, ∀ v : Vec Usize,
        v.val.length + perStrat s ≤ isizeMaxNat →
        GlobSetMatchStrategy.matches_into s path v ⦃ (out : Vec Usize) =>
          out.val.length ≤ v.val.length + perStrat s ∧
          (∀ x ∈ v.val, x ∈ out.val) ∧
          (∀ x ∈ out.val, x ∈ v.val ∨
            (x.val < self.len.val ∧ strategyReportsIndex s path x)) ∧
          (∀ idx : Usize, strategyReportsIndex s path idx → idx ∈ out.val) ⦄ := by
      intro s hs
      rw [hderef_val] at hs
      exact hstrat_step s hs
    step with matches_into_rec_spec (Vec.deref self.strats).val.length self
      (Vec.deref self.strats) path into1 perStrat (Nat.le_refl _) h_core hbound0 hstep'
      as ⟨into2, _, hmem2, hrep2⟩
    rw [hderef_val] at hmem2 hrep2
    simp only [lift, Vec.deref_mut, bind_ok]
    step with hSort into2.slice as ⟨s2, hs2_pw, hs2_mem⟩
    have hs2_pw' : (({ slice := s2 } : Vec Usize).val).Pairwise (fun a b => a.val ≤ b.val) := hs2_pw
    step with hDedup { slice := s2 } hs2_pw' as ⟨res, hres_asc, hres_mem⟩
    have hlen_specs : self.len.val = specs.length := by rw [hlen, hwf.length_eq]
    refine ⟨hres_asc, ?_, ?_⟩
    · intro x hx
      have hx2 : x ∈ into2.val := (hs2_mem x).mp ((hres_mem x).mp hx)
      rcases hmem2 x hx2 with hx1 | ⟨hlt, _⟩
      · rw [hinto1] at hx1; exact False.elim (List.not_mem_nil hx1)
      · rw [← hlen_specs]; exact hlt
    · intro idx
      constructor
      · intro hx
        have hx2 : idx ∈ into2.val := (hs2_mem idx).mp ((hres_mem idx).mp hx)
        rcases hmem2 idx hx2 with hx1 | ⟨_, s', hs', hrep⟩
        · rw [hinto1] at hx1; exact False.elim (List.not_mem_nil hx1)
        · exact (hrep_iff idx).mp ⟨s', hs', hrep⟩
      · intro hpure
        rcases (hrep_iff idx).mpr hpure with ⟨s', hs', hrep⟩
        have hx2 : idx ∈ into2.val := hrep2 s' hs' idx hrep
        exact (hres_mem idx).mpr ((hs2_mem idx).mpr hx2)

/-- **Spec theorem for `globset::GlobSet::matches_candidate`**

Returns a strictly ascending, deduplicated `Vec<usize>` of all 0-based matching
indices satisfying `globSetIndicesPost specs path result.val` (query capacity
is supplied directly by `globSetCompiledFrom`).
Claim: `conditional` on `h_alloc`, `h_core`, `h_cand`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      globSetIndicesPost specs path result.val ⦄ := by
  unfold GlobSet.matches_candidate
  step with GlobSet.is_empty_spec self as ⟨b, hb⟩
  by_cases hempty : b = true
  · simp only [hempty, ↓reduceIte, WP.spec_ok]
    rcases h_gs with ⟨hlen, _, hwf, _, _, _⟩
    have h0 : items.length = 0 := by rw [← hlen]; exact hb.mp hempty
    have hs0 : specs.length = 0 := by rw [← hwf.length_eq, h0]
    refine ⟨by simp [strictlyAscending], ?_, ?_⟩
    · intro i hi; simp at hi
    · intro idx
      simp only [Vec.new, Vec.from_val, List.not_mem_nil, false_iff]
      rintro ⟨h, _⟩
      rw [hs0] at h
      exact Nat.not_lt_zero _ h
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    exact GlobSet.matches_candidate_into_spec self path (Vec.new Usize) items specs
      h_alloc h_core h_cand h_gs

/-- **Spec theorem for `globset::GlobSet::matches_into`**

Clears `into`, converts `path` to a well-formed Unix `Candidate` (using
`pathBytes`), and populates `into` with strictly ascending, deduplicated
matching indices satisfying `globSetIndicesPost` (assumes non-panicking /
effect-free `Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_into_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (into : Vec Usize)
    (p : Path) (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_into inst self path into
      ⦃ (result : Vec Usize) =>
        ∃ cand : Candidate,
          preparedCandidateBytes (pathBytes p) cand ∧
          globSetIndicesPost specs cand result.val ⦄ := by
  unfold GlobSet.matches_into
  unfold asRefReturns at h_as_ref
  step with h_as_ref as ⟨p1, hp1⟩
  rw [hp1]
  have hSelfRef : asRefReturns Path.Insts.CoreConvertAsRefPath p p := h_std.2.1 p
  step with Candidate.new_spec Path.Insts.CoreConvertAsRefPath p p pathBytes
    hSelfRef h_lossy h_alloc h_bstr as ⟨cand, hcand⟩
  step with GlobSet.matches_candidate_into_spec self cand into items specs
    h_alloc h_core hcand.2 h_gs as ⟨res, hres⟩
  exact ⟨cand, hcand, hres⟩

/-- **Spec theorem for `globset::GlobSet::matches`**

Converts `path` to a well-formed Unix `Candidate` (using `pathBytes`) and
returns a strictly ascending, deduplicated `Vec<usize>` of all matching 0-based
indices satisfying `globSetIndicesPost` (assumes non-panicking / effect-free
`Drop` on generic `P`).
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_core`, and `h_gs`. -/
@[step]
theorem GlobSet.matches_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches inst self path ⦃ (result : Vec Usize) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        globSetIndicesPost specs cand result.val ⦄ := by
  unfold GlobSet.matches
  unfold asRefReturns at h_as_ref
  step with h_as_ref as ⟨p1, hp1⟩
  rw [hp1]
  have hSelfRef : asRefReturns Path.Insts.CoreConvertAsRefPath p p := h_std.2.1 p
  step with Candidate.new_spec Path.Insts.CoreConvertAsRefPath p p pathBytes
    hSelfRef h_lossy h_alloc h_bstr as ⟨cand, hcand⟩
  step with GlobSet.matches_candidate_spec self cand items specs
    h_alloc h_core hcand.2 h_gs as ⟨res, hres⟩
  exact ⟨cand, hcand, hres⟩

/-- **Spec theorem for `globset::GlobSet::new`**

Builds a `GlobSet` from any finite ordered `IntoIterator` of `AsRef<Glob>`
items aligned with `specs`:
- When `items = []`, ALWAYS returns `Ok gs` equal to `GlobSet::empty()` (never
  `Err`, with no AC or regex obligations).
- When `items ≠ []` and the reached Aho-Corasick builds succeed
  (`acBuildsSucceedFor (buildGlobSetBuckets specs)` — trivially `True` for
  literal/extension-only sets), satisfies `globSetRegexOutcome eng items specs`:
  returns `Ok gs` establishing `globSetCompiledFrom gs items specs` (including
  the exact query capacity invariant) iff all reached regex builds succeed
  (guaranteed `Ok` for literal-only sets via `globSetRegexOutcome_noRegex_ok`),
  and otherwise returns `Err e` with exact provenance (`e.glob = some re` for
  `RequiredExtension`, `e.glob = none` for `BasenameRegex` / `Regex`).
Note on generic destructors: `h_drop` scopes explicit `core.mem.drop` to the
exhausted `Peekable` iterator; Aeneas omits implicit Rust `Drop` on yielded `G`
items and early-returned empty iterators, so source correspondence assumes
non-panicking / effect-free `Drop`.
Claim: `conditional` on `h_iter`, `h_peek_adm`, `h_drop`, `h_valid`, `h_ac_ok`,
and `h_deps` (`GlobSetBuildContracts eng`). -/
@[step]
theorem GlobSet.new_spec {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items specs)
    (h_peek_adm : ∀ (init : Iter) (raw : List G),
      iterInst.into_iter globs = ok init →
      iterYields iterInst.iteratorInst init raw →
      iterPeekableAdmissible iterInst.iteratorInst init raw)
    (h_drop : ∀ p : Peekable Iter G,
      iterYields { next := CoreIterTraitsIteratorIterator.next iterInst.iteratorInst } p [] →
      dropAdmissible p)
    (h_valid : ∀ p ∈ specs, tokensByteRegexValid p.1 p.2 = true)
    (h_ac_ok : acBuildsSucceedFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSet.new iterInst asRefInst globs
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if items.isEmpty then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          globSetRegexOutcome eng items specs result ⦄ := by
  -- Unprovable under frozen GlobSetBuildContracts: glob.MatchStrategy.new calls
  -- unconstrained Option Try::branch and FromResidual axioms absent from contracts.
  sorry

/-- **Panic path for `globset::GlobSet::new`**

When `items` is non-empty and the first populated Aho-Corasick build derived
from `buildGlobSetBuckets specs` in exact upstream order (`suffixes` before
`prefixes`) returns `Err` (`acBuildsFailFor`, proven disjoint from
`acBuildsSucceedFor` by `acBuilds_disjoint`), `GlobSet::new` panics via `.unwrap()`.
Claim: `conditional` on `h_iter`, `h_nonempty`, `h_peek_adm`, `h_drop`,
`h_ac_fail`, and `h_deps`. -/
theorem GlobSet.new_aho_corasick_panic {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items specs)
    (h_nonempty : items ≠ [])
    (h_peek_adm : ∀ (init : Iter) (raw : List G),
      iterInst.into_iter globs = ok init →
      iterYields iterInst.iteratorInst init raw →
      iterPeekableAdmissible iterInst.iteratorInst init raw)
    (h_drop : ∀ p : Peekable Iter G,
      iterYields { next := CoreIterTraitsIteratorIterator.next iterInst.iteratorInst } p [] →
      dropAdmissible p)
    (h_ac_fail : acBuildsFailFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSet.new iterInst asRefInst globs = fail .panic := by
  -- Unprovable under frozen GlobSetBuildContracts: glob.MatchStrategy.new calls
  -- unconstrained Option Try::branch and FromResidual axioms absent from contracts.
  sorry

/-- **Spec theorem for `globset::GlobSetBuilder::new`**

Creates an empty `GlobSetBuilder`.
Claim: `exact`. -/
@[step]
theorem GlobSetBuilder.new_spec :
    GlobSetBuilder.new ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄ := by
  unfold GlobSetBuilder.new
  simp

/-- **Spec theorem for `globset::GlobSetBuilder::add`**

Appends `pat` in insertion order to the builder's pattern list when capacity
permits (`self.pats.length < Usize.max` in Aeneas's element-count model; note
that Rust additionally aborts if `new_cap * size_of::<Glob>() > isize::MAX`),
returning the identity backward continuation.
Claim: `conditional` on `h_cap` (`self.pats.length < Usize.max`). -/
@[step]
theorem GlobSetBuilder.add_spec (self : GlobSetBuilder) (pat : glob.Glob)
    (h_cap : self.pats.length < Usize.max) :
    GlobSetBuilder.add self pat ⦃ (res : GlobSetBuilder)
      (back : GlobSetBuilder → GlobSetBuilder) =>
      res.pats.val = self.pats.val ++ [pat] ∧ back = id ⦄ := by
  unfold GlobSetBuilder.add
  step as ⟨v, hv⟩
  exact ⟨hv, rfl⟩

/-- **Overflow path for `globset::GlobSetBuilder::add`**

In Aeneas's bounded `Vec` element-count model, pushing onto a full vector
(`self.pats.length = Usize.max`) fails with `.maximumSizeExceeded` (modeling
Rust's capacity-overflow abort; in Rust with non-ZST `Glob`, byte-size overflow
at `isize::MAX / size_of::<Glob>()` occurs earlier).
Claim: `conditional` on `h_full` (`self.pats.length = Usize.max`). -/
theorem GlobSetBuilder.add_overflow (self : GlobSetBuilder) (pat : glob.Glob)
    (h_full : self.pats.length = Usize.max) :
    GlobSetBuilder.add self pat = fail .maximumSizeExceeded := by
  let pats := self.pats
  have hlen : pats.val.length = Usize.max := by simpa [Vec.length] using h_full
  have h1 : ¬ (pats.val.length + 1 ≤ U32.max) := by scalar_tac
  have h2 : ¬ (pats.val.length + 1 ≤ Usize.max) := by scalar_tac
  show (do
    let v ← Vec.push pats pat
    ok (({ pats := v } : GlobSetBuilder), fun self1 => self1)) = fail .maximumSizeExceeded
  unfold Vec.push
  simp [h1, h2]

open core.slice.iter in
private theorem slice_iter_yields_drop {T : Type} (s : Slice T) :
    ∀ (rem k : Nat), k + rem = s.val.length →
      iterYields (IteratorSliceIter T) ⟨s, k⟩ (s.val.drop k)
  | 0, k, hk => by
    have hge : s.val.length ≤ k := by scalar_tac
    rw [List.drop_eq_nil_of_le hge]
    refine iterYields.nil (inst := IteratorSliceIter T) ⟨s, k⟩ ⟨s, k⟩ ?_
    simp only [IteratorSliceIter.next]
    have hnot : ¬ k < s.val.length := by scalar_tac
    simp [hnot]
  | n + 1, k, hk => by
    have hlt : k < s.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hlt]
    refine iterYields.cons (inst := IteratorSliceIter T) ⟨s, k⟩ ⟨s, k + 1⟩
      (s.val[k]'hlt) (s.val.drop (k + 1)) ?_ (slice_iter_yields_drop s n (k + 1) (by scalar_tac))
    simp only [IteratorSliceIter.next]
    have hlt' : k < s.len := by simp [Slice.len]; exact hlt
    simp only [hlt', ↓reduceDIte, WP.spec_ok]
    exact ⟨rfl, rfl⟩

private theorem iterYields_det {I Item : Type} {inst : Iterator I Item} {it : I}
    {xs ys : List Item}
    (hx : iterYields inst it xs) (hy : iterYields inst it ys) : xs = ys := by
  induction hx generalizing ys with
  | nil it it' hnext =>
    cases hy with
    | nil _ _ _ => rfl
    | cons _ _ y _ hnext' _ =>
      obtain ⟨⟨o1, _⟩, heq1, ho1, _⟩ := exists_ok_of_spec hnext
      obtain ⟨⟨o2, _⟩, heq2, ho2, _⟩ := exists_ok_of_spec hnext'
      rw [heq1] at heq2
      have hpair := ok_inj heq2
      have ho := congrArg Prod.fst hpair
      rw [ho1, ho2] at ho
      cases ho
  | cons it it' x xs hnext _ ih =>
    cases hy with
    | nil _ _ hnext' =>
      obtain ⟨⟨o1, _⟩, heq1, ho1, _⟩ := exists_ok_of_spec hnext
      obtain ⟨⟨o2, _⟩, heq2, ho2, _⟩ := exists_ok_of_spec hnext'
      rw [heq1] at heq2
      have hpair := ok_inj heq2
      have ho := congrArg Prod.fst hpair
      rw [ho1, ho2] at ho
      cases ho
    | cons _ it'' y ys hnext' hy' =>
      obtain ⟨⟨o1, n1⟩, heq1, ho1, hn1⟩ := exists_ok_of_spec hnext
      obtain ⟨⟨o2, n2⟩, heq2, ho2, hn2⟩ := exists_ok_of_spec hnext'
      rw [heq1] at heq2
      have hpair := ok_inj heq2
      have ho := congrArg Prod.fst hpair
      have hn := congrArg Prod.snd hpair
      rw [ho1, ho2] at ho
      cases ho
      rw [hn1, hn2] at hn
      subst hn
      rw [ih hy']

open Shared0T.Insts glob.Glob.Insts in
private theorem shared_as_ref_glob_forall (h_shared : SharedAsRefContract) :
    ∀ xs : List glob.Glob,
      List.Forall₂ (asRefReturns (CoreConvertAsRef CoreConvertAsRefGlob)) xs xs
  | [] => List.Forall₂.nil
  | g :: rest =>
    List.Forall₂.cons
      (by
        unfold asRefReturns
        change sharedAsRef CoreConvertAsRefGlob g ⦃ res => res = g ⦄
        rw [h_shared CoreConvertAsRefGlob g]
        simp [CoreConvertAsRefGlob.as_ref])
      (shared_as_ref_glob_forall h_shared rest)

/-- **Spec theorem for `globset::GlobSetBuilder::build`**

Compiles all patterns added to `self` in exact insertion order (delegating via
`Slice::iter` and `Shared0T.Insts.CoreConvertAsRef`, covered by
`SharedAsRefContract` inside `GlobSetBuildContracts`):
- When `self.pats.val = []`, ALWAYS returns `Ok` empty `GlobSet` (never `Err`).
- When non-empty and reached AC builds succeed (`acBuildsSucceedFor`), satisfies
  `globSetRegexOutcome eng self.pats.val specs result`.
Claim: `conditional` on `h_len`, `h_wf`, `h_valid`, `h_peek_adm`, `h_drop`,
`h_ac_ok`, and `h_deps`. -/
@[step]
theorem GlobSetBuilder.build_spec (self : GlobSetBuilder)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_len : 2 * vecLen self.pats ≤ isizeMaxNat)
    (h_wf : List.Forall₂ globWellFormed self.pats.val specs)
    (h_valid : ∀ p ∈ specs, tokensByteRegexValid p.1 p.2 = true)
    (h_peek_adm : ∀ it : SliceIter glob.Glob,
      iterYields (IteratorSliceIter glob.Glob) it self.pats.val →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) it self.pats.val)
    (h_drop : ∀ p : Peekable (SliceIter glob.Glob) glob.Glob,
      iterYields
        { next := CoreIterTraitsIteratorIterator.next (IteratorSliceIter glob.Glob) } p [] →
      dropAdmissible p)
    (h_ac_ok : acBuildsSucceedFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSetBuilder.build self
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if vecIsEmpty self.pats then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          globSetRegexOutcome eng self.pats.val specs result ⦄ := by
  unfold GlobSetBuilder.build
  open core.slice in simp only [Slice.iter, bind_ok]
  let s := Vec.deref self.pats
  let it0 : SliceIter glob.Glob := ⟨s, 0⟩
  have hs_val : s.val = self.pats.val := by simp [s, Vec.deref]
  have hyield0 : iterYields (IteratorSliceIter glob.Glob) it0 self.pats.val := by
    have h := slice_iter_yields_drop s s.val.length 0 (by simp)
    simpa [it0, hs_val] using h
  have hShared : SharedAsRefContract := h_deps.2.2.2.2.2.2.2.2.1
  open glob.Glob.Insts in
  have h_iter : intoIterGlobsSpec
      (IntoIterator.Blanket (IteratorSliceIter glob.Glob))
      (Shared0T.Insts.CoreConvertAsRef CoreConvertAsRefGlob)
      it0 self.pats.val specs := by
    refine ⟨h_len, h_wf, it0, self.pats.val, ?_, hyield0,
      shared_as_ref_glob_forall hShared self.pats.val⟩
    simp
  have h_peek' : ∀ (init : SliceIter glob.Glob) (raw : List glob.Glob),
      (IntoIterator.Blanket (IteratorSliceIter glob.Glob)).into_iter it0 = ok init →
      iterYields (IteratorSliceIter glob.Glob) init raw →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) init raw := by
    intro init raw hinit hraw
    have heq : init = it0 := (ok_inj hinit).symm
    subst heq
    have hreq : raw = self.pats.val := iterYields_det hraw hyield0
    subst hreq
    exact h_peek_adm it0 hyield0
  open glob.Glob.Insts in
  exact GlobSet.new_spec
    (IntoIterator.Blanket (IteratorSliceIter glob.Glob))
    (Shared0T.Insts.CoreConvertAsRef CoreConvertAsRefGlob)
    it0 self.pats.val specs eng h_iter h_peek' h_drop h_valid h_ac_ok h_deps

/-- **Panic path for `globset::GlobSetBuilder::build`**

When `self.pats` is non-empty and the first populated Aho-Corasick build derived
from `buildGlobSetBuckets specs` (`suffixes` before `prefixes`) fails
(`acBuildsFailFor`, disjoint from `acBuildsSucceedFor` via `acBuilds_disjoint`),
`GlobSetBuilder::build` panics via `.unwrap()`.
Claim: `conditional` on `h_nonempty`, `h_len`, `h_wf`, `h_peek_adm`, `h_drop`,
`h_ac_fail`, and `h_deps` (including `SharedAsRefContract`). -/
theorem GlobSetBuilder.build_aho_corasick_panic (self : GlobSetBuilder)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_nonempty : self.pats.val ≠ [])
    (h_len : 2 * vecLen self.pats ≤ isizeMaxNat)
    (h_wf : List.Forall₂ globWellFormed self.pats.val specs)
    (h_peek_adm : ∀ it : SliceIter glob.Glob,
      iterYields (IteratorSliceIter glob.Glob) it self.pats.val →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) it self.pats.val)
    (h_drop : ∀ p : Peekable (SliceIter glob.Glob) glob.Glob,
      iterYields
        { next := CoreIterTraitsIteratorIterator.next (IteratorSliceIter glob.Glob) } p [] →
      dropAdmissible p)
    (h_ac_fail : acBuildsFailFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSetBuilder.build self = fail .panic := by
  unfold GlobSetBuilder.build
  open core.slice in simp only [Slice.iter, bind_ok]
  let s := Vec.deref self.pats
  let it0 : SliceIter glob.Glob := ⟨s, 0⟩
  have hs_val : s.val = self.pats.val := by simp [s, Vec.deref]
  have hyield0 : iterYields (IteratorSliceIter glob.Glob) it0 self.pats.val := by
    have h := slice_iter_yields_drop s s.val.length 0 (by simp)
    simpa [it0, hs_val] using h
  have hShared : SharedAsRefContract := h_deps.2.2.2.2.2.2.2.2.1
  open glob.Glob.Insts in
  have h_iter : intoIterGlobsSpec
      (IntoIterator.Blanket (IteratorSliceIter glob.Glob))
      (Shared0T.Insts.CoreConvertAsRef CoreConvertAsRefGlob)
      it0 self.pats.val specs := by
    refine ⟨h_len, h_wf, it0, self.pats.val, ?_, hyield0,
      shared_as_ref_glob_forall hShared self.pats.val⟩
    simp
  have h_peek' : ∀ (init : SliceIter glob.Glob) (raw : List glob.Glob),
      (IntoIterator.Blanket (IteratorSliceIter glob.Glob)).into_iter it0 = ok init →
      iterYields (IteratorSliceIter glob.Glob) init raw →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) init raw := by
    intro init raw hinit hraw
    have heq : init = it0 := (ok_inj hinit).symm
    subst heq
    have hreq : raw = self.pats.val := iterYields_det hraw hyield0
    subst hreq
    exact h_peek_adm it0 hyield0
  open glob.Glob.Insts in
  exact GlobSet.new_aho_corasick_panic
    (IntoIterator.Blanket (IteratorSliceIter glob.Glob))
    (Shared0T.Insts.CoreConvertAsRef CoreConvertAsRefGlob)
    it0 self.pats.val specs eng h_iter h_nonempty h_peek' h_drop h_ac_fail h_deps

end globset
