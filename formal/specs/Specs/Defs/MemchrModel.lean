import Aeneas

/-!
# Aeneas-Only Shared Byte-Search & ASCII Models (`Specs.Defs.MemchrModel`)

Extraction-independent pure models and concrete 0-`sorry` returning witnesses
for `memchr`-style forward search (`memchr`), reverse search (`memrchr`),
exact byte counting (`memchr_iter::count`), and 7-bit ASCII classification.
Importing only `Aeneas` allows any consumer crate to share these definitions
without triggering cross-crate extraction collisions.
-/

open Aeneas Aeneas.Std Result

namespace Specs.Memchr

/-- Whether a byte is 7-bit ASCII (`< 128`). -/
def isAsciiByte (b : U8) : Bool :=
  b.val < 128

/-- First index of `needle` in `xs`, or `none` if absent. -/
def findByteIdx (needle : U8) : List U8 → Option Nat
  | [] => none
  | b :: rest =>
    if b = needle then some 0
    else (findByteIdx needle rest).map (· + 1)

/-- Last (greatest) index of `needle` in `xs`, or `none` if absent. -/
def findByteLastIdx (needle : U8) : List U8 → Option Nat
  | [] => none
  | b :: rest =>
    match findByteLastIdx needle rest with
    | some k => some (k + 1)
    | none => if b = needle then some 0 else none

/-- Exact number of occurrences of `needle` in `xs`. -/
def countByte (needle : U8) (xs : List U8) : Nat :=
  (xs.filter (fun b => b == needle)).length

theorem countByte_le_length (needle : U8) (xs : List U8) :
    countByte needle xs ≤ xs.length := by
  unfold countByte
  exact List.length_filter_le _ _

theorem findByteIdx_none_iff (needle : U8) :
    ∀ xs : List U8,
      findByteIdx needle xs = none ↔ ∀ i, i < xs.length → xs[i]! ≠ needle := by
  intro xs
  induction xs with
  | nil => simp [findByteIdx]
  | cons b rest ih =>
    simp only [findByteIdx]
    by_cases h : b = needle
    · subst h
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
      refine ⟨0, by simp, by simp⟩
    · simp only [h, ↓reduceIte, Option.map_eq_none_iff, ih]
      constructor
      · intro hrest i hi
        cases i with
        | zero => simpa using h
        | succ j =>
          have hj : j < rest.length := by
            simp only [List.length_cons] at hi
            exact Nat.lt_of_succ_lt_succ hi
          simpa using hrest j hj
      · intro hall j hj
        have hsucc : j + 1 < (b :: rest).length := Nat.succ_lt_succ hj
        simpa using hall (j + 1) hsucc

theorem findByteIdx_some_iff (needle : U8) :
    ∀ (xs : List U8) (k : Nat),
      findByteIdx needle xs = some k ↔
        (k < xs.length ∧ xs[k]! = needle ∧ ∀ j, j < k → xs[j]! ≠ needle) := by
  intro xs
  induction xs with
  | nil =>
    intro k
    simp [findByteIdx]
  | cons b rest ih =>
    intro k
    simp only [findByteIdx]
    by_cases h : b = needle
    · subst h
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.zero_lt_succ _, by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨_, _, hprev⟩
        cases k with
        | zero => rfl
        | succ j =>
          have h0 := hprev 0 (Nat.zero_lt_succ j)
          simp at h0
    · simp only [h, ↓reduceIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have ⟨hmlt, hmeq, hmprev⟩ := (ih m).mp hm
        refine ⟨Nat.succ_lt_succ hmlt, by simpa using hmeq, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using h
        | succ j' => simpa using hmprev j' (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hklt, hkeq, hkprev⟩
        cases k with
        | zero =>
          simp at hkeq
          exact absurd hkeq h
        | succ m =>
          refine ⟨m, (ih m).mpr ⟨Nat.lt_of_succ_lt_succ hklt, by simpa using hkeq, ?_⟩, rfl⟩
          intro j hj
          simpa using hkprev (j + 1) (Nat.succ_lt_succ hj)

theorem findByteLastIdx_none_iff (needle : U8) :
    ∀ xs : List U8,
      findByteLastIdx needle xs = none ↔ ∀ i, i < xs.length → xs[i]! ≠ needle := by
  intro xs
  induction xs with
  | nil => simp [findByteLastIdx]
  | cons b rest ih =>
    simp only [findByteLastIdx]
    cases hrest : findByteLastIdx needle rest with
    | some k =>
      simp only [reduceCtorEq, false_iff, not_forall]
      have hne : ¬ (∀ i, i < rest.length → rest[i]! ≠ needle) := by
        intro hall
        have := (ih.mpr hall)
        rw [hrest] at this
        cases this
      rcases Classical.not_forall.mp hne with ⟨i, hi⟩
      have ⟨hlt, hneq⟩ := Classical.not_imp.mp hi
      refine ⟨i + 1, Nat.succ_lt_succ hlt, ?_⟩
      simpa using hneq
    | none =>
      have hall := ih.mp hrest
      by_cases h : b = needle
      · subst h
        simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
        exact ⟨0, by simp, by simp⟩
      · simp only [h, ↓reduceIte, true_iff]
        intro i hi
        cases i with
        | zero => simpa using h
        | succ j =>
          have hj : j < rest.length := by
            simp only [List.length_cons] at hi
            exact Nat.lt_of_succ_lt_succ hi
          simpa using hall j hj

theorem findByteLastIdx_some_iff (needle : U8) :
    ∀ (xs : List U8) (k : Nat),
      findByteLastIdx needle xs = some k ↔
        (k < xs.length ∧ xs[k]! = needle ∧ ∀ j, k < j → j < xs.length → xs[j]! ≠ needle) := by
  intro xs
  induction xs with
  | nil =>
    intro k
    simp [findByteLastIdx]
  | cons b rest ih =>
    intro k
    simp only [findByteLastIdx]
    cases hrest : findByteLastIdx needle rest with
    | some m =>
      have ⟨hmlt, hmeq, hmgt⟩ := (ih m).mp hrest
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨Nat.succ_lt_succ hmlt, by simpa using hmeq, ?_⟩
        intro j hgt hjlt
        cases j with
        | zero => exact absurd hgt (Nat.not_lt_zero _)
        | succ j' =>
          have hj1 : m < j' := Nat.lt_of_succ_lt_succ hgt
          have hj2 : j' < rest.length := Nat.lt_of_succ_lt_succ hjlt
          simpa using hmgt j' hj1 hj2
      · rintro ⟨hklt, hkeq, hkgt⟩
        cases k with
        | zero =>
          have hcontra := hkgt (m + 1) (Nat.zero_lt_succ m) (Nat.succ_lt_succ hmlt)
          exact absurd hmeq (by simpa using hcontra)
        | succ k' =>
          have hkeq' : k' = m := by
            by_cases hlt : k' < m
            · have hcontra := hkgt (m + 1) (Nat.succ_lt_succ hlt) (Nat.succ_lt_succ hmlt)
              exact absurd hmeq (by simpa using hcontra)
            · by_cases hgt : m < k'
              · have hklt' : k' < rest.length := Nat.lt_of_succ_lt_succ hklt
                have hcontra := hmgt k' hgt hklt'
                exact absurd (by simpa using hkeq) hcontra
              · scalar_tac
          subst hkeq'; rfl
    | none =>
      have hall := (findByteLastIdx_none_iff needle rest).mp hrest
      by_cases h : b = needle
      · subst h
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨Nat.zero_lt_succ _, by simp, ?_⟩
          intro j hgt hjlt
          cases j with
          | zero => exact absurd hgt (Nat.not_lt_zero _)
          | succ j' => simpa using hall j' (Nat.lt_of_succ_lt_succ hjlt)
        · rintro ⟨hklt, hkeq, _⟩
          cases k with
          | zero => rfl
          | succ k' =>
            have hcontra := hall k' (Nat.lt_of_succ_lt_succ hklt)
            exact absurd (by simpa using hkeq) hcontra
      · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hklt, hkeq, _⟩
        cases k with
        | zero =>
          exact absurd (by simpa using hkeq) h
        | succ k' =>
          have hcontra := hall k' (Nat.lt_of_succ_lt_succ hklt)
          exact absurd (by simpa using hkeq) hcontra

/-- Parameterized specification of `memchr::memchr`: returns `none` iff
`needle` does not occur in `haystack`, and `some idx` with `idx.val = k` iff
`k` is the least index of `needle` in `haystack`. -/
def MemchrModel (fn : U8 → Slice U8 → Result (Option Usize)) : Prop :=
  ∀ (needle : U8) (haystack : Slice U8),
    fn needle haystack ⦃ (res : Option Usize) =>
      match findByteIdx needle haystack.val, res with
      | none, none => True
      | some k, some idx => idx.val = k
      | _, _ => False ⦄

/-- Parameterized specification of `memchr::memrchr`: returns `none` iff
`needle` does not occur in `haystack`, and `some idx` with `idx.val = k` iff
`k` is the greatest index of `needle` in `haystack`. -/
def MemrchrModel (fn : U8 → Slice U8 → Result (Option Usize)) : Prop :=
  ∀ (needle : U8) (haystack : Slice U8),
    fn needle haystack ⦃ (res : Option Usize) =>
      match findByteLastIdx needle haystack.val, res with
      | none, none => True
      | some k, some idx => idx.val = k
      | _, _ => False ⦄

/-- Parameterized specification of `memchr_iter(needle, haystack).count()`:
returns the exact occurrence count `countByte needle haystack.val`. -/
def MemchrCountModel (It : Type)
    (mkIter : U8 → Slice U8 → Result It)
    (countFn : It → Result Usize) : Prop :=
  ∀ (needle : U8) (haystack : Slice U8),
    mkIter needle haystack ⦃ (it : It) =>
      countFn it ⦃ (n : Usize) => n.val = countByte needle haystack.val ⦄ ⦄

/-- Concrete 0-`sorry` returning witness realizing forward `MemchrModel`,
reverse `MemrchrModel`, and exact `MemchrCountModel` on actual `Slice U8`
arguments simultaneously. -/
theorem memchrFull_witness :
    ∃ (fwdFn revFn : U8 → Slice U8 → Result (Option Usize))
      (It : Type) (mkIter : U8 → Slice U8 → Result It)
      (countFn : It → Result Usize),
      MemchrModel fwdFn ∧
      MemrchrModel revFn ∧
      MemchrCountModel It mkIter countFn ∧
      findByteIdx 10#u8 [97#u8, 10#u8, 98#u8] = some 1 ∧
      findByteIdx 10#u8 [97#u8, 98#u8] = none ∧
      findByteLastIdx 10#u8 [97#u8, 10#u8] = some 1 ∧
      countByte 10#u8 [10#u8, 97#u8, 10#u8] = 2 := by
  let fwdFn : U8 → Slice U8 → Result (Option Usize) := fun needle haystack =>
    match h : findByteIdx needle haystack.val with
    | none => ok none
    | some k =>
      have hk : k < haystack.val.length :=
        ((findByteIdx_some_iff needle haystack.val k).mp h).1
      have hlt : k < 2 ^ System.Platform.numBits := by
        have := haystack.property
        scalar_tac
      ok (some (UScalar.ofNatCore k hlt))
  let revFn : U8 → Slice U8 → Result (Option Usize) := fun needle haystack =>
    match h : findByteLastIdx needle haystack.val with
    | none => ok none
    | some k =>
      have hk : k < haystack.val.length :=
        ((findByteLastIdx_some_iff needle haystack.val k).mp h).1
      have hlt : k < 2 ^ System.Platform.numBits := by
        have := haystack.property
        scalar_tac
      ok (some (UScalar.ofNatCore k hlt))
  let mkIter : U8 → Slice U8 → Result (U8 × Slice U8) := fun needle haystack =>
    ok (needle, haystack)
  let countFn : (U8 × Slice U8) → Result Usize := fun p =>
    have hc : countByte p.1 p.2.val ≤ p.2.val.length := countByte_le_length p.1 p.2.val
    have hlt : countByte p.1 p.2.val < 2 ^ System.Platform.numBits := by
      have := p.2.property
      scalar_tac
    ok (UScalar.ofNatCore (countByte p.1 p.2.val) hlt)
  refine ⟨fwdFn, revFn, U8 × Slice U8, mkIter, countFn, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide⟩
  · intro needle haystack
    simp only [fwdFn]
    split
    · rename_i h; simp [h]
    · rename_i k h; simp [h]
  · intro needle haystack
    simp only [revFn]
    split
    · rename_i h; simp [h]
    · rename_i k h; simp [h]
  · intro needle haystack
    simp [mkIter, countFn]

/-- Concrete 0-`sorry` returning witness for forward `MemchrModel` (projected
directly from `memchrFull_witness`). -/
theorem memchrModel_witness :
    ∃ fn : U8 → Slice U8 → Result (Option Usize),
      MemchrModel fn ∧
      findByteIdx 10#u8 [97#u8, 10#u8, 98#u8] = some 1 ∧
      findByteIdx 10#u8 [97#u8, 98#u8] = none := by
  obtain ⟨fwdFn, _, _, _, _, hfwd, _, _, h1, h2, _, _⟩ := memchrFull_witness
  exact ⟨fwdFn, hfwd, h1, h2⟩

end Specs.Memchr
