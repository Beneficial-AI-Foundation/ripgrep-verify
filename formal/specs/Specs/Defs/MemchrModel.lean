import Aeneas

/-!
# Aeneas-Only Shared Byte-Search & ASCII Models (`Specs.Defs.MemchrModel`)

Extraction-independent pure models and concrete 0-`sorry` returning witness
for `memchr`-style first-byte search and 7-bit ASCII classification. Importing
only `Aeneas` allows any consumer crate to share `findByteIdx`, `MemchrModel`,
and `memchrModel_witness` without triggering cross-crate extraction collisions.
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

/-- Concrete 0-`sorry` returning witness proving `MemchrModel` is inhabited on
an explicit non-empty domain (impossible for `fun _ _ => fail .panic`). -/
theorem memchrModel_witness :
    ∃ fn : U8 → Slice U8 → Result (Option Usize),
      MemchrModel fn ∧
      findByteIdx 10#u8 [97#u8, 10#u8, 98#u8] = some 1 ∧
      findByteIdx 10#u8 [97#u8, 98#u8] = none := by
  let model : U8 → Slice U8 → Result (Option Usize) := fun needle haystack =>
    match h : findByteIdx needle haystack.val with
    | none => ok none
    | some k =>
      have hk : k < haystack.val.length :=
        ((findByteIdx_some_iff needle haystack.val k).mp h).1
      have hlt : k < 2 ^ System.Platform.numBits := by
        have := haystack.property
        scalar_tac
      ok (some (UScalar.ofNatCore k hlt))
  refine ⟨model, fun needle haystack => ?_, by decide, by decide⟩
  simp only [model]
  split
  · rename_i h; simp [h]
  · rename_i k h; simp [h]

end Specs.Memchr
