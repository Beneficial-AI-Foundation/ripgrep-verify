import Aeneas
import Ripgrep.Extraction.GrepMatcher.GrepMatcher

/-!
# Shared External Boundary Contracts (`Specs.Defs.ExternalContracts`)

Triple-shaped contracts and concrete returning witnesses for external Rust
library functions left as axioms by Aeneas extraction.

Each zero-parameter `Prop` tied to a recorded external boundary cites its exact
record id in backticks (one record per `Prop`):
- `GrepMatcherMemchrContract` (`ext-grep_matcher-memchr_1`)
- `GrepMatcherVecExtendU8Contract` (`ext-grep_matcher-alloc`)
- `GrepMatcherCoreContract` (`ext-grep_matcher-core`)
- `GrepMatcherStrIndexRangeContract` (`ext-grep_matcher-Str`)
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function Aeneas.Std.core.ops.range

namespace Specs.External

/-- Subslice of a list over the half-open interval `[s, e)`, delegating directly
to Aeneas's `List.slice`. -/
abbrev sliceRange {α : Type u} (xs : List α) (s e : Nat) : List α :=
  List.slice s e xs

/-- Whether a byte is 7-bit ASCII (`< 128`). -/
def isAsciiByte (b : U8) : Bool :=
  b.val < 128

/-- Whether byte offset `i` is a UTF-8 character boundary of `s`
(i.e. `0`, `s.length`, or not pointing at a continuation byte `10xxxxxx`). -/
def isUtf8Boundary (s : Str) (i : Nat) : Prop :=
  i = 0 ∨ i = s.val.length ∨ (i < s.val.length ∧ (s.val[i]!.val / 64) ≠ 2)

/-- First index of `byte` in a byte list, or `none` if absent. -/
def findByteIdx (byte : U8) : List U8 → Option Nat
  | [] => none
  | b :: rest =>
    if b = byte then some 0
    else (findByteIdx byte rest).map (· + 1)

theorem findByteIdx_none_iff (byte : U8) :
    ∀ (xs : List U8),
      findByteIdx byte xs = none ↔ ∀ i, i < xs.length → xs[i]! ≠ byte := by
  intro xs
  induction xs with
  | nil =>
    simp [findByteIdx]
  | cons b rest ih =>
    simp only [findByteIdx]
    by_cases h : b = byte
    · subst h
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
      refine ⟨0, by simp, ?_⟩
      simp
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

theorem findByteIdx_some_iff (byte : U8) :
    ∀ (xs : List U8) (k : Nat),
      findByteIdx byte xs = some k ↔
        (k < xs.length ∧ xs[k]! = byte ∧ ∀ j, j < k → xs[j]! ≠ byte) := by
  intro xs
  induction xs with
  | nil =>
    intro k
    simp [findByteIdx]
  | cons b rest ih =>
    intro k
    simp only [findByteIdx]
    by_cases h : b = byte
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
        | succ j' =>
          simpa using hmprev j' (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hklt, hkeq, hkprev⟩
        cases k with
        | zero =>
          simp at hkeq
          exact absurd hkeq h
        | succ m =>
          refine ⟨m, (ih m).mpr ⟨Nat.lt_of_succ_lt_succ hklt, by simpa using hkeq, ?_⟩, rfl⟩
          intro j hj
          simpa using hkprev (j + 1) (Nat.succ_lt_succ hj)

/-- Accumulate ASCII decimal digits into a natural number via standard `List.foldlM`. -/
def parseAsciiDigitsAux (bs : List U8) (acc : Nat) : Option Nat :=
  bs.foldlM
    (fun a b => if 48 ≤ b.val ∧ b.val ≤ 57 then some (a * 10 + (b.val - 48)) else none)
    acc

/-- Parse ASCII bytes as a Rust `u32` (optional leading `'+'`, at least one
ASCII digit, value `≤ U32.max`), returning the parsed natural number. -/
def parseAsciiU32Nat (bs : List U8) : Option Nat :=
  let digits := match bs with
    | b :: rest => if b.val = 43 then rest else bs
    | [] => []
  match digits with
  | [] => none
  | _ => (parseAsciiDigitsAux digits 0).filter (fun n => decide (n ≤ U32.max))

theorem parseAsciiU32Nat_le_max (bs : List U8) (n : Nat)
    (h : parseAsciiU32Nat bs = some n) : n ≤ U32.max := by
  unfold parseAsciiU32Nat at h
  generalize hdigits :
    (match bs with | b :: rest => if b.val = 43 then rest else bs | [] => []) = d
  rw [hdigits] at h
  cases d with
  | nil => simp at h
  | cons x xs =>
    dsimp only at h
    cases hd : parseAsciiDigitsAux (x :: xs) 0 with
    | none => simp [hd] at h
    | some m =>
      simp only [hd, Option.filter] at h
      split at h
      · rename_i hle
        cases h
        exact of_decide_eq_true hle
      · simp at h

/-! ## `memchr` contract (`ext-grep_matcher-memchr_1`) -/

/-- Triple-shaped contract for a single-byte search `memchr(byte, slice)`. -/
def MemchrContract (f : U8 → Slice U8 → Result (Option Usize)) : Prop :=
  ∀ (byte : U8) (slice : Slice U8),
    f byte slice ⦃ (res : Option Usize) =>
      match res with
      | none => ∀ i, i < slice.val.length → slice.val[i]! ≠ byte
      | some idx =>
        idx.val < slice.val.length ∧
        slice.val[idx.val]! = byte ∧
        ∀ j, j < idx.val → slice.val[j]! ≠ byte ⦄

/-- Concrete returning witness proving `MemchrContract` has an inhabited domain
and returns on every input. -/
theorem memchrContract_witness :
    ∃ f, MemchrContract f ∧
      ∃ (byte : U8) (slice : Slice U8), byte = 36#u8 ∧ slice.val = [36#u8] := by
  refine ⟨fun byte slice =>
    match h : findByteIdx byte slice.val with
    | none => ok none
    | some k =>
      have hk : k < 2 ^ UScalarTy.Usize.numBits := by
        have hlt := ((findByteIdx_some_iff byte slice.val k).mp h).1
        have hle := slice.property
        scalar_tac
      ok (some (UScalar.ofNatCore k hk)), ?_,
    ⟨36#u8, Slice.from [36#u8] (by scalar_tac), rfl, rfl⟩⟩
  intro byte slice
  dsimp only
  split
  · rename_i h
    simp only [WP.spec_ok]
    exact (findByteIdx_none_iff byte slice.val).mp h
  · rename_i k h
    simp only [WP.spec_ok, UScalar.ofNatCore_val_eq]
    exact (findByteIdx_some_iff byte slice.val k).mp h

open grep_matcher.memchr_1 in
/-- External contract for `memchr_1.memchr.memchr` (`ext-grep_matcher-memchr_1`):
returns the smallest byte index matching `byte`, or `none` if absent. -/
def GrepMatcherMemchrContract : Prop :=
  MemchrContract memchr.memchr

/-! ## `Vec::extend` over `&[u8]` contract (`ext-grep_matcher-alloc`) -/

/-- Proof that Rust's `isize::MAX` byte allocation bound fits in `Usize.max`. -/
theorem isize_max_toNat_le_usize_max : Isize.max.toNat ≤ Usize.max := by
  have h1 : (Isize.max : Int) ≤ (Usize.max : Int) := by
    simp only [Isize.max, Usize.max]
    have hpow : 2 ^ (System.Platform.numBits - 1) ≤ 2 ^ System.Platform.numBits :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    scalar_tac
  have h2 := Int.toNat_le_toNat h1
  simpa using h2

/-- Triple-shaped contract for extending a `Vec U8` with a `Slice U8`, restricted
to Rust's `isize::MAX` byte-allocation ceiling (`Isize.max`, modeling successful
allocation within representable Rust vector sizes). -/
def VecExtendSliceU8Contract (f : Vec U8 → Slice U8 → Result (Vec U8)) : Prop :=
  ∀ (dst : Vec U8) (src : Slice U8),
    dst.val.length + src.val.length ≤ Isize.max.toNat →
    f dst src ⦃ (dst' : Vec U8) => dst'.val = dst.val ++ src.val ⦄

/-- Concrete returning witness proving `VecExtendSliceU8Contract` has an
inhabited domain and returns on every valid input. -/
theorem vecExtendSliceU8Contract_witness :
    ∃ f, VecExtendSliceU8Contract f ∧
      ∃ (dst : Vec U8) (src : Slice U8),
        dst.val.length + src.val.length ≤ Isize.max.toNat := by
  refine ⟨fun dst src =>
    if h : dst.val.length + src.val.length ≤ Isize.max.toNat then
      have hu : (dst.val ++ src.val).length ≤ Usize.max := by
        rw [List.length_append]
        exact Nat.le_trans h isize_max_toNat_le_usize_max
      ok (Vec.from (dst.val ++ src.val) hu)
    else
      fail .panic, ?_, ?_⟩
  · intro dst src h
    simp [h]
  · refine ⟨Vec.from [] (Nat.zero_le _), Slice.from [65#u8] (by scalar_tac), ?_⟩
    simp only [Vec.from_val, Slice.from_val, List.length_nil, List.length_singleton]
    have h1 : (1 : Int) ≤ Isize.max := by scalar_tac
    have h2 := Int.toNat_le_toNat h1
    simpa using h2

open grep_matcher.alloc.vec.Vec.Insts in
/-- External contract for `Vec::extend<&[u8]>` (`ext-grep_matcher-alloc`):
appends all bytes of `src` to `dst` when the combined length fits in
`isize::MAX` (`Isize.max`, Rust's `Vec<u8>` allocation ceiling). -/
def GrepMatcherVecExtendU8Contract : Prop :=
  VecExtendSliceU8Contract (fun dst src =>
    CoreIterTraitsCollectExtendSharedAT.extend
      alloc.alloc.Global core.marker.CopyU8
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8)
      dst src)

/-! ## `u32::from_str` / `str::parse::<u32>` contract -/

/-- Triple-shaped contract for parsing a UTF-8 `Str` as a `U32`. -/
def U32FromStrContract {Err : Type}
    (f : Str → Result (core.result.Result U32 Err)) : Prop :=
  ∀ (s : Str),
    f s ⦃ (res : core.result.Result U32 Err) =>
      match res with
      | .Ok n => parseAsciiU32Nat s.val = some n.val
      | .Err _ => parseAsciiU32Nat s.val = none ⦄

/-- Concrete returning witness proving `U32FromStrContract` has an inhabited
domain (both valid and invalid inputs) and returns on every input. -/
theorem u32FromStrContract_witness :
    ∃ (f : Str → Result (core.result.Result U32 Unit)),
      U32FromStrContract f ∧
      ∃ (sOk sErr : Str),
        parseAsciiU32Nat sOk.val = some 42 ∧ parseAsciiU32Nat sErr.val = none := by
  refine ⟨fun s =>
    match h : parseAsciiU32Nat s.val with
    | some n =>
      have hn : n < 2 ^ UScalarTy.U32.numBits := by
        have hle := parseAsciiU32Nat_le_max s.val n h
        scalar_tac
      ok (.Ok (UScalar.ofNatCore n hn))
    | none => ok (.Err ()), ?_, ?_⟩
  · intro s
    dsimp only
    split
    · rename_i n h
      simp [h]
    · rename_i h
      simp [h]
  · refine ⟨Slice.from [52#u8, 50#u8] (by scalar_tac), Slice.from [] (Nat.zero_le _), ?_, ?_⟩
    · have h42 : 42 ≤ U32.max := by scalar_tac
      simp [parseAsciiU32Nat, parseAsciiDigitsAux, h42]
    · simp [parseAsciiU32Nat]

/-! ## `core` helper contracts bundled under `ext-grep_matcher-core` -/

/-- Triple-shaped contract for `core::slice::last` at `U8`. -/
def SliceLastU8Contract (f : Slice U8 → Result (Option U8)) : Prop :=
  ∀ (s : Slice U8), f s ⦃ (res : Option U8) => res = s.val.getLast? ⦄

/-- Triple-shaped contract for `core::slice::from_ref` at `U8`. -/
def SliceFromRefU8Contract (f : U8 → Result (Slice U8)) : Prop :=
  ∀ (x : U8), f x ⦃ (s : Slice U8) => s.val = [x] ⦄

/-- Triple-shaped contract for `core::option::Option::map_or` specialized to
`U8 → Bool` closures used by `grep_matcher`. -/
def OptionMapOrU8BoolContract {F : Type}
    (fnInst : FnOnce F U8 Bool)
    (f : Option U8 → Bool → F → Result Bool) : Prop :=
  ∀ (o : Option U8) (d : Bool) (cb : F) (P : Bool → Prop),
    (match o with
     | none => P d
     | some x => fnInst.call_once cb x ⦃ (r : Bool) => P r ⦄) →
    f o d cb ⦃ (r : Bool) => P r ⦄

/-- Triple-shaped contract for `PartialEq::eq` on `Option Usize`. -/
def OptionEqUsizeContract (f : Option Usize → Option Usize → Result Bool) : Prop :=
  ∀ (a b : Option Usize), f a b ⦃ (r : Bool) => r = decide (a = b) ⦄

/-- Triple-shaped contract for `core::str::from_utf8` on ASCII byte slices. -/
def FromUtf8AsciiContract {Err : Type}
    (f : Slice U8 → Result (core.result.Result Str Err)) : Prop :=
  ∀ (s : Slice U8),
    (∀ b ∈ s.val, isAsciiByte b = true) →
    f s ⦃ (res : core.result.Result Str Err) =>
      match res with
      | .Ok st => st = s
      | .Err _ => False ⦄

/-- Combined parameterized model for all six reached `core.*` stdlib operations
in `grep_matcher` (`Slice.last`, `raw.from_ref`, `Option.map_or`,
`Option.eq`, `from_utf8`, `Str.parse<u32>`). -/
def GrepMatcherCoreOpsModel {Utf8Err ParseErr : Type}
    (lastFn : Slice U8 → Result (Option U8))
    (fromRefFn : U8 → Result (Slice U8))
    (mapOrFn : ∀ {F : Type}, FnOnce F U8 Bool → Option U8 → Bool → F → Result Bool)
    (optEqFn : Option Usize → Option Usize → Result Bool)
    (utf8Fn : Slice U8 → Result (core.result.Result Str Utf8Err))
    (parseFn : Str → Result (core.result.Result U32 ParseErr)) : Prop :=
  SliceLastU8Contract lastFn ∧
  SliceFromRefU8Contract fromRefFn ∧
  (∀ {F : Type} (fnInst : FnOnce F U8 Bool), OptionMapOrU8BoolContract fnInst (mapOrFn fnInst)) ∧
  OptionEqUsizeContract optEqFn ∧
  FromUtf8AsciiContract utf8Fn ∧
  U32FromStrContract parseFn

/-- Joint returning witness proving all six `GrepMatcherCoreOpsModel` contracts
hold simultaneously on concrete inhabited inputs (including both `none` and
`some` branches for `Option.map_or`, non-empty ASCII slices, and valid/invalid
`u32` parses). -/
theorem grepMatcherCoreContract_witness :
    ∃ (lastFn : Slice U8 → Result (Option U8))
      (fromRefFn : U8 → Result (Slice U8))
      (mapOrFn : ∀ {F : Type}, FnOnce F U8 Bool → Option U8 → Bool → F → Result Bool)
      (optEqFn : Option Usize → Option Usize → Result Bool)
      (utf8Fn : Slice U8 → Result (core.result.Result Str Unit))
      (parseFn : Str → Result (core.result.Result U32 Unit)),
      GrepMatcherCoreOpsModel lastFn fromRefFn mapOrFn optEqFn utf8Fn parseFn ∧
      ∃ (fnInst : FnOnce Unit U8 Bool) (s : Slice U8),
        (∀ b ∈ s.val, isAsciiByte b = true) ∧
        fnInst.call_once () 10#u8 = ok true ∧
        mapOrFn fnInst none false () = ok false ∧
        mapOrFn fnInst (some 10#u8) false () = ok true := by
  let lastFn : Slice U8 → Result (Option U8) := fun s => ok s.val.getLast?
  let fromRefFn : U8 → Result (Slice U8) := fun x =>
    ok (Slice.from [x] (by simp only [List.length_singleton]; scalar_tac))
  let mapOrFn : ∀ {F : Type}, FnOnce F U8 Bool → Option U8 → Bool → F → Result Bool :=
    fun fnInst o d cb => match o with | none => ok d | some x => fnInst.call_once cb x
  let optEqFn : Option Usize → Option Usize → Result Bool := fun a b => ok (decide (a = b))
  let utf8Fn : Slice U8 → Result (core.result.Result Str Unit) := fun s => ok (.Ok s)
  let parseFn : Str → Result (core.result.Result U32 Unit) := fun s =>
    match h : parseAsciiU32Nat s.val with
    | some n =>
      have hn : n < 2 ^ UScalarTy.U32.numBits := by
        have hle := parseAsciiU32Nat_le_max s.val n h
        scalar_tac
      ok (.Ok (UScalar.ofNatCore n hn))
    | none => ok (.Err ())
  let eq10 : FnOnce Unit U8 Bool := { call_once := fun _ b => ok (decide (b = 10#u8)) }
  let sAscii : Slice U8 := Slice.from [49#u8] (by scalar_tac)
  refine ⟨lastFn, fromRefFn, mapOrFn, optEqFn, utf8Fn, parseFn, ?_, eq10, sAscii, ?_, ?_, rfl, ?_⟩
  · refine ⟨fun _ => by simp [lastFn], fun _ => by simp [fromRefFn], ?_,
      fun _ _ => by simp [optEqFn], fun _ _ => by simp [utf8Fn]; rfl, ?_⟩
    · intro F fnInst o d cb P h
      cases o with
      | none => simpa [mapOrFn] using h
      | some x => exact h
    · intro s
      dsimp only [parseFn]
      split
      · rename_i n h
        simp [h]
      · rename_i h
        simp [h]
  · intro b hb
    simp [sAscii, isAsciiByte] at hb ⊢
    subst hb
    decide
  · simp [eq10]
  · simp [mapOrFn, eq10]

open grep_matcher.core grep_matcher.core.slice grep_matcher.core.str in
open grep_matcher.core.option.Option.Insts grep_matcher.U32.Insts in
/-- External contract bundling all six reached `core.*` stdlib operations in
`grep_matcher` (`ext-grep_matcher-core`): `Slice.last`, `raw.from_ref`,
`Option.map_or` (at `U8`/`Bool`), `Option<usize>::eq`, `converts.from_utf8`
(on ASCII slices), and `Str.parse::<u32>`. -/
def GrepMatcherCoreContract : Prop :=
  GrepMatcherCoreOpsModel
    Slice.last
    raw.from_ref
    (fun fnInst => option.Option.map_or fnInst)
    (CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize)
    converts.from_utf8
    (Str.parse CoreStrTraitsFromStrParseIntError)

/-! ## `str::index<Range<usize>>` contract (`ext-grep_matcher-Str`) -/

/-- Full specification predicate for a valid `str` range slice `[r.start, r.end)`. -/
def StrRangeValid (s : Str) (r : Range Usize) : Prop :=
  r.start.val ≤ r.end.val ∧
  r.end.val ≤ s.val.length ∧
  isUtf8Boundary s r.start.val ∧
  isUtf8Boundary s r.end.val

/-- Triple-and-panic contract for `str::index<Range<usize>>`: returns the exact
byte subslice on valid UTF-8 character boundaries and panics (`fail .panic`) on
any out-of-bounds, reversed, or non-character-boundary range. -/
def StrIndexRangeContract (f : Str → Range Usize → Result Str) : Prop :=
  (∀ (s : Str) (r : Range Usize),
    StrRangeValid s r →
    f s r ⦃ (sub : Str) => sub.val = sliceRange s.val r.start.val r.end.val ⦄) ∧
  (∀ (s : Str) (r : Range Usize),
    ¬ StrRangeValid s r →
    f s r = fail .panic)

/-- Concrete returning witness for `StrIndexRangeContract` proving both an
inhabited valid call and an inhabited invalid-boundary panic call. -/
theorem strIndexRangeContract_witness :
    ∃ f, StrIndexRangeContract f ∧
      (∃ (s : Str) (r : Range Usize), StrRangeValid s r) ∧
      (∃ (s : Str) (r : Range Usize), ¬ StrRangeValid s r) := by
  classical
  let f : Str → Range Usize → Result Str := fun s r =>
    if h : StrRangeValid s r then
      have hlen : (sliceRange s.val r.start.val r.end.val).length ≤ Usize.max := by
        have hle := List.slice_length_le r.start.val r.end.val s.val
        exact Nat.le_trans hle s.property
      ok (Slice.from (sliceRange s.val r.start.val r.end.val) hlen)
    else
      fail .panic
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s r h
    dsimp only [f]
    unfold Str at *
    simp only [h, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  · intro s r h
    dsimp only [f]
    simp only [h, ↓reduceDIte]
  · refine ⟨Slice.from [] (Nat.zero_le _), { start := 0#usize, «end» := 0#usize },
      Nat.le_refl 0, Nat.le_refl 0, Or.inl rfl, Or.inl rfl⟩
  · refine ⟨Slice.from [] (Nat.zero_le _), { start := 0#usize, «end» := 1#usize }, ?_⟩
    intro h
    have hle := h.2.1
    simp at hle

open grep_matcher.Str.Insts in
open grep_matcher.core.ops.range.RangeUsize.Insts in
/-- External contract for `str::index<Range<usize>>` (`ext-grep_matcher-Str`):
slices valid UTF-8 character-boundary ranges and panics on invalid or
out-of-bounds ranges. -/
def GrepMatcherStrIndexRangeContract : Prop :=
  StrIndexRangeContract (CoreOpsIndexIndex.index CoreSliceIndexSliceIndexStrStr)

end Specs.External
