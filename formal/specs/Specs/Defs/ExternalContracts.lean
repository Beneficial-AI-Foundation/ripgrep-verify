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

/-! ## Shared Canonical RFC 3629 UTF-8 Codec (`Specs.Utf8`) -/

namespace Specs.Utf8

open Aeneas Aeneas.Std

/-- Pure RFC 3629 UTF-8 encoding of a single Unicode scalar value `c : Char`. -/
def charUtf8Bytes (c : Char) : List U8 :=
  let n := c.toNat
  if _h1 : n ≤ 0x7F then
    [UScalar.ofNatCore n (by scalar_tac)]
  else if _h2 : n ≤ 0x7FF then
    [UScalar.ofNatCore (0xC0 + n / 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else if _h3 : n ≤ 0xFFFF then
    [UScalar.ofNatCore (0xE0 + n / 4096) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else if _h4 : n ≤ 0x10FFFF then
    [UScalar.ofNatCore (0xF0 + n / 262144) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 4096) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else []

/-- Byte list of a Lean `String` encoded as UTF-8 (pure, kernel-reducible). -/
def stringUtf8Bytes (s : String) : List U8 :=
  s.toList.flatMap charUtf8Bytes

/-- Representability predicate for a Lean `String` as an Aeneas `Str` (`Slice U8`). -/
def StringFitsUsize (s : String) : Prop :=
  (stringUtf8Bytes s).length ≤ Usize.max

/-- Whether a byte is a UTF-8 continuation byte (`0x80..0xBF`). -/
def isUtf8ContByte (b : U8) : Bool :=
  128 ≤ b.val && b.val ≤ 191

/-- Helper: decode a 2-byte UTF-8 sequence starting with `b0` (`194..223`). -/
private def decodeUtf8Two (b0 : U8) : List U8 → Option (Char × Nat)
  | b1 :: _ =>
    if isUtf8ContByte b1 then
      some (Char.ofNat ((b0.val - 192) * 64 + (b1.val - 128)), 2)
    else none
  | _ => none

/-- Helper: decode a 3-byte UTF-8 sequence starting with `b0` (`224..239`). -/
private def decodeUtf8Three (b0 : U8) : List U8 → Option (Char × Nat)
  | b1 :: b2 :: _ =>
    let ok1 :=
      if b0.val = 224 then 160 ≤ b1.val && b1.val ≤ 191
      else if b0.val = 237 then 128 ≤ b1.val && b1.val ≤ 159
      else isUtf8ContByte b1
    if ok1 && isUtf8ContByte b2 then
      some (Char.ofNat ((b0.val - 224) * 4096 + (b1.val - 128) * 64 + (b2.val - 128)), 3)
    else none
  | _ => none

/-- Helper: decode a 4-byte UTF-8 sequence starting with `b0` (`240..244`). -/
private def decodeUtf8Four (b0 : U8) : List U8 → Option (Char × Nat)
  | b1 :: b2 :: b3 :: _ =>
    let ok1 :=
      if b0.val = 240 then 144 ≤ b1.val && b1.val ≤ 191
      else if b0.val = 244 then 128 ≤ b1.val && b1.val ≤ 143
      else isUtf8ContByte b1
    if ok1 && isUtf8ContByte b2 && isUtf8ContByte b3 then
      some (Char.ofNat ((b0.val - 240) * 262144 + (b1.val - 128) * 4096 +
        (b2.val - 128) * 64 + (b3.val - 128)), 4)
    else none
  | _ => none

/-- Decode the leading valid RFC 3629 UTF-8 scalar and its byte width (`1..4`),
or `none` if the leading bytes are not valid UTF-8. -/
def decodeUtf8HeadChar : List U8 → Option (Char × Nat)
  | b0 :: rest =>
    if b0.val ≤ 127 then some (Char.ofNat b0.val, 1)
    else if 194 ≤ b0.val && b0.val ≤ 223 then decodeUtf8Two b0 rest
    else if 224 ≤ b0.val && b0.val ≤ 239 then decodeUtf8Three b0 rest
    else if 240 ≤ b0.val && b0.val ≤ 244 then decodeUtf8Four b0 rest
    else none
  | [] => none

/-- Length (`1..4`) of a valid RFC 3629 UTF-8 scalar sequence at the head of
`bs`, projected directly from `decodeUtf8HeadChar`. -/
def utf8HeadSeqLen (bs : List U8) : Option Nat :=
  (decodeUtf8HeadChar bs).map Prod.snd

/-- Maximal invalid UTF-8 subpart length (1..3) at the head of a non-empty
invalid byte list, following Unicode / Rust `from_utf8_lossy` substitution. -/
def utf8InvalidSubpartLen : List U8 → Nat
  | [] => 0
  | b0 :: rest =>
    if b0.val = 224 then
      match rest with
      | b1 :: _ => if 160 ≤ b1.val && b1.val ≤ 191 then 2 else 1
      | _ => 1
    else if (225 ≤ b0.val && b0.val ≤ 236) || (238 ≤ b0.val && b0.val ≤ 239) then
      match rest with
      | b1 :: _ => if isUtf8ContByte b1 then 2 else 1
      | _ => 1
    else if b0.val = 237 then
      match rest with
      | b1 :: _ => if 128 ≤ b1.val && b1.val ≤ 159 then 2 else 1
      | _ => 1
    else if b0.val = 240 then
      match rest with
      | b1 :: b2 :: _ =>
        if (144 ≤ b1.val && b1.val ≤ 191) && isUtf8ContByte b2 then 3
        else if 144 ≤ b1.val && b1.val ≤ 191 then 2 else 1
      | b1 :: _ => if 144 ≤ b1.val && b1.val ≤ 191 then 2 else 1
      | _ => 1
    else if 241 ≤ b0.val && b0.val ≤ 243 then
      match rest with
      | b1 :: b2 :: _ =>
        if isUtf8ContByte b1 && isUtf8ContByte b2 then 3
        else if isUtf8ContByte b1 then 2 else 1
      | b1 :: _ => if isUtf8ContByte b1 then 2 else 1
      | _ => 1
    else if b0.val = 244 then
      match rest with
      | b1 :: b2 :: _ =>
        if (128 ≤ b1.val && b1.val ≤ 143) && isUtf8ContByte b2 then 3
        else if 128 ≤ b1.val && b1.val ≤ 143 then 2 else 1
      | b1 :: _ => if 128 ≤ b1.val && b1.val ≤ 143 then 2 else 1
      | _ => 1
    else 1

/-- Canonical RFC 3629 UTF-8 validator: returns `none` iff `bs` is valid UTF-8,
or `some k` where `k` is the exact `Utf8Error::valid_up_to` byte offset. -/
def utf8FirstError (bs : List U8) : Option Nat :=
  go bs.length bs 0
where
  go : Nat → List U8 → Nat → Option Nat
    | 0, [], _ => none
    | 0, _ :: _, pos => some pos
    | _ + 1, [], _ => none
    | fuel + 1, cur, pos =>
      match utf8HeadSeqLen cur with
      | some k => go fuel (cur.drop k) (pos + k)
      | none => some pos

/-- Decode a valid RFC 3629 UTF-8 byte sequence into its list of Unicode scalar
values (`none` if any invalid UTF-8 sequence occurs). -/
def decodeUtf8Chars (bs : List U8) : Option (List Char) :=
  go bs.length bs
where
  go : Nat → List U8 → Option (List Char)
    | 0, [] => some []
    | 0, _ :: _ => none
    | _ + 1, [] => some []
    | fuel + 1, cur =>
      match decodeUtf8HeadChar cur with
      | some (c, k) => (go fuel (cur.drop k)).map (c :: ·)
      | none => none

/-- Whether `bs` is valid RFC 3629 UTF-8. -/
def ValidUtf8Bytes (bs : List U8) : Prop :=
  utf8FirstError bs = none

/-- Whether `i` is a valid UTF-8 character boundary in `bs` (matching Rust
`str::is_char_boundary`). -/
def IsUtf8CharBoundary (bs : List U8) (i : Nat) : Prop :=
  i = bs.length ∨ (∃ (h : i < bs.length), isUtf8ContByte bs[i] = false)

/-- Pure UTF-8 lossy decoding (`String::from_utf8_lossy` byte output). -/
def lossyUtf8Bytes (bs : List U8) : List U8 :=
  go bs.length bs
where
  go : Nat → List U8 → List U8
    | 0, _ => []
    | _, [] => []
    | fuel + 1, cur =>
      match utf8HeadSeqLen cur with
      | some k => cur.take k ++ go fuel (cur.drop k)
      | none =>
        let skip := Nat.max 1 (utf8InvalidSubpartLen cur)
        [239#u8, 191#u8, 189#u8] ++ go fuel (cur.drop skip)

/-- Helper: `Char.ofNat` preserves valid Unicode scalar values. -/
theorem charOfNat_toNat_eq (n : Nat)
    (h : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    (Char.ofNat n).toNat = n := by
  have hv : Nat.isValidChar n := h
  simp only [Char.ofNat, Char.ofNatAux, hv, ↓reduceDIte, Char.toNat, UInt32.toNat,
    BitVec.toNat_ofNatLT]

private theorem charUtf8Bytes_of_nat (c : Char) (m : Nat) (hm : c.toNat = m) :
    charUtf8Bytes c =
      if _h1 : m ≤ 0x7F then [UScalar.ofNatCore m (by scalar_tac)]
      else if _h2 : m ≤ 0x7FF then
        [UScalar.ofNatCore (0xC0 + m / 64) (by scalar_tac),
         UScalar.ofNatCore (0x80 + m % 64) (by scalar_tac)]
      else if _h3 : m ≤ 0xFFFF then
        [UScalar.ofNatCore (0xE0 + m / 4096) (by scalar_tac),
         UScalar.ofNatCore (0x80 + (m / 64) % 64) (by scalar_tac),
         UScalar.ofNatCore (0x80 + m % 64) (by scalar_tac)]
      else if _h4 : m ≤ 0x10FFFF then
        [UScalar.ofNatCore (0xF0 + m / 262144) (by scalar_tac),
         UScalar.ofNatCore (0x80 + (m / 4096) % 64) (by scalar_tac),
         UScalar.ofNatCore (0x80 + (m / 64) % 64) (by scalar_tac),
         UScalar.ofNatCore (0x80 + m % 64) (by scalar_tac)]
      else [] := by
  subst hm
  rfl

private theorem charUtf8Bytes_of_1byte (b0 : U8) (h : b0.val ≤ 127) :
    charUtf8Bytes (Char.ofNat b0.val) = [b0] := by
  rw [charUtf8Bytes_of_nat _ b0.val (charOfNat_toNat_eq b0.val (Or.inl (by scalar_tac)))]
  simp only [h, ↓reduceDIte, List.cons.injEq, and_true]
  exact UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq])

private theorem charUtf8Bytes_of_2byte (b0 b1 : U8)
    (h0 : 194 ≤ b0.val ∧ b0.val ≤ 223) (h1 : 128 ≤ b1.val ∧ b1.val ≤ 191) :
    charUtf8Bytes (Char.ofNat ((b0.val - 192) * 64 + (b1.val - 128))) = [b0, b1] := by
  let m := (b0.val - 192) * 64 + (b1.val - 128)
  have htn : (Char.ofNat m).toNat = m := charOfNat_toNat_eq m (Or.inl (by scalar_tac))
  have hn1 : ¬ m ≤ 0x7F := by scalar_tac
  have hn2 : m ≤ 0x7FF := by scalar_tac
  rw [charUtf8Bytes_of_nat _ m htn]
  simp only [hn1, hn2, ↓reduceDIte, List.cons.injEq, and_true]
  exact ⟨UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac),
    UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)⟩

private theorem charUtf8Bytes_of_3byte (b0 b1 b2 : U8)
    (hvalid : (b0.val = 224 ∧ 160 ≤ b1.val ∧ b1.val ≤ 191) ∨
      (((225 ≤ b0.val ∧ b0.val ≤ 236) ∨ (238 ≤ b0.val ∧ b0.val ≤ 239)) ∧
        128 ≤ b1.val ∧ b1.val ≤ 191) ∨
      (b0.val = 237 ∧ 128 ≤ b1.val ∧ b1.val ≤ 159))
    (h2 : 128 ≤ b2.val ∧ b2.val ≤ 191) :
    charUtf8Bytes (Char.ofNat ((b0.val - 224) * 4096 + (b1.val - 128) * 64 + (b2.val - 128))) =
      [b0, b1, b2] := by
  let m := (b0.val - 224) * 4096 + (b1.val - 128) * 64 + (b2.val - 128)
  have hval : m < 0xd800 ∨ (0xdfff < m ∧ m < 0x110000) := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨hmid, _, _⟩ | ⟨_, _, _⟩
    · left; scalar_tac
    · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩
      · left; scalar_tac
      · right; scalar_tac
    · left; scalar_tac
  have htn : (Char.ofNat m).toNat = m := charOfNat_toNat_eq m hval
  have hn1 : ¬ m ≤ 0x7F := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨hmid, _, _⟩ | ⟨_, _, _⟩
    · scalar_tac
    · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> scalar_tac
    · scalar_tac
  have hn2 : ¬ m ≤ 0x7FF := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨hmid, _, _⟩ | ⟨_, _, _⟩
    · scalar_tac
    · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> scalar_tac
    · scalar_tac
  have hn3 : m ≤ 0xFFFF := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨hmid, _, _⟩ | ⟨_, _, _⟩
    · scalar_tac
    · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> scalar_tac
    · scalar_tac
  have hb0 : 224 ≤ b0.val ∧ b0.val ≤ 239 := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨hmid, _, _⟩ | ⟨_, _, _⟩
    · scalar_tac
    · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> scalar_tac
    · scalar_tac
  have hb1 : 128 ≤ b1.val ∧ b1.val ≤ 191 := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  rw [charUtf8Bytes_of_nat _ m htn]
  simp only [hn1, hn2, hn3, ↓reduceDIte, List.cons.injEq, and_true]
  exact ⟨UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac),
    UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac),
    UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)⟩

private theorem charUtf8Bytes_of_4byte (b0 b1 b2 b3 : U8)
    (hvalid : (b0.val = 240 ∧ 144 ≤ b1.val ∧ b1.val ≤ 191) ∨
      (241 ≤ b0.val ∧ b0.val ≤ 243 ∧ 128 ≤ b1.val ∧ b1.val ≤ 191) ∨
      (b0.val = 244 ∧ 128 ≤ b1.val ∧ b1.val ≤ 143))
    (h2 : 128 ≤ b2.val ∧ b2.val ≤ 191) (h3 : 128 ≤ b3.val ∧ b3.val ≤ 191) :
    charUtf8Bytes (Char.ofNat ((b0.val - 240) * 262144 + (b1.val - 128) * 4096 +
      (b2.val - 128) * 64 + (b3.val - 128))) = [b0, b1, b2, b3] := by
  let m := (b0.val - 240) * 262144 + (b1.val - 128) * 4096 +
    (b2.val - 128) * 64 + (b3.val - 128)
  have htn : (Char.ofNat m).toNat = m := by
    apply charOfNat_toNat_eq m
    right
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  have hn1 : ¬ m ≤ 0x7F := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  have hn2 : ¬ m ≤ 0x7FF := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  have hn3 : ¬ m ≤ 0xFFFF := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  have hn4 : m ≤ 0x10FFFF := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  have hb0 : 240 ≤ b0.val ∧ b0.val ≤ 244 := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  have hb1 : 128 ≤ b1.val ∧ b1.val ≤ 191 := by
    rcases hvalid with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> scalar_tac
  rw [charUtf8Bytes_of_nat _ m htn]
  simp only [hn1, hn2, hn3, hn4, ↓reduceDIte, List.cons.injEq, and_true]
  exact ⟨UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac),
    UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac),
    UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac),
    UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)⟩

/-- `decodeUtf8HeadChar` consumes `1..4` bytes within `l.length` and
re-encodes via `charUtf8Bytes` to the exact consumed prefix `l.take k`. -/
theorem decodeUtf8HeadChar_spec (l : List U8) (c : Char) (k : Nat)
    (h : decodeUtf8HeadChar l = some (c, k)) :
    1 ≤ k ∧ k ≤ l.length ∧ charUtf8Bytes c = l.take k := by
  cases l with
  | nil => simp [decodeUtf8HeadChar] at h
  | cons b0 rest =>
    simp only [decodeUtf8HeadChar] at h
    by_cases h1 : b0.val ≤ 127
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by scalar_tac, by simp, charUtf8Bytes_of_1byte b0 h1⟩
    · simp only [h1, ↓reduceIte] at h
      cases h2b : (decide (194 ≤ b0.val) && decide (b0.val ≤ 223))
      · simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
        cases h3b : (decide (224 ≤ b0.val) && decide (b0.val ≤ 239))
        · simp only [h3b, Bool.false_eq_true, ↓reduceIte] at h
          cases h4b : (decide (240 ≤ b0.val) && decide (b0.val ≤ 244))
          · simp [h4b] at h
          · simp only [h4b, ↓reduceIte] at h
            have h4 : 240 ≤ b0.val ∧ b0.val ≤ 244 := by simpa [Bool.and_eq_true] using h4b
            cases rest with
            | nil => simp [decodeUtf8Four] at h
            | cons b1 r1 =>
              cases r1 with
              | nil => simp [decodeUtf8Four] at h
              | cons b2 r2 =>
                cases r2 with
                | nil => simp [decodeUtf8Four] at h
                | cons b3 r3 =>
                  simp only [decodeUtf8Four, Option.ite_none_right_eq_some, Option.some.injEq,
                    Prod.mk.injEq, Bool.and_eq_true] at h
                  rcases h with ⟨⟨⟨hok1, hb2⟩, hb3⟩, rfl, rfl⟩
                  have hb2' : 128 ≤ b2.val ∧ b2.val ≤ 191 := by simpa [isUtf8ContByte] using hb2
                  have hb3' : 128 ≤ b3.val ∧ b3.val ≤ 191 := by simpa [isUtf8ContByte] using hb3
                  by_cases h4a : b0.val = 240
                  · simp only [h4a, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok1
                    exact ⟨by scalar_tac, by simp,
                      charUtf8Bytes_of_4byte b0 b1 b2 b3 (Or.inl ⟨h4a, hok1⟩) hb2' hb3'⟩
                  · by_cases h4c : b0.val = 244
                    · simp only [h4a, ↓reduceIte] at hok1
                      simp only [h4c, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok1
                      exact ⟨by scalar_tac, by simp,
                        charUtf8Bytes_of_4byte b0 b1 b2 b3 (Or.inr (Or.inr ⟨h4c, hok1⟩)) hb2' hb3'⟩
                    · simp only [h4a, h4c, ↓reduceIte, isUtf8ContByte, Bool.and_eq_true,
                        decide_eq_true_eq] at hok1
                      have hmid : 241 ≤ b0.val ∧ b0.val ≤ 243 := by scalar_tac
                      exact ⟨by scalar_tac, by simp,
                        charUtf8Bytes_of_4byte b0 b1 b2 b3
                          (Or.inr (Or.inl ⟨hmid.1, hmid.2, hok1⟩)) hb2' hb3'⟩
        · simp only [h3b, ↓reduceIte] at h
          have h3 : 224 ≤ b0.val ∧ b0.val ≤ 239 := by simpa [Bool.and_eq_true] using h3b
          cases rest with
          | nil => simp [decodeUtf8Three] at h
          | cons b1 r1 =>
            cases r1 with
            | nil => simp [decodeUtf8Three] at h
            | cons b2 r2 =>
              simp only [decodeUtf8Three, Option.ite_none_right_eq_some, Option.some.injEq,
                Prod.mk.injEq, Bool.and_eq_true] at h
              rcases h with ⟨⟨hok1, hb2⟩, rfl, rfl⟩
              have hb2' : 128 ≤ b2.val ∧ b2.val ≤ 191 := by simpa [isUtf8ContByte] using hb2
              by_cases h3a : b0.val = 224
              · simp only [h3a, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok1
                exact ⟨by scalar_tac, by simp,
                  charUtf8Bytes_of_3byte b0 b1 b2 (Or.inl ⟨h3a, hok1⟩) hb2'⟩
              · by_cases h3c : b0.val = 237
                · simp only [h3a, ↓reduceIte] at hok1
                  simp only [h3c, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok1
                  exact ⟨by scalar_tac, by simp,
                    charUtf8Bytes_of_3byte b0 b1 b2 (Or.inr (Or.inr ⟨h3c, hok1⟩)) hb2'⟩
                · simp only [h3a, h3c, ↓reduceIte, isUtf8ContByte, Bool.and_eq_true,
                    decide_eq_true_eq] at hok1
                  have hmid : (225 ≤ b0.val ∧ b0.val ≤ 236) ∨ (238 ≤ b0.val ∧ b0.val ≤ 239) := by
                    by_cases hlt : b0.val < 237
                    · left; scalar_tac
                    · right; scalar_tac
                  exact ⟨by scalar_tac, by simp,
                    charUtf8Bytes_of_3byte b0 b1 b2 (Or.inr (Or.inl ⟨hmid, hok1⟩)) hb2'⟩
      · simp only [h2b, ↓reduceIte] at h
        have h2 : 194 ≤ b0.val ∧ b0.val ≤ 223 := by simpa [Bool.and_eq_true] using h2b
        cases rest with
        | nil => simp [decodeUtf8Two] at h
        | cons b1 r1 =>
          simp only [decodeUtf8Two] at h
          cases hc1 : isUtf8ContByte b1
          · simp [hc1] at h
          · simp only [hc1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb1 : 128 ≤ b1.val ∧ b1.val ≤ 191 := by simpa [isUtf8ContByte] using hc1
            exact ⟨by scalar_tac, by simp, charUtf8Bytes_of_2byte b0 b1 h2 hb1⟩

/-- `decodeUtf8HeadChar` depends only on the consumed `k`-byte prefix:
appending any `tail` to `l.take k` decodes to the same `(c, k)`. -/
theorem decodeUtf8HeadChar_take_append (l tail : List U8) (c : Char) (k : Nat)
    (h : decodeUtf8HeadChar l = some (c, k)) :
    decodeUtf8HeadChar (l.take k ++ tail) = some (c, k) := by
  cases l with
  | nil => simp [decodeUtf8HeadChar] at h
  | cons b0 rest =>
    simp only [decodeUtf8HeadChar] at h
    by_cases h1 : b0.val ≤ 127
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [decodeUtf8HeadChar, h1]
    · simp only [h1, ↓reduceIte] at h
      cases h2b : (decide (194 ≤ b0.val) && decide (b0.val ≤ 223))
      · simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
        cases h3b : (decide (224 ≤ b0.val) && decide (b0.val ≤ 239))
        · simp only [h3b, Bool.false_eq_true, ↓reduceIte] at h
          cases h4b : (decide (240 ≤ b0.val) && decide (b0.val ≤ 244))
          · simp [h4b] at h
          · simp only [h4b, ↓reduceIte] at h
            cases rest with
            | nil => simp [decodeUtf8Four] at h
            | cons b1 r1 =>
              cases r1 with
              | nil => simp [decodeUtf8Four] at h
              | cons b2 r2 =>
                cases r2 with
                | nil => simp [decodeUtf8Four] at h
                | cons b3 r3 =>
                  simp only [decodeUtf8Four, Option.ite_none_right_eq_some, Option.some.injEq,
                    Prod.mk.injEq] at h
                  rcases h with ⟨hok, rfl, rfl⟩
                  simp only [List.take_succ_cons, List.take_zero, List.cons_append,
                    List.nil_append, decodeUtf8HeadChar, h1, h2b, h3b, h4b, Bool.false_eq_true,
                    ↓reduceIte, decodeUtf8Four, hok]
        · simp only [h3b, ↓reduceIte] at h
          cases rest with
          | nil => simp [decodeUtf8Three] at h
          | cons b1 r1 =>
            cases r1 with
            | nil => simp [decodeUtf8Three] at h
            | cons b2 r2 =>
              simp only [decodeUtf8Three, Option.ite_none_right_eq_some, Option.some.injEq,
                Prod.mk.injEq] at h
              rcases h with ⟨hok, rfl, rfl⟩
              simp only [List.take_succ_cons, List.take_zero, List.cons_append,
                List.nil_append, decodeUtf8HeadChar, h1, h2b, h3b, Bool.false_eq_true,
                ↓reduceIte, decodeUtf8Three, hok]
      · simp only [h2b, ↓reduceIte] at h
        cases rest with
        | nil => simp [decodeUtf8Two] at h
        | cons b1 r1 =>
          simp only [decodeUtf8Two, Option.ite_none_right_eq_some, Option.some.injEq,
            Prod.mk.injEq] at h
          rcases h with ⟨hok, rfl, rfl⟩
          simp only [List.take_succ_cons, List.take_zero, List.cons_append,
            List.nil_append, decodeUtf8HeadChar, h1, h2b, ↓reduceIte, decodeUtf8Two, hok]

/-- `utf8HeadSeqLen` never exceeds the input list length. -/
theorem utf8HeadSeqLen_le (l : List U8) (k : Nat) (h : utf8HeadSeqLen l = some k) :
    k ≤ l.length := by
  unfold utf8HeadSeqLen at h
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨c, k'⟩, hdec, rfl⟩
  exact (decodeUtf8HeadChar_spec l c k' hdec).2.1

/-- Every valid RFC 3629 UTF-8 byte list decodes to a Lean `String` whose
UTF-8 encoding equals the original byte list. -/
theorem decodeUtf8Chars_of_valid (bs : List U8) (h : ValidUtf8Bytes bs) :
    ∃ cs : List Char, decodeUtf8Chars bs = some cs ∧
      stringUtf8Bytes (String.ofList cs) = bs := by
  suffices ∀ (fuel : Nat) (cur : List U8) (pos : Nat),
      utf8FirstError.go fuel cur pos = none →
      ∃ cs : List Char, decodeUtf8Chars.go fuel cur = some cs ∧
        cs.flatMap charUtf8Bytes = cur by
    rcases this bs.length bs 0 h with ⟨cs, hdec, hflat⟩
    refine ⟨cs, hdec, ?_⟩
    unfold stringUtf8Bytes
    simpa [String.toList_ofList] using hflat
  intro fuel
  induction fuel with
  | zero =>
    intro cur pos hgo
    cases cur with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp [utf8FirstError.go] at hgo
  | succ f ih =>
    intro cur pos hgo
    cases cur with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons b rest =>
      simp only [utf8FirstError.go] at hgo
      cases hdec : decodeUtf8HeadChar (b :: rest) with
      | none =>
        have hlen : utf8HeadSeqLen (b :: rest) = none := by
          simp [utf8HeadSeqLen, hdec]
        simp [hlen] at hgo
      | some ck =>
        rcases ck with ⟨c, k⟩
        have hlen : utf8HeadSeqLen (b :: rest) = some k := by
          simp [utf8HeadSeqLen, hdec]
        simp only [hlen] at hgo
        rcases ih ((b :: rest).drop k) (pos + k) hgo with ⟨cs, hcs, hflat⟩
        have hspec := decodeUtf8HeadChar_spec (b :: rest) c k hdec
        refine ⟨c :: cs, ?_, ?_⟩
        · simp [decodeUtf8Chars.go, hdec, hcs]
        · simp only [List.flatMap_cons, hspec.2.2, hflat, List.take_append_drop]

/-- Every `charUtf8Bytes c` has length at least 1. -/
theorem charUtf8Bytes_length_pos (c : Char) : 1 ≤ (charUtf8Bytes c).length := by
  have hvalid := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at hvalid
  have hto : c.toNat = c.val.toNat := rfl
  unfold charUtf8Bytes
  by_cases h1 : c.toNat ≤ 0x7F
  · simp [h1]
  · by_cases h2 : c.toNat ≤ 0x7FF
    · simp [h1, h2]
    · by_cases h3 : c.toNat ≤ 0xFFFF
      · simp [h1, h2, h3]
      · have h4 : c.toNat ≤ 0x10FFFF := by rcases hvalid with hv | ⟨_, hv2⟩ <;> scalar_tac
        simp [h1, h2, h3, h4]

/-- `decodeUtf8HeadChar` inverts `charUtf8Bytes` on any valid `Char`. -/
theorem decodeUtf8HeadChar_charUtf8Bytes (c : Char) (rest : List U8) :
    decodeUtf8HeadChar (charUtf8Bytes c ++ rest) = some (c, (charUtf8Bytes c).length) := by
  have hvalid := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at hvalid
  have htoNat : c.toNat = c.val.toNat := rfl
  unfold charUtf8Bytes
  by_cases h1 : c.toNat ≤ 0x7F
  · simp only [h1, ↓reduceDIte, List.cons_append, List.nil_append, List.length_singleton,
      decodeUtf8HeadChar, UScalar.ofNatCore_val_eq]
    simp only [↓reduceIte, Char.ofNat_toNat]
  · by_cases h2 : c.toNat ≤ 0x7FF
    · simp only [h1, h2, ↓reduceDIte, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil, decodeUtf8HeadChar, decodeUtf8Two, UScalar.ofNatCore_val_eq,
        isUtf8ContByte]
      have hb0_not : ¬ (0xC0 + c.toNat / 64 ≤ 127) := by scalar_tac
      have hb0_lo : 194 ≤ 0xC0 + c.toNat / 64 := by scalar_tac
      have hb0_hi : 0xC0 + c.toNat / 64 ≤ 223 := by scalar_tac
      have hb1_lo : 128 ≤ 0x80 + c.toNat % 64 := by scalar_tac
      have hb1_hi : 0x80 + c.toNat % 64 ≤ 191 := by scalar_tac
      simp [hb0_not, hb0_lo, hb0_hi, hb1_lo, hb1_hi]
      rw [show c.toNat / 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac, Char.ofNat_toNat]
    · by_cases h3 : c.toNat ≤ 0xFFFF
      · simp only [h1, h2, h3, ↓reduceDIte, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil, decodeUtf8HeadChar, decodeUtf8Three, UScalar.ofNatCore_val_eq,
          isUtf8ContByte]
        have hb0_not1 : ¬ (0xE0 + c.toNat / 4096 ≤ 127) := by scalar_tac
        have hb0_n2 : ¬ (0xE0 + c.toNat / 4096 ≤ 223) := by scalar_tac
        have hb0_lo3 : 224 ≤ 0xE0 + c.toNat / 4096 := by scalar_tac
        have hb0_hi3 : 0xE0 + c.toNat / 4096 ≤ 239 := by scalar_tac
        have hb2_c : 128 ≤ 0x80 + c.toNat % 64 ∧ 0x80 + c.toNat % 64 ≤ 191 := by scalar_tac
        by_cases h224 : 0xE0 + c.toNat / 4096 = 224
        · have hb1_r : 160 ≤ 0x80 + c.toNat / 64 % 64 ∧ 0x80 + c.toNat / 64 % 64 ≤ 191 := by
            scalar_tac
          simp [h224, hb1_r.1, hb1_r.2, hb2_c.1, hb2_c.2]
          rw [show c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac,
            Char.ofNat_toNat]
        · by_cases h237 : 0xE0 + c.toNat / 4096 = 237
          · have hlt_surr : c.toNat < 0xD800 := by
              rcases hvalid with hv | ⟨hv1, _⟩ <;> scalar_tac
            have hb1_r : 128 ≤ 0x80 + c.toNat / 64 % 64 ∧ 0x80 + c.toNat / 64 % 64 ≤ 159 := by
              scalar_tac
            simp [h237, hb1_r.1, hb1_r.2, hb2_c.1, hb2_c.2]
            rw [show 53248 + c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac,
              Char.ofNat_toNat]
          · have hb1_c : 128 ≤ 0x80 + c.toNat / 64 % 64 ∧ 0x80 + c.toNat / 64 % 64 ≤ 191 := by
              scalar_tac
            have hge4096 : 4096 ≤ c.toNat := by scalar_tac
            simp [hb0_not1, hb0_n2, hb0_lo3, hb0_hi3, h237, hb1_c.1, hb1_c.2, hb2_c.1, hb2_c.2,
              hge4096]
            rw [show c.toNat / 4096 * 4096 + c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by
                scalar_tac,
              Char.ofNat_toNat]
      · have h4 : c.toNat ≤ 0x10FFFF := by
          rcases hvalid with hv | ⟨_, hv2⟩ <;> scalar_tac
        simp only [h1, h2, h3, h4, ↓reduceDIte, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil, decodeUtf8HeadChar, decodeUtf8Four, UScalar.ofNatCore_val_eq,
          isUtf8ContByte]
        have hb0_not1 : ¬ (0xF0 + c.toNat / 262144 ≤ 127) := by scalar_tac
        have hb0_n2 : ¬ (0xF0 + c.toNat / 262144 ≤ 223) := by scalar_tac
        have hb0_n3 : ¬ (0xF0 + c.toNat / 262144 ≤ 239) := by scalar_tac
        have hb0_lo4 : 240 ≤ 0xF0 + c.toNat / 262144 := by scalar_tac
        have hb0_hi4 : 0xF0 + c.toNat / 262144 ≤ 244 := by scalar_tac
        have hb2_c : 128 ≤ 0x80 + c.toNat / 64 % 64 ∧ 0x80 + c.toNat / 64 % 64 ≤ 191 := by
          scalar_tac
        have hb3_c : 128 ≤ 0x80 + c.toNat % 64 ∧ 0x80 + c.toNat % 64 ≤ 191 := by scalar_tac
        by_cases h240 : 0xF0 + c.toNat / 262144 = 240
        · have hb1_r : 144 ≤ 0x80 + c.toNat / 4096 % 64 ∧ 0x80 + c.toNat / 4096 % 64 ≤ 191 := by
            scalar_tac
          simp [h240, hb1_r.1, hb1_r.2, hb2_c.1, hb2_c.2, hb3_c.1, hb3_c.2]
          rw [show c.toNat / 4096 % 64 * 4096 + c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by
              scalar_tac,
            Char.ofNat_toNat]
        · by_cases h244 : 0xF0 + c.toNat / 262144 = 244
          · have hb1_r : 128 ≤ 0x80 + c.toNat / 4096 % 64 ∧ 0x80 + c.toNat / 4096 % 64 ≤ 143 := by
              scalar_tac
            simp [h244, hb1_r.1, hb1_r.2, hb2_c.1, hb2_c.2, hb3_c.1, hb3_c.2]
            rw [show 1048576 + c.toNat / 4096 % 64 * 4096 + c.toNat / 64 % 64 * 64 +
                c.toNat % 64 = c.toNat by scalar_tac,
              Char.ofNat_toNat]
          · have hb1_c : 128 ≤ 0x80 + c.toNat / 4096 % 64 ∧ 0x80 + c.toNat / 4096 % 64 ≤ 191 := by
              scalar_tac
            have hge262 : 262144 ≤ c.toNat := by scalar_tac
            simp [hb0_not1, hb0_n2, hb0_n3, hb0_lo4, hb0_hi4, h244, hb1_c.1, hb1_c.2,
              hb2_c.1, hb2_c.2, hb3_c.1, hb3_c.2, hge262]
            rw [show c.toNat / 262144 * 262144 + c.toNat / 4096 % 64 * 4096 +
                c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac,
              Char.ofNat_toNat]

/-- `decodeUtf8Chars.go` with sufficient fuel decodes any encoded `List Char`. -/
theorem decodeUtf8Chars_go_flatMap (cs : List Char) :
    ∀ fuel, (cs.flatMap charUtf8Bytes).length ≤ fuel →
      decodeUtf8Chars.go fuel (cs.flatMap charUtf8Bytes) = some cs := by
  induction cs with
  | nil =>
    intro fuel _
    cases fuel <;> simp [decodeUtf8Chars.go]
  | cons c rest ih =>
    intro fuel hfuel
    have hpos := charUtf8Bytes_length_pos c
    have hlen : (charUtf8Bytes c).length + (rest.flatMap charUtf8Bytes).length ≤ fuel := by
      simpa [List.flatMap_cons, List.length_append] using hfuel
    cases fuel with
    | zero => scalar_tac
    | succ fuel' =>
      have hfuel' : (rest.flatMap charUtf8Bytes).length ≤ fuel' := by scalar_tac
      have hne : (charUtf8Bytes c ++ rest.flatMap charUtf8Bytes) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp at this
        scalar_tac
      cases hcur : (charUtf8Bytes c ++ rest.flatMap charUtf8Bytes) with
      | nil => exact absurd hcur hne
      | cons b bs =>
        simp only [List.flatMap_cons]
        rw [hcur]
        simp only [decodeUtf8Chars.go]
        rw [← hcur, decodeUtf8HeadChar_charUtf8Bytes]
        simp only [List.drop_left]
        rw [ih fuel' hfuel']
        rfl

/-- Exact round-trip: `decodeUtf8Chars (stringUtf8Bytes s) = some s.toList`. -/
theorem decodeUtf8Chars_stringUtf8Bytes (s : String) :
    decodeUtf8Chars (stringUtf8Bytes s) = some s.toList := by
  unfold decodeUtf8Chars stringUtf8Bytes
  exact decodeUtf8Chars_go_flatMap s.toList _ (Nat.le_refl _)

/-- Canonical content-preserving decoder from a Rust `&str` (`Str`) to its
mathematical Lean `String` value (`none` only on invalid UTF-8 bytes). -/
def strToString (s : Str) : Option String :=
  (decodeUtf8Chars s.val).map String.ofList

/-- Exact content-preserving string recovery: whenever `s.val = stringUtf8Bytes str`,
`strToString s = some str`. -/
theorem strToString_of_utf8Bytes (s : Str) (str : String) (h : s.val = stringUtf8Bytes str) :
    strToString s = some str := by
  unfold strToString
  rw [h, decodeUtf8Chars_stringUtf8Bytes]
  simp [String.ofList_toList]

/-- `stringUtf8Bytes` is injective on Lean `String`. -/
theorem stringUtf8Bytes_injective {s1 s2 : String}
    (h : stringUtf8Bytes s1 = stringUtf8Bytes s2) : s1 = s2 := by
  have h1 := decodeUtf8Chars_stringUtf8Bytes s1
  have h2 := decodeUtf8Chars_stringUtf8Bytes s2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hlist
  have := congrArg String.ofList hlist
  simpa [String.ofList_toList] using this

/-- Decreasing fuel preserves `decodeUtf8Chars.go` as long as `bs.length ≤ f2`. -/
theorem decodeUtf8Chars_go_fuel_down :
    ∀ f2 f1 (bs : List U8) cs, f2 ≤ f1 → bs.length ≤ f2 →
      decodeUtf8Chars.go f1 bs = some cs → decodeUtf8Chars.go f2 bs = some cs := by
  intro f2
  induction f2 with
  | zero =>
    intro f1 bs cs _ hlen h
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    cases f1 <;> simpa [decodeUtf8Chars.go] using h
  | succ m ih =>
    intro f1 bs cs hle hlen h
    cases f1 with
    | zero => scalar_tac
    | succ m1 =>
      cases bs with
      | nil =>
        simp only [decodeUtf8Chars.go, Option.some.injEq] at h ⊢
        exact h
      | cons x xs =>
        simp only [decodeUtf8Chars.go] at h ⊢
        cases hd : decodeUtf8HeadChar (x :: xs) with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨c, step⟩
          have hspec := decodeUtf8HeadChar_spec (x :: xs) c step hd
          simp only [hd, Option.map_eq_some_iff] at h ⊢
          rcases h with ⟨tail, htail, rfl⟩
          have hdl : ((x :: xs).drop step).length ≤ m := by
            simp only [List.length_drop, List.length_cons] at hlen ⊢
            scalar_tac
          exact ⟨tail, ih m1 ((x :: xs).drop step) tail (by scalar_tac) hdl htail, rfl⟩

/-- Convert a Lean `ByteArray` into an Aeneas `List U8` (matching `Aeneas.Std.toStr`). -/
def byteArrayToU8List (ba : ByteArray) : List U8 :=
  ba.toList.map (fun x =>
    UScalar.ofNatCore x.toNat (by
      have hx : x.toNat < 256 := x.toFin.isLt
      scalar_tac))

/-- Agreement between `Aeneas.Std.toStr` and `byteArrayToU8List` on Lean `String.toByteArray`. -/
theorem toStr_val_eq_byteArrayToU8List (s : String)
    (h : s.toByteArray.size ≤ U32.max := by rw [U32.max_eq]; decide +kernel) :
    (toStr s h).val = byteArrayToU8List s.toByteArray := by
  unfold toStr byteArrayToU8List
  simp only [Slice.from_val, List.map_inj_left]
  intro x _
  apply UScalar.eq_of_val_eq
  cases x
  rfl

end Specs.Utf8
