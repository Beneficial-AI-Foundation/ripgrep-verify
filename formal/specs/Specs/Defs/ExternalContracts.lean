import Aeneas
import Ripgrep.Extraction.GrepMatcher.GrepMatcher

/-!
# Shared External Boundary Contracts (`Specs.Defs.ExternalContracts`)

Triple-shaped contracts and concrete returning witnesses for external Rust
library functions left as axioms by Aeneas extraction.

Each zero-parameter `Prop` tied to a recorded external boundary cites its exact
record id in backticks (one record per `Prop`). Rust `core` declarations without
a separate external record are given matching triple-shaped contracts without
record-id citations.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function Aeneas.Std.core.ops.range

namespace Specs.External

/-- Subslice of a list over the half-open interval `[s, e)`. -/
def sliceRange {α : Type u} (xs : List α) (s e : Nat) : List α :=
  (xs.drop s).take (e - s)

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

/-- Accumulate ASCII decimal digits into a natural number. -/
def parseAsciiDigitsAux : List U8 → Nat → Option Nat
  | [], acc => some acc
  | b :: rest, acc =>
    if 48 ≤ b.val ∧ b.val ≤ 57 then
      parseAsciiDigitsAux rest (acc * 10 + (b.val - 48))
    else
      none

/-- Parse ASCII bytes as a Rust `u32` (optional leading `'+'`, at least one
ASCII digit, value `≤ U32.max`), returning the parsed natural number. -/
def parseAsciiU32Nat (bs : List U8) : Option Nat :=
  let digits := match bs with
    | b :: rest => if b.val = 43 then rest else bs
    | [] => []
  match digits with
  | [] => none
  | _ =>
    match parseAsciiDigitsAux digits 0 with
    | some n => if n ≤ U32.max then some n else none
    | none => none

theorem parseAsciiU32Nat_le_max (bs : List U8) (n : Nat)
    (h : parseAsciiU32Nat bs = some n) : n ≤ U32.max := by
  unfold parseAsciiU32Nat at h
  generalize hdigits : (match bs with | b :: rest => if b.val = 43 then rest else bs | [] => []) = d
  rw [hdigits] at h
  cases d with
  | nil => simp at h
  | cons x xs =>
    dsimp only at h
    cases hd : parseAsciiDigitsAux (x :: xs) 0 with
    | none => simp [hd] at h
    | some m =>
      simp only [hd] at h
      split at h
      · rename_i hle
        cases h
        exact hle
      · simp at h

/-! ## `memchr` contract -/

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

/-- Concrete returning witness proving `MemchrContract` is inhabited and returns. -/
theorem memchrContract_witness : ∃ f, MemchrContract f := by
  refine ⟨fun byte slice =>
    match h : findByteIdx byte slice.val with
    | none => ok none
    | some k =>
      have hk : k < 2 ^ UScalarTy.Usize.numBits := by
        have hlt := ((findByteIdx_some_iff byte slice.val k).mp h).1
        have hle := slice.property
        scalar_tac
      ok (some (UScalar.ofNatCore k hk)), ?_⟩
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

/-! ## `Vec::extend` over `&[u8]` contract -/

/-- Triple-shaped contract for extending a `Vec U8` with a `Slice U8`. -/
def VecExtendSliceU8Contract (f : Vec U8 → Slice U8 → Result (Vec U8)) : Prop :=
  ∀ (dst : Vec U8) (src : Slice U8),
    dst.val.length + src.val.length ≤ Usize.max →
    f dst src ⦃ (dst' : Vec U8) => dst'.val = dst.val ++ src.val ⦄

/-- Concrete returning witness proving `VecExtendSliceU8Contract` has an
inhabited domain and returns on every valid input. -/
theorem vecExtendSliceU8Contract_witness :
    ∃ f, VecExtendSliceU8Contract f ∧
      ∃ (dst : Vec U8) (src : Slice U8),
        dst.val.length + src.val.length ≤ Usize.max := by
  refine ⟨fun dst src =>
    if h : dst.val.length + src.val.length ≤ Usize.max then
      ok (Vec.from (dst.val ++ src.val) (by simp only [List.length_append]; exact h))
    else
      fail .panic, ?_, ?_⟩
  · intro dst src h
    simp [h]
  · refine ⟨Vec.from [] (Nat.zero_le _), Slice.from [] (Nat.zero_le _), ?_⟩
    simp

open grep_matcher.alloc.vec.Vec.Insts in
/-- External contract for `Vec::extend<&[u8]>` (`ext-grep_matcher-alloc`):
appends all bytes of `src` to `dst` when the combined length fits in `usize`. -/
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

/-- Concrete returning witness proving `U32FromStrContract` is inhabited and returns. -/
theorem u32FromStrContract_witness :
    ∃ (f : Str → Result (core.result.Result U32 Unit)), U32FromStrContract f := by
  refine ⟨fun s =>
    match h : parseAsciiU32Nat s.val with
    | some n =>
      have hn : n < 2 ^ UScalarTy.U32.numBits := by
        have hle := parseAsciiU32Nat_le_max s.val n h
        scalar_tac
      ok (.Ok (UScalar.ofNatCore n hn))
    | none => ok (.Err ()), ?_⟩
  intro s
  dsimp only
  split
  · rename_i n h
    simp [h]
  · rename_i h
    simp [h]

open grep_matcher.U32.Insts in
/-- External contract for `u32::from_str` (`ext-grep_matcher-U32`):
parses ASCII decimal strings within `U32.max` to `Ok n`, rejecting others with `Err`. -/
def GrepMatcherU32FromStrContract : Prop :=
  U32FromStrContract CoreStrTraitsFromStrParseIntError.from_str

open grep_matcher.core.str in
open grep_matcher.U32.Insts in
/-- Contract for `core.str.Str.parse` instantiated at `u32`:
matches `U32FromStrContract`. -/
def GrepMatcherStrParseU32Contract : Prop :=
  U32FromStrContract (Str.parse CoreStrTraitsFromStrParseIntError)

/-! ## Rust `core` stdlib contracts (no external boundary records) -/

/-- Triple-shaped contract for `core::slice::last`. -/
def SliceLastContract (T : Type) (f : Slice T → Result (Option T)) : Prop :=
  ∀ (s : Slice T), f s ⦃ (res : Option T) => res = s.val.getLast? ⦄

/-- Concrete returning witness for `SliceLastContract`. -/
theorem sliceLastContract_witness (T : Type) : ∃ f, SliceLastContract T f :=
  ⟨fun s => ok s.val.getLast?, fun _ => by simp⟩

open grep_matcher.core.slice in
/-- Contract for `core.slice.Slice.last` at `U8`. -/
def GrepMatcherSliceLastU8Contract : Prop :=
  SliceLastContract U8 Slice.last

/-- Triple-shaped contract for `core::slice::from_ref`. -/
def SliceFromRefContract (T : Type) (f : T → Result (Slice T)) : Prop :=
  ∀ (x : T), f x ⦃ (s : Slice T) => s.val = [x] ⦄

/-- Concrete returning witness for `SliceFromRefContract`. -/
theorem sliceFromRefContract_witness (T : Type) : ∃ f, SliceFromRefContract T f := by
  refine ⟨fun x => ok (Slice.from [x] (by simp only [List.length_singleton]; scalar_tac)), ?_⟩
  intro x
  simp

open grep_matcher.core.slice in
/-- Contract for `core.slice.raw.from_ref` at `U8`. -/
def GrepMatcherSliceFromRefU8Contract : Prop :=
  SliceFromRefContract U8 raw.from_ref

/-- Triple-shaped contract for `core::option::Option::map_or`. -/
def OptionMapOrContract {T U F : Type}
    (fnInst : FnOnce F T U)
    (f : Option T → U → F → Result U) : Prop :=
  ∀ (o : Option T) (d : U) (cb : F) (P : U → Prop),
    (match o with
     | none => P d
     | some x => fnInst.call_once cb x ⦃ (r : U) => P r ⦄) →
    f o d cb ⦃ (r : U) => P r ⦄

/-- Concrete returning witness for `OptionMapOrContract`. -/
theorem optionMapOrContract_witness {T U F : Type}
    (fnInst : FnOnce F T U) :
    ∃ f, OptionMapOrContract fnInst f := by
  refine ⟨fun o d cb => match o with | none => ok d | some x => fnInst.call_once cb x, ?_⟩
  intro o d cb P h
  cases o with
  | none =>
    simpa using h
  | some x =>
    exact h

open grep_matcher.core in
/-- Contract for `core.option.Option.map_or` across all `FnOnce` closures. -/
def GrepMatcherOptionMapOrContract : Prop :=
  ∀ {T U F : Type} (fnInst : FnOnce F T U),
    OptionMapOrContract fnInst (option.Option.map_or fnInst)

/-- Triple-shaped contract for `PartialEq::eq` on `Option Usize`. -/
def OptionEqUsizeContract (f : Option Usize → Option Usize → Result Bool) : Prop :=
  ∀ (a b : Option Usize), f a b ⦃ (r : Bool) => r = decide (a = b) ⦄

/-- Concrete returning witness for `OptionEqUsizeContract`. -/
theorem optionEqUsizeContract_witness : ∃ f, OptionEqUsizeContract f :=
  ⟨fun a b => ok (decide (a = b)), fun _ _ => by simp⟩

open grep_matcher.core.option.Option.Insts in
/-- Contract for `Option<usize>` equality in `grep_matcher`. -/
def GrepMatcherOptionEqUsizeContract : Prop :=
  OptionEqUsizeContract (CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize)

/-- Triple-shaped contract for `core::str::from_utf8` on ASCII byte slices. -/
def FromUtf8AsciiContract {Err : Type}
    (f : Slice U8 → Result (core.result.Result Str Err)) : Prop :=
  ∀ (s : Slice U8),
    (∀ b ∈ s.val, isAsciiByte b = true) →
    f s ⦃ (res : core.result.Result Str Err) =>
      match res with
      | .Ok st => st = s
      | .Err _ => False ⦄

/-- Concrete returning witness for `FromUtf8AsciiContract` (inhabited domain + returns). -/
theorem fromUtf8AsciiContract_witness :
    ∃ (f : Slice U8 → Result (core.result.Result Str Unit)),
      FromUtf8AsciiContract f ∧
      ∃ (s : Slice U8), ∀ b ∈ s.val, isAsciiByte b = true := by
  refine ⟨fun s => ok (.Ok s), ?_, ⟨Slice.from [] (Nat.zero_le _), by simp⟩⟩
  intro s _
  simp only [WP.spec_ok]
  rfl

open grep_matcher.core.str in
/-- Contract for `core.str.converts.from_utf8` on ASCII byte slices. -/
def GrepMatcherFromUtf8AsciiContract : Prop :=
  FromUtf8AsciiContract converts.from_utf8

/-- Triple-shaped contract for `str::index<Range<usize>>` on valid UTF-8 boundaries. -/
def StrIndexRangeContract (f : Str → Range Usize → Result Str) : Prop :=
  ∀ (s : Str) (r : Range Usize),
    r.start.val ≤ r.end.val →
    r.end.val ≤ s.val.length →
    isUtf8Boundary s r.start.val →
    isUtf8Boundary s r.end.val →
    f s r ⦃ (sub : Str) => sub.val = sliceRange s.val r.start.val r.end.val ⦄

/-- Concrete returning witness for `StrIndexRangeContract` (inhabited domain + returns). -/
theorem strIndexRangeContract_witness :
    ∃ f, StrIndexRangeContract f ∧
      ∃ (s : Str) (r : Range Usize),
        r.start.val ≤ r.end.val ∧
        r.end.val ≤ s.val.length ∧
        isUtf8Boundary s r.start.val ∧
        isUtf8Boundary s r.end.val := by
  refine ⟨fun s r =>
    if h : r.end.val ≤ s.val.length then
      have hlen : (sliceRange s.val r.start.val r.end.val).length ≤ Usize.max := by
        unfold sliceRange
        have hlen' : ((s.val.drop r.start.val).take (r.end.val - r.start.val)).length ≤
            s.val.length := by
          simp only [List.length_take, List.length_drop]
          scalar_tac
        exact Nat.le_trans hlen' s.property
      ok (Slice.from (sliceRange s.val r.start.val r.end.val) hlen)
    else
      fail .panic, ?_, ?_⟩
  · intro s r _ hend _ _
    dsimp only
    unfold Str at *
    simp only [hend, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  · refine ⟨Slice.from [] (Nat.zero_le _), { start := 0#usize, «end» := 0#usize },
      Nat.le_refl 0, Nat.le_refl 0, Or.inl rfl, Or.inl rfl⟩

open grep_matcher.Str.Insts in
open grep_matcher.core.ops.range.RangeUsize.Insts in
/-- Contract for `str::index<Range<usize>>` in `grep_matcher`. -/
def GrepMatcherStrIndexRangeContract : Prop :=
  StrIndexRangeContract (CoreOpsIndexIndex.index CoreSliceIndexSliceIndexStrStr)

end Specs.External
