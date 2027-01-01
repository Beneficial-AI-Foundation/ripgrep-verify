import Aeneas
import Ripgrep.Extraction.GrepMatcher.GrepMatcher
import Specs.Defs.ExternalContracts

/-!
# Domain Models and Opaque Contracts for `grep_matcher` (`Specs.Defs.GrepMatcher`)

Pure mathematical definitions for `Match`, `LineTerminator`, `ByteSet`,
stateful OOB-aware capture interpolation, `Matcher` iteration and cross-method
soundness, and zero-parameter opaque contracts tied to recorded opaque
boundaries (`opaque-011`, `opaque-014`, `opaque-015`), together with concrete
returning implementation witnesses and joint returning witnesses.

Note on deferred replacement defaults (`opaque-012`, `opaque-013`):
`Matcher::replace`, `Matcher::replace_with_captures`, and
`Matcher::replace_with_captures_at` are explicitly deferred in Stage 2 because
Aeneas extracts `FnMut F (A × Vec U8) Bool` returning `Result (Bool × F)`
without mutable `&mut Vec<u8>` write-back.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function
open Specs.External grep_matcher

namespace Specs.GrepMatcher

/-! ## `Match` domain invariants -/

/-- A `Match` is well-formed when its half-open byte range satisfies `start ≤ end`. -/
def MatchValid (m : Match) : Prop :=
  m.start.val ≤ m.end.val

/-- A `Match` is well-formed and within a slice of length `n`. -/
def MatchInBounds (m : Match) (n : Nat) : Prop :=
  MatchValid m ∧ m.end.val ≤ n

/-- Decidable check corresponding to `MatchInBounds m n`. -/
def matchInBoundsBool (m : Match) (n : Nat) : Bool :=
  decide (m.start.val ≤ m.end.val ∧ m.end.val ≤ n)

/-! ## `LineTerminator` mathematical views -/

/-- Single terminating byte returned by `LineTerminator::as_byte` (`\n` for `CRLF`). -/
def lineTermByte (lt : LineTerminator) : U8 :=
  match lt with
  | .Byte b => b
  | .CRLF => 10#u8

/-- Byte sequence returned by `LineTerminator::as_bytes` (`\r\n` for `CRLF`). -/
def lineTermBytes (lt : LineTerminator) : List U8 :=
  match lt with
  | .Byte b => [b]
  | .CRLF => [13#u8, 10#u8]

/-! ## `ByteSet` abstract membership view -/

/-- Select the 64-bit bucket word of a `ByteSet` (buckets `0..3`). -/
def byteSetWord (bs : ByteSet) (bucket : Nat) : U64 :=
  let (w0, w1, w2, w3) := bs
  match bucket with
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | _ => w3

/-- Abstract membership predicate of a `ByteSet` via bit extraction. -/
def byteSetMem (bs : ByteSet) (b : U8) : Bool :=
  (byteSetWord bs (b.val / 64)).bv.getLsbD (b.val % 64)

/-! ## Capture-reference parsing and stateful OOB-aware interpolation -/

/-- Pure predicate matching `grep_matcher::interpolate::is_valid_cap_letter`:
ASCII `[0-9A-Za-z_]`. -/
def isValidCapLetterSpec (b : U8) : Bool :=
  (48 ≤ b.val && b.val ≤ 57) ||
  (97 ≤ b.val && b.val ≤ 122) ||
  (65 ≤ b.val && b.val ≤ 90) ||
  (b.val == 95)

/-- Pure specification of `grep_matcher::interpolate::find_cap_ref`:
parses `$name`, `${name}`, `$0`, or `${0}` at the front of `rep`, returning
either a numeric group index (`Sum.inl`) or a byte-encoded name (`Sum.inr`),
paired with the end byte offset consumed. -/
def findCapRefBytes (rep : List U8) : Option (Sum Nat (List U8) × Nat) :=
  if rep.length ≤ 1 then
    none
  else if rep[0]! != 36#u8 then
    none
  else
    let brace := rep[1]! == 123#u8
    let start := if brace then 2 else 1
    let nameBytes := (rep.drop start).takeWhile isValidCapLetterSpec
    if nameBytes.isEmpty then
      none
    else
      let capEnd := start + nameBytes.length
      let refVal := match parseAsciiU32Nat nameBytes with
        | some n => Sum.inl n
        | none => Sum.inr nameBytes
      if brace then
        if rep[capEnd]? == some 125#u8 then
          some (refVal, capEnd + 1)
        else
          none
      else
        some (refVal, capEnd)

theorem findCapRefBytes_end_ge_two (rep : List U8) (ref : Sum Nat (List U8)) (e : Nat)
    (h : findCapRefBytes rep = some (ref, e)) : 2 ≤ e := by
  unfold findCapRefBytes at h
  by_cases h1 : rep.length ≤ 1
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (rep[0]! != 36#u8) = true
    · simp only [h2, ↓reduceIte] at h
      cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      set brace := rep[1]! == 123#u8
      set start := if brace then 2 else 1
      set nameBytes := (rep.drop start).takeWhile isValidCapLetterSpec
      have hstart : 1 ≤ start := by
        dsimp only [start]
        split <;> scalar_tac
      by_cases h3 : nameBytes.isEmpty = true
      · simp [h3] at h
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        have hlen : 1 ≤ nameBytes.length := by
          cases hnb : nameBytes with
          | nil => simp [hnb] at h3
          | cons _ _ => simp
        by_cases h4 : brace = true
        · simp only [h4, ↓reduceIte] at h
          by_cases h5 : (rep[start + nameBytes.length]? == some 125#u8) = true
          · simp only [h5, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            scalar_tac
          · simp [h5] at h
        · simp only [h4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          scalar_tac

private theorem drop_drop_lt {α : Type u} (rep : List α) (i k : Nat)
    (hi : i < rep.length) (hk : 1 ≤ k) :
    ((rep.drop i).drop k).length < rep.length := by
  simp only [List.length_drop]
  scalar_tac

/-- Pure stateful, OOB-aware specification of `Captures::interpolate` byte
expansion. Threads the `FnMut` resolver state `f : F` through named capture
references (preserving `f` on numeric and literal branches), returning:
- `some (out, f')` when every actually-accessed capture group `m` satisfies
  `MatchInBounds m haystack.length` (unused out-of-bounds groups are ignored),
- `none` when an accessed capture group is out of bounds for `haystack`
  (corresponding to the slice-index panic in Rust). -/
def interpolateBytes {F : Type}
    (resolve : F → List U8 → Option Nat × F)
    (getCap : Nat → Option Match)
    (haystack : List U8) (f : F) (rep : List U8) : Option (List U8 × F) :=
  match hfind : findByteIdx 36#u8 rep with
  | none => some (rep, f)
  | some i =>
    have hlt : i < rep.length := ((findByteIdx_some_iff 36#u8 rep i).mp hfind).1
    let prefixBytes := rep.take i
    let rest := rep.drop i
    if rest[1]? == some 36#u8 then
      have _ : (rest.drop 2).length < rep.length := drop_drop_lt rep i 2 hlt (by decide)
      match interpolateBytes resolve getCap haystack f (rest.drop 2) with
      | none => none
      | some (tail, f') => some (prefixBytes ++ [36#u8] ++ tail, f')
    else
      match hcap : findCapRefBytes rest with
      | none =>
        have _ : (rest.drop 1).length < rep.length := drop_drop_lt rep i 1 hlt (by decide)
        match interpolateBytes resolve getCap haystack f (rest.drop 1) with
        | none => none
        | some (tail, f') => some (prefixBytes ++ [36#u8] ++ tail, f')
      | some (ref, endPos) =>
        have hge : 2 ≤ endPos := findCapRefBytes_end_ge_two rest ref endPos hcap
        have _ : (rest.drop endPos).length < rep.length :=
          drop_drop_lt rep i endPos hlt (Nat.le_trans (by decide) hge)
        let (idx?, f1) := match ref with
          | .inl n => (some n, f)
          | .inr capName => resolve f capName
        match idx? with
        | none =>
          match interpolateBytes resolve getCap haystack f1 (rest.drop endPos) with
          | none => none
          | some (tail, f') => some (prefixBytes ++ tail, f')
        | some k =>
          match getCap k with
          | none =>
            match interpolateBytes resolve getCap haystack f1 (rest.drop endPos) with
            | none => none
            | some (tail, f') => some (prefixBytes ++ tail, f')
          | some m =>
            if matchInBoundsBool m haystack.length then
              let expanded := sliceRange haystack m.start.val m.end.val
              match interpolateBytes resolve getCap haystack f1 (rest.drop endPos) with
              | none => none
              | some (tail, f') => some (prefixBytes ++ expanded ++ tail, f')
            else
              none
termination_by rep.length

/-- Exact number of bytes written to `dst` by `Captures::interpolate` up to
(and excluding) the first out-of-bounds capture access (or total written bytes
if all accessed captures are in bounds), accounting for every literal segment
and every repeated capture expansion before failure. -/
def interpolatePrefixLen {F : Type}
    (resolve : F → List U8 → Option Nat × F)
    (getCap : Nat → Option Match)
    (haystack : List U8) (f : F) (rep : List U8) : Nat :=
  match hfind : findByteIdx 36#u8 rep with
  | none => rep.length
  | some i =>
    have hlt : i < rep.length := ((findByteIdx_some_iff 36#u8 rep i).mp hfind).1
    let rest := rep.drop i
    if rest[1]? == some 36#u8 then
      have _ : (rest.drop 2).length < rep.length := drop_drop_lt rep i 2 hlt (by decide)
      i + 1 + interpolatePrefixLen resolve getCap haystack f (rest.drop 2)
    else
      match hcap : findCapRefBytes rest with
      | none =>
        have _ : (rest.drop 1).length < rep.length := drop_drop_lt rep i 1 hlt (by decide)
        i + 1 + interpolatePrefixLen resolve getCap haystack f (rest.drop 1)
      | some (ref, endPos) =>
        have hge : 2 ≤ endPos := findCapRefBytes_end_ge_two rest ref endPos hcap
        have _ : (rest.drop endPos).length < rep.length :=
          drop_drop_lt rep i endPos hlt (Nat.le_trans (by decide) hge)
        let (idx?, f1) := match ref with
          | .inl n => (some n, f)
          | .inr capName => resolve f capName
        match idx? with
        | none =>
          i + interpolatePrefixLen resolve getCap haystack f1 (rest.drop endPos)
        | some k =>
          match getCap k with
          | none =>
            i + interpolatePrefixLen resolve getCap haystack f1 (rest.drop endPos)
          | some m =>
            if matchInBoundsBool m haystack.length then
              let expandedLen := (sliceRange haystack m.start.val m.end.val).length
              i + expandedLen + interpolatePrefixLen resolve getCap haystack f1 (rest.drop endPos)
            else
              i
termination_by rep.length

/-! ## `Captures` and `Matcher` behavioral model predicates -/

/-- Behavioral lookup model of a `Captures` value: every group lookup returns
`getFn i.val`, without requiring unaccessed groups to be in bounds. -/
def CapturesGetModel {C : Type} (inst : Captures C) (self : C)
    (getFn : Nat → Option Match) : Prop :=
  ∀ (i : Usize), inst.get self i ⦃ (res : Option Match) => res = getFn i.val ⦄

/-- Stateful behavioral model of a capture-name resolver
`FnMut(&str) -> Option<usize>` parameterized by a state invariant `InvF`.
Requires successful calls only on valid identifier names (`isValidCapLetterSpec`)
from states satisfying `InvF`, threading the updated closure state `f'`. -/
def NameResolverModel {F : Type} (fnInst : FnMut F Str (Option Usize))
    (InvF : F → Prop)
    (resolveFn : F → List U8 → Option Nat × F) : Prop :=
  ∀ (f : F) (capName : Str),
    InvF f →
    capName.val ≠ [] →
    (∀ b ∈ capName.val, isValidCapLetterSpec b = true) →
    fnInst.call_mut f capName ⦃ ((res, f') : Option Usize × F) =>
      res.map (·.val) = (resolveFn f capName.val).1 ∧
      f' = (resolveFn f capName.val).2 ∧
      InvF f' ⦄

/-- Next cursor position computed by `try_find_iter_at` / `try_captures_iter_at`
after match `m`: `m.end + 1` for an empty match, `m.end` for a non-empty match. -/
def iterNextEnd (m : Match) : Nat :=
  if m.start = m.end then m.end.val + 1 else m.end.val

/-- Cursor-indexed joint reachability model of an `FnMut` iteration callback:
relates callback state `f`, current search cursor `cursor`, and delivered match
or capture value `a` (whose match starts at or after `cursor`), requiring
preservation of `Inv (iterNextEnd m) f'` ONLY when the callback requests
continuation (`continueOf r = true`). This admits real previous-end slicing
callbacks (`prevEnd ≤ cursor ≤ m.start`) without demanding unreachable
`(f, a)` pairs. -/
def CallbackModel {F A R : Type} (fnInst : FnMut F A R)
    (Inv : Nat → F → Prop) (ArgAt : Nat → A → Match → Prop)
    (continueOf : R → Bool)
    (cbFn : F → A → R × F) : Prop :=
  ∀ (cursor : Nat) (f : F) (a : A) (m : Match),
    Inv cursor f →
    ArgAt cursor a m →
    fnInst.call_mut f a ⦃ ((r, f') : R × F) =>
      (r, f') = cbFn f a ∧ (continueOf r = true → Inv (iterNextEnd m) f') ⦄

/-- Helper extracting whether a `core.result.Result Bool E2` callback requests
iteration to continue. -/
def resBoolContinue {E2 : Type} : core.result.Result Bool E2 → Bool
  | .Ok b => b
  | .Err _ => false

/-- Behavioral model of `Matcher::find_at` on a fixed `self` and `haystack`:
returns `findFn pos.val` on every offset `pos ≤ haystack.length`, and every
returned `some m` starts at or after `pos` and lies within `haystack`. -/
def FindAtModel {M C E : Type} (inst : Matcher M C E) (self : M)
    (haystack : Slice U8) (findFn : Nat → core.result.Result (Option Match) E) : Prop :=
  (∀ (pos : Usize), pos.val ≤ haystack.val.length →
    inst.find_at self haystack pos ⦃ (res : core.result.Result (Option Match) E) =>
      res = findFn pos.val ⦄) ∧
  (∀ (pos : Nat) (m : Match), pos ≤ haystack.val.length →
    findFn pos = .Ok (some m) →
    pos ≤ m.start.val ∧ MatchInBounds m haystack.val.length)

/-- Behavioral model of `Matcher::captures_at` together with group-0 extraction,
guarded by a capture-buffer invariant `CapInv : C → Prop`.
Preservation of `CapInv caps'` is required ONLY when `capFn pos caps` returns
`.Ok true` (when iteration continues); terminal `.Ok false` and `.Err _`
outputs need not preserve `CapInv`, matching Rust's unspecified buffer contents
on non-matches. -/
def CapturesAtModel {M C E : Type} (inst : Matcher M C E) (self : M)
    (haystack : Slice U8) (CapInv : C → Prop)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match) : Prop :=
  (∀ (pos : Usize) (caps : C), pos.val ≤ haystack.val.length → CapInv caps →
    inst.captures_at self haystack pos caps ⦃ ((res, caps') : core.result.Result Bool E × C) =>
      (res, caps') = capFn pos.val caps ∧
      (match res with | .Ok true => CapInv caps' | _ => True) ⦄) ∧
  (∀ (pos : Nat) (caps caps' : C), pos ≤ haystack.val.length → CapInv caps →
    capFn pos caps = (.Ok true, caps') →
    inst.CapturesInst.get caps' 0#usize ⦃ (res : Option Match) =>
      res = firstMatchFn caps' ∧
      match res with
      | none => True
      | some m => pos ≤ m.start.val ∧ MatchInBounds m haystack.val.length ⦄)

/-- Line start offset in `hay` containing position `off` with line terminator
byte `term`: one past the last occurrence of `term` strictly before `off` (or
`0` if none occurs in `hay.take off`), matching `grep_searcher::lines::locate`. -/
def locateLineStart (term : U8) (hay : List U8) (off : Nat) : Nat :=
  let rec go (idx best : Nat) : List U8 → Nat
    | [] => best
    | b :: rest => go (idx + 1) (if b = term then idx + 1 else best) rest
  go 0 0 (hay.take off)

/-- Line end offset (exclusive) in `hay` containing position `off` with line
terminator byte `term`: one past the first occurrence of `term` at or after
`off` (or `hay.length` if none occurs in `hay.drop off`), matching
`grep_searcher::lines::locate`. -/
def locateLineEnd (term : U8) (hay : List U8) (off : Nat) : Nat :=
  match findByteIdx term (hay.drop off) with
  | none => hay.length
  | some rel => off + rel + 1

/-- Effective single-byte line terminator (`10#u8` LF for `CRLF` or `none`). -/
def effectiveLineTermByte (lt : Option LineTerminator) : U8 :=
  match lt with
  | some (.Byte tb) => tb
  | some .CRLF => 10#u8
  | none => 10#u8

/-- Helper: if `hay` has no `term` in `[0, off)` (or `term` does not appear
anywhere in `hay[..off]`), `locateLineStart term hay off ≤ pos` for every
`pos` beyond any terminator before `off`; in particular, every byte equal to
`term` at index `k < off` satisfies `k + 1 ≤ locateLineStart term hay off`,
and `locateLineStart term hay off ≤ off`. -/
theorem locateLineStart_le_of_no_term_after (term : U8) (hay : List U8) (off pos : Nat)
    (hno : ∀ k (hk : k < hay.length), pos ≤ k → k < off → hay[k]'hk ≠ term) :
    locateLineStart term hay off ≤ pos := by
  have go_le : ∀ (idx best : Nat) (l : List U8),
      best ≤ pos →
      (∀ j (hj : j < l.length), pos ≤ idx + j → l[j]'hj ≠ term) →
      locateLineStart.go term idx best l ≤ pos := by
    intro idx best l
    induction l generalizing idx best with
    | nil => intro hb _; exact hb
    | cons b rest ih =>
      intro hb hall
      unfold locateLineStart.go
      apply ih
      · split
        · next heq =>
          by_contra hgt
          have hge : pos ≤ idx + 0 := by scalar_tac
          exact hall 0 (Nat.zero_lt_succ _) hge (by simpa using heq)
        · exact hb
      · intro j hj hge
        have hj' : j + 1 < (b :: rest).length := Nat.succ_lt_succ hj
        have hge' : pos ≤ idx + (j + 1) := by scalar_tac
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hall (j + 1) hj' hge'
  unfold locateLineStart
  apply go_le 0 0 (hay.take off) (Nat.zero_le pos)
  intro j hj hge
  have hj_lt_off : j < off := by
    have hlen : (hay.take off).length ≤ off := List.length_take_le off hay
    exact Nat.lt_of_lt_of_le hj hlen
  have hj_lt_hay : j < hay.length := by
    have hlen : (hay.take off).length ≤ hay.length := List.length_take_le' off hay
    exact Nat.lt_of_lt_of_le hj hlen
  rw [List.getElem_take]
  exact hno j hj_lt_hay (by simpa using hge) hj_lt_off

/-- Helper: `off ≤ locateLineEnd term hay off`. -/
theorem le_locateLineEnd (term : U8) (hay : List U8) (off : Nat) (hoff : off ≤ hay.length) :
    off ≤ locateLineEnd term hay off := by
  unfold locateLineEnd
  cases findByteIdx term (hay.drop off) with
  | none => exact hoff
  | some rel => scalar_tac

/-- Semantic soundness contract for a `Matcher` implementation with respect to a
pure match specification `MatchesAt hay pos m` (meaning match `m` occurs at or
after `pos` in `hay`), under line-oriented search applicability:
1. `find_at` returns the earliest match at or after `pos`, or `Ok none` iff none;
2. `shortest_match_at` and `shortest_match` return `Ok none` iff no match exists,
   and on `Ok (some endPos)` locate a valid endpoint `m.start ≤ endPos ≤ m.end`
   of a match `m` at or after `pos` (preserving shorter endpoints while excluding
   endpoints before every match);
3. `find_candidate_line` satisfies the line-oriented no-false-negative invariant
   under the matcher's effective line terminator `term`:
   - `Ok none` implies no match anywhere in `haystack`;
   - `Ok (some (.Confirmed off))` implies `off ≤ hay.length`, there is a match
     `m` contained in the line `[locateLineStart term hay off, locateLineEnd term hay off)`
     located by `off`, AND no match exists on any strictly earlier line
     (`∀ m', MatchesAt hay 0 m' → locateLineStart term hay off ≤ m'.start.val`);
   - `Ok (some (.Candidate off))` implies `off ≤ hay.length` AND no match exists
     on any strictly earlier line
     (`∀ m', MatchesAt hay 0 m' → locateLineStart term hay off ≤ m'.start.val`);
4. Compatible `new_captures` and group-0 agreement of `captures_at` with
   `find_at` whenever capture groups are supported (`capture_count > 0`);
5. `non_matching_bytes` exclusion on every matched byte;
6. `line_terminator` exclusion (no matched byte equals the line terminator byte
   for single-byte terminators, or contains `\n` for `CRLF`). -/
def MatcherSoundnessModel {M C E : Type} (inst : Matcher M C E) (self : M)
    (MatchesAt : List U8 → Nat → Match → Prop) : Prop :=
  (∀ (haystack : Slice U8) (pos : Usize), pos.val ≤ haystack.val.length →
    inst.find_at self haystack pos ⦃ (res : core.result.Result (Option Match) E) =>
      match res with
      | .Ok (some m) =>
        pos.val ≤ m.start.val ∧ MatchInBounds m haystack.val.length ∧
        MatchesAt haystack.val pos.val m ∧
        (∀ m', MatchesAt haystack.val pos.val m' → m.start.val ≤ m'.start.val)
      | .Ok none => ∀ m, ¬ MatchesAt haystack.val pos.val m
      | .Err _ => True ⦄) ∧
  (∀ (haystack : Slice U8) (pos : Usize), pos.val ≤ haystack.val.length →
    inst.shortest_match_at self haystack pos ⦃ (res : core.result.Result (Option Usize) E) =>
      match res with
      | .Ok none => ∀ m, ¬ MatchesAt haystack.val pos.val m
      | .Ok (some endPos) =>
        pos.val ≤ endPos.val ∧ endPos.val ≤ haystack.val.length ∧
        (∃ m, MatchesAt haystack.val pos.val m ∧
          m.start.val ≤ endPos.val ∧ endPos.val ≤ m.end.val)
      | .Err _ => True ⦄) ∧
  (∀ (haystack : Slice U8),
    inst.shortest_match self haystack ⦃ (res : core.result.Result (Option Usize) E) =>
      match res with
      | .Ok none => ∀ m, ¬ MatchesAt haystack.val 0 m
      | .Ok (some endPos) =>
        endPos.val ≤ haystack.val.length ∧
        (∃ m, MatchesAt haystack.val 0 m ∧
          m.start.val ≤ endPos.val ∧ endPos.val ≤ m.end.val)
      | .Err _ => True ⦄) ∧
  (inst.line_terminator self ⦃ (lt : Option LineTerminator) =>
    let term := effectiveLineTermByte lt
    ∀ (haystack : Slice U8),
      inst.find_candidate_line self haystack
        ⦃ (res : core.result.Result (Option LineMatchKind) E) =>
        match res with
        | .Ok none => ∀ m, ¬ MatchesAt haystack.val 0 m
        | .Ok (some (.Confirmed off)) =>
          let ls := locateLineStart term haystack.val off.val
          let le := locateLineEnd term haystack.val off.val
          off.val ≤ haystack.val.length ∧
          (∃ m, MatchesAt haystack.val 0 m ∧ ls ≤ m.start.val ∧ m.end.val ≤ le) ∧
          (∀ m', MatchesAt haystack.val 0 m' → ls ≤ m'.start.val)
        | .Ok (some (.Candidate off)) =>
          let ls := locateLineStart term haystack.val off.val
          off.val ≤ haystack.val.length ∧
          (∀ m', MatchesAt haystack.val 0 m' → ls ≤ m'.start.val)
        | .Err _ => True ⦄ ⦄) ∧
  (inst.capture_count self ⦃ (cnt : Usize) =>
    cnt.val > 0 →
    inst.new_captures self ⦃ (nc : core.result.Result C E) =>
      match nc with
      | .Err _ => True
      | .Ok caps =>
        ∀ (haystack : Slice U8) (pos : Usize), pos.val ≤ haystack.val.length →
          inst.captures_at self haystack pos caps ⦃ ((r, caps') : core.result.Result Bool E × C) =>
            match r with
            | .Ok true =>
              inst.CapturesInst.get caps' 0#usize ⦃ (o : Option Match) =>
                ∃ m, o = some m ∧ pos.val ≤ m.start.val ∧ MatchInBounds m haystack.val.length ∧
                  MatchesAt haystack.val pos.val m ⦄
            | .Ok false => ∀ m, ¬ MatchesAt haystack.val pos.val m
            | .Err _ => True ⦄ ⦄ ⦄) ∧
  (inst.non_matching_bytes self ⦃ (res : Option ByteSet) =>
    match res with
    | none => True
    | some bs =>
      ∀ (hay : List U8) (pos : Nat) (m : Match),
        MatchesAt hay pos m →
        ∀ b ∈ sliceRange hay m.start.val m.end.val, byteSetMem bs b = false ⦄) ∧
  (inst.line_terminator self ⦃ (res : Option LineTerminator) =>
    match res with
    | none => True
    | some lt =>
      ∀ (hay : List U8) (pos : Nat) (m : Match),
        MatchesAt hay pos m →
        ∀ b ∈ sliceRange hay m.start.val m.end.val,
          match lt with
          | .Byte tb => b ≠ tb
          | .CRLF => b ≠ 10#u8 ⦄)

/-! ## Pure loop specifications for `try_find_iter_at` and `try_captures_iter_at` -/

/-- Pure status specification of `Matcher::try_find_iter_at`.
(Extraction signature note: Aeneas erases the final callback state `matched : F`
from the return type of `Matcher.try_find_iter_at.default`, returning only
`Result (Result Unit E2) E`; this function specifies that exact status.) -/
def tryFindIterSpec {F E E2 : Type} (haystackLen : Nat)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → core.result.Result Bool E2 × F)
    (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result (core.result.Result Unit E2) E :=
  if lastEnd > haystackLen then
    .Ok (.Ok ())
  else
    match findFn lastEnd with
    | .Err err => .Err err
    | .Ok none => .Ok (.Ok ())
    | .Ok (some m) =>
      if m.start = m.end then
        let nextEnd := m.end.val + 1
        if lastEnd < nextEnd then
          if some m.end.val = lastMatch then
            tryFindIterSpec haystackLen findFn cbFn matched nextEnd lastMatch
          else
            let (r, matched1) := cbFn matched m
            match r with
            | .Ok true =>
              tryFindIterSpec haystackLen findFn cbFn matched1 nextEnd (some m.end.val)
            | .Ok false => .Ok (.Ok ())
            | .Err err => .Ok (.Err err)
        else
          .Ok (.Ok ())
      else
        let nextEnd := m.end.val
        if lastEnd < nextEnd then
          let (r, matched1) := cbFn matched m
          match r with
          | .Ok true =>
            tryFindIterSpec haystackLen findFn cbFn matched1 nextEnd (some m.end.val)
          | .Ok false => .Ok (.Ok ())
          | .Err err => .Ok (.Err err)
        else
          .Ok (.Ok ())
termination_by haystackLen + 1 - lastEnd

/-- Helper: when the callback never returns `.Err ()` (as in `find_iter_at`'s
`Result<(), ()>` wrapper), `tryFindIterSpec` never produces `.Ok (.Err ())`. -/
theorem tryFindIterSpec_alwaysOk_ne_err {F E : Type} (haystackLen : Nat)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → Bool × F)
    (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    tryFindIterSpec (E2 := Unit) haystackLen findFn
      (fun f m => let (b, f') := cbFn f m; (.Ok b, f'))
      matched lastEnd lastMatch ≠ .Ok (.Err ()) := by
  suffices ∀ n (f : F) (le : Nat) (lm : Option Nat),
      haystackLen + 1 - le ≤ n →
      tryFindIterSpec (E2 := Unit) haystackLen findFn
        (fun st m => let (b, st') := cbFn st m; (.Ok b, st')) f le lm ≠ .Ok (.Err ()) from
    this (haystackLen + 1 - lastEnd) matched lastEnd lastMatch (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro f le lm hle
    unfold tryFindIterSpec
    have hgt : le > haystackLen := by scalar_tac
    simp [hgt]
  | succ k ih =>
    intro f le lm hle
    unfold tryFindIterSpec
    split
    · simp
    · cases hfind : findFn le with
      | Err e => simp
      | Ok o =>
        cases o with
        | none => simp
        | some m =>
          dsimp only
          split
          · split
            · split
              · apply ih; scalar_tac
              · cases hcb : cbFn f m with
                | mk b f1 =>
                  cases b with
                  | false => simp
                  | true =>
                    dsimp only
                    apply ih; scalar_tac
            · simp
          · split
            · cases hcb : cbFn f m with
              | mk b f1 =>
                cases b with
                | false => simp
                | true =>
                  dsimp only
                  apply ih; scalar_tac
            · simp

/-- Pure specification of `Matcher::find_iter_at` (infallible `Bool` callback,
matching Rust's `Result<(), ()>` specialization and `.unwrap()`). -/
def findIterSpec {F E : Type} (haystackLen : Nat)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → Bool × F)
    (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result Unit E :=
  match tryFindIterSpec (E2 := Unit) haystackLen findFn
      (fun f m => let (b, f') := cbFn f m; (.Ok b, f'))
      matched lastEnd lastMatch with
  | .Ok (.Ok ()) => .Ok ()
  | .Ok (.Err ()) => .Ok ()
  | .Err err => .Err err

/-- Outcome of `Matcher::try_captures_iter_at`: either normal termination with
`(status, finalCaps)` or a panic due to an `Ok true` capture result whose
group `0` is `none` (either initially or after any finite successful prefix).
(Extraction signature note: Aeneas erases the final callback state `matched : F`
from `Matcher.try_captures_iter_at.default`, returning `(status, finalCaps)`.) -/
inductive CapturesIterOutcome (C E E2 : Type) where
  | Done (status : core.result.Result (core.result.Result Unit E2) E) (caps' : C)
  | MissingGroup0

/-- Pure specification of `Matcher::try_captures_iter_at`'s capture-iteration
loop, explicitly tracking both normal termination and reachable post-prefix
missing-group-0 panics. -/
def tryCapturesIterOutcome {C F E E2 : Type} (haystackLen : Nat)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → core.result.Result Bool E2 × F)
    (caps : C) (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    CapturesIterOutcome C E E2 :=
  if lastEnd > haystackLen then
    .Done (.Ok (.Ok ())) caps
  else
    let (r, caps1) := capFn lastEnd caps
    match r with
    | .Err err => .Done (.Err err) caps1
    | .Ok false => .Done (.Ok (.Ok ())) caps1
    | .Ok true =>
      match firstMatchFn caps1 with
      | none => .MissingGroup0
      | some m =>
        if m.start = m.end then
          let nextEnd := m.end.val + 1
          if lastEnd < nextEnd then
            if some m.end.val = lastMatch then
              tryCapturesIterOutcome haystackLen capFn firstMatchFn cbFn
                caps1 matched nextEnd lastMatch
            else
              let (r1, matched1) := cbFn matched caps1
              match r1 with
              | .Ok true =>
                tryCapturesIterOutcome haystackLen capFn firstMatchFn cbFn
                  caps1 matched1 nextEnd (some m.end.val)
              | .Ok false => .Done (.Ok (.Ok ())) caps1
              | .Err err => .Done (.Ok (.Err err)) caps1
          else
            .Done (.Ok (.Ok ())) caps1
        else
          let nextEnd := m.end.val
          if lastEnd < nextEnd then
            let (r1, matched1) := cbFn matched caps1
            match r1 with
            | .Ok true =>
              tryCapturesIterOutcome haystackLen capFn firstMatchFn cbFn
                caps1 matched1 nextEnd (some m.end.val)
            | .Ok false => .Done (.Ok (.Ok ())) caps1
            | .Err err => .Done (.Ok (.Err err)) caps1
          else
            .Done (.Ok (.Ok ())) caps1
termination_by haystackLen + 1 - lastEnd

/-- Helper: when the callback never returns `.Err ()` (as in `captures_iter_at`'s
`Result<(), ()>` wrapper), `tryCapturesIterOutcome` never produces
`.Done (.Ok (.Err ())) _`. -/
theorem tryCapturesIterOutcome_alwaysOk_ne_err {C F E : Type} (haystackLen : Nat)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F)
    (caps : C) (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) (outCaps : C) :
    tryCapturesIterOutcome (E2 := Unit) haystackLen capFn firstMatchFn
      (fun f c => let (b, f') := cbFn f c; (.Ok b, f'))
      caps matched lastEnd lastMatch ≠ .Done (.Ok (.Err ())) outCaps := by
  suffices ∀ n (cs : C) (f : F) (le : Nat) (lm : Option Nat),
      haystackLen + 1 - le ≤ n →
      tryCapturesIterOutcome (E2 := Unit) haystackLen capFn firstMatchFn
        (fun st c => let (b, st') := cbFn st c; (.Ok b, st'))
        cs f le lm ≠ .Done (.Ok (.Err ())) outCaps from
    this (haystackLen + 1 - lastEnd) caps matched lastEnd lastMatch (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro cs f le lm hle
    unfold tryCapturesIterOutcome
    have hgt : le > haystackLen := by scalar_tac
    simp [hgt]
  | succ k ih =>
    intro cs f le lm hle
    unfold tryCapturesIterOutcome
    split
    · simp
    · cases hcap : capFn le cs with
      | mk r caps1 =>
        dsimp only
        cases r with
        | Err e => simp
        | Ok b =>
          cases b with
          | false => simp
          | true =>
            cases hfm : firstMatchFn caps1 with
            | none => simp
            | some m =>
              dsimp only
              split
              · split
                · split
                  · apply ih; scalar_tac
                  · cases hcb : cbFn f caps1 with
                    | mk b1 f1 =>
                      cases b1 with
                      | false => simp
                      | true =>
                        dsimp only
                        apply ih; scalar_tac
                · simp
              · split
                · cases hcb : cbFn f caps1 with
                  | mk b1 f1 =>
                    cases b1 with
                    | false => simp
                    | true =>
                      dsimp only
                      apply ih; scalar_tac
                · simp

/-- Pure specification of `Matcher::captures_iter_at` (infallible `Bool`
callback, matching Rust's `Result<(), ()>` specialization and `.unwrap()`)
returning `Option (Result Unit E × C)` (`none` on missing group 0). -/
def capturesIterSpec {C F E : Type} (haystackLen : Nat)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F)
    (caps : C) (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    Option (core.result.Result Unit E × C) :=
  match tryCapturesIterOutcome (E2 := Unit) haystackLen capFn firstMatchFn
      (fun f c => let (b, f') := cbFn f c; (.Ok b, f'))
      caps matched lastEnd lastMatch with
  | .MissingGroup0 => none
  | .Done (.Ok (.Ok ())) caps' => some (.Ok (), caps')
  | .Done (.Ok (.Err ())) caps' => some (.Ok (), caps')
  | .Done (.Err err) caps' => some (.Err err, caps')

/-! ## Opaque contracts tied to recorded opaque boundaries (`opaque-011`, `014`, `015`) -/

/-- Model-parameterized contract for `format_bitset_debug`, parameterized by
formatter type `Fmt` so the returning witness establishes `FormatBitsetDebugModel`
directly. Note: `core.fmt.Formatter` is an opaque Rust type whose inhabitance
is assumed at Rust call sites; only non-panicking `fmt::Result` return is
observable across the extraction boundary. -/
def FormatBitsetDebugModel {Fmt : Type}
    (f : BitSet → Fmt →
      Result (core.result.Result Unit core.fmt.Error × Fmt)) : Prop :=
  ∀ (bs : BitSet) (fmt : Fmt),
    f bs fmt ⦃ ((res, _fmt') : core.result.Result Unit core.fmt.Error × Fmt) =>
      match res with
      | .Ok () => True
      | .Err _ => True ⦄

/-- Opaque contract for `grep_matcher::format_bitset_debug`
(`opaque-011-grep_matcher-format_bitset_debug`): returns a `fmt::Result` without
panicking. -/
def FormatBitsetDebugContract : Prop :=
  FormatBitsetDebugModel format_bitset_debug

/-- Dispatch-consistent relation requiring a `Matcher` dictionary's selected
`try_find_iter_at` method to agree with `tryFindIterSpec` at Rust's actual
`E2 := Unit` specialization (matching `find_iter_at`'s `Result<(), ()>`
wrapper + `.unwrap()`). -/
def TryFindIterAtDispatchModel {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize)
    (findFn : Nat → core.result.Result (Option Match) E) : Prop :=
  ∀ {F : Type} (fnInst : FnMut F Match (core.result.Result Bool Unit))
    (Inv : Nat → F → Prop) (matched : F)
    (cbFn : F → Match → core.result.Result Bool Unit × F),
    Inv pos.val matched →
    CallbackModel fnInst Inv
      (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m haystack.val.length)
      resBoolContinue cbFn →
    inst.try_find_iter_at fnInst self haystack pos matched ⦃
      (res : core.result.Result (core.result.Result Unit Unit) E) =>
      res = tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none ⦄

/-- Model-parameterized contract for `Matcher::find_iter_at` default method,
conditioned on `TryFindIterAtDispatchModel` at `E2 := Unit` so overriding
`try_find_iter_at` implementations are respected rather than bypassed. -/
def MatcherFindIterAtModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F Match Bool →
      M → Slice U8 → Usize → F → Result (core.result.Result Unit E)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
    (Inv : Nat → F → Prop) (self : M) (haystack : Slice U8) (pos : Usize) (matched : F)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → Bool × F),
    haystack.val.length < Usize.max →
    Inv pos.val matched →
    TryFindIterAtDispatchModel inst self haystack pos findFn →
    CallbackModel fnInst Inv
      (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m haystack.val.length)
      id cbFn →
    f inst fnInst self haystack pos matched ⦃ (res : core.result.Result Unit E) =>
      match res with
      | .Ok () => findIterSpec haystack.val.length findFn cbFn matched pos.val none = .Ok ()
      | .Err e => findIterSpec haystack.val.length findFn cbFn matched pos.val none = .Err e ⦄

/-- Opaque contract for `grep_matcher::Matcher::find_iter_at`
(`opaque-014-grep_matcher-matcher-find_iter_at`): delegates to the dictionary's
`try_find_iter_at` at `E2 := Unit` with an always-`Ok` callback wrapper. -/
def MatcherFindIterAtContract : Prop :=
  MatcherFindIterAtModel (fun inst fnInst => Matcher.find_iter_at.default inst fnInst)

/-- Dispatch-consistent relation requiring a `Matcher` dictionary's selected
`try_captures_iter_at` method to agree with `tryCapturesIterOutcome` at Rust's
actual `E2 := Unit` specialization (matching `captures_iter_at`'s
`Result<(), ()>` wrapper + `.unwrap()`). -/
def TryCapturesIterAtDispatchModel {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize) (CapInv : C → Prop)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match) : Prop :=
  ∀ {F : Type} (fnInst : FnMut F C (core.result.Result Bool Unit))
    (Inv : Nat → F → Prop) (caps : C) (matched : F)
    (cbFn : F → C → core.result.Result Bool Unit × F)
    (st : core.result.Result (core.result.Result Unit Unit) E)
    (caps' : C),
    CapInv caps →
    Inv pos.val matched →
    CallbackModel fnInst Inv
      (fun cursor c m =>
        CapInv c ∧ firstMatchFn c = some m ∧ cursor ≤ m.start.val ∧
        MatchInBounds m haystack.val.length)
      resBoolContinue cbFn →
    tryCapturesIterOutcome haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none = .Done st caps' →
    inst.try_captures_iter_at fnInst self haystack pos caps matched ⦃
      ((res, outCaps) : core.result.Result (core.result.Result Unit Unit) E × C) =>
      res = st ∧ outCaps = caps' ⦄

/-- Model-parameterized contract for `Matcher::captures_iter_at` default method,
conditioned on `TryCapturesIterAtDispatchModel` at `E2 := Unit` so overriding
`try_captures_iter_at` implementations are respected rather than bypassed. -/
def MatcherCapturesIterAtModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F C Bool →
      M → Slice U8 → Usize → C → F → Result (core.result.Result Unit E × C)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E) (fnInst : FnMut F C Bool)
    (CapInv : C → Prop) (Inv : Nat → F → Prop)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F)
    (expected : core.result.Result Unit E × C),
    haystack.val.length < Usize.max →
    CapInv caps →
    Inv pos.val matched →
    TryCapturesIterAtDispatchModel inst self haystack pos CapInv capFn firstMatchFn →
    CallbackModel fnInst Inv
      (fun cursor c m =>
        CapInv c ∧ firstMatchFn c = some m ∧ cursor ≤ m.start.val ∧
        MatchInBounds m haystack.val.length)
      id cbFn →
    capturesIterSpec haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none = some expected →
    f inst fnInst self haystack pos caps matched ⦃
      ((res, caps') : core.result.Result Unit E × C) =>
      match res with
      | .Ok () => expected = (.Ok (), caps')
      | .Err e => expected = (.Err e, caps') ⦄

/-- Opaque contract for `grep_matcher::Matcher::captures_iter_at`
(`opaque-015-grep_matcher-matcher-captures_iter_at`): delegates to the
dictionary's `try_captures_iter_at` at `E2 := Unit` with an always-`Ok`
callback wrapper. -/
def MatcherCapturesIterAtContract : Prop :=
  MatcherCapturesIterAtModel (fun inst fnInst => Matcher.captures_iter_at.default inst fnInst)

/-! ## Concrete Returning Implementation Witnesses & Joint Witnesses -/

/-- Concrete `Captures` instance storing an `Option Match` for group `0`,
used across non-empty semantic, iteration, and `as_match` witnesses. -/
def optMatchCaptures : Captures (Option Match) := {
  len := fun _ => ok 1#usize
  get := fun c i => if i.val = 0 then ok c else ok none
  as_match := fun c =>
    match c with
    | some m => ok m
    | none => fail .panic
  is_empty := fun _ => ok false
  interpolate := fun _ _ _ _ _ dst => ok dst
}

/-- Helper: finds the earliest occurrence of byte `97#u8` (`'a'`) at or after
`pos` in `hay`. -/
def findByteA (hay : List U8) (pos : Nat) : Option Match :=
  match findByteIdx 97#u8 (hay.drop pos) with
  | none => none
  | some rel =>
    let s := pos + rel
    if hs : s + 1 ≤ Usize.max then
      have hs1 : s < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      have hs2 : s + 1 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      some { start := UScalar.ofNatCore s hs1, «end» := UScalar.ofNatCore (s + 1) hs2 }
    else none

/-- Semantic match relation for `singleByteMatcher`: `m` matches `'a'` (`97#u8`)
at `m.start.val ≥ pos` with `m.end.val = m.start.val + 1 ≤ hay.length`. -/
def MatchesByteA (hay : List U8) (pos : Nat) (m : Match) : Prop :=
  pos ≤ m.start.val ∧ m.end.val = m.start.val + 1 ∧
  ∃ (h : m.start.val < hay.length), hay[m.start.val] = 97#u8

/-- Concrete non-empty `Matcher` instance matching byte `'a'` (`97#u8`) with
compatible `Option Match` capture storage (`capture_count = 1`), `line_terminator = LF`,
and `non_matching_bytes = none`, used to witness `MatcherSoundnessModel`,
`TryFindIterAtDispatchModel`, `TryCapturesIterAtDispatchModel`, and positive
group-0 capture lookups together without contradiction tricks. -/
noncomputable def singleByteMatcher : Matcher Unit (Option Match) NoError := {
  CapturesInst := optMatchCaptures
  corefmtDisplayInst := NoError.Insts.CoreFmtDisplay
  find_at := fun _ hay pos => ok (.Ok (findByteA hay.val pos.val))
  new_captures := fun _ => ok (.Ok none)
  capture_count := fun _ => ok 1#usize
  capture_index := fun _ _ => ok none
  find := fun _ hay => ok (.Ok (findByteA hay.val 0))
  find_iter := fun _ _ _ _ => ok (.Ok ())
  find_iter_at := fun _ _ _ _ _ => ok (.Ok ())
  try_find_iter := fun _ _ _ _ => ok (.Ok (.Ok ()))
  try_find_iter_at := fun _ _ _ _ _ => ok (.Ok (.Ok ()))
  captures := fun _ hay _ =>
    match findByteA hay.val 0 with
    | some m => ok (.Ok true, some m)
    | none => ok (.Ok false, none)
  captures_iter := fun _ _ _ c _ => ok (.Ok (), c)
  captures_iter_at := fun _ _ _ _ c _ => ok (.Ok (), c)
  try_captures_iter := fun _ _ _ c _ => ok (.Ok (.Ok ()), c)
  try_captures_iter_at := fun _ _ _ _ c _ => ok (.Ok (.Ok ()), c)
  captures_at := fun _ hay pos _ =>
    match findByteA hay.val pos.val with
    | some m => ok (.Ok true, some m)
    | none => ok (.Ok false, none)
  replace := fun _ _ _ dst _ => ok (.Ok (), dst)
  replace_with_captures := fun _ _ _ c dst _ => ok (.Ok (), c, dst)
  replace_with_captures_at := fun _ _ _ _ c dst _ => ok (.Ok (), c, dst)
  is_match := fun _ hay => ok (.Ok (findByteA hay.val 0).isSome)
  is_match_at := fun _ hay pos => ok (.Ok (findByteA hay.val pos.val).isSome)
  shortest_match := fun _ hay => ok (.Ok ((findByteA hay.val 0).map (·.end)))
  shortest_match_at := fun _ hay pos => ok (.Ok ((findByteA hay.val pos.val).map (·.end)))
  non_matching_bytes := fun _ => ok none
  line_terminator := fun _ => ok (some (.Byte 10#u8))
  find_candidate_line := fun _ hay =>
    ok (.Ok ((findByteA hay.val 0).map (fun m => .Confirmed m.end)))
}

/-- Concrete returning implementation witness for `MatcherFindIterAtModel`
at Rust's actual `E2 := Unit` specialization (delegating to `inst.try_find_iter_at`
with an always-`Ok` `Unit`-error wrapper and `.unwrap()`), together with an
inhabited invocation on `singleByteMatcher` with a non-empty haystack and a
previous-end slicing callback. -/
theorem matcherFindIterAtModel_witness :
    ∃ f, MatcherFindIterAtModel f ∧
      ∃ (hay : Slice U8) (cb : FnMut Nat Match Bool),
        hay.val.length < Usize.max ∧
        TryFindIterAtDispatchModel singleByteMatcher () hay 0#usize (fun _ => .Ok none) ∧
        CallbackModel cb (fun cursor prevEnd => prevEnd ≤ cursor)
          (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m hay.val.length)
          id (fun _ m => (true, m.end.val)) := by
  let f : ∀ {M F C E : Type}, Matcher M C E → FnMut F Match Bool →
      M → Slice U8 → Usize → F → Result (core.result.Result Unit E) :=
    fun {M F C E} inst fnInst self haystack pos matched => do
      let wrap : FnMut F Match (core.result.Result Bool Unit) := {
        FnOnceInst := { call_once := fun st m => do
          let b ← fnInst.FnOnceInst.call_once st m
          ok (.Ok b) }
        call_mut := fun st m => do
          let p ← fnInst.call_mut st m
          ok (.Ok p.1, p.2)
      }
      let r ← inst.try_find_iter_at wrap self haystack pos matched
      match r with
      | .Ok (.Ok ()) => ok (.Ok ())
      | .Ok (.Err ()) => fail .panic
      | .Err err => ok (.Err err)
  let hay : Slice U8 := Slice.from [98#u8] (by scalar_tac)
  let cb : FnMut Nat Match Bool := {
    FnOnceInst := { call_once := fun prevEnd m =>
      if prevEnd ≤ m.start.val then ok true else fail .panic }
    call_mut := fun prevEnd m =>
      if prevEnd ≤ m.start.val then ok (true, m.end.val) else fail .panic
  }
  refine ⟨f, ?_, hay, cb, ?_, ?_, ?_⟩
  · intro M F C E inst fnInst Inv self haystack pos matched findFn cbFn _ hInv hDisp hCb
    dsimp only [f]
    let wrap : FnMut F Match (core.result.Result Bool Unit) := {
      FnOnceInst := { call_once := fun st m => do
        let b ← fnInst.FnOnceInst.call_once st m
        ok (.Ok b) }
      call_mut := fun st m => do
        let p ← fnInst.call_mut st m
        ok (.Ok p.1, p.2)
    }
    have hWrapCb : CallbackModel wrap Inv
        (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m haystack.val.length)
        resBoolContinue (fun st m => let (b, st') := cbFn st m; (.Ok b, st')) := by
      intro cursor st m m' hSt hArg
      have hCall := hCb cursor st m m' hSt hArg
      dsimp only [wrap]
      apply WP.spec_bind hCall
      rintro ⟨b, st'⟩ ⟨heq, hCont⟩
      simp only [WP.spec_ok]
      cases hcf : cbFn st m with
      | mk b0 st0 =>
        rw [hcf] at heq
        injection heq with hb hst
        subst hb; subst hst
        refine ⟨rfl, fun hrc => hCont hrc⟩
    have hTry := hDisp wrap Inv matched
      (fun st m => let (b, st') := cbFn st m; (.Ok b, st')) hInv hWrapCb
    have hNeErr := tryFindIterSpec_alwaysOk_ne_err haystack.val.length findFn cbFn
      matched pos.val none
    apply WP.spec_bind hTry
    intro r hr
    cases r with
    | Ok inner =>
      cases inner with
      | Ok u =>
        cases u
        simp only [WP.spec_ok, findIterSpec, ← hr]
      | Err e =>
        cases e
        exact absurd hr.symm hNeErr
    | Err err =>
      simp only [WP.spec_ok, findIterSpec, ← hr]
  · simp only [hay, Slice.from_val, List.length_cons, List.length_nil]
    scalar_tac
  · intro F fnInst Inv matched cbFn _ _
    simp only [singleByteMatcher, WP.spec_ok]
    unfold tryFindIterSpec
    simp [hay]
  · intro cursor prevEnd m m' hInv ⟨hm, hle1, _⟩
    rw [hm]
    have hle : prevEnd ≤ m.start.val := Nat.le_trans hInv hle1
    simp only [cb, hle, ↓reduceIte, WP.spec_ok, true_and]
    intro _
    unfold iterNextEnd
    split
    · scalar_tac
    · exact Nat.le_refl _

/-- Concrete returning implementation witness for `MatcherCapturesIterAtModel`
at Rust's actual `E2 := Unit` specialization (delegating to
`inst.try_captures_iter_at` with an always-`Ok` `Unit`-error wrapper and
`.unwrap()`), together with a genuinely delivering `realCapIterMatcher` on
`hay = [97, 98]` (`"ab"`) that delivers `some [0, 1)` to a Boolean callback
(updating `prevEnd` from `0` to `1`) and completes with `(.Ok (), none)`. -/
theorem matcherCapturesIterAtModel_witness :
    ∃ f, MatcherCapturesIterAtModel f ∧
      ∃ (mInst : Matcher Unit (Option Match) NoError)
        (hay : Slice U8) (cb : FnMut Nat (Option Match) Bool),
        let capFn : Nat → Option Match → core.result.Result Bool NoError × Option Match :=
          fun pos _ =>
            match findByteA hay.val pos with
            | some m => (.Ok true, some m)
            | none => (.Ok false, none)
        let cbFn : Nat → Option Match → Bool × Nat :=
          fun _ c => (true, match c with | some m => m.end.val | none => 0)
        hay.val.length < Usize.max ∧
        TryCapturesIterAtDispatchModel mInst () hay 0#usize (fun _ => True) capFn id ∧
        CallbackModel cb (fun cursor prevEnd => prevEnd ≤ cursor)
          (fun cursor c m =>
            True ∧ c = some m ∧ cursor ≤ m.start.val ∧ MatchInBounds m hay.val.length)
          id cbFn ∧
        capturesIterSpec hay.val.length capFn id cbFn none 0 0 none =
          some (.Ok (), none) := by
  let f : ∀ {M F C E : Type}, Matcher M C E → FnMut F C Bool →
      M → Slice U8 → Usize → C → F → Result (core.result.Result Unit E × C) :=
    fun {M F C E} inst fnInst self haystack pos caps matched => do
      let wrap : FnMut F C (core.result.Result Bool Unit) := {
        FnOnceInst := { call_once := fun st c => do
          let b ← fnInst.FnOnceInst.call_once st c
          ok (.Ok b) }
        call_mut := fun st c => do
          let p ← fnInst.call_mut st c
          ok (.Ok p.1, p.2)
      }
      let p ← inst.try_captures_iter_at wrap self haystack pos caps matched
      match p.1 with
      | .Ok (.Ok ()) => ok (.Ok (), p.2)
      | .Ok (.Err ()) => fail .panic
      | .Err err => ok (.Err err, p.2)
  let hay : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
  let m0 : Match := { start := 0#usize, «end» := 1#usize }
  let realCapIterMatcher : Matcher Unit (Option Match) NoError := {
    singleByteMatcher with
    try_captures_iter_at := fun {F E2} fnInst _ _ _ _ matched => do
      let (res, _) ← fnInst.call_mut matched (some m0)
      match res with
      | .Ok true => ok (.Ok (.Ok ()), none)
      | .Ok false => ok (.Ok (.Ok ()), some m0)
      | .Err e => ok (.Ok (.Err e), some m0)
  }
  let cb : FnMut Nat (Option Match) Bool := {
    FnOnceInst := { call_once := fun prevEnd c =>
      match c with
      | some m => if prevEnd ≤ m.start.val then ok true else fail .panic
      | none => fail .panic }
    call_mut := fun prevEnd c =>
      match c with
      | some m => if prevEnd ≤ m.start.val then ok (true, m.end.val) else fail .panic
      | none => fail .panic
  }
  refine ⟨f, ?_, realCapIterMatcher, hay, cb, ?_, ?_, ?_, ?_⟩
  · intro M F C E inst fnInst CapInv Inv self haystack pos caps matched
      capFn firstMatchFn cbFn expected _ hCapInv hInv hDisp hCb hExp
    dsimp only [f]
    let wrap : FnMut F C (core.result.Result Bool Unit) := {
      FnOnceInst := { call_once := fun st c => do
        let b ← fnInst.FnOnceInst.call_once st c
        ok (.Ok b) }
      call_mut := fun st c => do
        let p ← fnInst.call_mut st c
        ok (.Ok p.1, p.2)
    }
    have hWrapCb : CallbackModel wrap Inv
        (fun cursor c m =>
          CapInv c ∧ firstMatchFn c = some m ∧ cursor ≤ m.start.val ∧
          MatchInBounds m haystack.val.length)
        resBoolContinue (fun st c => let (b, st') := cbFn st c; (.Ok b, st')) := by
      intro cursor st c m hSt hArg
      have hCall := hCb cursor st c m hSt hArg
      dsimp only [wrap]
      apply WP.spec_bind hCall
      rintro ⟨b, st'⟩ ⟨heq, hCont⟩
      simp only [WP.spec_ok]
      cases hcf : cbFn st c with
      | mk b0 st0 =>
        rw [hcf] at heq
        injection heq with hb hst
        subst hb; subst hst
        refine ⟨rfl, fun hrc => hCont hrc⟩
    unfold capturesIterSpec at hExp
    cases hout : tryCapturesIterOutcome (E2 := Unit) haystack.val.length capFn firstMatchFn
        (fun st c => let (b, st') := cbFn st c; (.Ok b, st'))
        caps matched pos.val none with
    | MissingGroup0 => simp [hout] at hExp
    | Done st caps' =>
      simp only [hout] at hExp
      have hNeErr := tryCapturesIterOutcome_alwaysOk_ne_err haystack.val.length capFn firstMatchFn
        cbFn caps matched pos.val none caps'
      have hTry := hDisp wrap Inv caps matched
        (fun st c => let (b, st') := cbFn st c; (.Ok b, st'))
        st caps' hCapInv hInv hWrapCb hout
      apply WP.spec_bind hTry
      rintro ⟨r, outCaps⟩ ⟨hr, hc⟩
      subst hr; subst hc
      cases r with
      | Ok inner =>
        cases inner with
        | Ok u =>
          cases u
          simp only [Option.some.injEq] at hExp
          simp only [WP.spec_ok, ← hExp]
        | Err e =>
          cases e
          exact absurd hout hNeErr
      | Err err =>
        simp only [Option.some.injEq] at hExp
        simp only [WP.spec_ok, ← hExp]
  · simp only [hay, Slice.from_val, List.length_cons, List.length_nil]
    scalar_tac
  · intro F fnInst Inv caps matched cbFn st caps' _ hInv hCb hout
    have h1max : 0 + 0 + 1 ≤ Usize.max := by scalar_tac
    have h0 : findByteA hay.val 0 = some m0 := by
      simp [findByteA, hay, findByteIdx, h1max, m0]
    have h1 : findByteA hay.val 1 = none := by
      simp [findByteA, hay, findByteIdx]
    have hM0In : MatchInBounds m0 hay.val.length := by
      simp [MatchInBounds, MatchValid, m0, hay]
    have hCall := hCb 0 matched (some m0) m0 hInv ⟨trivial, rfl, Nat.zero_le _, hM0In⟩
    dsimp only [realCapIterMatcher]
    apply WP.spec_bind hCall
    rintro ⟨res, st1⟩ ⟨heq, _⟩
    have hUnf : tryCapturesIterOutcome (E := NoError) (E2 := Unit) hay.val.length
        (fun pos _ => match findByteA hay.val pos with
          | some m => (.Ok true, some m)
          | none => (.Ok false, none))
        id cbFn caps matched 0 none =
        match (cbFn matched (some m0)).1 with
        | .Ok true => .Done (.Ok (.Ok ())) none
        | .Ok false => .Done (.Ok (.Ok ())) (some m0)
        | .Err e => .Done (.Ok (.Err e)) (some m0) := by
      unfold tryCapturesIterOutcome
      have hle : ¬ (0 > hay.val.length) := by simp [hay]
      simp only [hle, ↓reduceIte, h0, id_eq]
      cases hcf : cbFn matched (some m0) with
      | mk r0 st0 =>
        cases r0 with
        | Err e => simp [m0]
        | Ok b =>
          cases b with
          | false => simp [m0]
          | true =>
            simp only [m0, UScalar.ofNatCore_val_eq]
            unfold tryCapturesIterOutcome
            have hle1 : ¬ (1 > hay.val.length) := by simp [hay]
            simp [hle1, h1]
    have h0u : (0#usize).val = 0 := rfl
    rw [h0u, hUnf] at hout
    rw [← heq] at hout
    cases res with
    | Ok b =>
      cases b <;> simp only [CapturesIterOutcome.Done.injEq] at hout <;>
        rcases hout with ⟨rfl, rfl⟩ <;> simp [WP.spec_ok]
    | Err e =>
      simp only [CapturesIterOutcome.Done.injEq] at hout
      rcases hout with ⟨rfl, rfl⟩
      simp [WP.spec_ok]
  · intro cursor prevEnd c m hInv ⟨_, hc, hle1, _⟩
    subst hc
    have hle : prevEnd ≤ m.start.val := Nat.le_trans hInv hle1
    simp only [cb, hle, ↓reduceIte, WP.spec_ok, true_and]
    intro _
    unfold iterNextEnd
    split
    · scalar_tac
    · exact Nat.le_refl _
  · have h1max : 0 + 0 + 1 ≤ Usize.max := by scalar_tac
    have h0 : findByteA hay.val 0 = some m0 := by
      simp [findByteA, hay, findByteIdx, h1max, m0]
    have h1 : findByteA hay.val 1 = none := by
      simp [findByteA, hay, findByteIdx]
    unfold capturesIterSpec
    unfold tryCapturesIterOutcome
    have hle0 : ¬ (0 > hay.val.length) := by simp [hay]
    have hle1 : ¬ (1 > hay.val.length) := by simp [hay]
    simp only [hle0, ↓reduceIte, h0, id_eq, m0, UScalar.ofNatCore_val_eq]
    unfold tryCapturesIterOutcome
    simp [hle1, h1]

/-- Joint returning witness for `Captures.interpolate` and `Captures.as_match`
covering ALL shared and local hypotheses simultaneously:
1. Shared external operations: `MemchrModel`, `VecExtendSliceU8Model`, and
   `GrepMatcherCoreOpsModel`;
2. `CapturesGetModel` with a positive group-0 `as_match` (`some [0, 2)`) AND
   valid groups `1` (`[0, 1)`), `2` (`[1, 2)`) alongside unaccessed OOB group `3` (`[0, 5)`);
3. Stateful `Bool`-toggling `NameResolverModel` producing `"ab"` from `"$x$x"`;
4. Repeated-expansion OOB panic (`"$1$1$3"` expanding `$1` twice before `$3`)
   with exact `interpolatePrefixLen = 2` and `dst.length + 2 ≤ Isize.max.toNat`. -/
theorem capturesInterpolateModels_witness :
    ∃ (fMemchr : U8 → Slice U8 → Result (Option Usize))
      (fExtend : Vec U8 → Slice U8 → Result (Vec U8))
      (fLast : Slice U8 → Result (Option U8))
      (fFromRef : U8 → Result (Slice U8))
      (fMapOr : ∀ {F : Type}, FnOnce F U8 Bool → Option U8 → Bool → F → Result Bool)
      (fOptEq : Option Usize → Option Usize → Result Bool)
      (fFromUtf8 : Slice U8 → Result (core.result.Result Str Unit))
      (fParseU32 : Str → Result (core.result.Result U32 Unit))
      (capsInst : Captures Unit)
      (fnInst : FnMut Bool Str (Option Usize))
      (hay repOk repRepOob : Slice U8) (dst : Vec U8),
      let getFn : Nat → Option Match := fun
        | 0 => some { start := 0#usize, «end» := 2#usize }
        | 1 => some { start := 0#usize, «end» := 1#usize }
        | 2 => some { start := 1#usize, «end» := 2#usize }
        | 3 => some { start := 0#usize, «end» := 5#usize }
        | _ => none
      let resolveFn : Bool → List U8 → Option Nat × Bool := fun st _ =>
        if st then (some 2, false) else (some 1, true)
      MemchrContract fMemchr ∧
      VecExtendSliceU8Contract fExtend ∧
      GrepMatcherCoreOpsModel fLast fFromRef fMapOr fOptEq fFromUtf8 fParseU32 ∧
      CapturesGetModel capsInst () getFn ∧
      getFn 0 = some { start := 0#usize, «end» := 2#usize } ∧
      NameResolverModel fnInst (fun _ => True) resolveFn ∧
      interpolateBytes resolveFn getFn hay.val false repOk.val = some ([97#u8, 98#u8], false) ∧
      dst.val.length + 2 ≤ Isize.max.toNat ∧
      interpolateBytes resolveFn getFn hay.val false repRepOob.val = none ∧
      interpolatePrefixLen resolveFn getFn hay.val false repRepOob.val = 2 ∧
      dst.val.length + interpolatePrefixLen resolveFn getFn hay.val false repRepOob.val ≤
        Isize.max.toNat := by
  obtain ⟨fMemchr, hMemchr, _⟩ := memchrContract_witness
  obtain ⟨fExtend, hExtend, _⟩ := vecExtendSliceU8Contract_witness
  obtain ⟨fLast, fFromRef, fMapOr, fOptEq, fFromUtf8, fParseU32, hCore, _⟩ :=
    grepMatcherCoreContract_witness
  let getFn : Nat → Option Match := fun
    | 0 => some { start := 0#usize, «end» := 2#usize }
    | 1 => some { start := 0#usize, «end» := 1#usize }
    | 2 => some { start := 1#usize, «end» := 2#usize }
    | 3 => some { start := 0#usize, «end» := 5#usize }
    | _ => none
  let capsInst : Captures Unit := {
    len := fun _ => ok 4#usize
    get := fun _ i => ok (getFn i.val)
    as_match := fun _ => ok { start := 0#usize, «end» := 2#usize }
    is_empty := fun _ => ok false
    interpolate := fun _ _ _ _ _ dst => ok dst
  }
  let resolveFn : Bool → List U8 → Option Nat × Bool := fun st _ =>
    if st then (some 2, false) else (some 1, true)
  let fnInst : FnMut Bool Str (Option Usize) := {
    FnOnceInst := { call_once := fun st _ => ok (some (if st then 2#usize else 1#usize)) }
    call_mut := fun st _ =>
      if st then ok (some 2#usize, false) else ok (some 1#usize, true)
  }
  let hay : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
  let repOk : Slice U8 := Slice.from [36#u8, 120#u8, 36#u8, 120#u8] (by scalar_tac)
  let repRepOob : Slice U8 :=
    Slice.from [36#u8, 49#u8, 36#u8, 49#u8, 36#u8, 51#u8] (by scalar_tac)
  let dst : Vec U8 := Vec.from [] (Nat.zero_le _)
  have hCap2 : dst.val.length + 2 ≤ Isize.max.toNat := by
    simp only [dst, Vec.from_val, List.length_nil]
    have h1 : (2 : Int) ≤ Isize.max := by scalar_tac
    have h2 := Int.toNat_le_toNat h1
    simpa using h2
  have h1u : 1 ≤ U32.max := by scalar_tac
  have h3u : 3 ≤ U32.max := by scalar_tac
  have hPref : interpolatePrefixLen resolveFn getFn hay.val false repRepOob.val = 2 := by
    simp only [hay, repRepOob, Slice.from_val]
    simp [interpolatePrefixLen, findByteIdx, findCapRefBytes, isValidCapLetterSpec,
      parseAsciiU32Nat, parseAsciiDigitsAux, matchInBoundsBool, sliceRange, List.slice,
      Option.filter, h1u, h3u, getFn]
  refine ⟨fMemchr, fExtend, fLast, fFromRef, fMapOr, fOptEq, fFromUtf8, fParseU32,
    capsInst, fnInst, hay, repOk, repRepOob, dst,
    hMemchr, hExtend, hCore, ?_, rfl, ?_, ?_, hCap2, ?_, hPref, ?_⟩
  · intro i
    simp [capsInst, getFn]
  · intro f capName _ _ _
    cases f <;> simp [fnInst]
  · simp only [hay, repOk, Slice.from_val]
    simp [interpolateBytes, findByteIdx, findCapRefBytes, isValidCapLetterSpec,
      parseAsciiU32Nat, parseAsciiDigitsAux, matchInBoundsBool, sliceRange, List.slice]
  · simp only [hay, repRepOob, Slice.from_val]
    simp [interpolateBytes, findByteIdx, findCapRefBytes, isValidCapLetterSpec,
      parseAsciiU32Nat, parseAsciiDigitsAux, matchInBoundsBool, Option.filter, h1u, h3u]
  · change dst.val.length +
      interpolatePrefixLen resolveFn getFn hay.val false repRepOob.val ≤ Isize.max.toNat
    rw [hPref]
    exact hCap2

/-- Concrete returning witness directly establishing `FormatBitsetDebugModel`
at the inhabited formatter type `Unit` (with `core.fmt.Formatter` inhabitance
separately assumed at Rust call sites because `Formatter` is opaque). -/
theorem formatBitsetDebugModel_witness :
    ∃ (f : BitSet → Unit → Result (core.result.Result Unit core.fmt.Error × Unit))
      (bs : BitSet) (_fmt : Unit),
      bs = (0#u64, 0#u64, 0#u64, 0#u64) ∧
      FormatBitsetDebugModel f :=
  ⟨fun _ fm => ok (.Ok (), fm), (0#u64, 0#u64, 0#u64, 0#u64), (), rfl,
    fun _ _ => by simp⟩

/-- Joint returning witness covering ALL distinct iteration, callback, capture,
and soundness hypothesis sets using the EXACT SAME haystack, matcher, initial
buffer, invariant, callback, and transition function inside each behavioral law
and its corresponding outcome equation (plus shared `GrepMatcherCoreOpsModel`):
1. Normal `try_find_iter_at`: `singleByteMatcher` on `hay = "aba"` with BOTH an
   always-continuing `cbFind` AND an early-stopping `cbFindStop` (with matching
   `CallbackModel` AND `tryFindIterSpec = .Ok (.Ok ())` equations);
2. Normal `try_captures_iter_at`: `singleByteMatcher` on `hay = "aba"` with
   `CapInv c := c.isSome = true`, initial buffer `some [0, 1)` satisfying
   `CapInv`, `cbCap` previous-end slicing callback, AND
   `tryCapturesIterOutcome ... = .Done (.Ok (.Ok ())) none` (showing terminal
   `Ok false` safely breaks `CapInv` after the final step);
3. Malformed `try_captures_iter_at` (`MissingGroup0` after continuing prefix):
   concrete `malformedCapMatcher` on `hay2 = "ab"` with `CapInv := fun _ => True`,
   initial buffer `none`, matching `CapturesAtModel`, the SAME `cbCap` callback,
   AND `tryCapturesIterOutcome ... = .MissingGroup0`;
4. Non-empty `MatcherSoundnessModel` for `singleByteMatcher` / `MatchesByteA`
   PLUS an explicit two-line negative check confirming `Confirmed 2` and
   `Candidate 2` on `"a\nb"` (`[97, 10, 98]`) are rejected. -/
theorem matcherIterationModels_witness :
    ∃ (fLast : Slice U8 → Result (Option U8))
      (fFromRef : U8 → Result (Slice U8))
      (fMapOr : ∀ {F : Type}, FnOnce F U8 Bool → Option U8 → Bool → F → Result Bool)
      (fOptEq : Option Usize → Option Usize → Result Bool)
      (fFromUtf8 : Slice U8 → Result (core.result.Result Str Unit))
      (fParseU32 : Str → Result (core.result.Result U32 Unit))
      (hay hay2 : Slice U8)
      (cbFind cbFindStop : FnMut Nat Match (core.result.Result Bool Unit))
      (cbCap : FnMut Nat (Option Match) (core.result.Result Bool Unit))
      (malformedCapMatcher : Matcher Unit (Option Match) Unit),
      let m0 : Match := { start := 0#usize, «end» := 1#usize }
      let findA : Nat → core.result.Result (Option Match) NoError :=
        fun pos => .Ok (findByteA hay.val pos)
      let capA : Nat → Option Match → core.result.Result Bool NoError × Option Match :=
        fun pos _ => match findByteA hay.val pos with
          | some m => (.Ok true, some m)
          | none => (.Ok false, none)
      let cbFindFn : Nat → Match → core.result.Result Bool Unit × Nat :=
        fun _ m => (.Ok true, m.end.val)
      let cbStopFn : Nat → Match → core.result.Result Bool Unit × Nat :=
        fun prevEnd m => (if prevEnd = 0 then .Ok false else .Ok true, m.end.val)
      let cbCapFn : Nat → Option Match → core.result.Result Bool Unit × Nat :=
        fun _ c => (.Ok true, match c with | some m => m.end.val | none => 0)
      let capFail : Nat → Option Match → core.result.Result Bool Unit × Option Match :=
        fun pos _ => if pos = 0 then (.Ok true, some m0) else (.Ok true, none)
      GrepMatcherCoreOpsModel fLast fFromRef fMapOr fOptEq fFromUtf8 fParseU32 ∧
      hay.val.length < Usize.max ∧
      FindAtModel singleByteMatcher () hay findA ∧
      CallbackModel cbFind (fun cursor prevEnd => prevEnd ≤ cursor)
        (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m hay.val.length)
        resBoolContinue cbFindFn ∧
      tryFindIterSpec hay.val.length findA cbFindFn 0 0 none = .Ok (.Ok ()) ∧
      CallbackModel cbFindStop (fun cursor prevEnd => prevEnd ≤ cursor)
        (fun cursor m m' => m' = m ∧ cursor ≤ m.start.val ∧ MatchInBounds m hay.val.length)
        resBoolContinue cbStopFn ∧
      tryFindIterSpec hay.val.length findA cbStopFn 0 0 none = .Ok (.Ok ()) ∧
      CapturesAtModel singleByteMatcher () hay (fun c => c.isSome = true) capA id ∧
      (some m0).isSome = true ∧
      CallbackModel cbCap (fun cursor prevEnd => prevEnd ≤ cursor)
        (fun cursor c m =>
          c = some m ∧ cursor ≤ m.start.val ∧ MatchInBounds m hay.val.length)
        resBoolContinue cbCapFn ∧
      tryCapturesIterOutcome hay.val.length capA id cbCapFn (some m0) 0 0 none =
        .Done (.Ok (.Ok ())) none ∧
      hay2.val.length < Usize.max ∧
      CapturesAtModel malformedCapMatcher () hay2 (fun _ => True) capFail id ∧
      CallbackModel cbCap (fun cursor prevEnd => prevEnd ≤ cursor)
        (fun cursor c m =>
          c = some m ∧ cursor ≤ m.start.val ∧ MatchInBounds m hay2.val.length)
        resBoolContinue cbCapFn ∧
      tryCapturesIterOutcome hay2.val.length capFail id cbCapFn none 0 0 none =
        .MissingGroup0 ∧
      MatcherSoundnessModel singleByteMatcher () MatchesByteA ∧
      (locateLineStart 10#u8 [97#u8, 10#u8, 98#u8] 2 = 2 ∧
       MatchesByteA [97#u8, 10#u8, 98#u8] 0 m0 ∧
       ¬ (locateLineStart 10#u8 [97#u8, 10#u8, 98#u8] 2 ≤ m0.start.val)) := by
  obtain ⟨fLast, fFromRef, fMapOr, fOptEq, fFromUtf8, fParseU32, hCore, _⟩ :=
    grepMatcherCoreContract_witness
  let hay : Slice U8 := Slice.from [97#u8, 98#u8, 97#u8] (by scalar_tac)
  let hay2 : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
  let m0 : Match := { start := 0#usize, «end» := 1#usize }
  let cbFind : FnMut Nat Match (core.result.Result Bool Unit) := {
    FnOnceInst := { call_once := fun prevEnd m =>
      if prevEnd ≤ m.start.val then ok (.Ok true) else fail .panic }
    call_mut := fun prevEnd m =>
      if prevEnd ≤ m.start.val then ok (.Ok true, m.end.val) else fail .panic
  }
  let cbFindStop : FnMut Nat Match (core.result.Result Bool Unit) := {
    FnOnceInst := {
      call_once := fun prevEnd m =>
        if prevEnd ≤ m.start.val then ok (if prevEnd = 0 then .Ok false else .Ok true)
        else fail .panic
    }
    call_mut := fun prevEnd m =>
      if prevEnd ≤ m.start.val then
        ok (if prevEnd = 0 then .Ok false else .Ok true, m.end.val)
      else fail .panic
  }
  let cbCap : FnMut Nat (Option Match) (core.result.Result Bool Unit) := {
    FnOnceInst := { call_once := fun prevEnd c =>
      match c with
      | some m => if prevEnd ≤ m.start.val then ok (.Ok true) else fail .panic
      | none => fail .panic }
    call_mut := fun prevEnd c =>
      match c with
      | some m => if prevEnd ≤ m.start.val then ok (.Ok true, m.end.val) else fail .panic
      | none => fail .panic
  }
  let malformedCapMatcher : Matcher Unit (Option Match) Unit := {
    CapturesInst := optMatchCaptures
    corefmtDisplayInst := { fmt := fun _ f => ok (.Ok (), f) }
    find_at := fun _ _ _ => ok (.Ok none)
    new_captures := fun _ => ok (.Ok none)
    capture_count := fun _ => ok 1#usize
    capture_index := fun _ _ => ok none
    find := fun _ _ => ok (.Ok none)
    find_iter := fun _ _ _ _ => ok (.Ok ())
    find_iter_at := fun _ _ _ _ _ => ok (.Ok ())
    try_find_iter := fun _ _ _ _ => ok (.Ok (.Ok ()))
    try_find_iter_at := fun _ _ _ _ _ => ok (.Ok (.Ok ()))
    captures := fun _ _ _ => ok (.Ok false, none)
    captures_iter := fun _ _ _ c _ => ok (.Ok (), c)
    captures_iter_at := fun _ _ _ _ c _ => ok (.Ok (), c)
    try_captures_iter := fun _ _ _ c _ => ok (.Ok (.Ok ()), c)
    try_captures_iter_at := fun _ _ _ _ c _ => ok (.Ok (.Ok ()), c)
    captures_at := fun _ _ pos _ =>
      if pos.val = 0 then ok (.Ok true, some m0) else ok (.Ok true, none)
    replace := fun _ _ _ dst _ => ok (.Ok (), dst)
    replace_with_captures := fun _ _ _ c dst _ => ok (.Ok (), c, dst)
    replace_with_captures_at := fun _ _ _ _ c dst _ => ok (.Ok (), c, dst)
    is_match := fun _ _ => ok (.Ok false)
    is_match_at := fun _ _ _ => ok (.Ok false)
    shortest_match := fun _ _ => ok (.Ok none)
    shortest_match_at := fun _ _ _ => ok (.Ok none)
    non_matching_bytes := fun _ => ok none
    line_terminator := fun _ => ok none
    find_candidate_line := fun _ _ => ok (.Ok none)
  }
  have hFindA : ∀ (h : Slice U8) (pos : Nat) (m : Match),
      pos ≤ h.val.length → findByteA h.val pos = some m →
      pos ≤ m.start.val ∧ MatchInBounds m h.val.length ∧
      MatchesByteA h.val pos m ∧
      (∀ m', MatchesByteA h.val pos m' → m.start.val ≤ m'.start.val) := by
    intro h pos m hpos hf
    unfold findByteA at hf
    cases hidx : findByteIdx 97#u8 (h.val.drop pos) with
    | none => simp [hidx] at hf
    | some rel =>
      simp only [hidx] at hf
      have ⟨hrel_lt, hrel_eq, hrel_min⟩ := (findByteIdx_some_iff 97#u8 (h.val.drop pos) rel).mp hidx
      simp only [List.length_drop] at hrel_lt
      have hsum_le : pos + rel + 1 ≤ h.val.length := by scalar_tac
      have hsum_max : pos + rel + 1 ≤ Usize.max := Nat.le_trans hsum_le h.property
      simp only [hsum_max, ↓reduceDIte, Option.some.injEq] at hf
      subst hf
      refine ⟨by scalar_tac, ?_, ?_, ?_⟩
      · simp only [MatchInBounds, MatchValid]; scalar_tac
      · refine ⟨by scalar_tac, by scalar_tac, ⟨by scalar_tac, ?_⟩⟩
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (by scalar_tac)] at hrel_eq
        simpa using hrel_eq
      · intro m' ⟨h1, _, ⟨h3, h4⟩⟩
        by_contra hlt
        have hlt' : m'.start.val - pos < rel := by scalar_tac
        have hne := hrel_min (m'.start.val - pos) hlt'
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop] at hne
        have heqIdx : pos + (m'.start.val - pos) = m'.start.val := by scalar_tac
        rw [heqIdx, List.getElem?_eq_getElem h3] at hne
        exact hne (by simpa using h4)
  have hFindANone : ∀ (h : Slice U8) (pos : Nat),
      findByteA h.val pos = none → ∀ m, ¬ MatchesByteA h.val pos m := by
    intro h pos hnone m ⟨h1, _, ⟨h3, h4⟩⟩
    unfold findByteA at hnone
    cases hidx : findByteIdx 97#u8 (h.val.drop pos) with
    | none =>
      have hall := (findByteIdx_none_iff 97#u8 (h.val.drop pos)).mp hidx
      have hne := hall (m.start.val - pos) (by simp; scalar_tac)
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop] at hne
      have heqIdx' : pos + (m.start.val - pos) = m.start.val := by scalar_tac
      rw [heqIdx', List.getElem?_eq_getElem h3] at hne
      exact hne (by simpa using h4)
    | some rel =>
      have ⟨hrel_lt, _, _⟩ := (findByteIdx_some_iff 97#u8 (h.val.drop pos) rel).mp hidx
      simp only [List.length_drop] at hrel_lt
      have hsum_max : pos + rel + 1 ≤ Usize.max := Nat.le_trans (by scalar_tac) h.property
      simp [hidx, hsum_max] at hnone
  have h1max : 0 + 0 + 1 ≤ Usize.max := by scalar_tac
  have h3max : 1 + 1 + 1 ≤ Usize.max := by scalar_tac
  have hfa0 : findByteA hay.val 0 = some m0 := by
    simp [findByteA, hay, findByteIdx, h1max, m0]
  have hfa1 : findByteA hay.val 1 = some { start := 2#usize, «end» := 3#usize } := by
    simp [findByteA, hay, findByteIdx, h3max]
  have hfa3 : findByteA hay.val 3 = none := by simp [findByteA, hay, findByteIdx]
  refine ⟨fLast, fFromRef, fMapOr, fOptEq, fFromUtf8, fParseU32,
    hay, hay2, cbFind, cbFindStop, cbCap, malformedCapMatcher,
    hCore, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hay, Slice.from_val, List.length_cons, List.length_nil]
    scalar_tac
  · refine ⟨fun _ _ => by simp [singleByteMatcher], fun pos m hpos hf => ?_⟩
    injection hf with hf
    have ⟨hge, hin, _, _⟩ := hFindA hay pos m hpos hf
    exact ⟨hge, hin⟩
  · intro cursor prevEnd m m' hInv ⟨hm, hle1, _⟩
    rw [hm]
    have hle : prevEnd ≤ m.start.val := Nat.le_trans hInv hle1
    simp only [cbFind, hle, ↓reduceIte, WP.spec_ok, true_and]
    intro _
    unfold iterNextEnd
    split
    · scalar_tac
    · exact Nat.le_refl _
  · unfold tryFindIterSpec
    have h0 : ¬ (0 > hay.val.length) := by simp [hay]
    have h1 : ¬ (1 > hay.val.length) := by simp [hay]
    have h3 : ¬ (3 > hay.val.length) := by simp [hay]
    simp only [h0, ↓reduceIte, hfa0, m0, UScalar.ofNatCore_val_eq]
    unfold tryFindIterSpec
    simp only [h1, ↓reduceIte, hfa1, UScalar.ofNatCore_val_eq]
    unfold tryFindIterSpec
    simp [h3, hfa3]
  · intro cursor prevEnd m m' hInv ⟨hm, hle1, _⟩
    rw [hm]
    have hle : prevEnd ≤ m.start.val := Nat.le_trans hInv hle1
    simp only [cbFindStop, hle, ↓reduceIte, WP.spec_ok, true_and]
    intro _
    unfold iterNextEnd
    split
    · scalar_tac
    · exact Nat.le_refl _
  · unfold tryFindIterSpec
    have h0 : ¬ (0 > hay.val.length) := by simp [hay]
    simp [h0, hfa0, m0]
  · refine ⟨?_, ?_⟩
    · intro pos caps hpos _
      simp only [singleByteMatcher]
      cases hfa : findByteA hay.val pos.val <;> simp
    · intro pos caps caps' hpos _ hcf
      cases hfa : findByteA hay.val pos with
      | none => simp [hfa] at hcf
      | some m =>
        simp only [hfa, Prod.mk.injEq] at hcf
        rcases hcf with ⟨_, rfl⟩
        have h0 : (0#usize).val = 0 := rfl
        simp only [singleByteMatcher, optMatchCaptures, h0, ↓reduceIte, WP.spec_ok, id_eq]
        have ⟨hge, hin, _, _⟩ := hFindA hay pos m hpos hfa
        exact ⟨trivial, hge, hin⟩
  · intro cursor prevEnd c m hInv ⟨hc, hle1, _⟩
    subst hc
    have hle : prevEnd ≤ m.start.val := Nat.le_trans hInv hle1
    simp only [cbCap, hle, ↓reduceIte, WP.spec_ok, true_and]
    intro _
    unfold iterNextEnd
    split
    · scalar_tac
    · exact Nat.le_refl _
  · unfold tryCapturesIterOutcome
    have h0 : ¬ (0 > hay.val.length) := by simp [hay]
    have h1 : ¬ (1 > hay.val.length) := by simp [hay]
    have h3 : ¬ (3 > hay.val.length) := by simp [hay]
    simp only [h0, ↓reduceIte, hfa0, id_eq, m0, UScalar.ofNatCore_val_eq]
    unfold tryCapturesIterOutcome
    simp only [h1, ↓reduceIte, hfa1, id_eq, UScalar.ofNatCore_val_eq]
    unfold tryCapturesIterOutcome
    simp [h3, hfa3]
  · simp only [hay2, Slice.from_val, List.length_cons, List.length_nil]
    scalar_tac
  · refine ⟨?_, ?_⟩
    · intro pos caps _ _
      simp only [malformedCapMatcher]
      by_cases hp : pos.val = 0 <;> simp [hp, m0]
    · intro pos caps caps' _ _ hcf
      by_cases hp : pos = 0
      · subst hp
        simp only [↓reduceIte, Prod.mk.injEq] at hcf
        rcases hcf with ⟨_, rfl⟩
        have h0 : (0#usize).val = 0 := rfl
        simp only [malformedCapMatcher, optMatchCaptures, h0, ↓reduceIte, WP.spec_ok, id_eq]
        refine ⟨trivial, Nat.zero_le _, ?_⟩
        simp [MatchInBounds, MatchValid, hay2]
      · simp only [hp, ↓reduceIte, Prod.mk.injEq] at hcf
        rcases hcf with ⟨_, rfl⟩
        have h0 : (0#usize).val = 0 := rfl
        simp only [malformedCapMatcher, optMatchCaptures, h0, ↓reduceIte, WP.spec_ok, id_eq]
        trivial
  · intro cursor prevEnd c m hInv ⟨hc, hle1, _⟩
    subst hc
    have hle : prevEnd ≤ m.start.val := Nat.le_trans hInv hle1
    simp only [cbCap, hle, ↓reduceIte, WP.spec_ok, true_and]
    intro _
    unfold iterNextEnd
    split
    · scalar_tac
    · exact Nat.le_refl _
  · unfold tryCapturesIterOutcome
    have h0 : ¬ (0 > hay2.val.length) := by simp [hay2]
    have h1 : ¬ (1 > hay2.val.length) := by simp [hay2]
    simp only [h0, ↓reduceIte, id_eq, UScalar.ofNatCore_val_eq]
    unfold tryCapturesIterOutcome
    simp [h1]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h pos hpos
      simp only [singleByteMatcher, WP.spec_ok]
      cases hfa : findByteA h.val pos.val with
      | none => exact hFindANone h pos.val hfa
      | some m => exact hFindA h pos.val m hpos hfa
    · intro h pos hpos
      simp only [singleByteMatcher, WP.spec_ok]
      cases hfa : findByteA h.val pos.val with
      | none => exact hFindANone h pos.val hfa
      | some m =>
        have ⟨hge, hin, hma, _⟩ := hFindA h pos.val m hpos hfa
        exact ⟨by simp [MatchInBounds, MatchValid] at hin; scalar_tac, hin.2,
          ⟨m, hma, hin.1, Nat.le_refl _⟩⟩
    · intro h
      simp only [singleByteMatcher, WP.spec_ok]
      cases hfa : findByteA h.val 0 with
      | none => exact hFindANone h 0 hfa
      | some m =>
        have ⟨_, hin, hma, _⟩ := hFindA h 0 m (Nat.zero_le _) hfa
        exact ⟨hin.2, ⟨m, hma, hin.1, Nat.le_refl _⟩⟩
    · simp only [singleByteMatcher, WP.spec_ok, effectiveLineTermByte]
      intro h
      cases hfa : findByteA h.val 0 with
      | none => exact hFindANone h 0 hfa
      | some m =>
        have ⟨_, hin, hma, hmin⟩ := hFindA h 0 m (Nat.zero_le _) hfa
        have hls : locateLineStart 10#u8 h.val m.end.val ≤ m.start.val := by
          apply locateLineStart_le_of_no_term_after 10#u8 h.val m.end.val m.start.val
          intro k hk hge hlt
          rcases hma with ⟨_, hend, ⟨hltm, heq⟩⟩
          have hkEq : k = m.start.val := by scalar_tac
          subst hkEq
          rw [heq]
          decide
        have hle : m.end.val ≤ locateLineEnd 10#u8 h.val m.end.val :=
          le_locateLineEnd 10#u8 h.val m.end.val hin.2
        refine ⟨hin.2, ⟨m, hma, hls, hle⟩, fun m' hm' => Nat.le_trans hls (hmin m' hm')⟩
    · simp only [singleByteMatcher, WP.spec_ok]
      intro _ h pos hpos
      cases hfa : findByteA h.val pos.val with
      | none =>
        simp only [WP.spec_ok]
        exact hFindANone h pos.val hfa
      | some m =>
        have h0 : (0#usize).val = 0 := rfl
        simp only [optMatchCaptures, h0, ↓reduceIte, WP.spec_ok]
        have ⟨hge, hin, hma, _⟩ := hFindA h pos.val m hpos hfa
        exact ⟨m, rfl, hge, hin, hma⟩
    · simp [singleByteMatcher]
    · simp only [singleByteMatcher, WP.spec_ok]
      intro h pos m hma b hb
      rcases hma with ⟨_, hend, ⟨hlt, heq⟩⟩
      have hslice : sliceRange h m.start.val m.end.val = [97#u8] := by
        simp only [sliceRange, List.slice, hend, Nat.add_sub_cancel_left]
        have hdrop : (h.drop m.start.val).take 1 = [h[m.start.val]] := by
          cases hd : h.drop m.start.val with
          | nil =>
            have hlen := congrArg List.length hd
            simp at hlen
            scalar_tac
          | cons x xs =>
            have hget : h[m.start.val] = x := by
              have h0 : (h.drop m.start.val)[0]? = some x := by simp [hd]
              rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at h0
              injection h0
            simp [hget]
        rw [hdrop, heq]
      rw [hslice] at hb
      simp at hb
      subst hb
      decide
  · refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    exact ⟨Nat.zero_le _, rfl, ⟨by decide, rfl⟩⟩

end Specs.GrepMatcher
