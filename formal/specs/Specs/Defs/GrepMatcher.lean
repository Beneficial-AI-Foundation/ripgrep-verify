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

/-- State- and argument-guarded behavioral model of an `FnMut` callback:
requires `call_mut` to return `(r, f') = cbFn f a` and preserve `InvF` only on
reachable states satisfying `InvF` and admissible arguments satisfying `ArgP`. -/
def CallbackModel {F A R : Type} (fnInst : FnMut F A R)
    (InvF : F → Prop) (ArgP : A → Prop)
    (cbFn : F → A → R × F) : Prop :=
  ∀ (f : F) (a : A),
    InvF f →
    ArgP a →
    fnInst.call_mut f a ⦃ ((r, f') : R × F) =>
      (r, f') = cbFn f a ∧ InvF f' ⦄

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
Whenever `CapInv caps` and `capFn pos caps = (.Ok true, caps')`, `CapInv caps'`
holds and `inst.CapturesInst.get caps' 0#usize` returns `firstMatchFn caps'`;
when `firstMatchFn caps' = some m`, `m` starts at or after `pos` and is in
bounds for `haystack`. When `firstMatchFn caps' = none`, a reachable call to
`try_captures_iter_at` reaches the missing-group-0 panic path. -/
def CapturesAtModel {M C E : Type} (inst : Matcher M C E) (self : M)
    (haystack : Slice U8) (CapInv : C → Prop)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match) : Prop :=
  (∀ (pos : Usize) (caps : C), pos.val ≤ haystack.val.length → CapInv caps →
    inst.captures_at self haystack pos caps ⦃ ((res, caps') : core.result.Result Bool E × C) =>
      (res, caps') = capFn pos.val caps ∧ CapInv caps' ⦄) ∧
  (∀ (pos : Nat) (caps caps' : C), pos ≤ haystack.val.length → CapInv caps →
    capFn pos caps = (.Ok true, caps') →
    inst.CapturesInst.get caps' 0#usize ⦃ (res : Option Match) =>
      res = firstMatchFn caps' ∧
      match res with
      | none => True
      | some m => pos ≤ m.start.val ∧ MatchInBounds m haystack.val.length ⦄)

/-- Shared cross-method soundness relation for downstream `Matcher` consumers
(such as `grep_searcher`) relative to a semantic pattern relation
`MatchesAt (haystack : List U8) (pos : Nat) (m : Match) : Prop`.
Expresses first-match soundness, capture group-0 agreement with `find_at`,
shortest-match non-false-negative existence, line-candidate soundness, and
`non_matching_bytes` soundness. -/
def MatcherSoundnessModel {M C E : Type} (inst : Matcher M C E) (self : M)
    (MatchesAt : List U8 → Nat → Match → Prop) : Prop :=
  (∀ (haystack : Slice U8) (pos : Usize), pos.val ≤ haystack.val.length →
    inst.find_at self haystack pos ⦃ (res : core.result.Result (Option Match) E) =>
      match res with
      | .Ok (some m) => pos.val ≤ m.start.val ∧ MatchInBounds m haystack.val.length ∧
          MatchesAt haystack.val pos.val m
      | .Ok none => ∀ m, ¬ MatchesAt haystack.val pos.val m
      | .Err _ => True ⦄) ∧
  (∀ (haystack : Slice U8) (pos : Usize), pos.val ≤ haystack.val.length →
    inst.shortest_match_at self haystack pos ⦃ (res : core.result.Result (Option Usize) E) =>
      match res with
      | .Ok none => ∀ m, ¬ MatchesAt haystack.val pos.val m
      | .Ok (some endPos) => pos.val ≤ endPos.val ∧ endPos.val ≤ haystack.val.length
      | .Err _ => True ⦄) ∧
  (∀ (haystack : Slice U8),
    inst.find_candidate_line self haystack ⦃ (res : core.result.Result (Option LineMatchKind) E) =>
      match res with
      | .Ok none => ∀ m, ¬ MatchesAt haystack.val 0 m
      | .Ok (some _) => True
      | .Err _ => True ⦄) ∧
  (inst.non_matching_bytes self ⦃ (res : Option ByteSet) =>
    match res with
    | none => True
    | some bs =>
      ∀ (hay : List U8) (pos : Nat) (m : Match),
        MatchesAt hay pos m →
        ∀ b ∈ sliceRange hay m.start.val m.end.val, byteSetMem bs b = false ⦄)

/-! ## Pure loop specifications for `try_find_iter_at` and `try_captures_iter_at` -/

/-- Pure trace-and-status specification of `Matcher::try_find_iter_at`.
Returns `(status, deliveredMatches, finalCallbackState)` so both the full
callback-delivery sequence and the final status are defined explicitly.
(Note: Aeneas's extracted `Matcher.try_find_iter_at.default` returns only the
status component `Result (Result Unit E2) E`, erasing the final `matched : F`
state; public specs match `.1` and document this extraction-signature limit.) -/
def tryFindIterTrace {F E E2 : Type} (haystackLen : Nat)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → core.result.Result Bool E2 × F)
    (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result (core.result.Result Unit E2) E × List Match × F :=
  if lastEnd > haystackLen then
    (.Ok (.Ok ()), [], matched)
  else
    match findFn lastEnd with
    | .Err err => (.Err err, [], matched)
    | .Ok none => (.Ok (.Ok ()), [], matched)
    | .Ok (some m) =>
      if m.start = m.end then
        let nextEnd := m.end.val + 1
        if lastEnd < nextEnd then
          if some m.end.val = lastMatch then
            tryFindIterTrace haystackLen findFn cbFn matched nextEnd lastMatch
          else
            let (r, matched1) := cbFn matched m
            match r with
            | .Ok true =>
              let (st, ms, f') :=
                tryFindIterTrace haystackLen findFn cbFn matched1 nextEnd (some m.end.val)
              (st, m :: ms, f')
            | .Ok false => (.Ok (.Ok ()), [m], matched1)
            | .Err err => (.Ok (.Err err), [m], matched1)
        else
          (.Ok (.Ok ()), [], matched)
      else
        let nextEnd := m.end.val
        if lastEnd < nextEnd then
          let (r, matched1) := cbFn matched m
          match r with
          | .Ok true =>
            let (st, ms, f') :=
              tryFindIterTrace haystackLen findFn cbFn matched1 nextEnd (some m.end.val)
            (st, m :: ms, f')
          | .Ok false => (.Ok (.Ok ()), [m], matched1)
          | .Err err => (.Ok (.Err err), [m], matched1)
        else
          (.Ok (.Ok ()), [], matched)
termination_by haystackLen + 1 - lastEnd

/-- Status projection of `tryFindIterTrace`. -/
def tryFindIterSpec {F E E2 : Type} (haystackLen : Nat)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → core.result.Result Bool E2 × F)
    (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result (core.result.Result Unit E2) E :=
  (tryFindIterTrace haystackLen findFn cbFn matched lastEnd lastMatch).1

/-- Pure specification of `Matcher::find_iter_at` (infallible `Bool` callback). -/
def findIterSpec {F E : Type} (haystackLen : Nat)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → Bool × F)
    (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result Unit E :=
  match tryFindIterSpec (E2 := Empty) haystackLen findFn
      (fun f m => let (b, f') := cbFn f m; (.Ok b, f'))
      matched lastEnd lastMatch with
  | .Ok (.Ok ()) => .Ok ()
  | .Ok (.Err e) => nomatch e
  | .Err err => .Err err

/-- Outcome of `Matcher::try_captures_iter_at`: either normal termination with
`(status, finalCaps, deliveredCaptures, finalCallbackState)` or a panic due to
an `Ok true` capture result whose group `0` is `none` (either initially or
after any finite successful prefix). -/
inductive CapturesIterOutcome (C F E E2 : Type) where
  | Done (status : core.result.Result (core.result.Result Unit E2) E)
      (caps' : C) (delivered : List C) (f' : F)
  | MissingGroup0

/-- Pure specification of `Matcher::try_captures_iter_at`'s capture-iteration
loop, explicitly tracking both normal termination and reachable post-prefix
missing-group-0 panics. -/
def tryCapturesIterOutcome {C F E E2 : Type} (haystackLen : Nat)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → core.result.Result Bool E2 × F)
    (caps : C) (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    CapturesIterOutcome C F E E2 :=
  if lastEnd > haystackLen then
    .Done (.Ok (.Ok ())) caps [] matched
  else
    let (r, caps1) := capFn lastEnd caps
    match r with
    | .Err err => .Done (.Err err) caps1 [] matched
    | .Ok false => .Done (.Ok (.Ok ())) caps1 [] matched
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
                match tryCapturesIterOutcome haystackLen capFn firstMatchFn cbFn
                    caps1 matched1 nextEnd (some m.end.val) with
                | .MissingGroup0 => .MissingGroup0
                | .Done st cf cs f' => .Done st cf (caps1 :: cs) f'
              | .Ok false => .Done (.Ok (.Ok ())) caps1 [caps1] matched1
              | .Err err => .Done (.Ok (.Err err)) caps1 [caps1] matched1
          else
            .Done (.Ok (.Ok ())) caps1 [] matched
        else
          let nextEnd := m.end.val
          if lastEnd < nextEnd then
            let (r1, matched1) := cbFn matched caps1
            match r1 with
            | .Ok true =>
              match tryCapturesIterOutcome haystackLen capFn firstMatchFn cbFn
                  caps1 matched1 nextEnd (some m.end.val) with
              | .MissingGroup0 => .MissingGroup0
              | .Done st cf cs f' => .Done st cf (caps1 :: cs) f'
            | .Ok false => .Done (.Ok (.Ok ())) caps1 [caps1] matched1
            | .Err err => .Done (.Ok (.Err err)) caps1 [caps1] matched1
          else
            .Done (.Ok (.Ok ())) caps1 [] matched
termination_by haystackLen + 1 - lastEnd

/-- Pure specification of `Matcher::captures_iter_at` (infallible `Bool`
callback) returning `Option (Result Unit E × C)` (`none` on missing group 0). -/
def capturesIterSpec {C F E : Type} (haystackLen : Nat)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F)
    (caps : C) (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    Option (core.result.Result Unit E × C) :=
  match tryCapturesIterOutcome (E2 := Empty) haystackLen capFn firstMatchFn
      (fun f c => let (b, f') := cbFn f c; (.Ok b, f'))
      caps matched lastEnd lastMatch with
  | .MissingGroup0 => none
  | .Done (.Ok (.Ok ())) caps' _ _ => some (.Ok (), caps')
  | .Done (.Ok (.Err e)) _ _ _ => nomatch e
  | .Done (.Err err) caps' _ _ => some (.Err err, caps')

/-! ## Opaque contracts tied to recorded opaque boundaries (`opaque-011`, `014`, `015`) -/

/-- Model-parameterized contract for `format_bitset_debug`.
(Note: `core.fmt.Formatter` is opaque with no observable byte buffer in this
extraction, so only non-panicking `fmt::Result` return is specified.) -/
def FormatBitsetDebugModel
    (f : BitSet → core.fmt.Formatter →
      Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)) : Prop :=
  ∀ (bs : BitSet) (fmt : core.fmt.Formatter),
    f bs fmt ⦃ ((res, _fmt') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      match res with
      | .Ok () => True
      | .Err _ => True ⦄

/-- Opaque contract for `grep_matcher::format_bitset_debug`
(`opaque-011-grep_matcher-format_bitset_debug`): returns a `fmt::Result` without
panicking. -/
def FormatBitsetDebugContract : Prop :=
  FormatBitsetDebugModel format_bitset_debug

/-- Dispatch-consistent relation requiring a `Matcher` dictionary's selected
`try_find_iter_at` method to agree with `tryFindIterSpec` on infallible `Empty`
error callbacks (respecting overridable Rust trait dispatch). -/
def TryFindIterAtDispatchModel {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize)
    (findFn : Nat → core.result.Result (Option Match) E) : Prop :=
  ∀ {F : Type} (fnInst : FnMut F Match (core.result.Result Bool Empty))
    (InvF : F → Prop) (matched : F)
    (cbFn : F → Match → core.result.Result Bool Empty × F),
    InvF matched →
    CallbackModel fnInst InvF (fun m => MatchInBounds m haystack.val.length) cbFn →
    inst.try_find_iter_at fnInst self haystack pos matched ⦃
      (res : core.result.Result (core.result.Result Unit Empty) E) =>
      res = tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none ⦄

/-- Model-parameterized contract for `Matcher::find_iter_at` default method,
conditioned on `TryFindIterAtDispatchModel` so overriding `try_find_iter_at`
implementations are respected rather than bypassed. -/
def MatcherFindIterAtModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F Match Bool →
      M → Slice U8 → Usize → F → Result (core.result.Result Unit E)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
    (InvF : F → Prop) (self : M) (haystack : Slice U8) (pos : Usize) (matched : F)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → Bool × F),
    haystack.val.length < Usize.max →
    InvF matched →
    TryFindIterAtDispatchModel inst self haystack pos findFn →
    CallbackModel fnInst InvF (fun m => MatchInBounds m haystack.val.length) cbFn →
    f inst fnInst self haystack pos matched ⦃ (res : core.result.Result Unit E) =>
      match res with
      | .Ok () => findIterSpec haystack.val.length findFn cbFn matched pos.val none = .Ok ()
      | .Err e => findIterSpec haystack.val.length findFn cbFn matched pos.val none = .Err e ⦄

/-- Opaque contract for `grep_matcher::Matcher::find_iter_at`
(`opaque-014-grep_matcher-matcher-find_iter_at`): delegates to the dictionary's
`try_find_iter_at` with an infallible `Bool` callback wrapper. -/
def MatcherFindIterAtContract : Prop :=
  MatcherFindIterAtModel (fun inst fnInst => Matcher.find_iter_at.default inst fnInst)

/-- Dispatch-consistent relation requiring a `Matcher` dictionary's selected
`try_captures_iter_at` method to agree with `tryCapturesIterOutcome` on
infallible `Empty` error callbacks (respecting overridable Rust trait dispatch). -/
def TryCapturesIterAtDispatchModel {M C E : Type} (inst : Matcher M C E)
    (self : M) (haystack : Slice U8) (pos : Usize) (CapInv : C → Prop)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match) : Prop :=
  ∀ {F : Type} (fnInst : FnMut F C (core.result.Result Bool Empty))
    (InvF : F → Prop) (caps : C) (matched : F)
    (cbFn : F → C → core.result.Result Bool Empty × F)
    (st : core.result.Result (core.result.Result Unit Empty) E)
    (caps' : C) (deliv : List C) (f' : F),
    CapInv caps →
    InvF matched →
    CallbackModel fnInst InvF
      (fun c => CapInv c ∧ ∃ m, firstMatchFn c = some m ∧ MatchInBounds m haystack.val.length)
      cbFn →
    tryCapturesIterOutcome haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none = .Done st caps' deliv f' →
    inst.try_captures_iter_at fnInst self haystack pos caps matched ⦃
      ((res, outCaps) : core.result.Result (core.result.Result Unit Empty) E × C) =>
      res = st ∧ outCaps = caps' ⦄

/-- Model-parameterized contract for `Matcher::captures_iter_at` default method,
conditioned on `TryCapturesIterAtDispatchModel` so overriding
`try_captures_iter_at` implementations are respected rather than bypassed. -/
def MatcherCapturesIterAtModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F C Bool →
      M → Slice U8 → Usize → C → F → Result (core.result.Result Unit E × C)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E) (fnInst : FnMut F C Bool)
    (CapInv : C → Prop) (InvF : F → Prop)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F)
    (expected : core.result.Result Unit E × C),
    haystack.val.length < Usize.max →
    CapInv caps →
    InvF matched →
    TryCapturesIterAtDispatchModel inst self haystack pos CapInv capFn firstMatchFn →
    CallbackModel fnInst InvF
      (fun c => CapInv c ∧ ∃ m, firstMatchFn c = some m ∧ MatchInBounds m haystack.val.length)
      cbFn →
    capturesIterSpec haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none = some expected →
    f inst fnInst self haystack pos caps matched ⦃
      ((res, caps') : core.result.Result Unit E × C) =>
      match res with
      | .Ok () => expected = (.Ok (), caps')
      | .Err e => expected = (.Err e, caps') ⦄

/-- Opaque contract for `grep_matcher::Matcher::captures_iter_at`
(`opaque-015-grep_matcher-matcher-captures_iter_at`): delegates to the
dictionary's `try_captures_iter_at` with an infallible `Bool` callback wrapper. -/
def MatcherCapturesIterAtContract : Prop :=
  MatcherCapturesIterAtModel (fun inst fnInst => Matcher.captures_iter_at.default inst fnInst)

/-! ## Concrete Returning Implementation Witnesses & Joint Witnesses -/

/-- Concrete `Matcher` instance over `Unit`, `NoCaptures`, `NoError` that
never matches, used in joint returning witnesses. -/
noncomputable def emptyMatcher : Matcher Unit NoCaptures NoError := {
  CapturesInst := NoCaptures.Insts.Grep_matcherCaptures
  corefmtDisplayInst := NoError.Insts.CoreFmtDisplay
  find_at := fun _ _ _ => ok (.Ok none)
  new_captures := fun _ => ok (.Ok ())
  capture_count := fun _ => ok 0#usize
  capture_index := fun _ _ => ok none
  find := fun _ _ => ok (.Ok none)
  find_iter := fun _ _ _ _ => ok (.Ok ())
  find_iter_at := fun _ _ _ _ _ => ok (.Ok ())
  try_find_iter := fun _ _ _ _ => ok (.Ok (.Ok ()))
  try_find_iter_at := fun _ _ _ _ _ => ok (.Ok (.Ok ()))
  captures := fun _ _ c => ok (.Ok false, c)
  captures_iter := fun _ _ _ c _ => ok (.Ok (), c)
  captures_iter_at := fun _ _ _ _ c _ => ok (.Ok (), c)
  try_captures_iter := fun _ _ _ c _ => ok (.Ok (.Ok ()), c)
  try_captures_iter_at := fun _ _ _ _ c _ => ok (.Ok (.Ok ()), c)
  captures_at := fun _ _ _ c => ok (.Ok false, c)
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

/-- Concrete returning implementation witness for `MatcherFindIterAtModel`
(constructs an executable `f` that delegates to `inst.try_find_iter_at` using
an infallible wrapper around `fnInst`, together with a concrete inhabited
invocation). -/
theorem matcherFindIterAtModel_witness :
    ∃ f, MatcherFindIterAtModel f ∧
      ∃ (hay : Slice U8) (cb : FnMut Unit Match Bool),
        hay.val.length < Usize.max ∧
        TryFindIterAtDispatchModel emptyMatcher () hay 0#usize (fun _ => .Ok none) ∧
        CallbackModel cb (fun _ => True) (fun m => MatchInBounds m hay.val.length)
          (fun _ _ => (true, ())) := by
  let f : ∀ {M F C E : Type}, Matcher M C E → FnMut F Match Bool →
      M → Slice U8 → Usize → F → Result (core.result.Result Unit E) :=
    fun {M F C E} inst fnInst self haystack pos matched => do
      let wrap : FnMut F Match (core.result.Result Bool Empty) := {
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
      | .Ok (.Err e) => nomatch e
      | .Err err => ok (.Err err)
  let hay : Slice U8 := Slice.from [] (Nat.zero_le _)
  let cb : FnMut Unit Match Bool := {
    FnOnceInst := { call_once := fun _ _ => ok true }
    call_mut := fun _ _ => ok (true, ())
  }
  refine ⟨f, ?_, hay, cb, ?_, ?_, ?_⟩
  · intro M F C E inst fnInst InvF self haystack pos matched findFn cbFn _ hInv hDisp hCb
    dsimp only [f]
    let wrap : FnMut F Match (core.result.Result Bool Empty) := {
      FnOnceInst := { call_once := fun st m => do
        let b ← fnInst.FnOnceInst.call_once st m
        ok (.Ok b) }
      call_mut := fun st m => do
        let p ← fnInst.call_mut st m
        ok (.Ok p.1, p.2)
    }
    have hWrapCb : CallbackModel wrap InvF (fun m => MatchInBounds m haystack.val.length)
        (fun st m => let (b, st') := cbFn st m; (.Ok b, st')) := by
      intro st m hSt hArg
      have hCall := hCb st m hSt hArg
      dsimp only [wrap]
      apply WP.spec_bind hCall
      rintro ⟨b, st'⟩ ⟨heq, hSt'⟩
      simp only [WP.spec_ok]
      cases hcf : cbFn st m with
      | mk b0 st0 =>
        rw [hcf] at heq
        injection heq with hb hst
        subst hb; subst hst
        exact ⟨rfl, hSt'⟩
    have hTry := hDisp wrap InvF matched
      (fun st m => let (b, st') := cbFn st m; (.Ok b, st')) hInv hWrapCb
    apply WP.spec_bind hTry
    intro r hr
    cases r with
    | Ok inner =>
      cases inner with
      | Ok u =>
        cases u
        simp only [WP.spec_ok, findIterSpec, ← hr]
      | Err e => exact nomatch e
    | Err err =>
      simp only [WP.spec_ok, findIterSpec, ← hr]
  · simp only [hay, Slice.from_val, List.length_nil]
    scalar_tac
  · intro F fnInst InvF matched cbFn _ _
    simp only [emptyMatcher, WP.spec_ok]
    unfold tryFindIterSpec tryFindIterTrace
    simp [hay]
  · intro _ _ _ _
    simp [cb]

/-- Concrete returning implementation witness for `MatcherCapturesIterAtModel`
(constructs an executable `f` that delegates to `inst.try_captures_iter_at`
using an infallible wrapper around `fnInst`, together with a concrete inhabited
invocation). -/
theorem matcherCapturesIterAtModel_witness :
    ∃ f, MatcherCapturesIterAtModel f ∧
      ∃ (hay : Slice U8) (cb : FnMut Unit NoCaptures Bool),
        hay.val.length < Usize.max ∧
        TryCapturesIterAtDispatchModel emptyMatcher () hay 0#usize (fun _ => True)
          (fun _ c => (.Ok false, c)) (fun _ => none) ∧
        CallbackModel cb (fun _ => True)
          (fun _c => True ∧ ∃ m, (none : Option Match) = some m ∧ MatchInBounds m hay.val.length)
          (fun _ _ => (true, ())) := by
  let f : ∀ {M F C E : Type}, Matcher M C E → FnMut F C Bool →
      M → Slice U8 → Usize → C → F → Result (core.result.Result Unit E × C) :=
    fun {M F C E} inst fnInst self haystack pos caps matched => do
      let wrap : FnMut F C (core.result.Result Bool Empty) := {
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
      | .Ok (.Err e) => nomatch e
      | .Err err => ok (.Err err, p.2)
  let hay : Slice U8 := Slice.from [] (Nat.zero_le _)
  let cb : FnMut Unit NoCaptures Bool := {
    FnOnceInst := { call_once := fun _ _ => ok true }
    call_mut := fun _ _ => ok (true, ())
  }
  refine ⟨f, ?_, hay, cb, ?_, ?_, ?_⟩
  · intro M F C E inst fnInst CapInv InvF self haystack pos caps matched
      capFn firstMatchFn cbFn expected _ hCapInv hInv hDisp hCb hExp
    dsimp only [f]
    let wrap : FnMut F C (core.result.Result Bool Empty) := {
      FnOnceInst := { call_once := fun st c => do
        let b ← fnInst.FnOnceInst.call_once st c
        ok (.Ok b) }
      call_mut := fun st c => do
        let p ← fnInst.call_mut st c
        ok (.Ok p.1, p.2)
    }
    have hWrapCb : CallbackModel wrap InvF
        (fun c => CapInv c ∧ ∃ m, firstMatchFn c = some m ∧ MatchInBounds m haystack.val.length)
        (fun st c => let (b, st') := cbFn st c; (.Ok b, st')) := by
      intro st c hSt hArg
      have hCall := hCb st c hSt hArg
      dsimp only [wrap]
      apply WP.spec_bind hCall
      rintro ⟨b, st'⟩ ⟨heq, hSt'⟩
      simp only [WP.spec_ok]
      cases hcf : cbFn st c with
      | mk b0 st0 =>
        rw [hcf] at heq
        injection heq with hb hst
        subst hb; subst hst
        exact ⟨rfl, hSt'⟩
    unfold capturesIterSpec at hExp
    cases hout : tryCapturesIterOutcome (E2 := Empty) haystack.val.length capFn firstMatchFn
        (fun st c => let (b, st') := cbFn st c; (.Ok b, st'))
        caps matched pos.val none with
    | MissingGroup0 => simp [hout] at hExp
    | Done st caps' deliv f' =>
      simp only [hout] at hExp
      have hTry := hDisp wrap InvF caps matched
        (fun st c => let (b, st') := cbFn st c; (.Ok b, st'))
        st caps' deliv f' hCapInv hInv hWrapCb hout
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
        | Err e => exact nomatch e
      | Err err =>
        simp only [Option.some.injEq] at hExp
        simp only [WP.spec_ok, ← hExp]
  · simp only [hay, Slice.from_val, List.length_nil]
    scalar_tac
  · intro F fnInst InvF caps matched cbFn st caps' deliv f' _ _ _ hout
    cases caps; cases caps'
    unfold tryCapturesIterOutcome at hout
    have hpos : ¬ (0#usize).val > hay.val.length := by simp [hay]
    simp only [hpos, ↓reduceIte, CapturesIterOutcome.Done.injEq] at hout
    rcases hout with ⟨rfl, _, _, _⟩
    simp [emptyMatcher]
  · intro _ _ _ ⟨_, _, hm, _⟩
    cases hm

/-- Joint returning witness for `Captures.interpolate` covering:
1. A stateful `Bool`-toggling `FnMut` resolver (returning group `1` on first
   `$x` and group `2` on second `$x`, producing `"ab"` from `"$x$x"`),
2. An unaccessed out-of-bounds group `3` alongside valid groups `1` and `2`,
3. An accessed out-of-bounds group case yielding `interpolateBytes = none`
   (witnessing `Captures.interpolate_default_oob_panic`), and
4. Joint satisfaction with `Isize.max` output capacity and `GrepMatcherCoreOpsModel`. -/
theorem capturesInterpolateModels_witness :
    ∃ (capsInst : Captures Unit)
      (fnInst : FnMut Bool Str (Option Usize))
      (hay repOk repOob : Slice U8) (dst : Vec U8),
      let getFn : Nat → Option Match := fun
        | 1 => some { start := 0#usize, «end» := 1#usize }
        | 2 => some { start := 1#usize, «end» := 2#usize }
        | 3 => some { start := 0#usize, «end» := 5#usize }
        | _ => none
      let resolveFn : Bool → List U8 → Option Nat × Bool := fun st _ =>
        if st then (some 2, false) else (some 1, true)
      CapturesGetModel capsInst () getFn ∧
      NameResolverModel fnInst (fun _ => True) resolveFn ∧
      interpolateBytes resolveFn getFn hay.val false repOk.val = some ([97#u8, 98#u8], false) ∧
      dst.val.length + 2 ≤ Isize.max.toNat ∧
      interpolateBytes resolveFn getFn hay.val false repOob.val = none := by
  let getFn : Nat → Option Match := fun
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
  let repOob : Slice U8 := Slice.from [36#u8, 51#u8] (by scalar_tac)
  let dst : Vec U8 := Vec.from [] (Nat.zero_le _)
  refine ⟨capsInst, fnInst, hay, repOk, repOob, dst, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [capsInst, getFn]
  · intro f capName _ _ _
    cases f <;> simp [fnInst]
  · simp only [hay, repOk, Slice.from_val]
    simp [interpolateBytes, findByteIdx, findCapRefBytes, isValidCapLetterSpec,
      parseAsciiU32Nat, parseAsciiDigitsAux, matchInBoundsBool, sliceRange, List.slice]
  · simp only [dst, Vec.from_val, List.length_nil]
    have h1 : (2 : Int) ≤ Isize.max := by scalar_tac
    have h2 := Int.toNat_le_toNat h1
    simpa using h2
  · simp only [hay, repOob, Slice.from_val]
    have h3 : 3 ≤ U32.max := by scalar_tac
    simp [interpolateBytes, findByteIdx, findCapRefBytes, isValidCapLetterSpec,
      parseAsciiU32Nat, parseAsciiDigitsAux, matchInBoundsBool, Option.filter, h3]

/-- Concrete returning witness for `FormatBitsetDebugModel` parameterized over
an inhabited formatter type (`Unit`). -/
theorem formatBitsetDebugModel_witness :
    ∃ (Fmt : Type) (f : BitSet → Fmt → Result (core.result.Result Unit core.fmt.Error × Fmt))
      (bs : BitSet) (_fmt : Fmt),
      bs = (0#u64, 0#u64, 0#u64, 0#u64) ∧
      (∀ (b : BitSet) (fm : Fmt),
        f b fm ⦃ ((res, _fm') : core.result.Result Unit core.fmt.Error × Fmt) =>
          match res with | .Ok () => True | .Err _ => True ⦄) :=
  ⟨Unit, fun _ fm => ok (.Ok (), fm), (0#u64, 0#u64, 0#u64, 0#u64), (), rfl,
    fun _ _ => by simp⟩

/-- Joint returning witness covering:
1. `FindAtModel`, `CapturesAtModel` (with a capture-buffer invariant `CapInv`),
   `CallbackModel` (with a group-0-reading callback guarded by `ArgP`),
   `haystack.length < Usize.max`, and `MatcherSoundnessModel`;
2. A nontrivial `tryFindIterTrace` execution exercising a non-empty match,
   a suppressed adjacent empty match, and early stop (`Ok false`); and
3. A post-prefix `MissingGroup0` witness for `tryCapturesIterOutcome` (first
   match succeeds and callback continues, second match reports `Ok true` with
   `firstMatchFn = none`). -/
theorem matcherIterationModels_witness :
    ∃ (hay : Slice U8)
      (cbFind : FnMut Unit Match (core.result.Result Bool Unit))
      (cbCap : FnMut Unit (Option Match) (core.result.Result Bool Unit)),
      hay.val.length < Usize.max ∧
      FindAtModel emptyMatcher () hay (fun _ => .Ok none) ∧
      CapturesAtModel emptyMatcher () hay (fun _ => True)
        (fun _ c => (.Ok false, c)) (fun _ => none) ∧
      CallbackModel cbFind (fun _ => True) (fun m => MatchInBounds m hay.val.length)
        (fun _ _ => (.Ok true, ())) ∧
      CallbackModel cbCap (fun _ => True)
        (fun c => ∃ m, c = some m ∧ MatchInBounds m hay.val.length)
        (fun _ _ => (.Ok true, ())) ∧
      MatcherSoundnessModel emptyMatcher () (fun _ _ _ => False) ∧
      (∃ (findNonTriv : Nat → core.result.Result (Option Match) Unit),
        let m1 : Match := { start := 0#usize, «end» := 1#usize }
        let m3 : Match := { start := 2#usize, «end» := 2#usize }
        (tryFindIterTrace (E2 := Unit) 3 findNonTriv
          (fun n _ => if n = 0 then (.Ok true, 1) else (.Ok false, 2)) 0 0 none) =
          (.Ok (.Ok ()), [m1, m3], 2)) ∧
      (∃ (capFail : Nat → Nat → core.result.Result Bool Unit × Nat)
         (g0 : Nat → Option Match),
        tryCapturesIterOutcome (E2 := Unit) 2 capFail g0
          (fun _ _ => (.Ok true, ())) 0 () 0 none = .MissingGroup0) := by
  let hay : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)
  let cbFind : FnMut Unit Match (core.result.Result Bool Unit) := {
    FnOnceInst := { call_once := fun _ _ => ok (.Ok true) }
    call_mut := fun _ _ => ok (.Ok true, ())
  }
  let cbCap : FnMut Unit (Option Match) (core.result.Result Bool Unit) := {
    FnOnceInst := { call_once := fun _ _ => ok (.Ok true) }
    call_mut := fun _ c =>
      match c with
      | some _ => ok (.Ok true, ())
      | none => fail .panic
  }
  refine ⟨hay, cbFind, cbCap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hay, Slice.from_val, List.length_cons, List.length_nil]
    scalar_tac
  · refine ⟨fun _ _ => by simp [emptyMatcher], fun _ _ _ h => by cases h⟩
  · refine ⟨fun _ _ _ _ => by simp [emptyMatcher], fun _ _ _ _ _ h => by cases h⟩
  · intro _ _ _ _
    simp [cbFind]
  · intro _ c _ ⟨m, hm, _⟩
    subst hm
    simp [cbCap]
  · refine ⟨fun _ _ _ => by simp [emptyMatcher], fun _ _ _ => by simp [emptyMatcher],
      fun _ => by simp [emptyMatcher], by simp [emptyMatcher]⟩
  · let m1 : Match := { start := 0#usize, «end» := 1#usize }
    let m2 : Match := { start := 1#usize, «end» := 1#usize }
    let m3 : Match := { start := 2#usize, «end» := 2#usize }
    let findNonTriv : Nat → core.result.Result (Option Match) Unit := fun
      | 0 => .Ok (some m1)
      | 1 => .Ok (some m2)
      | 2 => .Ok (some m3)
      | _ => .Ok none
    refine ⟨findNonTriv, ?_⟩
    simp [tryFindIterTrace, findNonTriv, m1, m2, m3]
  · let capFail : Nat → Nat → core.result.Result Bool Unit × Nat := fun
      | 0, _ => (.Ok true, 1)
      | _, _ => (.Ok true, 2)
    let g0 : Nat → Option Match := fun
      | 1 => some { start := 0#usize, «end» := 1#usize }
      | _ => none
    refine ⟨capFail, g0, ?_⟩
    simp [tryCapturesIterOutcome, capFail, g0]

end Specs.GrepMatcher
