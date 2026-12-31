import Aeneas
import Ripgrep.Extraction.GrepMatcher.GrepMatcher
import Specs.Defs.ExternalContracts

/-!
# Domain Models and Opaque Contracts for `grep_matcher` (`Specs.Defs.GrepMatcher`)

Pure mathematical definitions for `Match`, `LineTerminator`, `ByteSet`,
capture interpolation, `Matcher` iteration/replacement, and zero-parameter
opaque contracts tied to recorded opaque boundaries `opaque-011` through
`opaque-015`, together with concrete joint returning witnesses.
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
  m.start.val ≤ m.end.val ∧ m.end.val ≤ n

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

/-! ## Capture-reference parsing and interpolation specification -/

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

/-- Pure specification of `Captures::interpolate` byte expansion:
expands `$$` to `$`, expands recognized `$name`/`${name}`/`$N`/`${N}` via
`resolve` and `getCap` into the corresponding `haystack` slice (or empty if
missing), and copies all other bytes (including unrecognized `$`) literally. -/
def interpolateBytes (resolve : List U8 → Option Nat)
    (getCap : Nat → Option Match) (haystack rep : List U8) : List U8 :=
  match hfind : findByteIdx 36#u8 rep with
  | none => rep
  | some i =>
    have hlt : i < rep.length := ((findByteIdx_some_iff 36#u8 rep i).mp hfind).1
    let prefixBytes := rep.take i
    let rest := rep.drop i
    have hrestLen : rest.length = rep.length - i := List.length_drop
    if rest[1]? == some 36#u8 then
      have hdec : (rest.drop 2).length < rep.length := by
        simp only [List.length_drop, hrestLen]
        scalar_tac
      prefixBytes ++ [36#u8] ++ interpolateBytes resolve getCap haystack (rest.drop 2)
    else
      match hcap : findCapRefBytes rest with
      | none =>
        have hdec : (rest.drop 1).length < rep.length := by
          simp only [List.length_drop, hrestLen]
          scalar_tac
        prefixBytes ++ [36#u8] ++ interpolateBytes resolve getCap haystack (rest.drop 1)
      | some (ref, endPos) =>
        have hge : 2 ≤ endPos := findCapRefBytes_end_ge_two rest ref endPos hcap
        have hdec : (rest.drop endPos).length < rep.length := by
          simp only [List.length_drop, hrestLen]
          scalar_tac
        let idx? := match ref with
          | .inl n => some n
          | .inr capName => resolve capName
        let expanded := match idx? with
          | none => []
          | some k =>
            match getCap k with
            | none => []
            | some m => sliceRange haystack m.start.val m.end.val
        prefixBytes ++ expanded ++ interpolateBytes resolve getCap haystack (rest.drop endPos)
termination_by rep.length

/-! ## `Captures` and `Matcher` behavioral model predicates -/

/-- Behavioral model of a `Captures` value against a haystack of length `n`:
every group lookup returns `getFn i`, and every present `Match` is in bounds. -/
def CapturesModel {C : Type} (inst : Captures C) (self : C)
    (haystackLen : Nat) (getFn : Nat → Option Match) : Prop :=
  ∀ (i : Usize),
    inst.get self i ⦃ (res : Option Match) =>
      res = getFn i.val ∧
      match res with
      | none => True
      | some m => MatchInBounds m haystackLen ⦄

/-- Behavioral model of a capture-name resolver `FnMut(&str) -> Option<usize>`. -/
def NameResolverModel {F : Type} (fnInst : FnMut F Str (Option Usize))
    (resolveFn : List U8 → Option Nat) : Prop :=
  ∀ (f : F) (capName : Str),
    fnInst.call_mut f capName ⦃ (res : Option Usize × F) =>
      res.1.map (·.val) = resolveFn capName.val ⦄

/-- Behavioral model of a pure-state `FnMut` callback. -/
def CallbackModel {F A R : Type} (fnInst : FnMut F A R)
    (cbFn : F → A → R × F) : Prop :=
  ∀ (f : F) (a : A),
    fnInst.call_mut f a ⦃ (res : R × F) => res = cbFn f a ⦄

/-- Behavioral model of `Matcher::find_at` on a fixed `self` and `haystack`:
returns `findFn pos` on every offset `pos ≤ haystack.length`, and every
returned `some m` starts at or after `pos` and lies within `haystack`. -/
def FindAtModel {M C E : Type} (inst : Matcher M C E) (self : M)
    (haystack : Slice U8) (findFn : Nat → core.result.Result (Option Match) E) : Prop :=
  (∀ (pos : Usize), pos.val ≤ haystack.val.length →
    inst.find_at self haystack pos ⦃ (res : core.result.Result (Option Match) E) =>
      res = findFn pos.val ⦄) ∧
  (∀ (pos : Nat) (m : Match), pos ≤ haystack.val.length →
    findFn pos = .Ok (some m) →
    pos ≤ m.start.val ∧ MatchInBounds m haystack.val.length)

/-- Behavioral model of `Matcher::captures_at` together with group-0 extraction:
returns `capFn pos caps` on every offset `pos ≤ haystack.length`, and whenever
`capFn pos caps = (.Ok true, caps')`, group 0 of `caps'` is `some (firstMatchFn caps')`
starting at or after `pos` and within `haystack`. -/
def CapturesAtModel {M C E : Type} (inst : Matcher M C E) (self : M)
    (haystack : Slice U8)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match) : Prop :=
  (∀ (pos : Usize) (caps : C), pos.val ≤ haystack.val.length →
    inst.captures_at self haystack pos caps ⦃ (res : core.result.Result Bool E × C) =>
      res = capFn pos.val caps ⦄) ∧
  (∀ (pos : Nat) (caps caps' : C), pos ≤ haystack.val.length →
    capFn pos caps = (.Ok true, caps') →
    inst.CapturesInst.get caps' 0#usize ⦃ (res : Option Match) =>
      res = firstMatchFn caps' ∧
      match res with
      | none => False
      | some m => pos ≤ m.start.val ∧ MatchInBounds m haystack.val.length ⦄)

/-! ## Pure loop specifications for `try_find_iter_at` and `try_captures_iter_at` -/

/-- Pure specification of `Matcher::try_find_iter_at`'s match-iteration loop:
advances past each match (`m.end` for non-empty, `m.end + 1` for empty), skips
empty matches abutting `lastMatch`, stops with `Ok (Ok ())` on `lastEnd > n`,
`Ok none`, or callback `Ok false`, and propagates callback (`Ok (Err e)`) or
matcher (`Err e`) errors. -/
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

/-- Pure specification of `Matcher::try_captures_iter_at`'s capture-iteration loop. -/
def tryCapturesIterSpec {C F E E2 : Type} (haystackLen : Nat)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → core.result.Result Bool E2 × F)
    (caps : C) (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result (core.result.Result Unit E2) E × C :=
  if lastEnd > haystackLen then
    (.Ok (.Ok ()), caps)
  else
    let (r, caps1) := capFn lastEnd caps
    match r with
    | .Err err => (.Err err, caps1)
    | .Ok false => (.Ok (.Ok ()), caps1)
    | .Ok true =>
      match firstMatchFn caps1 with
      | none => (.Ok (.Ok ()), caps1)
      | some m =>
        if m.start = m.end then
          let nextEnd := m.end.val + 1
          if lastEnd < nextEnd then
            if some m.end.val = lastMatch then
              tryCapturesIterSpec haystackLen capFn firstMatchFn cbFn
                caps1 matched nextEnd lastMatch
            else
              let (r1, matched1) := cbFn matched caps1
              match r1 with
              | .Ok true =>
                tryCapturesIterSpec haystackLen capFn firstMatchFn cbFn
                  caps1 matched1 nextEnd (some m.end.val)
              | .Ok false => (.Ok (.Ok ()), caps1)
              | .Err err => (.Ok (.Err err), caps1)
          else
            (.Ok (.Ok ()), caps1)
        else
          let nextEnd := m.end.val
          if lastEnd < nextEnd then
            let (r1, matched1) := cbFn matched caps1
            match r1 with
            | .Ok true =>
              tryCapturesIterSpec haystackLen capFn firstMatchFn cbFn
                caps1 matched1 nextEnd (some m.end.val)
            | .Ok false => (.Ok (.Ok ()), caps1)
            | .Err err => (.Ok (.Err err), caps1)
          else
            (.Ok (.Ok ()), caps1)
termination_by haystackLen + 1 - lastEnd

/-- Pure specification of `Matcher::captures_iter_at` (infallible `Bool` callback). -/
def capturesIterSpec {C F E : Type} (haystackLen : Nat)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F)
    (caps : C) (matched : F) (lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result Unit E × C :=
  let (res, caps') :=
    tryCapturesIterSpec (E2 := Empty) haystackLen capFn firstMatchFn
      (fun f c => let (b, f') := cbFn f c; (.Ok b, f'))
      caps matched lastEnd lastMatch
  match res with
  | .Ok (.Ok ()) => (.Ok (), caps')
  | .Ok (.Err e) => nomatch e
  | .Err err => (.Err err, caps')

/-- Pure specification of `Matcher::replace`: iterates matches from offset `0`,
appending unmatched haystack spans verbatim and delegating each match to `append`,
then copying any remaining haystack tail into `dst`. -/
def replaceLoopSpec {F E : Type} (haystack : List U8)
    (findFn : Nat → core.result.Result (Option Match) E)
    (appendFn : F → Match → List U8 → Bool × List U8 × F)
    (append : F) (dst : List U8) (lastCopy lastEnd : Nat) (lastMatch : Option Nat) :
    core.result.Result Unit E × List U8 :=
  if lastEnd > haystack.length then
    (.Ok (), dst ++ haystack.drop lastCopy)
  else
    match findFn lastEnd with
    | .Err err => (.Err err, dst)
    | .Ok none => (.Ok (), dst ++ haystack.drop lastCopy)
    | .Ok (some m) =>
      let dst1 := dst ++ sliceRange haystack lastCopy m.start.val
      if m.start = m.end then
        let nextEnd := m.end.val + 1
        if lastEnd < nextEnd then
          if some m.end.val = lastMatch then
            replaceLoopSpec haystack findFn appendFn append dst lastCopy nextEnd lastMatch
          else
            let (cont, dst2, append1) := appendFn append m dst1
            if cont then
              replaceLoopSpec haystack findFn appendFn append1 dst2
                m.end.val nextEnd (some m.end.val)
            else
              (.Ok (), dst2 ++ haystack.drop m.end.val)
        else
          (.Ok (), dst ++ haystack.drop lastCopy)
      else
        let nextEnd := m.end.val
        if lastEnd < nextEnd then
          let (cont, dst2, append1) := appendFn append m dst1
          if cont then
            replaceLoopSpec haystack findFn appendFn append1 dst2
              m.end.val nextEnd (some m.end.val)
          else
            (.Ok (), dst2 ++ haystack.drop m.end.val)
        else
          (.Ok (), dst ++ haystack.drop lastCopy)
termination_by haystack.length + 1 - lastEnd

/-- Pure specification of `Matcher::replace_with_captures_at`: iterates captures
from `lastEnd`, appending unmatched haystack spans from `lastCopy` onward and
delegating each match to `append`, then copying any remaining tail into `dst`. -/
def replaceWithCapturesLoopSpec {C F E : Type} (haystack : List U8)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (appendFn : F → C → List U8 → Bool × List U8 × F)
    (caps : C) (append : F) (dst : List U8) (lastCopy lastEnd : Nat)
    (lastMatch : Option Nat) :
    core.result.Result Unit E × C × List U8 :=
  if lastEnd > haystack.length then
    (.Ok (), caps, dst ++ haystack.drop lastCopy)
  else
    let (r, caps1) := capFn lastEnd caps
    match r with
    | .Err err => (.Err err, caps1, dst)
    | .Ok false => (.Ok (), caps1, dst ++ haystack.drop lastCopy)
    | .Ok true =>
      match firstMatchFn caps1 with
      | none => (.Ok (), caps1, dst ++ haystack.drop lastCopy)
      | some m =>
        let dst1 := dst ++ sliceRange haystack lastCopy m.start.val
        if m.start = m.end then
          let nextEnd := m.end.val + 1
          if lastEnd < nextEnd then
            if some m.end.val = lastMatch then
              replaceWithCapturesLoopSpec haystack capFn firstMatchFn appendFn
                caps1 append dst lastCopy nextEnd lastMatch
            else
              let (cont, dst2, append1) := appendFn append caps1 dst1
              if cont then
                replaceWithCapturesLoopSpec haystack capFn firstMatchFn appendFn
                  caps1 append1 dst2 m.end.val nextEnd (some m.end.val)
              else
                (.Ok (), caps1, dst2 ++ haystack.drop m.end.val)
          else
            (.Ok (), caps1, dst ++ haystack.drop lastCopy)
        else
          let nextEnd := m.end.val
          if lastEnd < nextEnd then
            let (cont, dst2, append1) := appendFn append caps1 dst1
            if cont then
              replaceWithCapturesLoopSpec haystack capFn firstMatchFn appendFn
                caps1 append1 dst2 m.end.val nextEnd (some m.end.val)
            else
              (.Ok (), caps1, dst2 ++ haystack.drop m.end.val)
          else
            (.Ok (), caps1, dst ++ haystack.drop lastCopy)
termination_by haystack.length + 1 - lastEnd

/-- Behavioral model of a replacement callback `FnMut((A, &mut Vec<u8>)) -> bool`. -/
def ReplaceAppendModel {F A : Type}
    (fnInst : FnMut F (A × Vec U8) Bool)
    (appendFn : F → A → List U8 → Bool × List U8 × F) : Prop :=
  ∀ (f : F) (a : A) (dst : Vec U8),
    (appendFn f a dst.val).2.1.length ≤ Usize.max →
    fnInst.call_mut f (a, dst) ⦃ (res : Bool × F) =>
      res.1 = (appendFn f a dst.val).1 ∧
      res.2 = (appendFn f a dst.val).2.2 ⦄

/-! ## Opaque contracts tied to recorded opaque boundaries (`opaque-011` .. `opaque-015`) -/

/-- Model-parameterized contract for `format_bitset_debug`. -/
def FormatBitsetDebugModel
    (f : BitSet → core.fmt.Formatter →
      Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)) : Prop :=
  ∀ (bs : BitSet) (fmt : core.fmt.Formatter),
    f bs fmt ⦃ (res : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      match res.1 with
      | .Ok () => True
      | .Err _ => True ⦄

/-- Opaque contract for `grep_matcher::format_bitset_debug`
(`opaque-011-grep_matcher-format_bitset_debug`): returns a `fmt::Result` without
panicking. -/
def FormatBitsetDebugContract : Prop :=
  FormatBitsetDebugModel format_bitset_debug

/-- Model-parameterized contract for `Matcher::find_iter_at` default method. -/
def MatcherFindIterAtModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F Match Bool →
      M → Slice U8 → Usize → F → Result (core.result.Result Unit E)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
    (self : M) (haystack : Slice U8) (pos : Usize) (matched : F)
    (findFn : Nat → core.result.Result (Option Match) E)
    (cbFn : F → Match → Bool × F),
    haystack.val.length < Usize.max →
    FindAtModel inst self haystack findFn →
    CallbackModel fnInst cbFn →
    f inst fnInst self haystack pos matched ⦃ (res : core.result.Result Unit E) =>
      res = findIterSpec haystack.val.length findFn cbFn matched pos.val none ⦄

/-- Opaque contract for `grep_matcher::Matcher::find_iter_at`
(`opaque-014-grep_matcher-matcher-find_iter_at`): delegates to `try_find_iter_at`
with an infallible `Bool` callback and matches `findIterSpec`. -/
def MatcherFindIterAtContract : Prop :=
  MatcherFindIterAtModel (fun inst fnInst => Matcher.find_iter_at.default inst fnInst)

/-- Model-parameterized contract for `Matcher::captures_iter_at` default method. -/
def MatcherCapturesIterAtModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F C Bool →
      M → Slice U8 → Usize → C → F → Result (core.result.Result Unit E × C)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E) (fnInst : FnMut F C Bool)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (cbFn : F → C → Bool × F),
    haystack.val.length < Usize.max →
    CapturesAtModel inst self haystack capFn firstMatchFn →
    CallbackModel fnInst cbFn →
    f inst fnInst self haystack pos caps matched ⦃ (res : core.result.Result Unit E × C) =>
      res = capturesIterSpec haystack.val.length capFn firstMatchFn cbFn
        caps matched pos.val none ⦄

/-- Opaque contract for `grep_matcher::Matcher::captures_iter_at`
(`opaque-015-grep_matcher-matcher-captures_iter_at`): delegates to
`try_captures_iter_at` with an infallible `Bool` callback and matches
`capturesIterSpec`. -/
def MatcherCapturesIterAtContract : Prop :=
  MatcherCapturesIterAtModel (fun inst fnInst => Matcher.captures_iter_at.default inst fnInst)

/-- Model-parameterized contract for `Matcher::replace` default method. -/
def MatcherReplaceModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F (Match × Vec U8) Bool →
      M → Slice U8 → Vec U8 → F → Result (core.result.Result Unit E × Vec U8)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E)
    (fnInst : FnMut F (Match × Vec U8) Bool)
    (self : M) (haystack : Slice U8) (dst : Vec U8) (append : F)
    (findFn : Nat → core.result.Result (Option Match) E)
    (appendFn : F → Match → List U8 → Bool × List U8 × F),
    haystack.val.length < Usize.max →
    FindAtModel inst self haystack findFn →
    ReplaceAppendModel fnInst appendFn →
    (replaceLoopSpec haystack.val findFn appendFn append dst.val 0 0 none).2.length ≤ Usize.max →
    f inst fnInst self haystack dst append ⦃ (res : core.result.Result Unit E × Vec U8) =>
      let expected := replaceLoopSpec haystack.val findFn appendFn append dst.val 0 0 none
      res.1 = expected.1 ∧ res.2.val = expected.2 ⦄

/-- Opaque contract for `grep_matcher::Matcher::replace`
(`opaque-012-grep_matcher-matcher-replace`): iterates matches from offset `0`,
appending unmatched haystack slices and callback replacements into `dst`,
matching `replaceLoopSpec`. -/
def MatcherReplaceContract : Prop :=
  MatcherReplaceModel (fun inst fnInst => Matcher.replace.default inst fnInst)

/-- Model-parameterized contract for `Matcher::replace_with_captures_at` default method. -/
def MatcherReplaceWithCapturesAtModel
    (f : ∀ {M F C E : Type}, Matcher M C E → FnMut F (C × Vec U8) Bool →
      M → Slice U8 → Usize → C → Vec U8 → F →
        Result (core.result.Result Unit E × C × Vec U8)) : Prop :=
  ∀ {M F C E : Type} (inst : Matcher M C E)
    (fnInst : FnMut F (C × Vec U8) Bool)
    (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (dst : Vec U8) (append : F)
    (capFn : Nat → C → core.result.Result Bool E × C)
    (firstMatchFn : C → Option Match)
    (appendFn : F → C → List U8 → Bool × List U8 × F),
    haystack.val.length < Usize.max →
    pos.val ≤ haystack.val.length →
    CapturesAtModel inst self haystack capFn firstMatchFn →
    ReplaceAppendModel fnInst appendFn →
    (replaceWithCapturesLoopSpec haystack.val capFn firstMatchFn appendFn
      caps append dst.val pos.val pos.val none).2.2.length ≤ Usize.max →
    f inst fnInst self haystack pos caps dst append ⦃
      (res : core.result.Result Unit E × C × Vec U8) =>
      let expected := replaceWithCapturesLoopSpec haystack.val capFn firstMatchFn appendFn
        caps append dst.val pos.val pos.val none
      res.1 = expected.1 ∧ res.2.1 = expected.2.1 ∧ res.2.2.val = expected.2.2 ⦄

/-- Opaque contract for `grep_matcher::Matcher::replace_with_captures_at`
(`opaque-013-grep_matcher-matcher-replace_with_captures_at`): iterates captures
from `pos`, appending unmatched haystack slices and callback replacements into
`dst`, matching `replaceWithCapturesLoopSpec`. -/
def MatcherReplaceWithCapturesAtContract : Prop :=
  MatcherReplaceWithCapturesAtModel
    (fun inst fnInst => Matcher.replace_with_captures_at.default inst fnInst)

/-! ## Concrete Joint Returning Witnesses -/

/-- Joint returning witness for `CapturesModel` and `NameResolverModel` using
`NoCaptures` and a constant `none` resolver on an empty haystack. -/
theorem capturesInterpolateModels_witness :
    ∃ (fnInst : FnMut Unit Str (Option Usize)),
      CapturesModel NoCaptures.Insts.Grep_matcherCaptures () 0 (fun _ => none) ∧
      NameResolverModel fnInst (fun _ => none) := by
  let fnInst : FnMut Unit Str (Option Usize) := {
    FnOnceInst := { call_once := fun _ _ => ok none }
    call_mut := fun _ _ => ok (none, ())
  }
  refine ⟨fnInst, ?_, ?_⟩
  · intro i
    open grep_matcher.NoCaptures.Insts in
    simp [Grep_matcherCaptures.get]
  · intro f capName
    simp [fnInst]

/-- Concrete returning witness for `FormatBitsetDebugModel`. -/
theorem formatBitsetDebugModel_witness : ∃ f, FormatBitsetDebugModel f :=
  ⟨fun _ fmt => ok (.Ok (), fmt), fun _ _ => by simp⟩

/-- Concrete `Matcher` instance over `Unit`, `NoCaptures`, `NoError` that
never matches, used to witness joint satisfiability of `FindAtModel`,
`CapturesAtModel`, and `CallbackModel`. -/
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

/-- Joint returning witness showing `FindAtModel`, `CapturesAtModel`,
`CallbackModel`, and `haystack.length < Usize.max` hold together in one
concrete model (`emptyMatcher` on an empty haystack). -/
theorem matcherIterationModels_witness :
    ∃ (haystack : Slice U8)
      (cbFind : FnMut Unit Match (core.result.Result Bool Unit))
      (cbCap : FnMut Unit NoCaptures (core.result.Result Bool Unit)),
      haystack.val.length < Usize.max ∧
      FindAtModel emptyMatcher () haystack (fun _ => .Ok none) ∧
      CapturesAtModel emptyMatcher () haystack (fun _ c => (.Ok false, c)) (fun _ => none) ∧
      CallbackModel cbFind (fun _ _ => (.Ok true, ())) ∧
      CallbackModel cbCap (fun _ _ => (.Ok true, ())) := by
  let hay : Slice U8 := Slice.from [] (Nat.zero_le _)
  let cbFind : FnMut Unit Match (core.result.Result Bool Unit) := {
    FnOnceInst := { call_once := fun _ _ => ok (.Ok true) }
    call_mut := fun _ _ => ok (.Ok true, ())
  }
  let cbCap : FnMut Unit NoCaptures (core.result.Result Bool Unit) := {
    FnOnceInst := { call_once := fun _ _ => ok (.Ok true) }
    call_mut := fun _ _ => ok (.Ok true, ())
  }
  refine ⟨hay, cbFind, cbCap, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hay, Slice.from_val, List.length_nil]
    scalar_tac
  · refine ⟨fun pos _ => by simp [emptyMatcher], fun _ _ _ h => by cases h⟩
  · refine ⟨fun pos caps _ => by simp [emptyMatcher], fun _ _ _ _ h => by cases h⟩
  · intro f a
    simp [cbFind]
  · intro f a
    simp [cbCap]

/-- Joint returning witness for `ReplaceAppendModel` on `Match` and `NoCaptures`
with `emptyMatcher`, `haystack = []`, and `dst = []`. -/
theorem matcherReplaceModels_witness :
    ∃ (haystack : Slice U8) (dst : Vec U8)
      (appM : FnMut Unit (Match × Vec U8) Bool)
      (appC : FnMut Unit (NoCaptures × Vec U8) Bool),
      haystack.val.length < Usize.max ∧
      FindAtModel emptyMatcher () haystack (fun _ => .Ok none) ∧
      CapturesAtModel emptyMatcher () haystack (fun _ c => (.Ok false, c)) (fun _ => none) ∧
      ReplaceAppendModel appM (fun _ _ d => (true, d, ())) ∧
      ReplaceAppendModel appC (fun _ _ d => (true, d, ())) ∧
      (replaceLoopSpec (E := NoError) haystack.val (fun _ => .Ok none)
        (fun _ _ d => (true, d, ())) () dst.val 0 0 none).2.length ≤ Usize.max ∧
      (replaceWithCapturesLoopSpec (E := NoError) haystack.val
        (fun _ c => (.Ok false, c)) (fun _ => none)
        (fun _ _ d => (true, d, ())) () () dst.val 0 0 none).2.2.length ≤ Usize.max := by
  let hay : Slice U8 := Slice.from [] (Nat.zero_le _)
  let dst : Vec U8 := Vec.from [] (Nat.zero_le _)
  let appM : FnMut Unit (Match × Vec U8) Bool := {
    FnOnceInst := { call_once := fun _ _ => ok true }
    call_mut := fun _ _ => ok (true, ())
  }
  let appC : FnMut Unit (NoCaptures × Vec U8) Bool := {
    FnOnceInst := { call_once := fun _ _ => ok true }
    call_mut := fun _ _ => ok (true, ())
  }
  refine ⟨hay, dst, appM, appC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hay, Slice.from_val, List.length_nil]
    scalar_tac
  · refine ⟨fun _ _ => by simp [emptyMatcher], fun _ _ _ h => by cases h⟩
  · refine ⟨fun _ _ _ => by simp [emptyMatcher], fun _ _ _ _ h => by cases h⟩
  · intro f a d _
    simp [appM]
  · intro f a d _
    simp [appC]
  · unfold replaceLoopSpec
    simp [hay, dst]
  · unfold replaceWithCapturesLoopSpec
    simp [hay, dst]

end Specs.GrepMatcher
