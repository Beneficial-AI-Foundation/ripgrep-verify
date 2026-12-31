import Aeneas
import Specs.Defs.ExternalContracts

/-!
# Extraction-Independent Pure Codecs (`Specs.Defs.PureCodecs`)

Shared pure mathematical models that depend ONLY on `Aeneas` and
`Specs.Defs.ExternalContracts` (`Specs.Utf8`, `Specs.External.parseAsciiDigitsAux`),
with no crate-specific extraction imports that define conflicting root-namespace
discriminants (`instDiscriminantCowIsize`).

Provides single-source-of-truth models for:
- Rust unsigned decimal parsing with optional leading `'+'` (`parseRustUintBytes`)
  and `grep_cli::human::parse_human_readable_size` (`parseHumanSizeSpec`,
  `parseHumanSizeOpt`) built on `Specs.External.parseAsciiDigitsAux`;
- pinned `bstr 1.14.0` character-level byte unescaping (`unescapeBytesSpec`)
  built on `Specs.Utf8.decodeUtf8HeadChar`;
- pinned `grep_printer::util::replace_controls` UTF-8-unit control detection
  and replacement (`isUnicodeControl`, `isControlUnitAt`, `hasControlUnit`,
  `replaceControlsBytes`) built on `Specs.Utf8.decodeUtf8HeadChar` and
  `Specs.Utf8.utf8InvalidSubpartLen`;
- pinned `bstr 1.14.0` Unicode `White_Space` bidirectional trimming
  (`isUnicodeWhiteSpace`, `trimUnicodeWsBytes`) preserving non-whitespace and
  invalid UTF-8 bytes;
- platform-indexed lossy byte views (`TargetPlatform`, `platformLossyBytes`),
  POSIX/Rust path-component normalization & `./` prefix stripping
  (`PathComp`, `pathComponents`, `pathEqByComps`, `pathHasDotSlashPrefix`,
  `pathStripDotSlashComps`, `renderPathComps`);
- substring containment over `Specs.Utf8.stringUtf8Bytes` (`strContainsPure`,
  `bannedNulNeedle`).
-/

open Aeneas Aeneas.Std
open Specs.Utf8 Specs.External

namespace Specs.PureCodecs

/-! ## Unsigned Decimal & Human-Readable Size Parsers -/

/-- Whether a byte is an ASCII decimal digit (`'0'..'9'`). -/
def isAsciiDigitByte (b : U8) : Bool :=
  48 ≤ b.val && b.val ≤ 57

/-- Parse a non-empty ASCII decimal digit list as a `Nat` bounded by `U64.max`,
reusing `Specs.External.parseAsciiDigitsAux`. -/
def parseAsciiU64Nat (bs : List U8) : Option Nat :=
  match bs with
  | [] => none
  | _ =>
    match parseAsciiDigitsAux bs 0 with
    | some n => if n ≤ U64.max then some n else none
    | none => none

/-- Full Rust unsigned integer `FromStr` grammar (`usize::from_str`,
`u64::from_str`): optional single leading `'+'` (`43#u8`) followed by a
non-empty sequence of ASCII decimal digits. Returns the exact unbounded `Nat`
value on syntactic match (so callers can distinguish overflow `> maxVal` from
syntax error `none`). -/
def parseRustUintBytes (bs : List U8) : Option Nat :=
  let digits := match bs with
    | b :: rest => if b = 43#u8 then rest else bs
    | [] => []
  if digits.isEmpty then none
  else parseAsciiDigitsAux digits 0

/-- Mathematical outcome of `grep_cli::human::parse_human_readable_size`. -/
inductive HumanSizeOutcome where
  | okVal : Nat → HumanSizeOutcome
  | invalidFormat : HumanSizeOutcome
  | invalidInt : HumanSizeOutcome
  | overflow : HumanSizeOutcome
  deriving DecidableEq, Repr

/-- Pure specification of `grep_cli::human::parse_human_readable_size`:
splits leading ASCII digits (no leading `'+'`) from the trailing suffix, parses
digits as `u64`, and scales by `1` (`""`), `2^10` (`"K"`), `2^20` (`"M"`), or
`2^30` (`"G"`), distinguishing format errors, `u64` parse errors, and
multiplication overflow. -/
def parseHumanSizeSpec (bs : List U8) : HumanSizeOutcome :=
  let digits := bs.takeWhile isAsciiDigitByte
  let suffix := bs.drop digits.length
  if digits.isEmpty then
    .invalidFormat
  else
    match parseAsciiU64Nat digits with
    | none => .invalidInt
    | some v =>
      let mult? : Option Nat :=
        if suffix = [] then some 1
        else if suffix = [75#u8] then some (1 <<< 10)
        else if suffix = [77#u8] then some (1 <<< 20)
        else if suffix = [71#u8] then some (1 <<< 30)
        else none
      match mult? with
      | none => .invalidFormat
      | some m =>
        let total := v * m
        if total ≤ U64.max then .okVal total else .overflow

/-- Single consumer projection of `parseHumanSizeSpec` for callers that collapse
all `ParseSizeError` variants into `none`. -/
def parseHumanSizeOpt (bs : List U8) : Option Nat :=
  match parseHumanSizeSpec bs with
  | .okVal n => some n
  | .invalidFormat | .invalidInt | .overflow => none

/-- Any value accepted by `parseHumanSizeOpt` fits in `u64`. -/
theorem parseHumanSizeOpt_le_u64 (bs : List U8) (n : Nat)
    (h : parseHumanSizeOpt bs = some n) : n ≤ U64.max := by
  unfold parseHumanSizeOpt at h
  cases hs : parseHumanSizeSpec bs with
  | invalidFormat => simp [hs] at h
  | invalidInt => simp [hs] at h
  | overflow => simp [hs] at h
  | okVal m =>
    simp only [hs, Option.some.injEq] at h
    subst h
    unfold parseHumanSizeSpec at hs
    dsimp only at hs
    split at hs
    · cases hs
    · split at hs
      · cases hs
      · split at hs
        · cases hs
        · split at hs
          · rename_i hle
            cases hs
            exact hle
          · cases hs

/-! ## Pinned `bstr 1.14.0` Character-Level `unescape_bytes` -/

/-- Parse one ASCII hexadecimal digit character (`0-9`, `a-f`, `A-F`). -/
def parseHexDigitChar (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

/-- FSM states of pinned `bstr 1.14.0` `UnescapeBytes`. -/
inductive UnescapeState where
  | start : UnescapeState
  | escape : UnescapeState
  | hexFirst : UnescapeState
  | hexSecond : List U8 → Nat → UnescapeState

/-- Pop one leading valid RFC 3629 UTF-8 scalar (raw bytes + `some c`), or one
raw fallback byte (`none`) on invalid UTF-8, via `Specs.Utf8.decodeUtf8HeadChar`. -/
def popUtf8Unit : List U8 → Option (List U8 × Option Char × List U8)
  | [] => none
  | b :: rest =>
    match decodeUtf8HeadChar (b :: rest) with
    | some (c, k) => some ((b :: rest).take k, some c, (b :: rest).drop k)
    | none => some ([b], none, rest)

/-- Pure character-level byte-unescaping FSM matching pinned `bstr 1.14.0`
`Vec::unescape_bytes` (`\0`, `\t`, `\n`, `\r`, `\\`, `\xHH`; invalid escapes
emitted literally without rescanning). -/
def unescapeBytesSpec (bs : List U8) : List U8 :=
  go bs.length .start bs
where
  flushState : UnescapeState → List U8
    | .start => []
    | .escape => [92#u8]
    | .hexFirst => [92#u8, 120#u8]
    | .hexSecond raw1 _ => 92#u8 :: 120#u8 :: raw1
  go : Nat → UnescapeState → List U8 → List U8
    | 0, st, _ => flushState st
    | fuel + 1, st, cur =>
      match popUtf8Unit cur with
      | none => flushState st
      | some (raw, ch?, rest) =>
        match st with
        | .start =>
          match ch? with
          | some '\\' => go fuel .escape rest
          | _ => raw ++ go fuel .start rest
        | .escape =>
          match ch? with
          | some '0' => 0#u8 :: go fuel .start rest
          | some 't' => 9#u8 :: go fuel .start rest
          | some 'n' => 10#u8 :: go fuel .start rest
          | some 'r' => 13#u8 :: go fuel .start rest
          | some '\\' => 92#u8 :: go fuel .start rest
          | some 'x' => go fuel .hexFirst rest
          | _ => 92#u8 :: raw ++ go fuel .start rest
        | .hexFirst =>
          match ch?.bind parseHexDigitChar with
          | some d1 => go fuel (.hexSecond raw d1) rest
          | none => 92#u8 :: 120#u8 :: raw ++ go fuel .start rest
        | .hexSecond raw1 d1 =>
          match ch?.bind parseHexDigitChar with
          | some d2 =>
            let v := d1 * 16 + d2
            if _hv : v < 256 then
              UScalar.ofNatCore v (by scalar_tac) :: go fuel .start rest
            else
              92#u8 :: 120#u8 :: raw1 ++ raw ++ go fuel .start rest
          | none => 92#u8 :: 120#u8 :: raw1 ++ raw ++ go fuel .start rest

private theorem popUtf8Unit_lengths (l raw rest : List U8) (ch? : Option Char)
    (h : popUtf8Unit l = some (raw, ch?, rest)) :
    1 ≤ raw.length ∧ raw.length + rest.length = l.length := by
  cases l with
  | nil => simp [popUtf8Unit] at h
  | cons b tail =>
    simp only [popUtf8Unit] at h
    cases hdec : decodeUtf8HeadChar (b :: tail) with
    | none =>
      simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, rfl⟩
      simp; scalar_tac
    | some ck =>
      rcases ck with ⟨c, k⟩
      simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, rfl⟩
      have hsp := decodeUtf8HeadChar_spec (b :: tail) c k hdec
      simp only [List.length_take, List.length_drop]
      have hle : k ≤ (b :: tail).length := hsp.2.1
      have h1 : 1 ≤ k := hsp.1
      scalar_tac

private def unescapeStateWeight : UnescapeState → Nat
  | .start => 0
  | .escape => 1
  | .hexFirst => 2
  | .hexSecond raw1 _ => 2 + raw1.length

private theorem unescapeBytesSpec_go_length_le (n : Nat) :
    ∀ (st : UnescapeState) (l : List U8),
      (unescapeBytesSpec.go n st l).length ≤ unescapeStateWeight st + l.length := by
  induction n with
  | zero =>
    intro st l
    cases st <;> simp [unescapeBytesSpec.go, unescapeBytesSpec.flushState, unescapeStateWeight]
    scalar_tac
  | succ k ih =>
    intro st l
    simp only [unescapeBytesSpec.go]
    cases hpop : popUtf8Unit l with
    | none =>
      cases st <;> simp [unescapeBytesSpec.flushState, unescapeStateWeight]
      scalar_tac
    | some p =>
      rcases p with ⟨raw, ch?, rest⟩
      have ⟨hraw_pos, hsum⟩ := popUtf8Unit_lengths l raw rest ch? hpop
      cases st with
      | start =>
        dsimp only [unescapeStateWeight]
        cases ch? with
        | none =>
          have hih := ih .start rest
          simp only [unescapeStateWeight, List.length_append] at hih ⊢
          scalar_tac
        | some c =>
          by_cases hc : c = '\\'
          · subst hc
            have hih := ih .escape rest
            simp only [unescapeStateWeight] at hih ⊢
            scalar_tac
          · have hih := ih .start rest
            simp only [unescapeStateWeight] at hih
            split
            · rename_i heq; cases heq; exact absurd rfl hc
            · simp only [List.length_append]; scalar_tac
      | escape =>
        dsimp only [unescapeStateWeight]
        cases ch? with
        | none =>
          have hih := ih .start rest
          simp only [unescapeStateWeight, List.length_cons, List.length_append] at hih ⊢
          scalar_tac
        | some c =>
          split
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons] at hih ⊢; scalar_tac
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons] at hih ⊢; scalar_tac
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons] at hih ⊢; scalar_tac
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons] at hih ⊢; scalar_tac
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons] at hih ⊢; scalar_tac
          · have hih := ih .hexFirst rest; simp only [unescapeStateWeight] at hih ⊢; scalar_tac
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons, List.length_append] at hih ⊢
            scalar_tac
      | hexFirst =>
        dsimp only [unescapeStateWeight]
        cases hhex : ch?.bind parseHexDigitChar with
        | none =>
          have hih := ih .start rest
          simp only [unescapeStateWeight, List.length_cons, List.length_append] at hih ⊢
          scalar_tac
        | some d1 =>
          have hih := ih (.hexSecond raw d1) rest
          simp only [unescapeStateWeight] at hih ⊢
          scalar_tac
      | hexSecond raw1 d1 =>
        dsimp only [unescapeStateWeight]
        cases hhex : ch?.bind parseHexDigitChar with
        | none =>
          have hih := ih .start rest
          simp only [unescapeStateWeight, List.length_cons, List.length_append] at hih ⊢
          scalar_tac
        | some d2 =>
          dsimp only
          split
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons] at hih ⊢
            scalar_tac
          · have hih := ih .start rest
            simp only [unescapeStateWeight, List.length_cons, List.length_append] at hih ⊢
            scalar_tac

/-- `unescapeBytesSpec` never increases byte length (`|unescape(bs)| ≤ |bs|`). -/
theorem unescapeBytesSpec_length_le (bs : List U8) :
    (unescapeBytesSpec bs).length ≤ bs.length := by
  simpa [unescapeBytesSpec, unescapeStateWeight] using
    unescapeBytesSpec_go_length_le bs.length .start bs

/-! ## Pinned `grep_printer::util::replace_controls` UTF-8-Unit Model -/

/-- Exact Unicode General Category `Cc` (`char::is_control` in Rust):
`U+0000..=U+001F` (C0, including `\t`, `\n`, `\r`), `U+007F` (DEL), and
`U+0080..=U+009F` (C1). -/
def isUnicodeControl (c : Char) : Bool :=
  c.toNat ≤ 0x1F || (0x7F ≤ c.toNat && c.toNat ≤ 0x9F)

/-- UTF-8 encoding of Unicode replacement character `U+FFFD`. -/
def utf8ReplacementBytes : List U8 := [0xEF#u8, 0xBF#u8, 0xBD#u8]

/-- Whether byte position 0 of `bs` is a C0/DEL/C1 control unit under canonical
`bstr::utf8::decode` (`Specs.Utf8.decodeUtf8HeadChar` +
`Specs.Utf8.utf8InvalidSubpartLen`), paired with its consumed byte width:
- Valid UTF-8 scalar `(c, k)` (including 2-byte C1 `U+0080..=U+009F` as ONE unit):
  `(isUnicodeControl c, k)`.
- Invalid maximal subpart of length 1: `(b.val < 160, 1)` (replaces standalone
  invalid bytes `0x80..=0x9F`, preserves `0xA0..=0xFF`).
- Invalid maximal subpart of length 2 or 3: `(false, sz)` (preserved verbatim). -/
def isControlUnitAt : List U8 → Bool × Nat
  | [] => (false, 0)
  | b :: rest =>
    match decodeUtf8HeadChar (b :: rest) with
    | some (ch, sz) => (isUnicodeControl ch, sz)
    | none =>
      let sz := utf8InvalidSubpartLen (b :: rest)
      if sz == 1 then (b.val < 160, 1) else (false, sz)

/-- Whether `bs` contains at least one C0/DEL/C1 control unit (valid control
char including `\t`/`\n`/`\r`/C1, or standalone invalid byte `0x80..=0x9F`).
Determines `Cow::Owned` vs `Cow::Borrowed` in `grep_printer::util::replace_controls`. -/
def hasControlUnit (bs : List U8) : Bool :=
  go bs.length bs
where
  go : Nat → List U8 → Bool
    | 0, _ => false
    | _, [] => false
    | fuel + 1, cur =>
      let (ctrl, sz) := isControlUnitAt cur
      if ctrl then true
      else
        let step := if sz == 0 then 1 else sz
        go fuel (cur.drop step)

/-- Canonical UTF-8-unit byte specification of `grep_printer::util::replace_controls`:
replaces every C0/DEL/C1 control character (including `\t`, `\n`, `\r`, and
2-byte encoded UTF-8 C1 `U+0080..=U+009F` as a single unit) and every
standalone invalid byte `0x80..=0x9F` with `U+FFFD`, preserving all other bytes
verbatim. -/
def replaceControlsBytes (bs : List U8) : List U8 :=
  go bs.length bs
where
  go : Nat → List U8 → List U8
    | 0, cur => cur
    | _, [] => []
    | fuel + 1, cur =>
      let (ctrl, sz) := isControlUnitAt cur
      let step := if sz == 0 then 1 else sz
      (if ctrl then utf8ReplacementBytes else cur.take step) ++
        go fuel (cur.drop step)

/-- If `bs` has no control units, `replaceControlsBytes bs = bs`. -/
theorem replaceControlsBytes_eq_self_of_no_ctrl (bs : List U8)
    (hno : hasControlUnit bs = false) :
    replaceControlsBytes bs = bs := by
  have key : ∀ n (l : List U8), l.length ≤ n → hasControlUnit.go n l = false →
      replaceControlsBytes.go n l = l := by
    intro n
    induction n with
    | zero =>
      intro l hlen _
      cases l with
      | nil => rfl
      | cons _ _ => exact absurd hlen (Nat.not_succ_le_zero _)
    | succ k ih =>
      intro l hlen hl
      cases l with
      | nil => rfl
      | cons b rest =>
        simp only [hasControlUnit.go] at hl
        simp only [replaceControlsBytes.go]
        cases hpair : isControlUnitAt (b :: rest) with
        | mk ctrl sz =>
          simp only [hpair] at hl ⊢
          cases ctrl with
          | true => simp at hl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
            let step := if (sz == 0) = true then 1 else sz
            have hpos : 1 ≤ step := by
              dsimp only [step]
              split
              · exact Nat.le_refl 1
              · rename_i hne
                have hnz : sz ≠ 0 := by
                  intro hz; subst hz; exact hne rfl
                scalar_tac
            have hdl : ((b :: rest).drop step).length ≤ k := by
              simp only [List.length_drop, List.length_cons] at hlen ⊢
              scalar_tac
            have hrec := ih ((b :: rest).drop step) hdl hl
            change (b :: rest).take step ++ replaceControlsBytes.go k ((b :: rest).drop step) =
              b :: rest
            rw [hrec, List.take_append_drop]
  exact key bs.length bs (Nat.le_refl _) hno

/-! ## Pinned `bstr 1.14.0` Unicode `White_Space` Trimming -/

/-- Exact Unicode `White_Space` property (all 25 scalar values in Unicode /
pinned `bstr 1.14.0` `WHITESPACE_ANCHORED_{FWD,REV}`). -/
def isUnicodeWhiteSpace (c : Char) : Bool :=
  let n := c.toNat
  (0x0009 ≤ n && n ≤ 0x000D) ||
  n == 0x0020 ||
  n == 0x0085 ||
  n == 0x00A0 ||
  n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200A) ||
  n == 0x2028 ||
  n == 0x2029 ||
  n == 0x202F ||
  n == 0x205F ||
  n == 0x3000

/-- Strip leading Unicode `White_Space` UTF-8 scalar sequences, stopping at the
first non-whitespace scalar or invalid UTF-8 byte (preserving invalid bytes). -/
def trimStartUnicodeWs (bs : List U8) : List U8 :=
  go bs.length bs
where
  go : Nat → List U8 → List U8
    | 0, cur => cur
    | fuel + 1, cur =>
      match decodeUtf8HeadChar cur with
      | some (c, k) =>
        if isUnicodeWhiteSpace c && 0 < k then go fuel (cur.drop k) else cur
      | none => cur

/-- Byte width (`1`, `2`, or `3`) of a trailing valid Unicode `White_Space`
scalar at the end of `bs` (all 25 `White_Space` code points have UTF-8 length
`≤ 3`), or `0` if `bs` does not end with a valid `White_Space` scalar. -/
def trailingWsWidth (bs : List U8) : Nat :=
  let n := bs.length
  if n ≥ 1 then
    match decodeUtf8HeadChar (bs.drop (n - 1)) with
    | some (c, 1) => if isUnicodeWhiteSpace c then 1 else 0
    | _ =>
      if n ≥ 2 then
        match decodeUtf8HeadChar (bs.drop (n - 2)) with
        | some (c, 2) => if isUnicodeWhiteSpace c then 2 else 0
        | _ =>
          if n ≥ 3 then
            match decodeUtf8HeadChar (bs.drop (n - 3)) with
            | some (c, 3) => if isUnicodeWhiteSpace c then 3 else 0
            | _ => 0
          else 0
      else 0
  else 0

/-- Strip trailing Unicode `White_Space` UTF-8 scalar sequences, preserving
non-whitespace and invalid UTF-8 bytes. -/
def trimEndUnicodeWs (bs : List U8) : List U8 :=
  go bs.length bs
where
  go : Nat → List U8 → List U8
    | 0, cur => cur
    | fuel + 1, cur =>
      let w := trailingWsWidth cur
      if w > 0 then go fuel (cur.take (cur.length - w)) else cur

/-- Exact bidirectional Unicode `White_Space` trimming matching pinned
`bstr 1.14.0` `ByteSlice::trim` (`trim_start().trim_end()`). -/
def trimUnicodeWsBytes (bs : List U8) : List U8 :=
  trimEndUnicodeWs (trimStartUnicodeWs bs)

private theorem trimStartUnicodeWs_go_length_le :
    ∀ fuel (l : List U8), (trimStartUnicodeWs.go fuel l).length ≤ l.length
  | 0, _ => Nat.le_refl _
  | fuel + 1, cur => by
    unfold trimStartUnicodeWs.go
    cases h : decodeUtf8HeadChar cur with
    | none => exact Nat.le_refl _
    | some ck =>
      rcases ck with ⟨c, k⟩
      dsimp only
      split
      · exact Nat.le_trans (trimStartUnicodeWs_go_length_le fuel (cur.drop k))
          (by simp only [List.length_drop]; scalar_tac)
      · exact Nat.le_refl _

private theorem trimEndUnicodeWs_go_length_le :
    ∀ fuel (l : List U8), (trimEndUnicodeWs.go fuel l).length ≤ l.length
  | 0, _ => Nat.le_refl _
  | fuel + 1, cur => by
    unfold trimEndUnicodeWs.go
    dsimp only
    split
    · exact Nat.le_trans
        (trimEndUnicodeWs_go_length_le fuel (cur.take (cur.length - trailingWsWidth cur)))
        (by simp only [List.length_take]; scalar_tac)
    · exact Nat.le_refl _

/-- `trimUnicodeWsBytes` never increases byte length. -/
theorem trimUnicodeWsBytes_length_le (bs : List U8) :
    (trimUnicodeWsBytes bs).length ≤ bs.length :=
  Nat.le_trans (trimEndUnicodeWs_go_length_le _ _) (trimStartUnicodeWs_go_length_le _ _)

/-! ## Platform Views & POSIX/Rust Path-Component Model -/

/-- Target OS platform family distinguishing Unix raw-byte OS strings/paths from
non-Unix (Windows) UTF-8/WTF-8 encoding boundaries. -/
inductive TargetPlatform where
  | unix : TargetPlatform
  | nonUnix : TargetPlatform
  deriving DecidableEq, Repr

/-- Platform-indexed lossy byte projection matching `bstr`'s
`Vec::from_path_lossy` / `ByteSlice::to_path_lossy`: byte-exact on Unix,
RFC 3629 lossy UTF-8 (`Specs.Utf8.lossyUtf8Bytes`) on non-Unix. -/
def platformLossyBytes (plat : TargetPlatform) (bs : List U8) : List U8 :=
  match plat with
  | .unix => bs
  | .nonUnix => lossyUtf8Bytes bs

/-- Normalized POSIX/Rust `std::path::Component` view (preserving raw bytes in
normal segments, including non-UTF-8 bytes). -/
inductive PathComp where
  | rootDir : PathComp
  | curDir : PathComp
  | parentDir : PathComp
  | normal (seg : List U8) : PathComp
  deriving DecidableEq, Repr

/-- Split raw bytes on ASCII `'/'` (`47#u8`), omitting empty segments. -/
def splitPathSegments (bs : List U8) : List (List U8) :=
  go bs [] []
where
  go : List U8 → List U8 → List (List U8) → List (List U8)
    | [], cur, acc =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
    | b :: rest, cur, acc =>
      if b = 47#u8 then
        let acc' := if cur.isEmpty then acc else cur.reverse :: acc
        go rest [] acc'
      else
        go rest (b :: cur) acc

/-- Normalized `std::path::Path::components` sequence for POSIX paths:
- leading `'/'` yields `.rootDir`;
- leading `"."` (when no leading `'/'`) yields `.curDir`;
- all subsequent `"."` segments are normalized away;
- `".."` yields `.parentDir`;
- every other non-empty segment yields `.normal seg` verbatim. -/
def pathComponents (bs : List U8) : List PathComp :=
  let hasRoot := bs.head? == some 47#u8
  let segs := splitPathSegments bs
  let rec normSegs (isFirst : Bool) : List (List U8) → List PathComp
    | [] => []
    | seg :: rest =>
      if seg = [46#u8] then
        if isFirst && !hasRoot then .curDir :: normSegs false rest
        else normSegs false rest
      else if seg = [46#u8, 46#u8] then
        .parentDir :: normSegs false rest
      else
        .normal seg :: normSegs false rest
  let tail := normSegs true segs
  if hasRoot then .rootDir :: tail else tail

/-- Component-wise Rust `Path::eq` / `PathBuf::eq` relation (handles trailing
slashes and interior `.`, while distinguishing a leading `./` dash path from
`-` and preserving arbitrary non-UTF-8 segment bytes). -/
def pathEqByComps (a b : List U8) : Bool :=
  decide (pathComponents a = pathComponents b)

/-- Whether `Path::starts_with(p, "./")` holds: true iff the first normalized
component is `.curDir` (since `pathComponents "./" = [.curDir]`). -/
def pathHasDotSlashPrefix (bs : List U8) : Bool :=
  match pathComponents bs with
  | .curDir :: _ => true
  | _ => false

/-- Exact remaining components after `Path::strip_prefix(p, "./")`. -/
def pathStripDotSlashComps (bs : List U8) : Option (List PathComp) :=
  match pathComponents bs with
  | .curDir :: rest => some rest
  | _ => none

/-- Render a normalized `List PathComp` back into canonical byte syntax. -/
def renderPathComps : List PathComp → List U8
  | [] => []
  | .rootDir :: rest => 47#u8 :: joinSlash rest
  | cs => joinSlash cs
where
  compBytes : PathComp → List U8
    | .rootDir => [47#u8]
    | .curDir => [46#u8]
    | .parentDir => [46#u8, 46#u8]
    | .normal seg => seg
  joinSlash : List PathComp → List U8
    | [] => []
    | [c] => compBytes c
    | c :: rest => compBytes c ++ (47#u8 :: joinSlash rest)

/-! ## Substring Containment & Exact Banned-NUL Literal -/

/-- Decidable byte-list infix containment (reusing `List.isPrefixOf` cleanly). -/
def bytesContains (hay needle : List U8) : Bool :=
  if needle.isEmpty then true
  else
    let rec go : List U8 → Bool
      | [] => false
      | b :: rest => needle.isPrefixOf (b :: rest) || go rest
    go hay

/-- Pure UTF-8 substring containment predicate built on
`Specs.Utf8.stringUtf8Bytes`. -/
def strContainsPure (hay needle : String) : Bool :=
  bytesContains (stringUtf8Bytes hay) (stringUtf8Bytes needle)

/-- Exact substring checked by `rg::flags::hiargs::suggest_text`
(`crates/core/flags/hiargs.rs:1648`: `pattern contains "\0"`). -/
def bannedNulNeedle : String := "pattern contains \"\\0\""

/-! ## Verified Pure Codec Regression Vectors (0 sorry) -/

/-- Comprehensive kernel-verified regression vectors for all shared pure codecs:
1. RFC 3629 malformed-UTF-8 rejection (`AR-0044`);
2. Rust unsigned `FromStr` with optional leading `'+'` (`AR-0042`);
3. `parseHumanSizeOpt` projection (`AR-0054`);
4. `bstr 1.14.0` `unescapeBytesSpec` (`AR-0010`);
5. `grep_printer` UTF-8-unit `hasControlUnit` & `replaceControlsBytes` incl.
   tab, LF, CR, ESC, encoded C1 `U+009B`, standalone C1 `0x80`/`0x9B`,
   invalid `0xFF`, clean multibyte `"a é"`, and existing `U+FFFD` (`AR-0008`);
6. `bstr 1.14.0` Unicode `White_Space` `trimUnicodeWsBytes` incl. Unicode-only
   blank lines, Unicode-prefixed comments, trailing Unicode whitespace, and
   invalid byte preservation (`AR-0004`);
7. `bannedNulNeedle` positive, negative, and near-match vectors (`AR-0012`);
8. `pathComponents`, `pathEqByComps`, `pathHasDotSlashPrefix`, and
   `pathStripDotSlashComps` across dash, trailing-slash normalization, `./`,
   and `<stdin>` (`AR-0006`, `AR-0013`). -/
theorem pure_codecs_regression_vectors :
    -- (1) Malformed UTF-8 rejection (AR-0044)
    decodeUtf8Chars [0xC0#u8, 0x80#u8] = none ∧
    decodeUtf8Chars [0x80#u8] = none ∧
    decodeUtf8Chars [0xED#u8, 0xA0#u8, 0x80#u8] = none ∧
    decodeUtf8Chars [0xF4#u8, 0x90#u8, 0x80#u8, 0x80#u8] = none ∧
    decodeUtf8Chars [0xC3#u8] = none ∧
    -- (2) Rust unsigned FromStr leading '+' & rejection (AR-0042)
    parseRustUintBytes (stringUtf8Bytes "+10") = some 10 ∧
    parseRustUintBytes (stringUtf8Bytes "+0") = some 0 ∧
    parseRustUintBytes (stringUtf8Bytes "42") = some 42 ∧
    parseRustUintBytes (stringUtf8Bytes "+") = none ∧
    parseRustUintBytes (stringUtf8Bytes "++1") = none ∧
    parseRustUintBytes (stringUtf8Bytes "-1") = none ∧
    parseRustUintBytes (stringUtf8Bytes "12x") = none ∧
    parseRustUintBytes (stringUtf8Bytes "18446744073709551616") = some 18446744073709551616 ∧
    -- (3) Human-readable size projection (no leading '+') (AR-0054)
    parseHumanSizeOpt (stringUtf8Bytes "1K") = some 1024 ∧
    parseHumanSizeOpt (stringUtf8Bytes "2M") = some 2097152 ∧
    parseHumanSizeOpt (stringUtf8Bytes "1G") = some 1073741824 ∧
    parseHumanSizeOpt (stringUtf8Bytes "+1K") = none ∧
    parseHumanSizeOpt (stringUtf8Bytes "18446744073709551616") = none ∧
    parseHumanSizeOpt (stringUtf8Bytes "123T") = none ∧
    -- (4) bstr 1.14.0 unescape_bytes (AR-0010)
    unescapeBytesSpec (stringUtf8Bytes "XYZ") = stringUtf8Bytes "XYZ" ∧
    unescapeBytesSpec (stringUtf8Bytes "\\t") = [9#u8] ∧
    unescapeBytesSpec (stringUtf8Bytes "\\0") = [0#u8] ∧
    unescapeBytesSpec (stringUtf8Bytes "\\xFF") = [255#u8] ∧
    unescapeBytesSpec (stringUtf8Bytes "\\x\\n") = stringUtf8Bytes "\\x\\n" ∧
    unescapeBytesSpec (stringUtf8Bytes "\\x4\\n") = stringUtf8Bytes "\\x4\\n" ∧
    -- (5) UTF-8-unit control replacement (AR-0008, messages.rs::escape_error_paths)
    hasControlUnit [9#u8] = true ∧
    replaceControlsBytes [9#u8] = utf8ReplacementBytes ∧
    hasControlUnit (stringUtf8Bytes "b\nc") = true ∧
    replaceControlsBytes (stringUtf8Bytes "b\nc") =
      [98#u8] ++ utf8ReplacementBytes ++ [99#u8] ∧
    replaceControlsBytes [13#u8] = utf8ReplacementBytes ∧
    replaceControlsBytes [97#u8, 27#u8, 91#u8, 50#u8, 74#u8] =
      [97#u8] ++ utf8ReplacementBytes ++ [91#u8, 50#u8, 74#u8] ∧
    hasControlUnit [100#u8, 0xC2#u8, 0x9B#u8] = true ∧
    replaceControlsBytes [100#u8, 0xC2#u8, 0x9B#u8] =
      [100#u8] ++ utf8ReplacementBytes ∧
    hasControlUnit [0x80#u8] = true ∧
    replaceControlsBytes [0x80#u8] = utf8ReplacementBytes ∧
    hasControlUnit [0x9B#u8] = true ∧
    replaceControlsBytes [0x9B#u8] = utf8ReplacementBytes ∧
    hasControlUnit [0xFF#u8] = false ∧
    replaceControlsBytes [0xFF#u8] = [0xFF#u8] ∧
    hasControlUnit (stringUtf8Bytes "a é") = false ∧
    replaceControlsBytes (stringUtf8Bytes "a é") = stringUtf8Bytes "a é" ∧
    hasControlUnit utf8ReplacementBytes = false ∧
    -- (6) bstr 1.14.0 Unicode White_Space trim (AR-0004)
    trimUnicodeWsBytes (stringUtf8Bytes " --\n") = stringUtf8Bytes "--" ∧
    trimUnicodeWsBytes
      [0xE2#u8, 0x80#u8, 0x83#u8, 0xC2#u8, 0xA0#u8, 0xE3#u8, 0x80#u8, 0x80#u8, 10#u8] = [] ∧
    trimUnicodeWsBytes ([0xE2#u8, 0x80#u8, 0x83#u8] ++ stringUtf8Bytes "#comment\n") =
      stringUtf8Bytes "#comment" ∧
    trimUnicodeWsBytes (stringUtf8Bytes "--foo=é" ++ [0xE2#u8, 0x80#u8, 0x83#u8, 13#u8, 10#u8]) =
      stringUtf8Bytes "--foo=é" ∧
    trimUnicodeWsBytes [32#u8, 0xFF#u8, 0xE2#u8, 0x80#u8, 0x83#u8] = [0xFF#u8] ∧
    -- (7) Banned-NUL selector (AR-0012)
    strContainsPure "regex parse error: pattern contains \"\\0\" byte" bannedNulNeedle = true ∧
    strContainsPure "ordinary regex syntax error" bannedNulNeedle = false ∧
    strContainsPure "pattern contains \\0" bannedNulNeedle = false ∧
    strContainsPure ("pattern contains \"" ++ String.ofList [Char.ofNat 0] ++ "\"")
      bannedNulNeedle = false ∧
    -- (8) Path component equality, dash normalization & ./ stripping (AR-0006, AR-0013)
    pathEqByComps (stringUtf8Bytes "-") (stringUtf8Bytes "-") = true ∧
    pathEqByComps (stringUtf8Bytes "-/") (stringUtf8Bytes "-") = true ∧
    pathEqByComps (stringUtf8Bytes "-/.") (stringUtf8Bytes "-") = true ∧
    pathEqByComps (stringUtf8Bytes "./-") (stringUtf8Bytes "-") = false ∧
    pathEqByComps (stringUtf8Bytes "foo") (stringUtf8Bytes "-") = false ∧
    pathHasDotSlashPrefix (stringUtf8Bytes "./file") = true ∧
    pathStripDotSlashComps (stringUtf8Bytes "./file") =
      some [.normal (stringUtf8Bytes "file")] ∧
    renderPathComps [.normal (stringUtf8Bytes "file")] = stringUtf8Bytes "file" ∧
    pathHasDotSlashPrefix (stringUtf8Bytes "<stdin>") = false ∧
    pathHasDotSlashPrefix (stringUtf8Bytes "foo/bar") = false := by
  have hU64 : U64.max = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  · simp [parseHumanSizeOpt, parseHumanSizeSpec, parseAsciiU64Nat, parseAsciiDigitsAux,
      stringUtf8Bytes, charUtf8Bytes, isAsciiDigitByte, hU64]
  · simp [parseHumanSizeOpt, parseHumanSizeSpec, parseAsciiU64Nat, parseAsciiDigitsAux,
      stringUtf8Bytes, charUtf8Bytes, isAsciiDigitByte, hU64]
  · simp [parseHumanSizeOpt, parseHumanSizeSpec, parseAsciiU64Nat, parseAsciiDigitsAux,
      stringUtf8Bytes, charUtf8Bytes, isAsciiDigitByte, hU64]
  · simp [parseHumanSizeOpt, parseHumanSizeSpec, stringUtf8Bytes, charUtf8Bytes,
      isAsciiDigitByte]
  · simp [parseHumanSizeOpt, parseHumanSizeSpec, parseAsciiU64Nat, parseAsciiDigitsAux,
      stringUtf8Bytes, charUtf8Bytes, isAsciiDigitByte, hU64]
  · simp [parseHumanSizeOpt, parseHumanSizeSpec, parseAsciiU64Nat, parseAsciiDigitsAux,
      stringUtf8Bytes, charUtf8Bytes, isAsciiDigitByte, hU64]

end Specs.PureCodecs
