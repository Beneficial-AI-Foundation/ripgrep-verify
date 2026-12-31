import Aeneas
import Ripgrep.Extraction.GrepPcre2.GrepPcre2
import Specs.Defs.ExternalContracts

/-!
# Domain Models and Boundary Contracts for `grep_pcre2` (`Specs.Defs.GrepPcre2`)

Pure mathematical models for `RegexMatcherBuilder` configuration (including
mutually exclusive `JitChoice` policy and `ucp`→`utf` effective UTF mode),
Unicode smart-case scanning, RFC 3629 UTF-8 string representation, PCRE2 search
and capture semantics (valid starting offsets, capture-location compatibility,
custom JIT stack validity, non-overlapping iteration, and immediate callback
stopping), factored operation-level boundary contracts, zero-parameter
record-bound contracts (`opaque-035`, `ext-grep_pcre2-*`), and concrete joint
returning witnesses at the exact specializations used by public theorems.

Unstitched provider boundary disclosure: `grep_pcre2` is extracted independently
of `grep_matcher` (`ext-grep_pcre2-grep_matcher`), so consumer types
`grep_pcre2.grep_matcher.Match` and the six-method consumer `Matcher` dictionary
are standalone and do not instantiate provider default methods (`is_match`,
`shortest_match_at`, `find_candidate_line`, `line_terminator`,
`non_matching_bytes`).

Formatting erasure disclosure: Aeneas erases `core.fmt.Arguments` to `Unit`, so
`format!`-assembled pattern templates in `build_many` (`(?:...)`, `whole_line`,
`word`) and `Error`'s `Display` payload are narrowed honestly where erased,
while non-erased builder configuration, empty-pattern sentinel compilation,
Unicode `has_uppercase_literal`, and PCRE2 search/capture delegation retain
exact or conditional specifications.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.External grep_pcre2

namespace Specs.GrepPcre2

/-! ## Short aliases for extracted stdlib/pcre2 types and operations -/

open Aeneas.Std.core.str.iter in
/-- Short alias for `core.str.iter.Chars`. -/
abbrev StrChars := Chars

open Aeneas.Std.core.str.iter in
/-- Short alias for `core.str.iter.IteratorChars.next`. -/
noncomputable abbrev strCharsNext := IteratorChars.next

open grep_pcre2.grep_matcher in
/-- Short alias for unstitched consumer-local `grep_pcre2.grep_matcher.Match`. -/
abbrev ConsumerMatch := Match

open grep_pcre2.grep_matcher in
/-- Short alias for unstitched consumer-local `grep_pcre2.grep_matcher.Match.new`. -/
noncomputable abbrev consumerMatchNew := Match.new

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.RegexBuilder`. -/
abbrev Pcre2RB := RegexBuilder

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.Regex`. -/
abbrev Pcre2Regex := Regex

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.Match`. -/
abbrev Pcre2Match := Match

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.CaptureLocations`. -/
abbrev Pcre2Locs := CaptureLocations

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.Matches`. -/
abbrev Pcre2Matches := Matches

/-- Short alias for `pcre2.error.Error`. -/
abbrev Pcre2Err := pcre2.error.Error

open grep_pcre2.std.collections.hash.map grep_pcre2.std.hash.random in
/-- Short alias for `HashMap<String, usize, RandomState, Global>`. -/
abbrev CaptureNameMap := HashMap String Usize RandomState alloc.alloc.Global

open grep_pcre2.pcre2.error.Error.Insts in
/-- Extracted `Display` instance for `pcre2::error::Error`. -/
noncomputable def pcre2ErrDisplay : core.fmt.Display Pcre2Err :=
  CoreFmtDisplay

open grep_pcre2.alloc.string in
/-- Extracted `ToString::to_string` on `pcre2::error::Error`. -/
noncomputable def pcre2ErrToString : Pcre2Err → Result String :=
  ToString.Blanket.to_string pcre2ErrDisplay

open grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<String as Deref<str>>::deref`. -/
noncomputable def pcre2StrDeref : String → Result Str :=
  CoreOpsDerefDerefStr.deref

open grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<String as Clone>::clone`. -/
noncomputable def pcre2StrClone : String → Result String :=
  CoreCloneClone.clone

open grep_pcre2.alloc.string grep_pcre2.Str.Insts in
/-- Extracted `<str as ToString>::to_string`. -/
noncomputable def pcre2ToStrFromStr : Str → Result String :=
  ToString.Blanket.to_string CoreFmtDisplay

open grep_pcre2.alloc.string grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<String as ToString>::to_string`. -/
noncomputable def pcre2ToStrFromString : String → Result String :=
  ToString.Blanket.to_string CoreFmtDisplay

open grep_pcre2.alloc.slice grep_pcre2.Slice.Insts grep_pcre2.alloc.string.String.Insts in
/-- Extracted `alloc::slice::Slice::join` for `&[String]` with `&str`. -/
noncomputable def pcre2SliceJoin : Slice String → Str → Result String :=
  Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr)

open grep_pcre2.Slice.Insts grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<[String] as Join<&str>>::join`. -/
noncomputable def pcre2JoinTrait : Slice String → Str → Result String :=
  AllocSliceJoinShared0StrString.join CoreBorrowBorrowStr

open grep_pcre2.std.collections.hash.map in
/-- Extracted `HashMap::<String, usize>::new`. -/
noncomputable def pcre2HashMapNew : Result CaptureNameMap :=
  HashMapKVRandomStateGlobal.new String Usize

open grep_pcre2.std.collections.hash.map grep_pcre2.std.hash.random in
open grep_pcre2.alloc.string.String.Insts in
/-- Extracted `HashMap::<String, usize>::insert`. -/
noncomputable def pcre2HashMapInsert :
    CaptureNameMap → String → Usize → Result (Option Usize × CaptureNameMap) :=
  HashMap.insert CoreCmpEq CoreHashHash RandomState.Insts.CoreHashBuildHasherDefaultHasher

open grep_pcre2.std.collections.hash.map grep_pcre2.std.hash.random in
open grep_pcre2.alloc.string.String.Insts grep_pcre2.Str.Insts in
/-- Extracted `HashMap::<String, usize>::get` with `&str`. -/
noncomputable def pcre2HashMapGet : CaptureNameMap → Str → Result (Option Usize) :=
  HashMap.get CoreCmpEq CoreHashHash RandomState.Insts.CoreHashBuildHasherDefaultHasher
    CoreBorrowBorrowStr CoreHashHash CoreCmpEq

open grep_pcre2.std.collections.hash.map.HashMap.Insts in
open grep_pcre2.alloc.string grep_pcre2.std.hash.random in
/-- Extracted `HashMap::<String, usize>::clone`. -/
noncomputable def pcre2HashMapClone : CaptureNameMap → Result CaptureNameMap :=
  CoreCloneClone.clone String.Insts.CoreCloneClone core.clone.CloneUsize
    RandomState.Insts.CoreCloneClone core.clone.CloneGlobal

open grep_pcre2.pcre2.bytes.RegexBuilder.Insts in
/-- Extracted `pcre2::bytes::RegexBuilder::clone`. -/
noncomputable def pcre2RBClone : Pcre2RB → Result Pcre2RB :=
  CoreCloneClone.clone

open grep_pcre2.pcre2.bytes.Regex.Insts in
/-- Extracted `pcre2::bytes::Regex::clone`. -/
noncomputable def pcre2RegexClone : Pcre2Regex → Result Pcre2Regex :=
  CoreCloneClone.clone

open grep_pcre2.pcre2.bytes.CaptureLocations.Insts in
/-- Extracted `pcre2::bytes::CaptureLocations::clone`. -/
noncomputable def pcre2LocsClone : Pcre2Locs → Result Pcre2Locs :=
  CoreCloneClone.clone

open grep_pcre2.pcre2.bytes.Matches.Insts in
/-- Extracted `<pcre2::bytes::Matches as Iterator>::next`. -/
noncomputable def pcre2MatchesNext :
    Pcre2Matches → Result (Option (core.result.Result Pcre2Match Pcre2Err) × Pcre2Matches) :=
  CoreIterTraitsIteratorIteratorResultMatchError.next

/-! ## Canonical RFC 3629 UTF-8 codec and representable-string domain -/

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

/-- Pure, kernel-reducible UTF-8 byte encoding of a Lean `String`. -/
def stringUtf8Bytes (s : String) : List U8 :=
  s.toList.flatMap charUtf8Bytes

/-- Whether a byte is a UTF-8 continuation byte (`0x80..0xBF`). -/
def isUtf8Cont (b : U8) : Bool :=
  128 ≤ b.val && b.val ≤ 191

/-- Decode one valid RFC 3629 UTF-8 scalar value at the head of `bs`, returning
`(c, byteLen)` with `1 ≤ byteLen ≤ 4`, or `none` on invalid/truncated UTF-8. -/
def decodeUtf8Head : List U8 → Option (Char × Nat)
  | b0 :: rest =>
    if b0.val ≤ 127 then
      some (Char.ofNat b0.val, 1)
    else if 194 ≤ b0.val && b0.val ≤ 223 then
      match rest with
      | b1 :: _ =>
        if isUtf8Cont b1 then
          some (Char.ofNat ((b0.val - 192) * 64 + (b1.val - 128)), 2)
        else none
      | _ => none
    else if b0.val = 224 then
      match rest with
      | b1 :: b2 :: _ =>
        if (160 ≤ b1.val && b1.val ≤ 191) && isUtf8Cont b2 then
          some (Char.ofNat ((b0.val - 224) * 4096 + (b1.val - 128) * 64 + (b2.val - 128)), 3)
        else none
      | _ => none
    else if (225 ≤ b0.val && b0.val ≤ 236) || (238 ≤ b0.val && b0.val ≤ 239) then
      match rest with
      | b1 :: b2 :: _ =>
        if isUtf8Cont b1 && isUtf8Cont b2 then
          some (Char.ofNat ((b0.val - 224) * 4096 + (b1.val - 128) * 64 + (b2.val - 128)), 3)
        else none
      | _ => none
    else if b0.val = 237 then
      match rest with
      | b1 :: b2 :: _ =>
        if (128 ≤ b1.val && b1.val ≤ 159) && isUtf8Cont b2 then
          some (Char.ofNat ((b0.val - 224) * 4096 + (b1.val - 128) * 64 + (b2.val - 128)), 3)
        else none
      | _ => none
    else if b0.val = 240 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if (144 ≤ b1.val && b1.val ≤ 191) && isUtf8Cont b2 && isUtf8Cont b3 then
          some (Char.ofNat ((b0.val - 240) * 262144 + (b1.val - 128) * 4096 +
            (b2.val - 128) * 64 + (b3.val - 128)), 4)
        else none
      | _ => none
    else if 241 ≤ b0.val && b0.val ≤ 243 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 then
          some (Char.ofNat ((b0.val - 240) * 262144 + (b1.val - 128) * 4096 +
            (b2.val - 128) * 64 + (b3.val - 128)), 4)
        else none
      | _ => none
    else if b0.val = 244 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if (128 ≤ b1.val && b1.val ≤ 143) && isUtf8Cont b2 && isUtf8Cont b3 then
          some (Char.ofNat ((b0.val - 240) * 262144 + (b1.val - 128) * 4096 +
            (b2.val - 128) * 64 + (b3.val - 128)), 4)
        else none
      | _ => none
    else none
  | [] => none

/-- Decode a valid RFC 3629 UTF-8 byte list into its exact sequence of Unicode
scalar values, returning `none` if any byte sequence is invalid UTF-8. -/
def decodeUtf8Chars (bs : List U8) : Option (List Char) :=
  go bs.length bs
where
  go : Nat → List U8 → Option (List Char)
    | 0, [] => some []
    | 0, _ :: _ => none
    | _ + 1, [] => some []
    | fuel + 1, cur =>
      match decodeUtf8Head cur with
      | some (c, k) => (go fuel (cur.drop k)).map (c :: ·)
      | none => none

/-- Canonical content-preserving decoder from a Rust `&str` (`Str`) to its
mathematical Lean `String` value (`none` only on invalid UTF-8 bytes). -/
def strToString (s : Str) : Option String :=
  (decodeUtf8Chars s.val).map String.ofList

/-- Representability domain for Rust `String` / `&str` values within Rust's
`isize::MAX` byte allocation ceiling (`Isize.max.toNat ≤ Usize.max`). -/
def StringRepresentable (s : String) : Prop :=
  (stringUtf8Bytes s).length ≤ Isize.max.toNat

/-- Valid UTF-8 `Str` whose byte length also fits within Rust's `isize::MAX`
allocation ceiling, exposing its unique decoded `String`. -/
def StrRepresentable (s : Str) (str : String) : Prop :=
  s.val = stringUtf8Bytes str ∧ StringRepresentable str

/-- Allocation-capacity domain for `RegexMatcherBuilder::build_many`:
1. `Vec<String>::with_capacity(patterns.len())` fits within `isize::MAX` bytes
   (excluding large zero-sized-element slices such as `[(); isize::MAX]`, where
   `sizeof(String) = 3 * wordBytes`);
2. Every intermediate pattern / joined string fits `StringRepresentable`. -/
def BuildManyCapacityValid (patternsLen : Nat) : Prop :=
  patternsLen * (3 * (System.Platform.numBits / 8)) ≤ Isize.max.toNat

/-- Helper: `decodeUtf8Head` inverts `charUtf8Bytes` on any valid `Char`. -/
theorem decodeUtf8Head_charUtf8Bytes (c : Char) (rest : List U8) :
    decodeUtf8Head (charUtf8Bytes c ++ rest) = some (c, (charUtf8Bytes c).length) := by
  have hvalid := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at hvalid
  have htoNat : c.toNat = c.val.toNat := rfl
  unfold charUtf8Bytes
  by_cases h1 : c.toNat ≤ 0x7F
  · simp only [h1, ↓reduceDIte, List.cons_append, List.nil_append, List.length_singleton,
      decodeUtf8Head, UScalar.ofNatCore_val_eq]
    simp only [↓reduceIte, Char.ofNat_toNat]
  · by_cases h2 : c.toNat ≤ 0x7FF
    · simp only [h1, h2, ↓reduceDIte, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil, decodeUtf8Head, UScalar.ofNatCore_val_eq, isUtf8Cont]
      have hb0_not : ¬ (0xC0 + c.toNat / 64 ≤ 127) := by scalar_tac
      have hb0_lo : 194 ≤ 0xC0 + c.toNat / 64 := by scalar_tac
      have hb0_hi : 0xC0 + c.toNat / 64 ≤ 223 := by scalar_tac
      have hb1_lo : 128 ≤ 0x80 + c.toNat % 64 := by scalar_tac
      have hb1_hi : 0x80 + c.toNat % 64 ≤ 191 := by scalar_tac
      simp [hb0_not, hb0_lo, hb0_hi, hb1_lo, hb1_hi]
      rw [show c.toNat / 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac, Char.ofNat_toNat]
    · by_cases h3 : c.toNat ≤ 0xFFFF
      · simp only [h1, h2, h3, ↓reduceDIte, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil, decodeUtf8Head, UScalar.ofNatCore_val_eq, isUtf8Cont]
        have hb0_not1 : ¬ (0xE0 + c.toNat / 4096 ≤ 127) := by scalar_tac
        have hb2_c : 128 ≤ 0x80 + c.toNat % 64 ∧ 0x80 + c.toNat % 64 ≤ 191 := by scalar_tac
        by_cases h224 : 0xE0 + c.toNat / 4096 = 224
        · have hb1_r : 160 ≤ 0x80 + c.toNat / 64 % 64 ∧ 0x80 + c.toNat / 64 % 64 ≤ 191 := by
            scalar_tac
          simp [h224, hb1_r.1, hb1_r.2, hb2_c.1, hb2_c.2]
          rw [show c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac, Char.ofNat_toNat]
        · by_cases h237 : 0xE0 + c.toNat / 4096 = 237
          · have hlt_surr : c.toNat < 0xD800 := by
              rcases hvalid with hv | ⟨hv1, _⟩
              · scalar_tac
              · scalar_tac
            have hb1_r : 128 ≤ 0x80 + c.toNat / 64 % 64 ∧ 0x80 + c.toNat / 64 % 64 ≤ 159 := by
              scalar_tac
            simp [h237, hb1_r.1, hb1_r.2, hb2_c.1, hb2_c.2]
            rw [show 53248 + c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac,
              Char.ofNat_toNat]
          · have hmid : (225 ≤ 0xE0 + c.toNat / 4096 ∧ 0xE0 + c.toNat / 4096 ≤ 236) ∨
                (238 ≤ 0xE0 + c.toNat / 4096 ∧ 0xE0 + c.toNat / 4096 ≤ 239) := by scalar_tac
            have hb1_c : 128 ≤ 0x80 + c.toNat / 64 % 64 ∧ 0x80 + c.toNat / 64 % 64 ≤ 191 := by
              scalar_tac
            have hmidB :
                ((225 ≤ 0xE0 + c.toNat / 4096 && 0xE0 + c.toNat / 4096 ≤ 236) ||
                 (238 ≤ 0xE0 + c.toNat / 4096 && 0xE0 + c.toNat / 4096 ≤ 239)) = true := by
              rcases hmid with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
            have hnot2b : (decide (194 ≤ 0xE0 + c.toNat / 4096) &&
                decide (0xE0 + c.toNat / 4096 ≤ 223)) = false := by
              have h1' : ¬ (0xE0 + c.toNat / 4096 ≤ 223) := by scalar_tac
              simp [h1']
            have hnotlt : ¬ (c.toNat < 4096) := by scalar_tac
            simp [hb0_not1, hnot2b, hmidB, hb1_c.1, hb1_c.2, hb2_c.1, hb2_c.2, hnotlt]
            rw [show c.toNat / 4096 * 4096 + c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by
                scalar_tac,
              Char.ofNat_toNat]
      · have h4 : c.toNat ≤ 0x10FFFF := by
          rcases hvalid with hv | ⟨_, hv2⟩ <;> scalar_tac
        simp only [h1, h2, h3, h4, ↓reduceDIte, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil, decodeUtf8Head, UScalar.ofNatCore_val_eq, isUtf8Cont]
        have hb0_not1 : ¬ (0xF0 + c.toNat / 262144 ≤ 127) := by scalar_tac
        have hb0_not2 : (decide (194 ≤ 0xF0 + c.toNat / 262144) &&
            decide (0xF0 + c.toNat / 262144 ≤ 223)) = false := by
          have h1' : ¬ (0xF0 + c.toNat / 262144 ≤ 223) := by scalar_tac
          simp [h1']
        have hb0_n224 : 0xF0 + c.toNat / 262144 ≠ 224 := by scalar_tac
        have hb0_nmid :
            ((225 ≤ 0xF0 + c.toNat / 262144 && 0xF0 + c.toNat / 262144 ≤ 236) ||
             (238 ≤ 0xF0 + c.toNat / 262144 && 0xF0 + c.toNat / 262144 ≤ 239)) = false := by
          have h1' : ¬ (0xF0 + c.toNat / 262144 ≤ 236) := by scalar_tac
          have h2' : ¬ (0xF0 + c.toNat / 262144 ≤ 239) := by scalar_tac
          simp [h1', h2']
        have hb0_n237 : 0xF0 + c.toNat / 262144 ≠ 237 := by scalar_tac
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
          · have h241 : 241 ≤ 0xF0 + c.toNat / 262144 ∧ 0xF0 + c.toNat / 262144 ≤ 243 := by
              scalar_tac
            have hb1_c : 128 ≤ 0x80 + c.toNat / 4096 % 64 ∧ 0x80 + c.toNat / 4096 % 64 ≤ 191 := by
              scalar_tac
            have hnotlt : ¬ (c.toNat < 262144) := by scalar_tac
            simp [hb0_not1, hb0_not2, hb0_n224, hb0_nmid, hb0_n237, h241.1, h241.2,
              hb1_c.1, hb1_c.2, hb2_c.1, hb2_c.2, hb3_c.1, hb3_c.2, hnotlt]
            rw [show c.toNat / 262144 * 262144 + c.toNat / 4096 % 64 * 4096 +
                c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat by scalar_tac,
              Char.ofNat_toNat]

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
        rw [← hcur, decodeUtf8Head_charUtf8Bytes]
        simp only [List.drop_left]
        rw [ih fuel' hfuel']
        rfl

/-- Exact round-trip: `decodeUtf8Chars (stringUtf8Bytes s) = some s.toList`. -/
theorem decodeUtf8Chars_stringUtf8Bytes (s : String) :
    decodeUtf8Chars (stringUtf8Bytes s) = some s.toList := by
  unfold decodeUtf8Chars stringUtf8Bytes
  exact decodeUtf8Chars_go_flatMap s.toList _ (Nat.le_refl _)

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

/-- Kernel-verified literal identities for `toStr` constants used in `grep_pcre2`. -/
theorem toStr_pipe_eq : (toStr "|").val = stringUtf8Bytes "|" := by decide +kernel
theorem toStr_empty_sentinel_eq : (toStr "[^\\S\\s]").val = stringUtf8Bytes "[^\\S\\s]" := by
  decide +kernel
theorem toStr_regex_error_eq : (toStr "regex error").val = stringUtf8Bytes "regex error" := by
  decide +kernel
theorem strToString_pipe : strToString (toStr "|") = some "|" :=
  strToString_of_utf8Bytes (toStr "|") "|" toStr_pipe_eq
theorem strToString_empty_sentinel : strToString (toStr "[^\\S\\s]") = some "[^\\S\\s]" :=
  strToString_of_utf8Bytes (toStr "[^\\S\\s]") "[^\\S\\s]" toStr_empty_sentinel_eq

/-! ## Pure PCRE2 configuration, JIT choice, smart-case, and capture-name models -/

/-- Mutually exclusive PCRE2 JIT mode matching `pcre2::bytes::JITChoice`
(`Never`, `Always`, `Attempt`) with last-call-wins setter semantics. -/
inductive JitChoice where
  | never
  | always
  | attempt
  deriving DecidableEq, Repr

/-- Pure configuration view of a `pcre2::bytes::RegexBuilder`. -/
structure Pcre2BuilderConfig where
  caseless : Bool := false
  dotall : Bool := false
  extended : Bool := false
  multi_line : Bool := false
  crlf : Bool := false
  ucp : Bool := false
  utf : Bool := false
  jit : JitChoice := .never
  max_jit_stack_size : Option Usize := none
  deriving DecidableEq

/-- Effective UTF matching mode of a `Pcre2BuilderConfig`: enabling `ucp`
implies UTF matching mode in PCRE2 (`utf || ucp`). -/
def Pcre2BuilderConfig.effectiveUtf (cfg : Pcre2BuilderConfig) : Bool :=
  cfg.utf || cfg.ucp

/-- Match-data / JIT-stack allocation validity condition: on a regex whose JIT
is active (`jitActive = true`), configuring `max_jit_stack_size = Some(0)`
causes `pcre2 0.2.11` to allocate a zero-size JIT stack and assert non-null
(panicking deterministically). -/
def JitStackAllocValid (jitActive : Bool) (maxStack : Option Usize) : Prop :=
  jitActive = true → maxStack ≠ some 0#usize

/-- Specification of Rust's `char::is_uppercase` (Unicode `Uppercase` property
`Lu ∪ Other_Uppercase`):
1. Exact agreement with ASCII uppercase `'A'..'Z'` on all ASCII scalars;
2. Concrete non-ASCII Unicode uppercase/lowercase checkpoints (Greek `Δ`/`δ`,
   Latin-1 `Ä`/`ä`, Cyrillic `Ж`/`ж`, Kelvin `K`), ruling out ASCII-only
   predicates such as Lean's `Char.isUpper`. -/
def RustUnicodeUppercaseSpec (isUpper : Char → Bool) : Prop :=
  (∀ c : Char, c.val.toNat < 128 → isUpper c = decide (65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90)) ∧
  isUpper 'Δ' = true ∧
  isUpper 'δ' = false ∧
  isUpper 'Ä' = true ∧
  isUpper 'ä' = false ∧
  isUpper 'Ж' = true ∧
  isUpper 'ж' = false ∧
  isUpper 'K' = true

/-- Lean's ASCII-only `Char.isUpper` provably fails `RustUnicodeUppercaseSpec`
(witnessed by `'Δ'`). -/
theorem char_isUpper_not_rust_unicode : ¬ RustUnicodeUppercaseSpec Char.isUpper := by
  intro h
  have hDelta : Char.isUpper 'Δ' = true := h.2.1
  have hFalse : Char.isUpper 'Δ' = false := by decide
  rw [hFalse] at hDelta
  cases hDelta

/-- Concrete kernel-reducible Unicode uppercase predicate satisfying
`RustUnicodeUppercaseSpec`, used in witnesses and examples. -/
def sampleUnicodeUpper (c : Char) : Bool :=
  let n := c.val.toNat
  (65 ≤ n && n ≤ 90) || c = 'Δ' || c = 'Ä' || c = 'Ж' || c = 'K'

theorem sampleUnicodeUpper_valid : RustUnicodeUppercaseSpec sampleUnicodeUpper := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro c hlt
  unfold sampleUnicodeUpper
  have h1 : c ≠ 'Δ' := by intro h; subst h; simp at hlt
  have h2 : c ≠ 'Ä' := by intro h; subst h; simp at hlt
  have h3 : c ≠ 'Ж' := by intro h; subst h; simp at hlt
  have h4 : c ≠ 'K' := by intro h; subst h; simp at hlt
  simp only [h1, h2, h3, h4, decide_false, Bool.or_false, Bool.decide_and]

/-- Pure model of `grep_pcre2::matcher::has_uppercase_literal`:
scans characters left-to-right, skipping any character immediately following
`'\\'`, and returns `true` iff any unescaped character satisfies `isUpper`. -/
def hasUppercaseLiteralChars (isUpper : Char → Bool) : List Char → Bool
  | [] => false
  | '\\' :: [] => false
  | '\\' :: _ :: rest => hasUppercaseLiteralChars isUpper rest
  | c :: rest => if isUpper c then true else hasUppercaseLiteralChars isUpper rest

/-- Effective builder config after applying `case_smart` to `basePat`:
enables `caseless := true` iff `caseSmart` is `true` and `basePat` contains no
unescaped Unicode uppercase literal. -/
def applySmartCaseConfig (baseCfg : Pcre2BuilderConfig) (isUpper : Char → Bool)
    (caseSmart : Bool) (basePat : String) : Pcre2BuilderConfig :=
  if caseSmart && !hasUppercaseLiteralChars isUpper basePat.toList then
    { baseCfg with caseless := true }
  else
    baseCfg

/-- Pure capture-name map built from `regex.capture_names()` by inserting
`(name, i)` for each `some name` at index `i` (last occurrence wins), reusing
Aeneas's checked `UScalar.tryMkOpt .Usize`. -/
def buildCaptureNamesSpec (names : List (Option String)) : String → Option Usize :=
  let rec go (idx : Nat) :
      List (Option String) → (String → Option Usize) → (String → Option Usize)
    | [], acc => acc
    | none :: rest, acc => go (idx + 1) rest acc
    | some n :: rest, acc =>
      let acc' := fun k =>
        if k = n then UScalar.tryMkOpt .Usize idx else acc k
      go (idx + 1) rest acc'
  go 0 names (fun _ => none)

/-! ## Pure PCRE2 iterator stream and immediate-stopping callback models -/

/-- Observed prefix of `pcre2::bytes::Matches`:
- `done`: iterator exhausted (`next` returns `none`);
- `err msg`: iterator yields `some (.Err e)` with `errStr e = msg` (successor
  state after an engine error is unconstrained, matching `pcre2 0.2.11`);
- `matchCons (s, e) rest`: iterator yields `some (.Ok pm)` with span `(s, e)`
  and strictly smaller remaining stream `rest`. -/
inductive Pcre2IterStream where
  | done : Pcre2IterStream
  | err : String → Pcre2IterStream
  | matchCons : (Usize × Usize) → Pcre2IterStream → Pcre2IterStream
  deriving DecidableEq

/-- Well-formedness of a `Pcre2IterStream` relative to a haystack of length
`hayLen`: every yielded span is in-bounds (`s ≤ e ≤ hayLen`), and consecutive
spans are non-overlapping with strict progress past empty matches (`s1 = e1 →
e1 < s2`, otherwise `e1 ≤ s2`). -/
def Pcre2IterStreamValid (hayLen : Nat) : Pcre2IterStream → Option (Usize × Usize) → Prop
  | .done, _ => True
  | .err _, _ => True
  | .matchCons (s, e) rest, prev =>
    s.val ≤ e.val ∧ e.val ≤ hayLen ∧
    (match prev with
     | none => True
     | some (ps, pe) =>
       if ps.val = pe.val then pe.val < s.val else pe.val ≤ s.val) ∧
    Pcre2IterStreamValid hayLen rest (some (s, e))

/-- Observable trace and final status of `RegexMatcher::try_find_iter`:
records the exact sequence of spans delivered to the callback (stopping
immediately at the first `Ok false`, `Err e`, engine error, or exhaustion)
together with the final nested `Result`. -/
structure Pcre2IterTrace (E : Type) where
  delivered : List (Usize × Usize)
  status : core.result.Result (core.result.Result Unit E) error.Error

/-- Pure trace + status specification of `RegexMatcher::try_find_iter`. -/
def pcre2TryFindIterTrace {M F E : Type} (mkMatch : Usize → Usize → M)
    (cbFn : F → M → core.result.Result Bool E × F) :
    Pcre2IterStream → F → Pcre2IterTrace E
  | .done, _ => { delivered := [], status := .Ok (.Ok ()) }
  | .err msg, _ => { delivered := [], status := .Err { kind := .Regex msg } }
  | .matchCons (s, e) rest, f =>
    let (r, f') := cbFn f (mkMatch s e)
    match r with
    | .Ok true =>
      let tail := pcre2TryFindIterTrace mkMatch cbFn rest f'
      { delivered := (s, e) :: tail.delivered, status := tail.status }
    | .Ok false => { delivered := [(s, e)], status := .Ok (.Ok ()) }
    | .Err err => { delivered := [(s, e)], status := .Ok (.Err err) }

/-- Exact list of `(stateBefore, matchArg)` pairs actually invoked along a
`try_find_iter` execution, stopping immediately on `Ok false`, `Err e`, or an
engine error. -/
def pcre2ReachableCalls {M F E : Type} (mkMatch : Usize → Usize → M)
    (cbFn : F → M → core.result.Result Bool E × F) :
    Pcre2IterStream → F → List (F × M)
  | .done, _ => []
  | .err _, _ => []
  | .matchCons (s, e) rest, f =>
    let m := mkMatch s e
    let (r, f') := cbFn f m
    match r with
    | .Ok true => (f, m) :: pcre2ReachableCalls mkMatch cbFn rest f'
    | .Ok false => [(f, m)]
    | .Err _ => [(f, m)]

/-- Reachability-guarded callback contract for `RegexMatcher::try_find_iter`:
requires `fnInst.call_mut` to return ONLY on `(st, m)` pairs in
`pcre2ReachableCalls`; any extra invocation after `Ok false`, `Err e`, or an
engine error is unconstrained (and may panic), so total correctness of
`try_find_iter` enforces immediate callback stopping. -/
def Pcre2CallbackModel {M F E : Type}
    (fnInst : FnMut F M (core.result.Result Bool E))
    (mkMatch : Usize → Usize → M)
    (cbFn : F → M → core.result.Result Bool E × F)
    (stream : Pcre2IterStream) (initState : F) : Prop :=
  ∀ (st : F) (m : M),
    (st, m) ∈ pcre2ReachableCalls mkMatch cbFn stream initState →
    fnInst.call_mut st m ⦃ ((r, st') : core.result.Result Bool E × F) =>
      (r, st') = cbFn st m ⦄

/-! ## Shared postcondition helpers for setter and compilation families -/

/-- Shared postcondition for pure local `RegexMatcherBuilder` setters. -/
def LocalSetterPost (expected : matcher.RegexMatcherBuilder)
    (b' : matcher.RegexMatcherBuilder)
    (back : matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder) : Prop :=
  b' = expected ∧ ∀ b, back b = b

/-- Shared postcondition for `pcre2`-delegating `RegexMatcherBuilder` setters. -/
def DelegatedSetterPost (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder)
    (expectedCfg : Pcre2BuilderConfig)
    (b' : matcher.RegexMatcherBuilder)
    (back : matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder) : Prop :=
  builderCfg b'.builder = expectedCfg ∧
  b'.case_smart = self.case_smart ∧
  b'.word = self.word ∧
  b'.fixed_strings = self.fixed_strings ∧
  b'.whole_line = self.whole_line ∧
  ∀ b, back b = b

/-! ## Factored operation-level boundary contracts -/

/-- Model for `matcher::trace_final_regex` (`opaque-035-grep_pcre2-matcher-trace_final_regex`):
invoked on the final compiled pattern slice immediately prior to
`RegexBuilder::build` (both on compilation success and error). Because Lean's
pure `Result` monad does not model the global `log::Log` sink, runtime trace
record emission (enabled/disabled level and record fields) is an unmodeled side
effect audited externally by the translation patch equivalence gate. -/
def TraceFinalRegexModel (f : Str → Result Unit) : Prop :=
  ∀ (s : Str) (pat : String),
    StrRepresentable s pat →
    f s ⦃ (u : Unit) => u = () ⦄

/-- Zero-parameter opaque contract (`opaque-035-grep_pcre2-matcher-trace_final_regex`). -/
def TraceFinalRegexContract : Prop :=
  TraceFinalRegexModel matcher.trace_final_regex

/-- Model for `Char::from<u8>`. -/
def CharFromU8Model (f : U8 → Result Char) : Prop :=
  ∀ (b : U8), f b ⦃ (c : Char) => c = Char.ofNat b.val ⦄

open grep_pcre2.Char.Insts in
/-- Zero-parameter external contract (`ext-grep_pcre2-Char`). -/
def GrepPcre2CharFromU8Contract : Prop :=
  CharFromU8Model CoreConvertFromU8.from

/-- Model for `<str as AsRef<str>>::as_ref`. -/
def StrAsRefModel (f : Str → Result Str) : Prop :=
  ∀ (s : Str), f s ⦃ (r : Str) => r = s ⦄

open grep_pcre2.Str.Insts in
/-- Zero-parameter external contract (`ext-grep_pcre2-Str`). -/
def GrepPcre2StrAsRefContract : Prop :=
  StrAsRefModel CoreConvertAsRefStr.as_ref

/-- Model for `<&T as AsRef<U>>::as_ref`. -/
def SharedAsRefModel
    (f : ∀ {T U : Type}, core.convert.AsRef T U → T → Result U) : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ (r : U) => P r ⦄ →
    f inst x ⦃ (r : U) => P r ⦄

open grep_pcre2.Shared0T.Insts in
/-- Zero-parameter external contract (`ext-grep_pcre2-Shared0T`). -/
def GrepPcre2SharedAsRefContract : Prop :=
  SharedAsRefModel (fun inst => CoreConvertAsRef.as_ref inst)

/-- Model for `core::char::methods::Char::is_uppercase` constrained by
`RustUnicodeUppercaseSpec`. -/
def CharIsUppercaseModel (isUpper : Char → Bool) (fUpper : Char → Result Bool) : Prop :=
  RustUnicodeUppercaseSpec isUpper ∧
  ∀ (c : Char), fUpper c ⦃ (b : Bool) => b = isUpper c ⦄

/-- Model for `core::hint::must_use`. -/
def HintMustUseModel (fMustUse : ∀ {T : Type}, T → Result T) : Prop :=
  ∀ {T : Type} (x : T), fMustUse x ⦃ (r : T) => r = x ⦄

/-- Model for `core::option::Option<&T>::copied`. -/
def OptionCopiedModel
    (fCopied : ∀ {T : Type}, core.marker.Copy T → Option T → Result (Option T)) : Prop :=
  ∀ {T : Type} (inst : core.marker.Copy T) (o : Option T),
    fCopied inst o ⦃ (r : Option T) => r = o ⦄

/-- Remaining byte slice of a `StrChars` iterator. -/
def charsRemainingBytes (it : StrChars) : List U8 :=
  let sl := it.iter.slice
  sl.val.drop it.iter.i

/-- Model for Aeneas's opaque `core.str.iter.IteratorChars.next`:
decodes valid RFC 3629 UTF-8 characters strictly left-to-right, decreasing the
remaining byte slice on each `some c` step and terminating with `none` once
exhausted (covering both normal iteration and the extra `next` after `'\\'`). -/
def StrCharsNextModel
    (fNext : StrChars → Result (Option Char × StrChars)) : Prop :=
  ∀ (it : StrChars) (cs : List Char),
    decodeUtf8Chars (charsRemainingBytes it) = some cs →
    fNext it ⦃ ((o, it') : Option Char × StrChars) =>
      match cs with
      | [] => o = none ∧ charsRemainingBytes it' = []
      | c :: rest =>
        o = some c ∧
        decodeUtf8Chars (charsRemainingBytes it') = some rest ∧
        (charsRemainingBytes it').length < (charsRemainingBytes it).length ⦄

/-- Combined parameterized model for `core` helpers used by `grep_pcre2`. -/
def GrepPcre2CoreModel (isUpper : Char → Bool)
    (fUpper : Char → Result Bool)
    (fMustUse : ∀ {T : Type}, T → Result T)
    (fCopied : ∀ {T : Type}, core.marker.Copy T → Option T → Result (Option T))
    (fCharsNext : StrChars → Result (Option Char × StrChars)) : Prop :=
  CharIsUppercaseModel isUpper fUpper ∧
  HintMustUseModel fMustUse ∧
  OptionCopiedModel fCopied ∧
  StrCharsNextModel fCharsNext

open grep_pcre2.core.char.methods grep_pcre2.core.hint grep_pcre2.core.option in
/-- Zero-parameter external contract (`ext-grep_pcre2-core`): bundles
Unicode-faithful `Char::is_uppercase`, `hint::must_use`, `Option::copied`, and
opaque `Chars::next`. -/
def GrepPcre2CoreContract : Prop :=
  ∃ isUpper : Char → Bool,
    GrepPcre2CoreModel isUpper Char.is_uppercase must_use OptionShared0T.copied strCharsNext

/-- Factored model for `<String as Deref<str>>::deref` on `StringRepresentable`. -/
def StringDerefModel (fDeref : String → Result Str) : Prop :=
  ∀ (s : String), StringRepresentable s →
    fDeref s ⦃ (r : Str) => r.val = stringUtf8Bytes s ⦄

/-- Factored model for `<String as Clone>::clone` on `StringRepresentable`. -/
def StringCloneModel (fClone : String → Result String) : Prop :=
  ∀ (s : String), StringRepresentable s →
    fClone s ⦃ (r : String) => r = s ⦄

/-- Shared model for `[String]::join(&str)` with content-preserving UTF-8
separator decoding and representable joined output. -/
def SliceJoinStringModel (fJoin : Slice String → Str → Result String) : Prop :=
  ∀ (xs : Slice String) (sep : Str) (sepStr : String),
    StrRepresentable sep sepStr →
    StringRepresentable (String.intercalate sepStr xs.val) →
    fJoin xs sep ⦃ (r : String) => r = String.intercalate sepStr xs.val ⦄

/-- Zero-parameter external contract (`ext-grep_pcre2-Slice`): shares
`SliceJoinStringModel` directly. -/
def GrepPcre2SliceJoinContract : Prop :=
  SliceJoinStringModel pcre2JoinTrait

/-- Factored model for `<str as ToString>::to_string`. -/
def ToStrFromStrModel (fToStrStr : Str → Result String) : Prop :=
  ∀ (s : Str) (str : String), StrRepresentable s str →
    fToStrStr s ⦃ (r : String) => r = str ⦄

/-- Factored model for `<String as ToString>::to_string`. -/
def ToStrFromStringModel (fToStrS : String → Result String) : Prop :=
  ∀ (s : String), StringRepresentable s →
    fToStrS s ⦃ (r : String) => r = s ⦄

/-- Factored model for `alloc::fmt::format` under Aeneas `Arguments → Unit`
erasure: returns a fixed representable formatted `String` (`fmtOut`). -/
def FormatOutputModel (fmtOut : String) (fFormat : core.fmt.Arguments → Result String) : Prop :=
  StringRepresentable fmtOut ∧
  ∀ (args : core.fmt.Arguments), fFormat args ⦃ (r : String) => r = fmtOut ⦄

/-- Combined `alloc` string/slice model at the actual `String` specialization
(no vacuous unbounded `String → Str` surjection). -/
def GrepPcre2AllocOpsModel (fmtOut : String)
    (fDeref : String → Result Str)
    (fClone : String → Result String)
    (fJoin : Slice String → Str → Result String)
    (fToStrStr : Str → Result String)
    (fToStrS : String → Result String)
    (fFormat : core.fmt.Arguments → Result String) : Prop :=
  StringDerefModel fDeref ∧
  StringCloneModel fClone ∧
  SliceJoinStringModel fJoin ∧
  ToStrFromStrModel fToStrStr ∧
  ToStrFromStringModel fToStrS ∧
  FormatOutputModel fmtOut fFormat

open grep_pcre2.alloc.fmt in
/-- Zero-parameter external contract (`ext-grep_pcre2-alloc`). -/
def GrepPcre2AllocContract : Prop :=
  ∃ fmtOut : String,
    GrepPcre2AllocOpsModel fmtOut
      pcre2StrDeref pcre2StrClone pcre2SliceJoin
      pcre2ToStrFromStr pcre2ToStrFromString format

/-- Factored `HashMap` models with content-preserving UTF-8 lookup. -/
def HashMapNewModel {HM : Type} (mapView : HM → String → Option Usize)
    (fNew : Result HM) : Prop :=
  fNew ⦃ (hm : HM) => ∀ k, mapView hm k = none ⦄

def HashMapInsertModel {HM : Type} (mapView : HM → String → Option Usize)
    (fInsert : HM → String → Usize → Result (Option Usize × HM)) : Prop :=
  ∀ (hm : HM) (k : String) (v : Usize),
    StringRepresentable k →
    fInsert hm k v ⦃ ((prev, hm') : Option Usize × HM) =>
      prev = mapView hm k ∧
      ∀ k', mapView hm' k' = if k' = k then some v else mapView hm k' ⦄

def HashMapGetModel {HM : Type} (mapView : HM → String → Option Usize)
    (fGet : HM → Str → Result (Option Usize)) : Prop :=
  ∀ (hm : HM) (q : Str) (key : String),
    StrRepresentable q key →
    fGet hm q ⦃ (res : Option Usize) => res = mapView hm key ⦄

def HashMapCloneModel {HM : Type} (mapView : HM → String → Option Usize)
    (fClone : HM → Result HM) : Prop :=
  ∀ (hm : HM), fClone hm ⦃ (hm' : HM) => ∀ k, mapView hm' k = mapView hm k ⦄

/-- Combined `HashMap<String, usize>` model. -/
def HashMapModel {HM : Type} (mapView : HM → String → Option Usize)
    (fNew : Result HM)
    (fInsert : HM → String → Usize → Result (Option Usize × HM))
    (fGet : HM → Str → Result (Option Usize))
    (fClone : HM → Result HM) : Prop :=
  HashMapNewModel mapView fNew ∧
  HashMapInsertModel mapView fInsert ∧
  HashMapGetModel mapView fGet ∧
  HashMapCloneModel mapView fClone

/-- Zero-parameter external contract (`ext-grep_pcre2-std`). -/
def GrepPcre2HashMapContract : Prop :=
  ∃ mapView : CaptureNameMap → String → Option Usize,
    HashMapModel mapView
      pcre2HashMapNew pcre2HashMapInsert pcre2HashMapGet pcre2HashMapClone

/-- Model for consumer-local `grep_matcher::Match::new` (`ext-grep_pcre2-grep_matcher`). -/
def GrepPcre2MatchModel {M : Type} (mkMatch : Usize → Usize → M)
    (matchRange : M → Usize × Usize)
    (fNew : Usize → Usize → Result M) : Prop :=
  (∀ (s e : Usize), s.val ≤ e.val → matchRange (mkMatch s e) = (s, e)) ∧
  (∀ (s e : Usize), s.val ≤ e.val → fNew s e ⦃ (m : M) => m = mkMatch s e ⦄)

/-- Zero-parameter external contract (`ext-grep_pcre2-grep_matcher`):
consumer-local `Match::new` constructor (unstitched from provider crate). -/
def GrepPcre2MatcherMatchContract : Prop :=
  ∃ (mkMatch : Usize → Usize → ConsumerMatch) (matchRange : ConsumerMatch → Usize × Usize),
    GrepPcre2MatchModel mkMatch matchRange consumerMatchNew

/-! ## Factored PCRE2 external crate views and operation-level models -/

/-- Mathematical views for the external `pcre2` crate API used by `grep_pcre2`. -/
structure Pcre2ApiViews (RB R PM CL Iter Err : Type) where
  builderCfg : RB → Pcre2BuilderConfig
  regexBuild : Pcre2BuilderConfig → String → core.result.Result R Err
  regexJitActive : R → Bool
  regexMaxJitStack : R → Option Usize
  regexMatchesAt : R → List U8 → Nat → (Usize × Usize) → Prop
  errStr : Err → String
  escapeFn : String → String
  matchSpan : PM → Usize × Usize
  regexFindAt : R → Slice U8 → Usize → core.result.Result (Option PM) Err
  regexFindIter : R → Slice U8 → Pcre2IterStream
  regexCapturesReadAt : R → CL → Slice U8 → Usize →
    core.result.Result (Option PM) Err × CL
  regexCaptureNames : R → List (Option String)
  regexCapturesLen : R → Usize
  regexNewLocs : R → CL
  locsCompat : R → CL → Prop
  locsLen : CL → Usize
  locsGet : CL → Usize → Option (Usize × Usize)
  iterStream : Iter → Pcre2IterStream

/-- Shared search-outcome invariant for `Regex::find_at` at a valid offset. -/
def Pcre2FindAtPost {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (r : R) (h : Slice U8) (pos : Usize) (res : core.result.Result (Option PM) Err) : Prop :=
  match res with
  | .Ok none => ∀ sp, ¬ v.regexMatchesAt r h.val pos.val sp
  | .Ok (some pm) =>
    let (s, e) := v.matchSpan pm
    pos.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ h.val.length ∧
    v.regexMatchesAt r h.val pos.val (s, e)
  | .Err _ => True

/-- Shared capture-read invariant for `Regex::captures_read_at` at a valid offset
and compatible capture storage. -/
def Pcre2CapturesReadAtPost {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (r : R) (h : Slice U8) (pos : Usize)
    (res : core.result.Result (Option PM) Err) (cl' : CL) : Prop :=
  v.locsCompat r cl' ∧
  match res with
  | .Ok none => ∀ sp, ¬ v.regexMatchesAt r h.val pos.val sp
  | .Ok (some pm) =>
    let (s, e) := v.matchSpan pm
    pos.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ h.val.length ∧
    v.regexMatchesAt r h.val pos.val (s, e) ∧
    v.locsGet cl' 0#usize = some (s, e) ∧
    (∀ i gs ge, v.locsGet cl' i = some (gs, ge) → gs.val ≤ ge.val ∧ ge.val ≤ h.val.length)
  | .Err _ => True

/-- Semantic consistency invariants of a `Pcre2ApiViews` engine interpretation:
1. Effective JIT / custom stack propagation from `regexBuild` (mandatory `.always`
   implies `jitActive = true`; `.never` implies `jitActive = false`);
2. Empty-pattern sentinel `"[^\\S\\s]"` never matches any haystack;
3. Positive capture counts (`≥ 1`), `capture_names` length and group-0 `none`,
   all stored names representable, and compatible `locsLen = capturesLen`;
4. Out-of-range `locsGet` returns `none`, and every present span is ordered;
5. In-bounds `find_at`, `captures_read_at` (with group-0 overall match on
   success and `locsCompat` preservation across all outcomes), and non-overlapping
   `find_iter` streams. -/
def Pcre2EngineInvariants {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err) : Prop :=
  (∀ cfg pat r, v.regexBuild cfg pat = .Ok r →
    (cfg.jit = .never → v.regexJitActive r = false) ∧
    (cfg.jit = .always → v.regexJitActive r = true) ∧
    v.regexMaxJitStack r = cfg.max_jit_stack_size ∧
    (pat = "[^\\S\\s]" → ∀ h pos sp, ¬ v.regexMatchesAt r h pos sp)) ∧
  (∀ m, (v.matchSpan m).1.val ≤ (v.matchSpan m).2.val) ∧
  (∀ r, 1 ≤ (v.regexCapturesLen r).val ∧
    (v.regexCaptureNames r).length = (v.regexCapturesLen r).val ∧
    (v.regexCaptureNames r).head? = some none ∧
    (∀ nm, some nm ∈ v.regexCaptureNames r → StringRepresentable nm) ∧
    v.locsCompat r (v.regexNewLocs r)) ∧
  (∀ r cl, v.locsCompat r cl → v.locsLen cl = v.regexCapturesLen r) ∧
  (∀ cl i, i.val ≥ (v.locsLen cl).val → v.locsGet cl i = none) ∧
  (∀ cl i s e, v.locsGet cl i = some (s, e) → s.val ≤ e.val) ∧
  (∀ r h pos, pos.val ≤ h.val.length → Pcre2FindAtPost v r h pos (v.regexFindAt r h pos)) ∧
  (∀ r h, Pcre2IterStreamValid h.val.length (v.regexFindIter r h) none) ∧
  (∀ r cl h pos, pos.val ≤ h.val.length → v.locsCompat r cl →
    let (res, cl') := v.regexCapturesReadAt r cl h pos
    Pcre2CapturesReadAtPost v r h pos res cl')

/-- Operation-level model for `RegexBuilder::new`. -/
def Pcre2BuilderNewModel {RB : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (fNew : Result RB) : Prop :=
  fNew ⦃ (rb : RB) => builderCfg rb = {} ⦄

/-- Operation-level model for `RegexBuilder::clone`. -/
def Pcre2BuilderCloneModel {RB : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (fClone : RB → Result RB) : Prop :=
  ∀ (rb : RB), fClone rb ⦃ (rb' : RB) => builderCfg rb' = builderCfg rb ⦄

/-- Operation-level model for a single `RegexBuilder` setter mutating config by `upd`. -/
def Pcre2BuilderSetterModel {RB A : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (upd : Pcre2BuilderConfig → A → Pcre2BuilderConfig)
    (fSet : RB → A → Result (RB × (RB → RB))) : Prop :=
  ∀ (rb : RB) (arg : A),
    fSet rb arg ⦃ ((rb', back) : RB × (RB → RB)) =>
      builderCfg (back rb') = upd (builderCfg rb) arg ⦄

/-- Operation-level model for `pcre2::ffi::escape`. -/
def Pcre2EscapeModel (escapeFn : String → String) (fEscape : Str → Result String) : Prop :=
  ∀ (s : Str) (str : String),
    StrRepresentable s str →
    StringRepresentable (escapeFn str) →
    fEscape s ⦃ (r : String) => r = escapeFn str ⦄

/-- Operation-level model for `RegexBuilder::build`. -/
def Pcre2BuildModel {RB R Err : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (regexBuild : Pcre2BuilderConfig → String → core.result.Result R Err)
    (fBuild : RB → Str → Result (core.result.Result R Err)) : Prop :=
  ∀ (rb : RB) (pat : Str) (patStr : String),
    StrRepresentable pat patStr →
    fBuild rb pat ⦃ (res : core.result.Result R Err) =>
      res = regexBuild (builderCfg rb) patStr ⦄

/-- Operation-level model for `ToString::to_string` on `pcre2::error::Error`. -/
def Pcre2ErrToStringModel {Err : Type} (errStr : Err → String)
    (fErrToStr : Err → Result String) : Prop :=
  ∀ (e : Err), fErrToStr e ⦃ (s : String) => s = errStr e ⦄

/-- Operation-level model for `Regex::capture_names`. -/
def Pcre2CaptureNamesModel {R : Type} (regexCaptureNames : R → List (Option String))
    (fCapNames : R → Result (Slice (Option String))) : Prop :=
  ∀ (r : R), fCapNames r ⦃ (s : Slice (Option String)) => s.val = regexCaptureNames r ⦄

/-- Operation-level model for `Regex::captures_len`. -/
def Pcre2CapturesLenModel {R : Type} (regexCapturesLen : R → Usize)
    (fCapLen : R → Result Usize) : Prop :=
  (∀ r, 1 ≤ (regexCapturesLen r).val) ∧
  (∀ (r : R), fCapLen r ⦃ (n : Usize) => n = regexCapturesLen r ⦄)

/-- Operation-level model for `Regex::capture_locations` (returns compatible
locations when JIT stack allocation is valid; panics on active JIT with
`max_jit_stack_size = Some(0)`). -/
def Pcre2CaptureLocsModel {R CL : Type}
    (regexJitActive : R → Bool) (regexMaxJitStack : R → Option Usize)
    (regexNewLocs : R → CL) (locsCompat : R → CL → Prop)
    (locsLen : CL → Usize) (regexCapturesLen : R → Usize)
    (fCapLocs : R → Result CL) : Prop :=
  (∀ r, locsCompat r (regexNewLocs r) ∧ locsLen (regexNewLocs r) = regexCapturesLen r ∧
    1 ≤ (regexCapturesLen r).val) ∧
  (∀ (r : R), JitStackAllocValid (regexJitActive r) (regexMaxJitStack r) →
    fCapLocs r ⦃ (cl : CL) => cl = regexNewLocs r ⦄) ∧
  (∀ (r : R), regexJitActive r = true → regexMaxJitStack r = some 0#usize →
    fCapLocs r = fail .panic)

/-- Operation-level model for `pcre2::bytes::Match::{start, end}`. -/
def Pcre2MatchSpanModel {PM : Type} (matchSpan : PM → Usize × Usize)
    (fStart fEnd : PM → Result Usize) : Prop :=
  (∀ m, (matchSpan m).1.val ≤ (matchSpan m).2.val) ∧
  (∀ (m : PM), fStart m ⦃ (s : Usize) => s = (matchSpan m).1 ⦄) ∧
  (∀ (m : PM), fEnd m ⦃ (e : Usize) => e = (matchSpan m).2 ⦄)

/-- Operation-level model for `Regex::find_at` (valid `pos ≤ haystack.length`
and valid JIT stack returns `regexFindAt`; out-of-bounds `pos > haystack.length`
panics matching `pcre2 0.2.11`). -/
def Pcre2FindAtModel {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (fFindAt : R → Slice U8 → Usize → Result (core.result.Result (Option PM) Err)) : Prop :=
  (∀ (r : R) (h : Slice U8) (pos : Usize),
    pos.val ≤ h.val.length →
    JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fFindAt r h pos ⦃ (res : core.result.Result (Option PM) Err) =>
      res = v.regexFindAt r h pos ∧ Pcre2FindAtPost v r h pos res ⦄) ∧
  (∀ (r : R) (h : Slice U8) (pos : Usize),
    pos.val > h.val.length → fFindAt r h pos = fail .panic)

/-- Operation-level model for `Regex::find_iter` + `Matches::next`:
no post-error progress requirement (`Pcre2IterStream.err`). -/
def Pcre2FindIterModel {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (fFindIter : R → Slice U8 → Result Iter)
    (fIterNext : Iter → Result (Option (core.result.Result PM Err) × Iter)) : Prop :=
  (∀ r h, Pcre2IterStreamValid h.val.length (v.regexFindIter r h) none) ∧
  (∀ (r : R) (h : Slice U8),
    JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fFindIter r h ⦃ (it : Iter) => v.iterStream it = v.regexFindIter r h ⦄) ∧
  (∀ (it : Iter),
    fIterNext it ⦃ ((o, it') : Option (core.result.Result PM Err) × Iter) =>
      match v.iterStream it with
      | .done => o = none ∧ v.iterStream it' = .done
      | .err msg => ∃ pe, o = some (.Err pe) ∧ v.errStr pe = msg
      | .matchCons sp rest =>
        ∃ pm, o = some (.Ok pm) ∧ v.matchSpan pm = sp ∧ v.iterStream it' = rest ⦄)

/-- Operation-level model for `Regex::captures_read_at`:
requires `pos ≤ haystack.length`, `locsCompat r cl`, and valid JIT stack on
returning paths; preserves `locsCompat` across all outcomes; populates group 0
on `.Ok (some pm)`; panics on out-of-bounds `pos > haystack.length`. -/
def Pcre2CapturesReadAtModel {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (fCapReadAt : R → CL → Slice U8 → Usize →
      Result (core.result.Result (Option PM) Err × CL)) : Prop :=
  (∀ (r : R) (cl : CL) (h : Slice U8) (pos : Usize),
    pos.val ≤ h.val.length →
    v.locsCompat r cl →
    JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fCapReadAt r cl h pos ⦃ ((res, cl') : core.result.Result (Option PM) Err × CL) =>
      (res, cl') = v.regexCapturesReadAt r cl h pos ∧
      Pcre2CapturesReadAtPost v r h pos res cl' ⦄) ∧
  (∀ (r : R) (cl : CL) (h : Slice U8) (pos : Usize),
    pos.val > h.val.length → fCapReadAt r cl h pos = fail .panic)

/-- Operation-level model for `Regex::clone`. -/
def Pcre2RegexCloneModel {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (fCloneR : R → Result R) : Prop :=
  ∀ (r : R), fCloneR r ⦃ (r' : R) =>
    v.regexJitActive r' = v.regexJitActive r ∧
    v.regexMaxJitStack r' = v.regexMaxJitStack r ∧
    v.regexCapturesLen r' = v.regexCapturesLen r ∧
    v.regexCaptureNames r' = v.regexCaptureNames r ∧
    (∀ h pos sp, v.regexMatchesAt r' h pos sp ↔ v.regexMatchesAt r h pos sp) ∧
    (∀ cl, v.locsCompat r' cl ↔ v.locsCompat r cl) ⦄

/-- Operation-level model for `CaptureLocations::len`. -/
def Pcre2LocsLenModel {CL : Type} (locsLen : CL → Usize)
    (fLocsLen : CL → Result Usize) : Prop :=
  ∀ (cl : CL), fLocsLen cl ⦃ (n : Usize) => n = locsLen cl ⦄

/-- Operation-level model for `CaptureLocations::get`. -/
def Pcre2LocsGetModel {CL : Type} (locsLen : CL → Usize)
    (locsGet : CL → Usize → Option (Usize × Usize))
    (fLocsGet : CL → Usize → Result (Option (Usize × Usize))) : Prop :=
  (∀ cl i, i.val ≥ (locsLen cl).val → locsGet cl i = none) ∧
  (∀ cl i s e, locsGet cl i = some (s, e) → s.val ≤ e.val) ∧
  (∀ (cl : CL) (i : Usize),
    fLocsGet cl i ⦃ (res : Option (Usize × Usize)) =>
      res = locsGet cl i ∧
      (i.val ≥ (locsLen cl).val → res = none) ∧
      match res with
      | none => True
      | some (s, e) => s.val ≤ e.val ⦄)

/-- Operation-level model for `CaptureLocations::clone`. -/
def Pcre2LocsCloneModel {R CL : Type}
    (locsCompat : R → CL → Prop) (locsLen : CL → Usize)
    (locsGet : CL → Usize → Option (Usize × Usize))
    (fCloneCL : CL → Result CL) : Prop :=
  ∀ (cl : CL), fCloneCL cl ⦃ (cl' : CL) =>
    locsLen cl' = locsLen cl ∧
    (∀ i, locsGet cl' i = locsGet cl i) ∧
    (∀ r, locsCompat r cl' ↔ locsCompat r cl) ⦄

/-- Shared compilation postcondition across `build_many`, `build`, and
`RegexMatcher::new`. -/
def CompilationResultSpec {RB PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB Pcre2Regex PM CL Iter Err)
    (mapView : CaptureNameMap → String → Option Usize)
    (effCfg : Pcre2BuilderConfig) (finalPat : String)
    (res : core.result.Result matcher.RegexMatcher error.Error) : Prop :=
  match res with
  | .Ok rm =>
    v.regexBuild effCfg finalPat = .Ok rm.regex ∧
    (effCfg.jit = .never → v.regexJitActive rm.regex = false) ∧
    (effCfg.jit = .always → v.regexJitActive rm.regex = true) ∧
    v.regexMaxJitStack rm.regex = effCfg.max_jit_stack_size ∧
    ∀ k, mapView rm.names k = buildCaptureNamesSpec (v.regexCaptureNames rm.regex) k
  | .Err err =>
    ∃ pe, v.regexBuild effCfg finalPat = .Err pe ∧
      err = { kind := .Regex (v.errStr pe) }

/-- Full bundled `pcre2` external model assembling all factored operation-level
models and `Pcre2EngineInvariants`. -/
def Pcre2ExternalModel {RB R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB R PM CL Iter Err)
    (fNew : Result RB)
    (fCloneRB : RB → Result RB)
    (fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf fJit fJitAvail :
      RB → Bool → Result (RB × (RB → RB)))
    (fMaxJit : RB → Option Usize → Result (RB × (RB → RB)))
    (fBuild : RB → Str → Result (core.result.Result R Err))
    (fErrToStr : Err → Result String)
    (fEscape : Str → Result String)
    (fCloneR : R → Result R)
    (fMatchStart fMatchEnd : PM → Result Usize)
    (fFindAt : R → Slice U8 → Usize → Result (core.result.Result (Option PM) Err))
    (fFindIter : R → Slice U8 → Result Iter)
    (fIterNext : Iter → Result (Option (core.result.Result PM Err) × Iter))
    (fCapReadAt : R → CL → Slice U8 → Usize →
      Result (core.result.Result (Option PM) Err × CL))
    (fCapNames : R → Result (Slice (Option String)))
    (fCapLen : R → Result Usize)
    (fCapLocs : R → Result CL)
    (fLocsLen : CL → Result Usize)
    (fLocsGet : CL → Usize → Result (Option (Usize × Usize)))
    (fCloneCL : CL → Result CL) : Prop :=
  Pcre2EngineInvariants v ∧
  Pcre2BuilderNewModel v.builderCfg fNew ∧
  Pcre2BuilderCloneModel v.builderCfg fCloneRB ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with caseless := y }) fCaseless ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with dotall := y }) fDotall ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with extended := y }) fExtended ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with multi_line := y }) fMultiLine ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with crlf := y }) fCrlf ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with ucp := y }) fUcp ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with utf := y }) fUtf ∧
  Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with jit := if y then .always else .never }) fJit ∧
  Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with jit := if y then .attempt else .never }) fJitAvail ∧
  Pcre2BuilderSetterModel v.builderCfg
    (fun c b => { c with max_jit_stack_size := b }) fMaxJit ∧
  Pcre2BuildModel v.builderCfg v.regexBuild fBuild ∧
  Pcre2ErrToStringModel v.errStr fErrToStr ∧
  Pcre2EscapeModel v.escapeFn fEscape ∧
  Pcre2RegexCloneModel v fCloneR ∧
  Pcre2MatchSpanModel v.matchSpan fMatchStart fMatchEnd ∧
  Pcre2FindAtModel v fFindAt ∧
  Pcre2FindIterModel v fFindIter fIterNext ∧
  Pcre2CapturesReadAtModel v fCapReadAt ∧
  Pcre2CaptureNamesModel v.regexCaptureNames fCapNames ∧
  Pcre2CapturesLenModel v.regexCapturesLen fCapLen ∧
  Pcre2CaptureLocsModel v.regexJitActive v.regexMaxJitStack v.regexNewLocs
    v.locsCompat v.locsLen v.regexCapturesLen fCapLocs ∧
  Pcre2LocsLenModel v.locsLen fLocsLen ∧
  Pcre2LocsGetModel v.locsLen v.locsGet fLocsGet ∧
  Pcre2LocsCloneModel v.locsCompat v.locsLen v.locsGet fCloneCL

open grep_pcre2.pcre2.bytes grep_pcre2.pcre2.ffi in
/-- Zero-parameter external contract (`ext-grep_pcre2-pcre2`): bundles all
`pcre2` builder, compilation, error-rendering, search, iterator, capture, and
clone contracts under shared UTF-8 semantics (`stringUtf8Bytes` / `strToString`). -/
def GrepPcre2ExternalContract : Prop :=
  ∃ v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err,
    Pcre2ExternalModel v
      RegexBuilder.new pcre2RBClone
      RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
      RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
      RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
      RegexBuilder.max_jit_stack_size RegexBuilder.build
      pcre2ErrToString escape pcre2RegexClone Match.start Match.end
      Regex.find_at Regex.find_iter pcre2MatchesNext
      Regex.captures_read_at Regex.capture_names Regex.captures_len
      Regex.capture_locations CaptureLocations.len CaptureLocations.get pcre2LocsClone

/-! ## Boundary Projection Lemmas (caller obtains theorem premises from contracts) -/

open grep_pcre2.pcre2.bytes grep_pcre2.core.char.methods grep_pcre2.core.hint in
open grep_pcre2.core.option in
/-- Unpacking `GrepPcre2ExternalContract`, `GrepPcre2HashMapContract`,
`GrepPcre2AllocContract`, `GrepPcre2CoreContract`, and the remaining zero-parameter
boundary contracts yields compatible shared premises (sharing the canonical
UTF-8 codec without existential view mismatch) for every `grep_pcre2` theorem. -/
theorem grepPcre2Contracts_project_build_and_search
    (h_pcre2 : GrepPcre2ExternalContract)
    (h_hm : GrepPcre2HashMapContract)
    (h_alloc : GrepPcre2AllocContract)
    (h_core : GrepPcre2CoreContract)
    (h_match : GrepPcre2MatcherMatchContract) :
    ∃ (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
      (mapView : CaptureNameMap → String → Option Usize)
      (fmtOut : String)
      (isUpper : Char → Bool)
      (mkMatch : Usize → Usize → ConsumerMatch)
      (matchRange : ConsumerMatch → Usize × Usize),
      Pcre2EngineInvariants v ∧
      Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build ∧
      Pcre2ErrToStringModel v.errStr pcre2ErrToString ∧
      Pcre2FindAtModel v Regex.find_at ∧
      Pcre2CapturesReadAtModel v Regex.captures_read_at ∧
      Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext ∧
      HashMapModel mapView pcre2HashMapNew pcre2HashMapInsert pcre2HashMapGet pcre2HashMapClone ∧
      GrepPcre2AllocOpsModel fmtOut pcre2StrDeref pcre2StrClone pcre2SliceJoin
        pcre2ToStrFromStr pcre2ToStrFromString alloc.fmt.format ∧
      GrepPcre2CoreModel isUpper Char.is_uppercase must_use OptionShared0T.copied strCharsNext ∧
      GrepPcre2MatchModel mkMatch matchRange consumerMatchNew := by
  rcases h_pcre2 with ⟨v, hp⟩
  rcases h_hm with ⟨mapView, hhm⟩
  rcases h_alloc with ⟨fmtOut, halloc⟩
  rcases h_core with ⟨isUpper, hcore⟩
  rcases h_match with ⟨mkMatch, matchRange, hmat⟩
  exact ⟨v, mapView, fmtOut, isUpper, mkMatch, matchRange,
    hp.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hhm, halloc, hcore, hmat⟩

/-! ## Concrete Non-Trivial Joint Returning Witnesses & Behavioral Checkpoints -/

/-- Concrete single-byte PCRE2 toy engine for joint witnesses:
- Supports two patterns: `"[^\\S\\s]"` (matches nothing) and `"a"` (matches
  byte `97#u8` with 2 capture groups: group 0 overall + named group 1 `"g"`).
- Models a no-JIT host: `.always` fails compilation with `"JIT unavailable"`,
  while `.attempt` falls back (`jitActive := false`) and succeeds, and a
  separate `jitActive := true` regex value witnesses the `Some 0` stack panic. -/
structure ToyRegex where
  matchesA : Bool
  jitActive : Bool
  maxJitStack : Option Usize
  deriving DecidableEq

/-- Concrete `CaptureLocations` storing `numGroups` slots (1 or 2) and an
optional last matched span `(s, e)`. -/
structure ToyLocs where
  numGroups : Usize
  span : Option (Usize × Usize)
  deriving DecidableEq

/-- Find earliest byte `'a'` (`97#u8`) at or after `pos` in `hay`. -/
def toyFindByteA (hay : List U8) (pos : Nat) : Option (Usize × Usize) :=
  match findByteIdx 97#u8 (hay.drop pos) with
  | none => none
  | some rel =>
    let s := pos + rel
    if hs : s + 1 ≤ Usize.max then
      have hs1 : s < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      have hs2 : s + 1 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      some (UScalar.ofNatCore s hs1, UScalar.ofNatCore (s + 1) hs2)
    else none

/-- Semantic match relation for `ToyRegex`. -/
def toyMatchesAt (r : ToyRegex) (hay : List U8) (pos : Nat) (sp : Usize × Usize) : Prop :=
  r.matchesA = true ∧ pos ≤ sp.1.val ∧ sp.2.val = sp.1.val + 1 ∧
  ∃ (hlt : sp.1.val < hay.length), hay[sp.1.val] = 97#u8

/-- Soundness lemma for `toyFindByteA` returning `some (s, e)`. -/
theorem toyFindByteA_some (hay : Slice U8) (pos : Nat) (s e : Usize)
    (hpos : pos ≤ hay.val.length) (hf : toyFindByteA hay.val pos = some (s, e)) :
    pos ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ hay.val.length ∧
    e.val = s.val + 1 ∧ ∃ (hlt : s.val < hay.val.length), hay.val[s.val] = 97#u8 := by
  unfold toyFindByteA at hf
  cases hidx : findByteIdx 97#u8 (hay.val.drop pos) with
  | none => simp [hidx] at hf
  | some rel =>
    simp only [hidx] at hf
    have ⟨hrel_lt, hrel_eq, _⟩ := (findByteIdx_some_iff 97#u8 (hay.val.drop pos) rel).mp hidx
    rw [List.length_drop] at hrel_lt
    have hsum_le : pos + rel + 1 ≤ hay.val.length := by scalar_tac
    have hsum_max : pos + rel + 1 ≤ Usize.max := Nat.le_trans hsum_le hay.property
    simp only [hsum_max, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    simp only [UScalar.ofNatCore_val_eq]
    have hlt : pos + rel < hay.val.length := by scalar_tac
    have hget : hay.val[pos + rel] = 97#u8 := by
      have h1 : (hay.val.drop pos)[rel]! = (hay.val.drop pos)[rel]'(by
          rw [List.length_drop]; scalar_tac) := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
      rw [h1, List.getElem_drop] at hrel_eq
      exact hrel_eq
    exact ⟨by scalar_tac, by scalar_tac, hsum_le, trivial, hlt, hget⟩

/-- Soundness lemma for `toyFindByteA` returning `none`. -/
theorem toyFindByteA_none (hay : Slice U8) (pos : Nat)
    (hf : toyFindByteA hay.val pos = none) :
    ∀ (sp : Usize × Usize), ¬ (pos ≤ sp.1.val ∧ sp.2.val = sp.1.val + 1 ∧
      ∃ (hlt : sp.1.val < hay.val.length), hay.val[sp.1.val] = 97#u8) := by
  unfold toyFindByteA at hf
  intro sp ⟨hge, _, hlt, hget⟩
  cases hidx : findByteIdx 97#u8 (hay.val.drop pos) with
  | none =>
    have hnone := (findByteIdx_none_iff 97#u8 (hay.val.drop pos)).mp hidx
    have hrel_lt : sp.1.val - pos < (hay.val.drop pos).length := by
      rw [List.length_drop]; scalar_tac
    have hne := hnone (sp.1.val - pos) hrel_lt
    have h1 : (hay.val.drop pos)[sp.1.val - pos]! =
        (hay.val.drop pos)[sp.1.val - pos]'hrel_lt := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    rw [h1, List.getElem_drop] at hne
    have hadd : pos + (sp.1.val - pos) = sp.1.val := Nat.add_sub_of_le hge
    simp [hadd, hget] at hne
  | some rel =>
    have ⟨hrel_lt, _, _⟩ := (findByteIdx_some_iff 97#u8 (hay.val.drop pos) rel).mp hidx
    rw [List.length_drop] at hrel_lt
    have hsum_max : pos + rel + 1 ≤ Usize.max := Nat.le_trans (by scalar_tac) hay.property
    simp [hidx, hsum_max] at hf

/-- Build the finite non-overlapping `Pcre2IterStream` of all `'a'` matches in `hay`. -/
def toyFindIterStream (r : ToyRegex) (hay : Slice U8) : Pcre2IterStream :=
  if !r.matchesA then .done
  else go hay.val.length 0
where
  go : Nat → Nat → Pcre2IterStream
    | 0, _ => .done
    | fuel + 1, pos =>
      if pos > hay.val.length then .done
      else
        match toyFindByteA hay.val pos with
        | none => .done
        | some (s, e) => .matchCons (s, e) (go fuel e.val)

theorem toyFindIterStream_go_valid (hay : Slice U8) :
    ∀ fuel pos prev,
      (match prev with
       | none => True
       | some (ps, pe) => (if ps.val = pe.val then pe.val < pos else pe.val ≤ pos)) →
      Pcre2IterStreamValid hay.val.length (toyFindIterStream.go hay fuel pos) prev := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos prev _
    simp [toyFindIterStream.go, Pcre2IterStreamValid]
  | succ k ih =>
    intro pos prev hprev
    unfold toyFindIterStream.go
    split
    · simp [Pcre2IterStreamValid]
    · rename_i hnotgt
      have hpos : pos ≤ hay.val.length := by scalar_tac
      cases hf : toyFindByteA hay.val pos with
      | none => simp [Pcre2IterStreamValid]
      | some sp =>
        rcases sp with ⟨s, e⟩
        have ⟨hge, hle, hlen, hend, _⟩ := toyFindByteA_some hay pos s e hpos hf
        refine ⟨hle, hlen, ?_, ?_⟩
        · cases prev with
          | none => trivial
          | some p =>
            rcases p with ⟨ps, pe⟩
            dsimp only at hprev ⊢
            split at hprev
            · rename_i heq
              simp only [heq, ↓reduceIte]
              scalar_tac
            · rename_i hne
              simp only [hne, ↓reduceIte]
              scalar_tac
        · apply ih e.val (some (s, e))
          have hne : s.val ≠ e.val := by scalar_tac
          simp only [hne, ↓reduceIte]
          exact Nat.le_refl _

/-- Helper: concrete returning `StrCharsNextModel` witness using `decodeUtf8Head`. -/
def toyCharsNext (it : StrChars) : Result (Option Char × StrChars) :=
  let sl := it.iter.slice
  match decodeUtf8Head (charsRemainingBytes it) with
  | none => ok (none, { iter := { slice := sl, i := sl.val.length } })
  | some (c, k) => ok (some c, { iter := { slice := sl, i := it.iter.i + k } })

theorem decodeUtf8Head_pos (bs : List U8) (c : Char) (k : Nat)
    (h : decodeUtf8Head bs = some (c, k)) : 1 ≤ k ∧ k ≤ bs.length := by
  cases bs with
  | nil => simp [decodeUtf8Head] at h
  | cons b0 rest =>
    simp only [decodeUtf8Head] at h
    split at h
    · injection h with h; injection h with _ hk; subst hk; simp
    · split at h
      · cases rest with
        | nil => simp at h
        | cons b1 r1 =>
          dsimp only at h
          split at h
          · injection h with h; injection h with _ hk; subst hk; simp
          · simp at h
      · split at h
        · cases rest with
          | nil => simp at h
          | cons b1 r1 =>
            cases r1 with
            | nil => simp at h
            | cons b2 r2 =>
              dsimp only at h
              split at h
              · injection h with h; injection h with _ hk; subst hk; simp
              · simp at h
        · split at h
          · cases rest with
            | nil => simp at h
            | cons b1 r1 =>
              cases r1 with
              | nil => simp at h
              | cons b2 r2 =>
                dsimp only at h
                split at h
                · injection h with h; injection h with _ hk; subst hk; simp
                · simp at h
          · split at h
            · cases rest with
              | nil => simp at h
              | cons b1 r1 =>
                cases r1 with
                | nil => simp at h
                | cons b2 r2 =>
                  dsimp only at h
                  split at h
                  · injection h with h; injection h with _ hk; subst hk; simp
                  · simp at h
            · split at h
              · cases rest with
                | nil => simp at h
                | cons b1 r1 =>
                  cases r1 with
                  | nil => simp at h
                  | cons b2 r2 =>
                    cases r2 with
                    | nil => simp at h
                    | cons b3 r3 =>
                      dsimp only at h
                      split at h
                      · injection h with h; injection h with _ hk; subst hk; simp
                      · simp at h
              · split at h
                · cases rest with
                  | nil => simp at h
                  | cons b1 r1 =>
                    cases r1 with
                    | nil => simp at h
                    | cons b2 r2 =>
                      cases r2 with
                      | nil => simp at h
                      | cons b3 r3 =>
                        dsimp only at h
                        split at h
                        · injection h with h; injection h with _ hk; subst hk; simp
                        · simp at h
                · split at h
                  · cases rest with
                    | nil => simp at h
                    | cons b1 r1 =>
                      cases r1 with
                      | nil => simp at h
                      | cons b2 r2 =>
                        cases r2 with
                        | nil => simp at h
                        | cons b3 r3 =>
                          dsimp only at h
                          split at h
                          · injection h with h; injection h with _ hk; subst hk; simp
                          · simp at h
                  · simp at h

theorem decodeUtf8Chars_go_fuel_mono :
    ∀ f1 f2 (bs : List U8) cs, f1 ≤ f2 → decodeUtf8Chars.go f1 bs = some cs →
      decodeUtf8Chars.go f2 bs = some cs := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 bs cs _ h
    cases bs with
    | nil =>
      simp only [decodeUtf8Chars.go, Option.some.injEq] at h
      subst h
      cases f2 <;> simp [decodeUtf8Chars.go]
    | cons _ _ => simp [decodeUtf8Chars.go] at h
  | succ k ih =>
    intro f2 bs cs hle h
    cases f2 with
    | zero => scalar_tac
    | succ k2 =>
      cases bs with
      | nil => simpa [decodeUtf8Chars.go] using h
      | cons b rest =>
        simp only [decodeUtf8Chars.go] at h ⊢
        cases hd : decodeUtf8Head (b :: rest) with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨c, step⟩
          simp only [hd, Option.map_eq_some_iff] at h ⊢
          rcases h with ⟨tail, htail, rfl⟩
          exact ⟨tail, ih k2 ((b :: rest).drop step) tail (by scalar_tac) htail, rfl⟩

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
        cases hd : decodeUtf8Head (x :: xs) with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨c, step⟩
          have ⟨hpos, _⟩ := decodeUtf8Head_pos (x :: xs) c step hd
          simp only [hd, Option.map_eq_some_iff] at h ⊢
          rcases h with ⟨tail, htail, rfl⟩
          have hdl : ((x :: xs).drop step).length ≤ m := by
            simp only [List.length_drop, List.length_cons] at hlen ⊢
            scalar_tac
          exact ⟨tail, ih m1 ((x :: xs).drop step) tail (by scalar_tac) hdl htail, rfl⟩

theorem toyCharsNext_spec : StrCharsNextModel toyCharsNext := by
  intro it cs hdec
  unfold toyCharsNext
  cases hcur : charsRemainingBytes it with
  | nil =>
    rw [hcur] at hdec
    unfold decodeUtf8Chars at hdec
    simp only [List.length_nil, decodeUtf8Chars.go, Option.some.injEq] at hdec
    subst hdec
    simp [decodeUtf8Head, charsRemainingBytes]
  | cons b rest =>
    rw [hcur] at hdec
    unfold decodeUtf8Chars at hdec
    simp only [List.length_cons, decodeUtf8Chars.go] at hdec
    cases hd : decodeUtf8Head (b :: rest) with
    | none => simp [hd] at hdec
    | some p =>
      rcases p with ⟨c, k⟩
      simp only [hd, Option.map_eq_some_iff] at hdec
      rcases hdec with ⟨tail, htail, rfl⟩
      have ⟨hk_pos, _⟩ := decodeUtf8Head_pos (b :: rest) c k hd
      simp only [WP.spec_ok, true_and]
      have hdrop : charsRemainingBytes { iter := { slice := it.iter.slice, i := it.iter.i + k } } =
          (b :: rest).drop k := by
        unfold charsRemainingBytes at hcur ⊢
        rw [← List.drop_drop, hcur]
      rw [hdrop]
      refine ⟨?_, ?_⟩
      · unfold decodeUtf8Chars
        have hlen_le : ((b :: rest).drop k).length ≤ rest.length := by
          simp only [List.length_drop, List.length_cons]
          scalar_tac
        exact decodeUtf8Chars_go_fuel_down ((b :: rest).drop k).length rest.length
          ((b :: rest).drop k) tail hlen_le (Nat.le_refl _) htail
      · rw [List.length_drop, List.length_cons]
        scalar_tac

/-- Predicate asserting every match span in a `Pcre2IterStream` is ordered
(`s ≤ e`). -/
def Pcre2IterStreamOrdered : Pcre2IterStream → Prop
  | .done => True
  | .err _ => True
  | .matchCons (s, e) rest => s.val ≤ e.val ∧ Pcre2IterStreamOrdered rest

theorem pcre2IterStreamValid_ordered (hayLen : Nat) :
    ∀ (st : Pcre2IterStream) (prev : Option (Usize × Usize)),
      Pcre2IterStreamValid hayLen st prev → Pcre2IterStreamOrdered st
  | .done, _, _ => trivial
  | .err _, _, _ => trivial
  | .matchCons (_, _) rest, _, ⟨hle, _, _, hrest⟩ =>
    ⟨hle, pcre2IterStreamValid_ordered hayLen rest _ hrest⟩

/-- Ordered iterator stream type for the concrete `ToyRegex` witness. -/
abbrev ToyIter := { st : Pcre2IterStream // Pcre2IterStreamOrdered st }

/-- Ordered span type for the concrete `ToyRegex` PCRE2 match witness. -/
abbrev ToyMatch := { sp : Usize × Usize // sp.1.val ≤ sp.2.val }

/-- Find earliest byte `'a'` (`97#u8`) at or after `pos` in `hay`, returning an
ordered `ToyMatch`. -/
def toyFindByteAMatch (hay : List U8) (pos : Nat) : Option ToyMatch :=
  match toyFindByteA hay pos with
  | none => none
  | some (s, e) =>
    if hle : s.val ≤ e.val then some ⟨(s, e), hle⟩ else none

theorem toyFindByteAMatch_eq (hay : Slice U8) (pos : Nat) (hpos : pos ≤ hay.val.length) :
    (toyFindByteAMatch hay.val pos).map Subtype.val = toyFindByteA hay.val pos := by
  unfold toyFindByteAMatch
  cases hf : toyFindByteA hay.val pos with
  | none => rfl
  | some sp =>
    rcases sp with ⟨s, e⟩
    have ⟨_, hle, _, _, _⟩ := toyFindByteA_some hay pos s e hpos hf
    simp [hle]

/-- Concrete master joint returning witness at the EXACT specializations used
across ALL `grep_pcre2` public theorems (`S := String`, real `AsRef`,
`StrCharsNextModel`, `RustUnicodeUppercaseSpec`, `HashMap`, `Match`, and
non-trivial `Pcre2ExternalModel`), simultaneously witnessing:
1. All `core`, `alloc` (at `String`), `Slice.join`, `Char`, `Str`, `Shared0T`,
   `TraceFinalRegex`, `HashMap`, `Match`, and `Pcre2ExternalModel` contracts;
2. Concrete `AsRef Str Str` qualifying call on `"a"` + `SharedAsRef` call;
3. Concrete `HashMap` lookup on `toStr "g"` returning `some 1#usize`;
4. Concrete `JitChoice` policy contrast (`.always` compile error vs `.attempt`
   fallback success) and `jitActive = true, maxJitStack = some 0` panic;
5. Concrete `try_find_iter` callback on 2-match haystack `"aa"` that returns
   `Ok false` on the first match and `fail .panic` on any second invocation,
   proving immediate callback stopping is inhabited and enforced;
6. Concrete `captures_read_at` populating group 0 = `some (0, 1)` and group 1 =
   `some (0, 1)` with OOB group 2 = `none`, plus OOB `find_at`/`captures_read_at`
   panic on `pos = 3 > 2`. -/
theorem grepPcre2JointModels_witness :
    ∃ (v : Pcre2ApiViews Pcre2BuilderConfig ToyRegex ToyMatch ToyLocs ToyIter String)
      (mapView : (String → Option Usize) → String → Option Usize)
      (fTrace : Str → Result Unit)
      (fChar : U8 → Result Char)
      (fStrRef : Str → Result Str)
      (fSharedRef : ∀ {T U : Type}, core.convert.AsRef T U → T → Result U)
      (fUpper : Char → Result Bool)
      (fMustUse : ∀ {T : Type}, T → Result T)
      (fCopied : ∀ {T : Type}, core.marker.Copy T → Option T → Result (Option T))
      (fCharsNext : StrChars → Result (Option Char × StrChars))
      (fDeref : String → Result Str)
      (fCloneS : String → Result String)
      (fJoin : Slice String → Str → Result String)
      (fToStrStr : Str → Result String)
      (fToStrS : String → Result String)
      (fFormat : core.fmt.Arguments → Result String)
      (fHmNew : Result (String → Option Usize))
      (fHmIns : (String → Option Usize) → String → Usize →
        Result (Option Usize × (String → Option Usize)))
      (fHmGet : (String → Option Usize) → Str → Result (Option Usize))
      (fHmClone : (String → Option Usize) → Result (String → Option Usize))
      (fMatchNew : Usize → Usize → Result (Usize × Usize))
      (fNew : Result Pcre2BuilderConfig)
      (fCloneRB : Pcre2BuilderConfig → Result Pcre2BuilderConfig)
      (fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf fJit fJitAvail :
        Pcre2BuilderConfig → Bool →
        Result (Pcre2BuilderConfig × (Pcre2BuilderConfig → Pcre2BuilderConfig)))
      (fMaxJit : Pcre2BuilderConfig → Option Usize →
        Result (Pcre2BuilderConfig × (Pcre2BuilderConfig → Pcre2BuilderConfig)))
      (fBuild : Pcre2BuilderConfig → Str → Result (core.result.Result ToyRegex String))
      (fErrToStr : String → Result String)
      (fEscape : Str → Result String)
      (fCloneR : ToyRegex → Result ToyRegex)
      (fMatchStart fMatchEnd : ToyMatch → Result Usize)
      (fFindAt : ToyRegex → Slice U8 → Usize →
        Result (core.result.Result (Option ToyMatch) String))
      (fFindIter : ToyRegex → Slice U8 → Result ToyIter)
      (fIterNext : ToyIter →
        Result (Option (core.result.Result ToyMatch String) × ToyIter))
      (fCapReadAt : ToyRegex → ToyLocs → Slice U8 → Usize →
        Result (core.result.Result (Option ToyMatch) String × ToyLocs))
      (fCapNames : ToyRegex → Result (Slice (Option String)))
      (fCapLen : ToyRegex → Result Usize)
      (fCapLocs : ToyRegex → Result ToyLocs)
      (fLocsLen : ToyLocs → Result Usize)
      (fLocsGet : ToyLocs → Usize → Result (Option (Usize × Usize)))
      (fCloneCL : ToyLocs → Result ToyLocs),
      TraceFinalRegexModel fTrace ∧
      CharFromU8Model fChar ∧
      StrAsRefModel fStrRef ∧
      SharedAsRefModel fSharedRef ∧
      GrepPcre2CoreModel sampleUnicodeUpper fUpper fMustUse fCopied fCharsNext ∧
      GrepPcre2AllocOpsModel "" fDeref fCloneS fJoin fToStrStr fToStrS fFormat ∧
      SliceJoinStringModel fJoin ∧
      HashMapModel mapView fHmNew fHmIns fHmGet fHmClone ∧
      GrepPcre2MatchModel (fun s e => (s, e)) id fMatchNew ∧
      Pcre2ExternalModel v fNew fCloneRB fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf
        fJit fJitAvail fMaxJit fBuild fErrToStr fEscape fCloneR fMatchStart fMatchEnd fFindAt
        fFindIter fIterNext fCapReadAt fCapNames fCapLen fCapLocs fLocsLen fLocsGet fCloneCL ∧
      (∃ (asRefInst : core.convert.AsRef Str Str) (sA hayAA : Slice U8)
         (cbStop : FnMut Bool (Usize × Usize) (core.result.Result Bool Unit)),
        StrRepresentable sA "a" ∧
        BuildManyCapacityValid 1 ∧
        fSharedRef asRefInst sA = ok sA ∧
        v.regexBuild { jit := .always } "a" = .Err "JIT unavailable" ∧
        v.regexBuild { jit := .attempt } "a" =
          .Ok { matchesA := true, jitActive := false, maxJitStack := none } ∧
        fCapLocs { matchesA := true, jitActive := true, maxJitStack := some 0#usize } =
          fail .panic ∧
        fFindAt { matchesA := true, jitActive := false, maxJitStack := none } hayAA 3#usize =
          fail .panic ∧
        fCapReadAt { matchesA := true, jitActive := false, maxJitStack := none }
          { numGroups := 2#usize, span := none } hayAA 3#usize = fail .panic ∧
        Pcre2CallbackModel cbStop (fun s e => (s, e))
          (fun _ _ => (.Ok false, true))
          (v.regexFindIter { matchesA := true, jitActive := false, maxJitStack := none } hayAA)
          false ∧
        cbStop.call_mut true (1#usize, 2#usize) = fail .panic ∧
        (pcre2TryFindIterTrace (E := Unit) (fun s e => (s, e)) (fun _ _ => (.Ok false, true))
          (v.regexFindIter { matchesA := true, jitActive := false, maxJitStack := none } hayAA)
          false).delivered = [(0#usize, 1#usize)] ∧
        buildCaptureNamesSpec (v.regexCaptureNames
          { matchesA := true, jitActive := false, maxJitStack := none }) "g" = some 1#usize) := by
  let v : Pcre2ApiViews Pcre2BuilderConfig ToyRegex ToyMatch ToyLocs ToyIter String := {
    builderCfg := id
    regexBuild := fun cfg pat =>
      if cfg.jit = .always then .Err "JIT unavailable"
      else if pat = "[^\\S\\s]" then
        .Ok { matchesA := false, jitActive := false, maxJitStack := cfg.max_jit_stack_size }
      else
        .Ok { matchesA := true, jitActive := false, maxJitStack := cfg.max_jit_stack_size }
    regexJitActive := fun r => r.jitActive
    regexMaxJitStack := fun r => r.maxJitStack
    regexMatchesAt := toyMatchesAt
    errStr := id
    escapeFn := id
    matchSpan := Subtype.val
    regexFindAt := fun r h pos =>
      if r.matchesA then .Ok (toyFindByteAMatch h.val pos.val) else .Ok none
    regexFindIter := toyFindIterStream
    regexCapturesReadAt := fun r cl h pos =>
      if r.matchesA then
        match toyFindByteAMatch h.val pos.val with
        | none => (.Ok none, cl)
        | some pm => (.Ok (some pm), { cl with span := some pm.val })
      else (.Ok none, cl)
    regexCaptureNames := fun r => if r.matchesA then [none, some "g"] else [none]
    regexCapturesLen := fun r => if r.matchesA then 2#usize else 1#usize
    regexNewLocs := fun r =>
      { numGroups := if r.matchesA then 2#usize else 1#usize, span := none }
    locsCompat := fun r cl => cl.numGroups = (if r.matchesA then 2#usize else 1#usize)
    locsLen := fun cl => cl.numGroups
    locsGet := fun cl i =>
      if i.val < cl.numGroups.val then
        match cl.span with
        | some (s, e) => if s.val ≤ e.val then some (s, e) else none
        | none => none
      else none
    iterStream := Subtype.val
  }
  let fDeref : String → Result Str := fun s =>
    if h : (stringUtf8Bytes s).length ≤ Isize.max.toNat then
      ok (Slice.from (stringUtf8Bytes s) (Nat.le_trans h isize_max_toNat_le_usize_max))
    else fail .panic
  let fJoin : Slice String → Str → Result String := fun xs sep =>
    match strToString sep with
    | some sepStr => ok (String.intercalate sepStr xs.val)
    | none => fail .panic
  let fToStrStr : Str → Result String := fun s =>
    match strToString s with
    | some str => ok str
    | none => fail .panic
  let fHmGet : (String → Option Usize) → Str → Result (Option Usize) := fun hm q =>
    match strToString q with
    | some k => ok (hm k)
    | none => fail .panic
  let fBuild : Pcre2BuilderConfig → Str → Result (core.result.Result ToyRegex String) :=
    fun rb pat =>
      match strToString pat with
      | some patStr => ok (v.regexBuild rb patStr)
      | none => fail .panic
  let fEscape : Str → Result String := fun s =>
    match strToString s with
    | some str => ok str
    | none => fail .panic
  let fFindAt : ToyRegex → Slice U8 → Usize →
      Result (core.result.Result (Option ToyMatch) String) := fun r h pos =>
    if pos.val > h.val.length then fail .panic
    else if r.jitActive && r.maxJitStack = some 0#usize then fail .panic
    else ok (v.regexFindAt r h pos)
  let fFindIter : ToyRegex → Slice U8 → Result ToyIter := fun r h =>
    if r.jitActive && r.maxJitStack = some 0#usize then fail .panic
    else
      have hvalid : Pcre2IterStreamValid h.val.length (toyFindIterStream r h) none := by
        dsimp only [toyFindIterStream]
        cases r.matchesA
        · simp [Pcre2IterStreamValid]
        · exact toyFindIterStream_go_valid h h.val.length 0 none trivial
      ok ⟨toyFindIterStream r h, pcre2IterStreamValid_ordered h.val.length _ none hvalid⟩
  let fIterNext : ToyIter →
      Result (Option (core.result.Result ToyMatch String) × ToyIter) := fun ⟨st, hord⟩ =>
    match st, hord with
    | .done, _ => ok (none, ⟨.done, trivial⟩)
    | .err msg, _ => ok (some (.Err msg), ⟨.err msg, trivial⟩)
    | .matchCons sp rest, ⟨hle, hrest⟩ => ok (some (.Ok ⟨sp, hle⟩), ⟨rest, hrest⟩)
  let fCapReadAt : ToyRegex → ToyLocs → Slice U8 → Usize →
      Result (core.result.Result (Option ToyMatch) String × ToyLocs) := fun r cl h pos =>
    if pos.val > h.val.length then fail .panic
    else if r.jitActive && r.maxJitStack = some 0#usize then fail .panic
    else ok (v.regexCapturesReadAt r cl h pos)
  let fCapNames : ToyRegex → Result (Slice (Option String)) := fun r =>
    if r.matchesA then
      ok (Slice.from [none, some "g"]
        (by simp only [List.length_cons, List.length_nil]; scalar_tac))
    else
      ok (Slice.from [none] (by simp only [List.length_singleton]; scalar_tac))
  let fCapLocs : ToyRegex → Result ToyLocs := fun r =>
    if r.jitActive && r.maxJitStack = some 0#usize then fail .panic
    else ok (v.regexNewLocs r)
  let fLocsGet : ToyLocs → Usize → Result (Option (Usize × Usize)) := fun cl i =>
    ok (v.locsGet cl i)
  have h1leIsize : (1 : Nat) ≤ Isize.max.toNat := by
    have h1 : (1 : Int) ≤ Isize.max := by scalar_tac
    have h2 := Int.toNat_le_toNat h1
    simpa using h2
  have hgRepr : StringRepresentable "g" := by
    simp only [StringRepresentable, stringUtf8Bytes]
    have hlen : ("g".toList.flatMap charUtf8Bytes).length = 1 := by decide
    rw [hlen]; exact h1leIsize
  have hFindInv : ∀ (r : ToyRegex) (h : Slice U8) (pos : Usize), pos.val ≤ h.val.length →
      Pcre2FindAtPost v r h pos (v.regexFindAt r h pos) := by
    intro r h pos hpos
    unfold Pcre2FindAtPost
    dsimp only [v]
    cases hma : r.matchesA with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro sp hm
      dsimp only [toyMatchesAt] at hm
      rw [hma] at hm
      exact Bool.noConfusion hm.1
    | true =>
      simp only [↓reduceIte]
      have hmap := toyFindByteAMatch_eq h pos.val hpos
      cases hfm : toyFindByteAMatch h.val pos.val with
      | none =>
        rw [hfm] at hmap
        intro sp ⟨_, hge, hend, hlt, hget⟩
        exact toyFindByteA_none h pos.val hmap.symm sp ⟨hge, hend, hlt, hget⟩
      | some pm =>
        rw [hfm] at hmap
        rcases pm with ⟨⟨s, e⟩, hle⟩
        simp only [Option.map_some] at hmap
        have ⟨hge, hle', hlen, hend, hlt, hget⟩ := toyFindByteA_some h pos.val s e hpos hmap.symm
        exact ⟨hge, hle', hlen, hma, hge, hend, hlt, hget⟩
  have hCapInv : ∀ (r : ToyRegex) (cl : ToyLocs) (h : Slice U8) (pos : Usize),
      pos.val ≤ h.val.length → v.locsCompat r cl →
      let (res, cl') := v.regexCapturesReadAt r cl h pos
      Pcre2CapturesReadAtPost v r h pos res cl' := by
    intro r cl h pos hpos hcompat
    unfold Pcre2CapturesReadAtPost
    dsimp only [v] at hcompat ⊢
    cases hma : r.matchesA with
    | false =>
      simp only [hma, Bool.false_eq_true, ↓reduceIte] at hcompat ⊢
      refine ⟨hcompat, ?_⟩
      intro sp hm
      dsimp only [toyMatchesAt] at hm
      rw [hma] at hm
      exact Bool.noConfusion hm.1
    | true =>
      simp only [hma, ↓reduceIte] at hcompat ⊢
      have hmap := toyFindByteAMatch_eq h pos.val hpos
      cases hfm : toyFindByteAMatch h.val pos.val with
      | none =>
        rw [hfm] at hmap
        refine ⟨hcompat, ?_⟩
        intro sp ⟨_, hge, hend, hlt, hget⟩
        exact toyFindByteA_none h pos.val hmap.symm sp ⟨hge, hend, hlt, hget⟩
      | some pm =>
        rw [hfm] at hmap
        rcases pm with ⟨⟨s, e⟩, hle⟩
        simp only [Option.map_some] at hmap
        have ⟨hge, hle', hlen, hend, hlt, hget⟩ := toyFindByteA_some h pos.val s e hpos hmap.symm
        refine ⟨hcompat, hge, hle', hlen, ⟨hma, hge, hend, hlt, hget⟩, ?_, ?_⟩
        · have h0lt : (0#usize).val < cl.numGroups.val := by rw [hcompat]; decide
          simp only [h0lt, ↓reduceIte, hle']
        · intro i gs ge hget'
          by_cases hlt' : i.val < cl.numGroups.val
          · simp only [hlt', hle', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hget'
            rcases hget' with ⟨rfl, rfl⟩
            exact ⟨hle', hlen⟩
          · simp only [hlt', ↓reduceIte] at hget'
            cases hget'
  refine ⟨v, id,
    fun _ => ok (),
    fun b => ok (Char.ofNat b.val),
    fun s => ok s,
    fun inst x => inst.as_ref x,
    fun c => ok (sampleUnicodeUpper c),
    fun x => ok x,
    fun _ o => ok o,
    toyCharsNext,
    fDeref,
    fun s => ok s,
    fJoin,
    fToStrStr,
    fun s => ok s,
    fun _ => ok "",
    ok (fun _ => none),
    fun hm k val => ok (hm k, fun k' => if k' = k then some val else hm k'),
    fHmGet,
    fun hm => ok hm,
    fun s e => if s.val ≤ e.val then ok (s, e) else fail .panic,
    ok {},
    fun rb => ok rb,
    fun rb y => ok ({ rb with caseless := y }, id),
    fun rb y => ok ({ rb with dotall := y }, id),
    fun rb y => ok ({ rb with extended := y }, id),
    fun rb y => ok ({ rb with multi_line := y }, id),
    fun rb y => ok ({ rb with crlf := y }, id),
    fun rb y => ok ({ rb with ucp := y }, id),
    fun rb y => ok ({ rb with utf := y }, id),
    fun rb y => ok ({ rb with jit := if y then .always else .never }, id),
    fun rb y => ok ({ rb with jit := if y then .attempt else .never }, id),
    fun rb b => ok ({ rb with max_jit_stack_size := b }, id),
    fBuild,
    fun e => ok e,
    fEscape,
    fun r => ok r,
    fun m => ok m.val.1,
    fun m => ok m.val.2,
    fFindAt,
    fFindIter,
    fIterNext,
    fCapReadAt,
    fCapNames,
    fun r => ok (v.regexCapturesLen r),
    fCapLocs,
    fun cl => ok cl.numGroups,
    fLocsGet,
    fun cl => ok cl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; simp
  · intro _; simp
  · intro _; simp
  · intro _ _ _ _ _ h; exact h
  · exact ⟨⟨sampleUnicodeUpper_valid, fun _ => by simp⟩, fun _ => by simp,
      fun _ _ => by simp, toyCharsNext_spec⟩
  · refine ⟨?_, fun _ _ => by simp, ?_, ?_, fun _ _ => by simp, ?_⟩
    · intro s hs
      dsimp only [fDeref]
      split
      · unfold Str
        simp only [WP.spec_ok, Slice.from_val]
      · exact absurd hs ‹_›
    · intro xs sep sepStr hsep _
      simp [fJoin, strToString_of_utf8Bytes sep sepStr hsep.1]
    · intro s str hstr
      simp [fToStrStr, strToString_of_utf8Bytes s str hstr.1]
    · refine ⟨?_, fun _ => by simp⟩
      simp only [StringRepresentable, stringUtf8Bytes]
      have h0 : ("".toList.flatMap charUtf8Bytes).length = 0 := by decide
      rw [h0]
      exact Nat.zero_le _
  · intro xs sep sepStr hsep _
    simp [fJoin, strToString_of_utf8Bytes sep sepStr hsep.1]
  · refine ⟨by simp [HashMapNewModel], fun _ _ _ _ => by simp, ?_, fun _ => by simp⟩
    intro hm q key hq
    simp [fHmGet, strToString_of_utf8Bytes q key hq.1]
  · exact ⟨fun _ _ _ => rfl, fun s e h => by simp [h]⟩
  · refine ⟨?_, by simp [Pcre2BuilderNewModel, v], fun _ => by simp [v], fun _ _ => by simp [v],
      fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
      fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
      fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
      ?_, fun _ => by simp [v], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ => by simp [v], ?_, ?_⟩
    · -- Pcre2EngineInvariants
      refine ⟨?_, fun m => m.property, ?_, fun r cl hc => hc, ?_, ?_, hFindInv, ?_, hCapInv⟩
      · intro cfg pat r hbuild
        dsimp only [v] at hbuild
        by_cases hj : cfg.jit = .always
        · simp [hj] at hbuild
        · simp only [hj, ↓reduceIte] at hbuild
          split at hbuild
          · injection hbuild with hr; subst hr
            refine ⟨fun _ => rfl, fun h => absurd h hj, rfl, ?_⟩
            intro _ _ _ _ hm; exact Bool.noConfusion hm.1
          · injection hbuild with hr; subst hr
            rename_i hne
            refine ⟨fun _ => rfl, fun h => absurd h hj, rfl, fun hp => absurd hp hne⟩
      · intro r
        cases hma : r.matchesA <;> simp only [v, hma, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨by decide, by decide, rfl, ?_, trivial⟩
          intro nm hmem; simp at hmem
        · refine ⟨by decide, by decide, rfl, ?_, trivial⟩
          intro nm hmem
          simp at hmem
          subst hmem
          exact hgRepr
      · intro cl i hge
        have hnotlt : ¬ (i.val < cl.numGroups.val) := by scalar_tac
        simp [v, hnotlt]
      · intro cl i s e hget
        dsimp only [v] at hget
        split at hget
        · cases hs : cl.span with
          | none => simp [hs] at hget
          | some sp =>
            simp only [hs] at hget
            split at hget
            · rename_i hle
              injection hget with hp; injection hp with h1 h2; subst h1; subst h2; exact hle
            · simp at hget
        · simp at hget
      · intro r h
        dsimp only [v, toyFindIterStream]
        cases r.matchesA
        · simp [Pcre2IterStreamValid]
        · exact toyFindIterStream_go_valid h h.val.length 0 none trivial
    · -- Pcre2BuildModel
      intro rb pat patStr hpat
      simp [fBuild, v, strToString_of_utf8Bytes pat patStr hpat.1]
    · -- Pcre2EscapeModel
      intro s str hstr _
      simp [fEscape, v, strToString_of_utf8Bytes s str hstr.1]
    · -- Pcre2RegexCloneModel
      intro r
      simp [v]
    · -- Pcre2MatchSpanModel
      exact ⟨fun m => m.property, fun _ => by simp [v], fun _ => by simp [v]⟩
    · -- Pcre2FindAtModel
      refine ⟨?_, ?_⟩
      · intro r h pos hpos hjit
        have hnotgt : ¬ (pos.val > h.val.length) := by scalar_tac
        have hbool : (r.jitActive && decide (r.maxJitStack = some 0#usize)) = false := by
          cases ha : r.jitActive
          · rfl
          · by_cases hz : r.maxJitStack = some 0#usize
            · exact absurd hz (hjit ha)
            · simp [hz]
        simp only [fFindAt, hnotgt, ↓reduceIte, hbool, Bool.false_eq_true, WP.spec_ok]
        exact ⟨trivial, hFindInv r h pos hpos⟩
      · intro r h pos hgt
        simp [fFindAt, hgt]
    · -- Pcre2FindIterModel
      refine ⟨?_, ?_, ?_⟩
      · intro r h
        dsimp only [v, toyFindIterStream]
        cases r.matchesA
        · simp [Pcre2IterStreamValid]
        · exact toyFindIterStream_go_valid h h.val.length 0 none trivial
      · intro r h hjit
        have hbool : (r.jitActive && decide (r.maxJitStack = some 0#usize)) = false := by
          cases ha : r.jitActive
          · rfl
          · by_cases hz : r.maxJitStack = some 0#usize
            · exact absurd hz (hjit ha)
            · simp [hz]
        simp only [fFindIter, hbool, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, v]
      · intro it
        rcases it with ⟨st, hord⟩
        cases st with
        | done => simp [fIterNext, v]
        | err msg =>
          simp only [fIterNext, v, WP.spec_ok]
          exact ⟨msg, rfl, rfl⟩
        | matchCons sp rest =>
          rcases hord with ⟨hle, hrest⟩
          simp only [fIterNext, v, WP.spec_ok]
          exact ⟨⟨sp, hle⟩, rfl, rfl, trivial⟩
    · -- Pcre2CapturesReadAtModel
      refine ⟨?_, ?_⟩
      · intro r cl h pos hpos hcompat hjit
        have hnotgt : ¬ (pos.val > h.val.length) := by scalar_tac
        have hbool : (r.jitActive && decide (r.maxJitStack = some 0#usize)) = false := by
          cases ha : r.jitActive
          · rfl
          · by_cases hz : r.maxJitStack = some 0#usize
            · exact absurd hz (hjit ha)
            · simp [hz]
        simp only [fCapReadAt, hnotgt, ↓reduceIte, hbool, Bool.false_eq_true, WP.spec_ok]
        exact ⟨trivial, hCapInv r cl h pos hpos hcompat⟩
      · intro r cl h pos hgt
        simp [fCapReadAt, hgt]
    · -- Pcre2CaptureNamesModel
      intro r
      cases hma : r.matchesA <;> simp [fCapNames, v, hma]
    · -- Pcre2CapturesLenModel
      refine ⟨?_, fun _ => by simp [v]⟩
      intro r
      cases hma : r.matchesA <;> simp [v, hma]
    · -- Pcre2CaptureLocsModel
      refine ⟨?_, ?_, ?_⟩
      · intro r
        cases hma : r.matchesA <;> simp [v, hma]
      · intro r hjit
        have hbool : (r.jitActive && decide (r.maxJitStack = some 0#usize)) = false := by
          cases ha : r.jitActive
          · rfl
          · by_cases hz : r.maxJitStack = some 0#usize
            · exact absurd hz (hjit ha)
            · simp [hz]
        simp only [fCapLocs, hbool, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      · intro r ha hz
        dsimp only [v] at ha hz
        simp [fCapLocs, ha, hz]
    · -- Pcre2LocsGetModel
      refine ⟨?_, ?_, ?_⟩
      · intro cl i hge
        have hnotlt : ¬ (i.val < cl.numGroups.val) := by scalar_tac
        simp [v, hnotlt]
      · intro cl i s e hget
        dsimp only [v] at hget
        split at hget
        · cases hs : cl.span with
          | none => simp [hs] at hget
          | some sp =>
            simp only [hs] at hget
            split at hget
            · rename_i hle
              injection hget with hp; injection hp with h1 h2; subst h1; subst h2; exact hle
            · simp at hget
        · simp at hget
      · intro cl i
        simp only [fLocsGet, WP.spec_ok, true_and]
        refine ⟨?_, ?_⟩
        · intro hge
          have hnotlt : ¬ (i.val < cl.numGroups.val) := by scalar_tac
          simp [v, hnotlt]
        · dsimp only [v]
          by_cases hlt : i.val < cl.numGroups.val
          · simp only [hlt, ↓reduceIte]
            cases cl.span with
            | none => trivial
            | some sp =>
              by_cases hle : sp.1.val ≤ sp.2.val
              · simp [hle]
              · simp [hle]
          · simp only [hlt, ↓reduceIte]
    · -- Pcre2LocsCloneModel
      intro cl
      simp [v]
  · -- Inhabited behavioral witness obligations
    let asRefInst : core.convert.AsRef Str Str := { as_ref := fun s => ok s }
    let sA : Slice U8 := Slice.from [97#u8] (by scalar_tac)
    let hayAA : Slice U8 := Slice.from [97#u8, 97#u8] (by scalar_tac)
    let cbStop : FnMut Bool (Usize × Usize) (core.result.Result Bool Unit) := {
      FnOnceInst := { call_once := fun called _ => if called then fail .panic else ok (.Ok false) }
      call_mut := fun called _ => if called then fail .panic else ok (.Ok false, true)
    }
    have h1u : 1 ≤ Usize.max := by scalar_tac
    have h2u : 2 ≤ Usize.max := by scalar_tac
    have hStreamAA : v.regexFindIter { matchesA := true, jitActive := false, maxJitStack := none }
        hayAA = .matchCons (0#usize, 1#usize) (.matchCons (1#usize, 2#usize) .done) := by
      simp [v, toyFindIterStream, toyFindIterStream.go, toyFindByteA, findByteIdx, hayAA, h1u, h2u]
    refine ⟨asRefInst, sA, hayAA, cbStop, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · refine ⟨by decide, ?_⟩
      simp only [StringRepresentable, stringUtf8Bytes]
      have hlen : ("a".toList.flatMap charUtf8Bytes).length = 1 := by decide
      rw [hlen]; exact h1leIsize
    · unfold BuildManyCapacityValid
      have hbits : 3 * (System.Platform.numBits / 8) ≤ 24 := by
        cases System.Platform.numBits_eq <;> simp_all
      have h24 : (24 : Int) ≤ Isize.max := by scalar_tac
      have h24n := Int.toNat_le_toNat h24
      change 24 ≤ Isize.max.toNat at h24n
      scalar_tac
    · simp [fCapLocs]
    · simp [fFindAt, hayAA]
    · simp [fCapReadAt, hayAA]
    · intro st m hmem
      rw [hStreamAA] at hmem
      simp only [pcre2ReachableCalls, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simp [cbStop]
    · rw [hStreamAA]
      rfl
    · have htry1 : UScalar.tryMkOpt .Usize 1 = some 1#usize := by
        have h := UScalar.tryMkOpt_eq .Usize 1
        cases ht : UScalar.tryMkOpt .Usize 1 with
        | none =>
          rw [ht] at h
          scalar_tac
        | some u =>
          rw [ht] at h
          have hu : u = 1#usize := by
            apply UScalar.eq_of_val_eq
            exact h.1
          rw [hu]
      simp [v, buildCaptureNamesSpec, buildCaptureNamesSpec.go, htry1]

/-! ## Kernel-checked behavioral checkpoints (`has_uppercase_literal`, `JitChoice`) -/

/-- ASCII and Unicode `has_uppercase_literal` checkpoints (including unescaped,
singly escaped, and doubled-backslash cases) hold for EVERY `isUpper`
satisfying `RustUnicodeUppercaseSpec`. -/
theorem hasUppercaseLiteral_unicode_checkpoints (isUpper : Char → Bool)
    (hU : RustUnicodeUppercaseSpec isUpper) :
    hasUppercaseLiteralChars isUpper "abc".toList = false ∧
    hasUppercaseLiteralChars isUpper "aBc".toList = true ∧
    hasUppercaseLiteralChars isUpper "\\A".toList = false ∧
    hasUppercaseLiteralChars isUpper "\\\\A".toList = true ∧
    hasUppercaseLiteralChars isUpper "[^\\S\\s]".toList = false ∧
    hasUppercaseLiteralChars isUpper "δ".toList = false ∧
    hasUppercaseLiteralChars isUpper "Δ".toList = true ∧
    hasUppercaseLiteralChars isUpper "\\Δ".toList = false ∧
    hasUppercaseLiteralChars isUpper "\\\\Δ".toList = true := by
  have ha := hU.1 'a' (by decide)
  have hb := hU.1 'b' (by decide)
  have hc := hU.1 'c' (by decide)
  have hB := hU.1 'B' (by decide)
  have hA := hU.1 'A' (by decide)
  have hlb := hU.1 '[' (by decide)
  have hct := hU.1 '^' (by decide)
  have hrb := hU.1 ']' (by decide)
  have hDelta := hU.2.1
  have hdelta := hU.2.2.1
  simp [hasUppercaseLiteralChars, ha, hb, hc, hB, hA, hlb, hct, hrb, hDelta, hdelta]

/-- `JitChoice` last-call-wins setter order contrast and `ucp`→`effectiveUtf` check. -/
theorem jitChoice_and_effectiveUtf_checkpoints :
    let setJit (c : Pcre2BuilderConfig) (y : Bool) :=
      { c with jit := if y then .always else .never }
    let setJitAvail (c : Pcre2BuilderConfig) (y : Bool) :=
      { c with jit := if y then .attempt else .never }
    (setJitAvail (setJit {} true) true).jit = .attempt ∧
    (setJit (setJitAvail {} true) true).jit = .always ∧
    (setJitAvail (setJit {} true) false).jit = .never ∧
    ({ ucp := true } : Pcre2BuilderConfig).effectiveUtf = true := by
  decide

end Specs.GrepPcre2
