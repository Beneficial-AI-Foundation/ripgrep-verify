import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter

/-!
# Shared Specification Definitions for `grep_printer`

Pure domain models, shorthand type and function aliases, 1-record-1-`Prop` external and opaque
boundary contracts, and `sorry`-free joint returning satisfiability witnesses for `grep_printer`
(`color`, `hyperlink`, `stats`, `util`, `counter`, `path`, `json`, `summary`, `standard`).

## Scope & Deferred Boundaries

This specification layer covers the complete pure, builder, constructor, accessor, path-printing,
and counter-writer API surface of `grep_printer`. The stateful `Sink` execution callbacks
(`JSONSink`, `SummarySink`, `StandardSink` `begin_impl`, `binary_data_impl`, `context_break_impl`,
`matched_impl`, `context_impl`, `finish_impl`), opaque `Sink` trait delegations
(`opaque-084..086`), serde helpers (`opaque-051..059`), and opaque `Debug`/`Display` formatting
helpers (`opaque-061..066`, `opaque-078`) are explicitly deferred due to Aeneas `RefCell`
interior-mutability modeling loss and unmodeled opaque serialization/formatting dependencies.
Accordingly, the external records `ext-grep_printer-SliceU8`, `ext-grep_printer-SharedAM`,
`ext-grep_printer-grep_matcher`, `ext-grep_printer-grep_searcher`, and opaque records
`opaque-051..071`, `opaque-073..075`, `opaque-078`, `opaque-081..088` are outside the active
contract surface of this module.
-/

namespace Specs.Defs.GrepPrinter

open Aeneas Aeneas.Std Result
open grep_printer

/-! ## Shorthand Type & Function Aliases -/

noncomputable section

section TypeAliases

open grep_printer.core.io grep_printer.std.ffi grep_printer.std.path grep_printer.std.time
open grep_printer.core.time grep_printer.core.cell
open Aeneas.Std.core.convert Aeneas.Std.core.result Aeneas.Std.core.ops.range
open grep_printer.core.str.traits
open grep_printer.alloc.borrow grep_printer.alloc.sync grep_printer.termcolor
open grep_printer.grep_searcher

abbrev PrinterIoErr := error.Error
abbrev PrinterPathT := Path
abbrev PrinterPathBuf := PathBuf
abbrev PrinterOsStr := os_str.OsStr
abbrev PrinterDuration := Duration
abbrev PrinterInstant := Instant
abbrev PrinterColorSpec := ColorSpec
abbrev PrinterColor := Color
abbrev PrinterParseColorErr := ParseColorError
abbrev PrinterNoColor (W : Type _) := NoColor W
abbrev PrinterWriteColor (W : Type _) := WriteColor W
abbrev PrinterWrite (W : Type _) := write.Write W
abbrev PrinterAsRefPath (P : Type _) := AsRef P Path
abbrev PrinterMatcher (M C E : Type _) := grep_matcher.Matcher M C E
abbrev PrinterStats := stats.Stats
abbrev PrinterCowBytes := Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)
abbrev PrinterArc (T : Type _) := Arc T
abbrev PrinterRefCell (T : Type _) := RefCell T
abbrev PrinterRef (T : Type _) := Ref T
abbrev PrinterOnceCell (T : Type _) := once.OnceCell T
abbrev PrinterCounterWriter (W : Type _) := counter.CounterWriter W
abbrev PrinterRes (α ε : Type _) := core.result.Result α ε
abbrev PrinterRange (T : Type _) := Range T
abbrev PrinterFromStr (F E : Type _) := FromStr F E
open Aeneas.Std.core.str in
abbrev PrinterCharsIter := iter.Chars

end TypeAliases

open grep_printer.termcolor.ColorSpec.Insts in
abbrev colorSpecDefault := CoreDefaultDefault.default

open grep_printer.termcolor.ColorSpec.Insts in
abbrev colorSpecClone := CoreCloneClone.clone

open grep_printer.core.time.Duration.Insts in
abbrev durationDefault := CoreDefaultDefault.default

open grep_printer.core.time.Duration.Insts in
abbrev durationAdd := CoreOpsArithAddDurationDuration.add

open grep_printer.core.time.Duration.Insts in
abbrev durationAddAssign := CoreOpsArithAddAssignDuration.add_assign

open grep_printer.std.time in
abbrev instantNow := Instant.now

open grep_printer.std.time in
abbrev instantElapsed := Instant.elapsed

open grep_printer.alloc.sync in
abbrev arcNew {T : Type _} := @Arc.new T

open grep_printer.alloc.sync.Arc.Insts in
abbrev arcDeref {T : Type _} := @CoreOpsDerefDeref.deref T alloc.alloc.Global

open grep_printer.alloc.sync.Arc.Insts grep_printer.alloc.alloc.Global.Insts in
abbrev arcClone {T : Type _} :=
  @CoreCloneClone.clone T alloc.alloc.Global CoreAllocAllocatorClone

open grep_printer.alloc.sync.Arc.Insts in
abbrev arcDefault {T : Type _} := @CoreDefaultDefault.default T

open grep_printer.core.cell.once in
abbrev onceCellNew := OnceCell.new

open grep_printer.core.cell.once in
abbrev onceCellGetOrInit {T F : Type _} := @OnceCell.get_or_init T F

open grep_printer.core.cell in
abbrev refCellNew {T : Type _} := @RefCell.new T

open grep_printer.core.cell in
abbrev refCellBorrow {T : Type _} := @RefCell.borrow T

open grep_printer.core.cell in
abbrev refCellGetMut {T : Type _} := @RefCell.get_mut T

open grep_printer.core.cell in
abbrev refCellIntoInner {T : Type _} := @RefCell.into_inner T

open grep_printer.core.cell.Ref.Insts in
abbrev refDeref {T : Type _} := @CoreOpsDerefDeref.deref T

open grep_printer.core.option in
abbrev optionAsRef {T : Type _} := @Option.as_ref T

open grep_printer.core.option.Option.Insts in
abbrev optionDefault := CoreDefaultDefault.default

open grep_printer.core.option.Option.Insts in
abbrev optionClone {T : Type _} := @CoreCloneClone.clone T

open grep_printer.alloc.vec.Vec.Insts in
abbrev vecDefault := CoreDefaultDefault.default

open grep_printer.alloc.vec in
abbrev vecAsSlice {T : Type _} := @Vec.as_slice T alloc.alloc.Global

open grep_printer.alloc.borrow.Cow.Insts in
abbrev cowDerefBytes :=
  CoreOpsDerefDeref.deref
    (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8)

open grep_printer.alloc in
abbrev rustStringNew := string.String.new

open grep_printer.alloc in
abbrev rustStringClear := string.String.clear

open grep_printer.alloc in
abbrev rustStringPush := string.String.push

open grep_printer.alloc.string.String.Insts in
abbrev rustStringDeref := CoreOpsDerefDerefStr.deref

open grep_printer.alloc.str in
abbrev strToLowercase := Str.to_lowercase

open grep_printer.alloc.string.ToString in
abbrev strToString := Blanket.to_string Str.Insts.CoreFmtDisplay

open grep_printer.alloc.string.ToString grep_printer.termcolor.ParseColorError.Insts in
abbrev parseColorErrToString :=
  Blanket.to_string CoreFmtDisplay

open grep_printer.core.slice in
abbrev sliceFirst {T : Type _} := @Slice.first T

open grep_printer.core.slice in
abbrev sliceLastMut {T : Type _} := @Slice.last_mut T

open grep_printer.core.slice in
abbrev sliceStartsWith {T : Type _} := @Slice.starts_with T

open grep_printer.core.char.methods in
abbrev charEncodeUtf8 := Char.encode_utf8

open grep_printer.core.char.methods in
abbrev charIsControl := Char.is_control

open grep_printer.core.str in
abbrev strAsBytes := Str.as_bytes

open grep_printer.core.str in
abbrev strParse {F E : Type _} := @Str.parse F E

open Aeneas.Std.core.str in
abbrev strChars := Str.chars

open Aeneas.Std.core.str.iter in
abbrev charsNext := IteratorChars.next

open grep_printer.Str.Insts in
abbrev strEq := CoreCmpPartialEqStr.eq

open grep_printer.Str.Insts in
abbrev strIndex {I O : Type _} := @CoreOpsIndexIndex.index I O

open grep_printer.Str.Insts in
abbrev strToOwned := AllocBorrowToOwnedString.to_owned

open grep_printer.core.ops.range in
abbrev strRangeIdxInst := RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr

open grep_printer.std.path.Path.Insts in
abbrev pathAsRef := CoreConvertAsRefPath.as_ref

open grep_printer.std.path in
abbrev pathNew {T : Type _} := @Path.new T

open grep_printer.std.path in
abbrev pathAsOsStr := Path.as_os_str

open grep_printer.std.path in
abbrev pathCanonicalize := Path.canonicalize

open grep_printer.std.path.PathBuf.Insts in
abbrev pathBufDeref := CoreOpsDerefDerefPath.deref

open grep_printer.std.ffi.os_str.OsStr.Insts in
abbrev osStrFromBytes := StdOsUnixFfiOs_strOsStrExt.from_bytes

open grep_printer.std.ffi.os_str.OsStr.Insts in
abbrev osStrAsBytes := StdOsUnixFfiOs_strOsStrExt.as_bytes

open grep_printer.bstr in
abbrev utf8Decode {B : Type _} := @utf8.decode B

open grep_printer.Shared0T.Insts grep_printer.Slice.Insts in
abbrev sharedSliceU8AsRef := CoreConvertAsRef (CoreConvertAsRefSlice Std.U8)

open grep_printer.Char.Insts in
abbrev charFromU8 := CoreConvertFromU8.from

open grep_printer.U32.Insts in
abbrev u32FromChar := CoreConvertFromChar.from

open grep_printer.MutAT.Insts in
abbrev mutSupportsColor {T : Type _} := @TermcolorWriteColor.supports_color T

open grep_printer.MutAT.Insts in
abbrev mutSupportsHyperlinks {T : Type _} := @TermcolorWriteColor.supports_hyperlinks T

abbrev noColorNew {W : Type _} := @termcolor.NoColor.new W

open grep_printer.termcolor.Color.Insts in
abbrev termcolorColorFromStr := CoreStrTraitsFromStrParseColorError.from_str

open grep_printer.color.UserColorSpec.Insts in
abbrev userColorFromStr := CoreStrTraitsFromStrColorError.from_str

open grep_printer.color.ColorSpecs.Insts in
abbrev colorSpecsDefault := CoreDefaultDefault.default

open grep_printer.color.ColorSpecs.Insts in
abbrev colorSpecsClone := CoreCloneClone.clone

open grep_printer.hyperlink.HyperlinkConfig.Insts in
abbrev hConfigDefault := CoreDefaultDefault.default

open grep_printer.hyperlink.HyperlinkConfig.Insts in
abbrev hConfigClone := CoreCloneClone.clone

open grep_printer.hyperlink.HyperlinkConfigInner.Insts in
abbrev hConfigInnerDefault := CoreDefaultDefault

open grep_printer.hyperlink.HyperlinkFormat.Insts in
abbrev hFormatDefault := CoreDefaultDefault.default

open grep_printer.hyperlink.HyperlinkFormat.Insts in
abbrev hFormatFromStr := CoreStrTraitsFromStrHyperlinkFormatError.from_str

open grep_printer.hyperlink.HyperlinkEnvironment.Insts in
abbrev hEnvDefault := CoreDefaultDefault.default

open grep_printer.stats.Stats.Insts in
abbrev statsDefault := CoreDefaultDefault.default

open grep_printer.stats.Stats.Insts in
abbrev statsAdd := CoreOpsArithAddStatsStats.add

open grep_printer.stats.Stats.Insts in
abbrev statsAddRef := CoreOpsArithAddSharedAStatsStats.add

open grep_printer.stats.Stats.Insts in
abbrev statsAddAssign := CoreOpsArithAddAssignStats.add_assign

open grep_printer.stats.Stats.Insts in
abbrev statsAddAssignRef := CoreOpsArithAddAssignSharedAStats.add_assign

open grep_printer.counter.CounterWriter.Insts in
abbrev counterWrite {W : Type _} := @CoreIoWriteWrite.write W

open grep_printer.counter.CounterWriter.Insts in
abbrev counterFlush {W : Type _} := @CoreIoWriteWrite.flush W

open grep_printer.counter.CounterWriter.Insts in
abbrev counterWriteAll {W : Type _} := @CoreIoWriteWrite.write_all W

open Aeneas.Std.core.ops in
abbrev PrinterFnOnce (F A O : Type _) := function.FnOnce F A O

open grep_printer.std.ffi.os_str.OsStr.Insts in
abbrev osStrAsRefInst := CoreConvertAsRefOsStr

open grep_printer.Shared0T.Insts in
abbrev shared0TAsRef {T U : Type _} := @CoreConvertAsRef.as_ref T U

open grep_printer.Slice.Insts in
abbrev sliceAsRefSlice {T : Type _} := @CoreConvertAsRefSlice.as_ref T

open grep_printer.Slice.Insts in
abbrev sliceToOwnedVec {T : Type _} := @AllocBorrowToOwnedVec.to_owned T

end

/-! ## Canonical RFC 3629 UTF-8 Codec & Unicode Control Classification -/

/-- Construct a `Std.U8` from `n % 256` cleanly without proof-obligation overhead. -/
def mkU8 (n : Nat) : Std.U8 :=
  UScalar.ofNatCore (ty := .U8) (n % 256) (Nat.mod_lt n (by decide : 0 < 2 ^ UScalarTy.U8.numBits))

/-- Canonical RFC 3629 UTF-8 encoding of a single Unicode scalar value `c : Char` into `1..=4`
`Std.U8` bytes. -/
def charUtf8Bytes (c : Char) : List Std.U8 :=
  let n := c.toNat
  if n < 0x80 then
    [mkU8 n]
  else if n < 0x800 then
    [ mkU8 (0xC0 ||| (n >>> 6)),
      mkU8 (0x80 ||| (n &&& 0x3F)) ]
  else if n < 0x10000 then
    [ mkU8 (0xE0 ||| (n >>> 12)),
      mkU8 (0x80 ||| ((n >>> 6) &&& 0x3F)),
      mkU8 (0x80 ||| (n &&& 0x3F)) ]
  else
    [ mkU8 (0xF0 ||| (n >>> 18)),
      mkU8 (0x80 ||| ((n >>> 12) &&& 0x3F)),
      mkU8 (0x80 ||| ((n >>> 6) &&& 0x3F)),
      mkU8 (0x80 ||| (n &&& 0x3F)) ]

/-- Canonical RFC 3629 UTF-8 encoding of a Lean `String` as `List Std.U8`. -/
def stringUtf8Bytes (s : String) : List Std.U8 :=
  (s.toList.map charUtf8Bytes).flatten

/-- Construct a `Char` from a `Nat` scalar value if valid. -/
def natToCharOpt (n : Nat) : Option Char :=
  if Nat.isValidChar n then some (Char.ofNat n)
  else none

/-- Whether a byte is a UTF-8 continuation byte `0x80..=0xBF`. -/
def isUtf8Cont (b : Std.U8) : Bool :=
  0x80 ≤ b.val && b.val ≤ 0xBF

/-- Valid second byte for 3-byte UTF-8 sequence starting with `v0 ∈ 0xE0..=0xEF`. -/
def validUtf8B1E (v0 : Nat) (b1 : Std.U8) : Bool :=
  if v0 == 0xE0 then 0xA0 ≤ b1.val && b1.val ≤ 0xBF
  else if v0 == 0xED then 0x80 ≤ b1.val && b1.val ≤ 0x9F
  else isUtf8Cont b1

/-- Valid second byte for 4-byte UTF-8 sequence starting with `v0 ∈ 0xF0..=0xF4`. -/
def validUtf8B1F (v0 : Nat) (b1 : Std.U8) : Bool :=
  if v0 == 0xF0 then 0x90 ≤ b1.val && b1.val ≤ 0xBF
  else if v0 == 0xF4 then 0x80 ≤ b1.val && b1.val ≤ 0x8F
  else isUtf8Cont b1

/-- Canonical RFC 3629 single-step UTF-8 decoder matching `bstr::utf8::decode`:
- Returns `(some ch, len)` for a valid `1..=4` byte UTF-8 sequence.
- Returns `(none, errLen)` for the maximal subpart of an ill-formed subsequence (`1 ≤ errLen ≤ 3`).
- Returns `(none, 0)` on the empty list. -/
def decodeUtf8Step (bs : List Std.U8) : Option Char × Nat :=
  match bs with
  | [] => (none, 0)
  | b0 :: rest =>
    let v0 := b0.val
    if v0 < 0x80 then
      (natToCharOpt v0, 1)
    else if 0xC2 ≤ v0 && v0 ≤ 0xDF then
      match rest with
      | b1 :: _ =>
        if isUtf8Cont b1 then
          let cp := ((v0 &&& 0x1F) <<< 6) ||| (b1.val &&& 0x3F)
          (natToCharOpt cp, 2)
        else (none, 1)
      | [] => (none, 1)
    else if 0xE0 ≤ v0 && v0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: _ =>
        if validUtf8B1E v0 b1 then
          if isUtf8Cont b2 then
            let cp :=
              ((v0 &&& 0x0F) <<< 12) ||| ((b1.val &&& 0x3F) <<< 6) ||| (b2.val &&& 0x3F)
            (natToCharOpt cp, 3)
          else (none, 2)
        else (none, 1)
      | [b1] => if validUtf8B1E v0 b1 then (none, 2) else (none, 1)
      | [] => (none, 1)
    else if 0xF0 ≤ v0 && v0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if validUtf8B1F v0 b1 then
          if isUtf8Cont b2 then
            if isUtf8Cont b3 then
              let cp :=
                ((v0 &&& 0x07) <<< 18) ||| ((b1.val &&& 0x3F) <<< 12) |||
                ((b2.val &&& 0x3F) <<< 6) ||| (b3.val &&& 0x3F)
              (natToCharOpt cp, 4)
            else (none, 3)
          else (none, 2)
        else (none, 1)
      | [b1, b2] =>
        if validUtf8B1F v0 b1 then
          if isUtf8Cont b2 then (none, 3) else (none, 2)
        else (none, 1)
      | [b1] => if validUtf8B1F v0 b1 then (none, 2) else (none, 1)
      | [] => (none, 1)
    else
      (none, 1)

/-- Progress lemma for `decodeUtf8Step` on non-empty byte lists. -/
theorem decodeUtf8Step_bounds (bs : List Std.U8) (hne : bs ≠ []) :
    1 ≤ (decodeUtf8Step bs).2 ∧ (decodeUtf8Step bs).2 ≤ bs.length := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 rest =>
    unfold decodeUtf8Step
    dsimp only
    by_cases h0 : b0.val < 0x80
    · simp only [h0, ↓reduceIte]; exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : (0xC2 ≤ b0.val && b0.val ≤ 0xDF) = true
      · simp only [h1, ↓reduceIte]
        cases rest with
        | nil => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
        | cons b1 r1 =>
          cases hb1 : isUtf8Cont b1 <;> simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          · exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
          · exact ⟨by decide, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))⟩
      · simp only [h1]
        by_cases h2 : (0xE0 ≤ b0.val && b0.val ≤ 0xEF) = true
        · simp only [h2, ↓reduceIte]
          cases rest with
          | nil => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
          | cons b1 r1 =>
            cases r1 with
            | nil =>
              cases hve : validUtf8B1E b0.val b1 <;> simp only [hve, Bool.false_eq_true, ↓reduceIte]
              · exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
              · exact ⟨by decide, Nat.le_refl 2⟩
            | cons b2 r2 =>
              cases hve : validUtf8B1E b0.val b1 <;> simp only [hve, Bool.false_eq_true, ↓reduceIte]
              · exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
              · cases isUtf8Cont b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · exact ⟨by decide, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))⟩
                · exact ⟨by decide,
                    Nat.succ_le_succ (Nat.succ_le_succ
                      (Nat.succ_le_succ (Nat.zero_le _)))⟩
        · simp only [h2]
          by_cases h3 : (0xF0 ≤ b0.val && b0.val ≤ 0xF4) = true
          · simp only [h3, ↓reduceIte]
            cases rest with
            | nil => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
            | cons b1 r1 =>
              cases r1 with
              | nil =>
                cases hvf : validUtf8B1F b0.val b1 <;>
                    simp only [hvf, Bool.false_eq_true, ↓reduceIte]
                · exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
                · exact ⟨by decide, Nat.le_refl 2⟩
              | cons b2 r2 =>
                cases r2 with
                | nil =>
                  cases hvf : validUtf8B1F b0.val b1 <;>
                    simp only [hvf, Bool.false_eq_true, ↓reduceIte]
                  · exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
                  · cases isUtf8Cont b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    · exact ⟨by decide,
                        Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))⟩
                    · exact ⟨by decide, Nat.le_refl 3⟩
                | cons b3 r3 =>
                  cases hvf : validUtf8B1F b0.val b1 <;>
                    simp only [hvf, Bool.false_eq_true, ↓reduceIte]
                  · exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
                  · cases isUtf8Cont b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    · exact ⟨by decide, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))⟩
                    · cases isUtf8Cont b3 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                      · exact ⟨by decide,
                          Nat.succ_le_succ (Nat.succ_le_succ
                            (Nat.succ_le_succ (Nat.zero_le _)))⟩
                      · exact ⟨by decide,
                          Nat.succ_le_succ (Nat.succ_le_succ
                            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))⟩
          · simp only [h3]
            exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩

/-- Decode a valid RFC 3629 UTF-8 byte sequence into its list of `Char`s, returning `none` if
any ill-formed subsequence is encountered. -/
def decodeUtf8Exact (bs : List Std.U8) : Option (List Char) :=
  go bs.length bs
where
  go : Nat → List Std.U8 → Option (List Char)
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel + 1, cur =>
      match decodeUtf8Step cur with
      | (some ch, sz) =>
        if 0 < sz then
          match go fuel (cur.drop sz) with
          | some rest => some (ch :: rest)
          | none => none
        else none
      | (none, _) => none

/-- Lossless UTF-8 decoding of a `Str` byte list to a Lean `String` (defaulting to `""` only for
non-UTF-8 byte slices outside valid `Str` inputs). -/
def utf8BytesToString (bs : List Std.U8) : String :=
  match decodeUtf8Exact bs with
  | some cs => String.ofList cs
  | none => ""

/-- Valid RFC 3629 UTF-8 predicate on raw byte lists. -/
def IsValidUtf8 (bs : List Std.U8) : Prop :=
  (decodeUtf8Exact bs).isSome = true

/-- UTF-8 character-boundary predicate on byte offset `i` in `bs`: `i = bs.length`, or
`i < bs.length` and byte `bs[i]` is not a UTF-8 continuation byte (`0x80..=0xBF`). For valid UTF-8
`bs`, this matches `str::is_char_boundary` exactly (for instance, `"é"` `[0xC3, 0xA9]` has
boundaries `0, 2` and rejects `1`). -/
def IsCharBoundary (bs : List Std.U8) (i : Nat) : Prop :=
  i = bs.length ∨ (∃ (h : i < bs.length), isUtf8Cont (bs[i]'h) = false)

/-- Exact Unicode General Category `Cc` (`char::is_control` in Rust): `U+0000..=U+001F` (C0),
`U+007F` (DEL), and `U+0080..=U+009F` (C1). -/
def isUnicodeControl (c : Char) : Bool :=
  c.toNat ≤ 0x1F || (0x7F ≤ c.toNat && c.toNat ≤ 0x9F)

/-- UTF-8 encoding of Unicode replacement character `U+FFFD`. -/
def utf8ReplacementBytes : List Std.U8 := [239#u8, 191#u8, 189#u8]

/-- Whether byte position 0 of `bs` is a C0/DEL/C1 control unit under canonical `bstr::utf8::decode`
and `isUnicodeControl`, together with the consumed byte width. -/
def isControlUnitAt (bs : List Std.U8) : Bool × Nat :=
  match decodeUtf8Step bs with
  | (some ch, sz) => (isUnicodeControl ch, sz)
  | (none, sz) =>
    if sz == 1 then
      match bs with
      | b :: _ => (b.val < 160, 1)
      | [] => (false, 0)
    else (false, sz)

/-- Whether `bs` contains at least one C0/DEL/C1 control unit (valid control char or lone byte in
`0x80..=0x9F`). Determines whether `replace_controls` returns `Cow::Owned` vs `Cow::Borrowed`
(note: an already-present valid `U+FFFD` `[0xEF, 0xBF, 0xBD]` has `isUnicodeControl = false`,
while a lone `0x80` byte is replaced by `U+FFFD`). -/
def hasControlUnit (bs : List Std.U8) : Bool :=
  match _h : bs with
  | [] => false
  | _ :: _ =>
    let (ctrl, sz) := isControlUnitAt bs
    if ctrl then true
    else
      let step := if sz == 0 then 1 else sz
      hasControlUnit (bs.drop step)
termination_by bs.length
decreasing_by
  simp only [List.length_drop, _h, List.length_cons]
  split
  · exact Nat.lt_succ_self _
  · next hne =>
    have hpos : 0 < sz := Nat.pos_of_ne_zero (by simpa using hne)
    exact Nat.sub_lt (Nat.succ_pos _) hpos

/-- Canonical byte-level specification of `util::replace_controls`: replaces every C0/DEL/C1
control character and every lone `0x80..=0x9F` byte with UTF-8 `U+FFFD`, preserving all other
bytes verbatim. -/
def replaceControlsBytes (bs : List Std.U8) : List Std.U8 :=
  match _h : bs with
  | [] => []
  | _ :: _ =>
    let (ctrl, sz) := isControlUnitAt bs
    let step := if sz == 0 then 1 else sz
    (if ctrl then utf8ReplacementBytes else bs.take step) ++
      replaceControlsBytes (bs.drop step)
termination_by bs.length
decreasing_by
  simp only [List.length_drop, _h, List.length_cons]
  split
  · exact Nat.lt_succ_self _
  · next hne =>
    have hpos : 0 < sz := Nat.pos_of_ne_zero (by simpa using hne)
    exact Nat.sub_lt (Nat.succ_pos _) hpos

/-- If `bs` has no control units, `replaceControlsBytes bs = bs`. -/
theorem replaceControlsBytes_eq_self_of_no_ctrl (bs : List Std.U8)
    (hno : hasControlUnit bs = false) :
    replaceControlsBytes bs = bs := by
  have key : ∀ n (l : List Std.U8), l.length ≤ n → hasControlUnit l = false →
      replaceControlsBytes l = l := by
    intro n
    induction n with
    | zero =>
      intro l hlen _
      cases l with
      | nil => simp [replaceControlsBytes]
      | cons _ _ => exact absurd hlen (Nat.not_succ_le_zero _)
    | succ k ih =>
      intro l hlen hl
      cases l with
      | nil => simp [replaceControlsBytes]
      | cons b rest =>
        unfold hasControlUnit at hl
        unfold replaceControlsBytes
        cases hpair : isControlUnitAt (b :: rest) with
        | mk ctrl sz =>
          simp only [hpair] at hl ⊢
          cases ctrl with
          | true => simp at hl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
            have hstep : 0 < (if sz == 0 then 1 else sz) := by
              split
              · exact Nat.zero_lt_one
              · next hne => exact Nat.pos_of_ne_zero (by simpa using hne)
            have hdropLen : ((b :: rest).drop (if sz == 0 then 1 else sz)).length ≤ k := by
              simp only [List.length_drop, List.length_cons]
              have hlt := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos _) hstep) hlen
              exact Nat.le_of_lt_succ hlt
            rw [ih _ hdropLen hl]
            exact List.take_append_drop _ _
  exact key bs.length bs (Nat.le_refl _) hno

/-! ## Pure Domain Models: Color (`grep_printer::color`) -/

/-- Expected Unix default color specifications produced by `default_color_specs()`. -/
def defaultColorSpecsModel : List color.UserColorSpec :=
  [ { ty := color.OutType.Path, value := color.SpecValue.Fg termcolor.Color.Magenta },
    { ty := color.OutType.Line, value := color.SpecValue.Fg termcolor.Color.Green },
    { ty := color.OutType.Match, value := color.SpecValue.Fg termcolor.Color.Red },
    { ty := color.OutType.Match, value := color.SpecValue.Style color.Style.Bold } ]

/-- Full 8-field pure semantic view of `termcolor::ColorSpec` (pinned `termcolor 1.4.1`,
including `dimmed` and `strikethrough` so `is_none` agrees on every concrete `ColorSpec`). -/
structure ColorSpecView where
  fg : Option termcolor.Color := none
  bg : Option termcolor.Color := none
  bold : Bool := false
  italic : Bool := false
  underline : Bool := false
  intense : Bool := false
  dimmed : Bool := false
  strikethrough : Bool := false

/-- Empty `ColorSpecView` corresponding to `ColorSpec::default()` and `ColorSpec::clear()`. -/
def ColorSpecView.empty : ColorSpecView := {}

/-- Exact `termcolor 1.4.1` `ColorSpec::is_none` predicate on `ColorSpecView`. -/
def ColorSpecView.isNone (c : ColorSpecView) : Bool :=
  c.fg.isNone && c.bg.isNone && !c.bold && !c.italic &&
  !c.underline && !c.intense && !c.dimmed && !c.strikethrough

/-- Pure merge semantics of `SpecValue::merge_into`. Note that `.None` clears all 8 fields
(including `dimmed` and `strikethrough`), whereas setters update only their targeted field. -/
def applySpecValue (v : color.SpecValue) (cs : ColorSpecView) : ColorSpecView :=
  match v with
  | .None => ColorSpecView.empty
  | .Fg col => { cs with fg := some col }
  | .Bg col => { cs with bg := some col }
  | .Style .Bold => { cs with bold := true }
  | .Style .NoBold => { cs with bold := false }
  | .Style .Intense => { cs with intense := true }
  | .Style .NoIntense => { cs with intense := false }
  | .Style .Underline => { cs with underline := true }
  | .Style .NoUnderline => { cs with underline := false }
  | .Style .Italic => { cs with italic := true }
  | .Style .NoItalic => { cs with italic := false }

/-- Pure semantic view of `ColorSpecs` (five `ColorSpecView` slots). -/
structure ColorSpecsView where
  path : ColorSpecView := ColorSpecView.empty
  line : ColorSpecView := ColorSpecView.empty
  column : ColorSpecView := ColorSpecView.empty
  matched : ColorSpecView := ColorSpecView.empty
  highlight : ColorSpecView := ColorSpecView.empty

/-- Projection of `color.ColorSpecs` into `ColorSpecsView` via a `ColorSpec` view map. -/
def colorSpecsViewOf (view : PrinterColorSpec → ColorSpecView)
    (cs : color.ColorSpecs) : ColorSpecsView :=
  { path := view cs.path, line := view cs.line, column := view cs.column,
    matched := view cs.matched, highlight := view cs.highlight }

/-- Pure fold semantics of `ColorSpecs::new`: applies user specs left-to-right to the
matching output slot, with later specs overriding earlier ones. -/
def mergeColorSpecs (specs : List color.UserColorSpec) : ColorSpecsView :=
  specs.foldl (fun acc s =>
    match s.ty with
    | .Path => { acc with path := applySpecValue s.value acc.path }
    | .Line => { acc with line := applySpecValue s.value acc.line }
    | .Column => { acc with column := applySpecValue s.value acc.column }
    | .Match => { acc with matched := applySpecValue s.value acc.matched }
    | .Highlight => { acc with highlight := applySpecValue s.value acc.highlight })
    {}

/-- Split a byte list on ASCII `':'` (`58#u8`), matching `s.split(':').collect()`. -/
def splitColonBytes (bs : List Std.U8) : List (List Std.U8) :=
  let rec go (cur : List Std.U8) : List Std.U8 → List (List Std.U8)
    | [] => [cur.reverse]
    | b :: rest =>
      if b == 58#u8 then cur.reverse :: go [] rest
      else go (b :: cur) rest
  go [] bs

/-- ASCII byte lowercasing (`'A'..'Z'` -> `'a'..'z'`), matching `str::to_lowercase` on ASCII. -/
def asciiLowerBytes (bs : List Std.U8) : List Std.U8 :=
  bs.map fun b =>
    if 65 ≤ b.val && b.val ≤ 90 then mkU8 (b.val + 32) else b

/-- Pure `OutType::from_str` semantics parameterized by `toLower : List Std.U8 → List Std.U8`
and string formatter `toStrFn : List Std.U8 → String`. -/
def parseOutTypePure (toLower : List Std.U8 → List Std.U8) (toStrFn : List Std.U8 → String)
    (piece : List Std.U8) : Except color.ColorError color.OutType :=
  let lo := toLower piece
  if lo == stringUtf8Bytes "path" then .ok .Path
  else if lo == stringUtf8Bytes "line" then .ok .Line
  else if lo == stringUtf8Bytes "column" then .ok .Column
  else if lo == stringUtf8Bytes "match" then .ok .Match
  else if lo == stringUtf8Bytes "highlight" then .ok .Highlight
  else .error (.UnrecognizedOutType (toStrFn piece))

/-- Pure `SpecType::from_str` semantics. -/
def parseSpecTypePure (toLower : List Std.U8 → List Std.U8) (toStrFn : List Std.U8 → String)
    (piece : List Std.U8) : Except color.ColorError color.SpecType :=
  let lo := toLower piece
  if lo == stringUtf8Bytes "fg" then .ok .Fg
  else if lo == stringUtf8Bytes "bg" then .ok .Bg
  else if lo == stringUtf8Bytes "style" then .ok .Style
  else if lo == stringUtf8Bytes "none" then .ok .None
  else .error (.UnrecognizedSpecType (toStrFn piece))

/-- Pure `Style::from_str` semantics. -/
def parseStylePure (toLower : List Std.U8 → List Std.U8) (toStrFn : List Std.U8 → String)
    (piece : List Std.U8) : Except color.ColorError color.Style :=
  let lo := toLower piece
  if lo == stringUtf8Bytes "bold" then .ok .Bold
  else if lo == stringUtf8Bytes "nobold" then .ok .NoBold
  else if lo == stringUtf8Bytes "intense" then .ok .Intense
  else if lo == stringUtf8Bytes "nointense" then .ok .NoIntense
  else if lo == stringUtf8Bytes "underline" then .ok .Underline
  else if lo == stringUtf8Bytes "nounderline" then .ok .NoUnderline
  else if lo == stringUtf8Bytes "italic" then .ok .Italic
  else if lo == stringUtf8Bytes "noitalic" then .ok .NoItalic
  else .error (.UnrecognizedStyle (toStrFn piece))

/-- Pure `UserColorSpec::from_str` semantics matching `crates/printer/src/color.rs:314-396`.
Note: when `{attribute}` parses as `SpecType::None`, the Rust implementation accepts either 2
fields (`type:none`) or 3 fields (`type:none:ignored`), discarding any 3rd field. -/
def parseUserColorSpecPure
    (toLower : List Std.U8 → List Std.U8)
    (toStrFn : List Std.U8 → String)
    (parseColor : List Std.U8 → Except (String × String) termcolor.Color)
    (raw : List Std.U8) : Except color.ColorError color.UserColorSpec :=
  match splitColonBytes raw with
  | [p0, p1] =>
    match parseOutTypePure toLower toStrFn p0 with
    | .error e => .error e
    | .ok ty =>
      match parseSpecTypePure toLower toStrFn p1 with
      | .error e => .error e
      | .ok .None => .ok { ty := ty, value := .None }
      | .ok .Style | .ok .Fg | .ok .Bg => .error (.InvalidFormat (toStrFn raw))
  | [p0, p1, p2] =>
    match parseOutTypePure toLower toStrFn p0 with
    | .error e => .error e
    | .ok ty =>
      match parseSpecTypePure toLower toStrFn p1 with
      | .error e => .error e
      | .ok .None => .ok { ty := ty, value := .None }
      | .ok .Style =>
        match parseStylePure toLower toStrFn p2 with
        | .error e => .error e
        | .ok st => .ok { ty := ty, value := .Style st }
      | .ok .Fg =>
        match parseColor p2 with
        | .error (inv, msg) => .error (.UnrecognizedColor inv msg)
        | .ok col => .ok { ty := ty, value := .Fg col }
      | .ok .Bg =>
        match parseColor p2 with
        | .error (inv, msg) => .error (.UnrecognizedColor inv msg)
        | .ok col => .ok { ty := ty, value := .Bg col }
  | _ => .error (.InvalidFormat (toStrFn raw))

/-- Pure `termcolor::Color::from_str` specification for named colors, 256-color ANSI indices,
and `r,g,b` 24-bit RGB triples (matching `termcolor 1.4.1`). -/
def parseU8DecOrHex (bs : List Std.U8) : Option Std.U8 :=
  let parseDigits (base : Nat) (ds : List Std.U8) : Option Nat :=
    if ds.isEmpty then none
    else
      ds.foldlM (fun acc b =>
        let d : Option Nat :=
          if 48 ≤ b.val && b.val ≤ 57 then some (b.val - 48)
          else if base == 16 && 65 ≤ b.val && b.val ≤ 70 then some (b.val - 55)
          else if base == 16 && 97 ≤ b.val && b.val ≤ 102 then some (b.val - 87)
          else none
        d.map (fun v => acc * base + v)) 0
  let nOpt :=
    match bs with
    | b0 :: b1 :: rest =>
      if b0 == 48#u8 && b1 == 120#u8 then parseDigits 16 rest else parseDigits 10 bs
    | _ => parseDigits 10 bs
  nOpt.bind fun n => if n ≤ 255 then some (mkU8 n) else none

/-- Split a byte list on ASCII `','` (`44#u8`). -/
def splitCommaBytes (bs : List Std.U8) : List (List Std.U8) :=
  let rec go (cur : List Std.U8) : List Std.U8 → List (List Std.U8)
    | [] => [cur.reverse]
    | b :: rest =>
      if b == 44#u8 then cur.reverse :: go [] rest
      else go (b :: cur) rest
  go [] bs

/-- Pure `termcolor::Color::from_str` color-value decoder (named colors, ANSI256, RGB). -/
def parseTermcolorColorVal (bs : List Std.U8) : Option termcolor.Color :=
  let lo := asciiLowerBytes bs
  if lo == stringUtf8Bytes "black" then some .Black
  else if lo == stringUtf8Bytes "blue" then some .Blue
  else if lo == stringUtf8Bytes "green" then some .Green
  else if lo == stringUtf8Bytes "red" then some .Red
  else if lo == stringUtf8Bytes "cyan" then some .Cyan
  else if lo == stringUtf8Bytes "magenta" then some .Magenta
  else if lo == stringUtf8Bytes "yellow" then some .Yellow
  else if lo == stringUtf8Bytes "white" then some .White
  else
    match splitCommaBytes bs with
    | [one] => (parseU8DecOrHex one).map termcolor.Color.Ansi256
    | [r, g, b] =>
      match parseU8DecOrHex r, parseU8DecOrHex g, parseU8DecOrHex b with
      | some rv, some gv, some bv => some (.Rgb rv gv bv)
      | _, _, _ => none
    | _ => none

/-! ## Pure Domain Models: Hyperlink (`grep_printer::hyperlink`) -/

/-- Pure record for a single entry in the Unix `HYPERLINK_PATTERN_ALIASES` table. -/
structure HyperlinkAliasEntry where
  aliasName : String
  description : String
  format : String
  displayPriority : Option Std.I16
  deriving DecidableEq

/-- Exact 12-entry sorted Unix `HYPERLINK_PATTERN_ALIASES` table from
`crates/printer/src/hyperlink/aliases.rs`. Both `hyperlink_aliases` and `find_alias_format`
bind to this single source-grounded table. -/
def unixHyperlinkAliases : List HyperlinkAliasEntry :=
  [ { aliasName := "cursor",
      description := "Cursor scheme (cursor://)",
      format := "cursor://file{path}:{line}:{column}",
      displayPriority := none },
    { aliasName := "default",
      description := "RFC 8089 scheme (file://) (platform-aware)",
      format := "file://{host}{path}",
      displayPriority := some 0#i16 },
    { aliasName := "file",
      description := "RFC 8089 scheme (file://) with host",
      format := "file://{host}{path}",
      displayPriority := none },
    { aliasName := "grep+",
      description := "grep+ scheme (grep+://)",
      format := "grep+://{path}:{line}",
      displayPriority := none },
    { aliasName := "kitty",
      description := "kitty-style RFC 8089 scheme (file://) with line number",
      format := "file://{host}{path}#{line}",
      displayPriority := none },
    { aliasName := "macvim",
      description := "MacVim scheme (mvim://)",
      format := "mvim://open?url=file://{path}&line={line}&column={column}",
      displayPriority := none },
    { aliasName := "none",
      description := "disable hyperlinks",
      format := "",
      displayPriority := some 1#i16 },
    { aliasName := "textmate",
      description := "TextMate scheme (txmt://)",
      format := "txmt://open?url=file://{path}&line={line}&column={column}",
      displayPriority := none },
    { aliasName := "vscode",
      description := "VS Code scheme (vscode://)",
      format := "vscode://file{path}:{line}:{column}",
      displayPriority := none },
    { aliasName := "vscode-insiders",
      description := "VS Code Insiders scheme (vscode-insiders://)",
      format := "vscode-insiders://file{path}:{line}:{column}",
      displayPriority := none },
    { aliasName := "vscodium",
      description := "VSCodium scheme (vscodium://)",
      format := "vscodium://file{path}:{line}:{column}",
      displayPriority := none },
    { aliasName := "zed",
      description := "Zed scheme (zed://)",
      format := "zed://file{path}:{line}:{column}",
      displayPriority := none } ]

/-- Byte-level lookup of an alias name in `unixHyperlinkAliases`. -/
def lookupUnixHyperlinkAlias (nameBytes : List Std.U8) : Option String :=
  (unixHyperlinkAliases.find? (fun e => stringUtf8Bytes e.aliasName == nameBytes)).map
    (fun e => e.format)

/-- Verify `unixHyperlinkAliases` is strictly sorted by alias name. -/
theorem unixHyperlinkAliases_sorted :
    (unixHyperlinkAliases.map (·.aliasName)).Pairwise (· < ·) := by
  decide +kernel

/-- Pure RFC 1738 URL scheme byte predicate: `[0-9A-Za-z+-.]`. -/
def isValidSchemeByte (b : Std.U8) : Bool :=
  (48 ≤ b.val && b.val ≤ 57) ||
  (65 ≤ b.val && b.val ≤ 90) ||
  (97 ≤ b.val && b.val ≤ 122) ||
  b.val == 43 || b.val == 45 || b.val == 46

/-- Pure representation of `hyperlink.Part` using `List Std.U8` for literal text segments. -/
inductive HyperlinkPartView where
  | text (bytes : List Std.U8)
  | host
  | wslPrefix
  | path
  | line
  | column
  deriving DecidableEq

/-- Project an extracted `hyperlink.Part` into `HyperlinkPartView`. -/
def hyperlinkPartViewOf : hyperlink.Part → HyperlinkPartView
  | .Text v => .text v.val
  | .Host => .host
  | .WSLPrefix => .wslPrefix
  | .Path => .path
  | .Line => .line
  | .Column => .column

/-- Whether a list of `HyperlinkPartView` contains a given part. -/
def hasPartView (target : HyperlinkPartView) (parts : List HyperlinkPartView) : Bool :=
  parts.any (· == target)

/-- Pure validity predicate on `List HyperlinkPartView` matching `FormatBuilder::validate`. -/
def validateHyperlinkPartsPure (parts : List HyperlinkPartView) :
    Except hyperlink.HyperlinkFormatErrorKind Unit :=
  if parts.isEmpty then .ok ()
  else if parts.all (fun p => match p with | .text _ => true | _ => false) then
    .error .NoVariables
  else if !hasPartView .path parts then
    .error .NoPathVariable
  else if hasPartView .column parts && !hasPartView .line parts then
    .error .NoLineVariable
  else
    match parts with
    | .text bs :: _ =>
      match bs.findIdx? (· == 58#u8) with
      | none => .error .InvalidScheme
      | some colon =>
        let scheme := bs.take colon
        if scheme.isEmpty || !scheme.all isValidSchemeByte then
          .error .InvalidScheme
        else .ok ()
    | _ => .error .InvalidScheme

/-- Append UTF-8 bytes of a character to the pure `List HyperlinkPartView` accumulator
(coalescing adjacent `.text` segments, matching `FormatBuilder::append_slice`). -/
def appendCharPartView (parts : List HyperlinkPartView) (ch : Char) :
    List HyperlinkPartView :=
  let bs := charUtf8Bytes ch
  match parts.reverse with
  | .text prev :: revRest => (revRest.reverse) ++ [.text (prev ++ bs)]
  | _ => parts ++ [.text bs]

/-- Resolve a variable name to a `HyperlinkPartView` or `InvalidVariable` error. -/
def lookupVarPartView (varChars : List Char) :
    Except hyperlink.HyperlinkFormatErrorKind HyperlinkPartView :=
  let s := String.ofList varChars
  if s == "host" then .ok .host
  else if s == "wslprefix" then .ok .wslPrefix
  else if s == "path" then .ok .path
  else if s == "line" then .ok .line
  else if s == "column" then .ok .column
  else .error (.InvalidVariable s)

/-- Pure state machine matching `hyperlink::parse_hyperlink_format` (`hyperlink/mod.rs:100-175`). -/
def parseHyperlinkFormatPure (cs : List Char) :
    Except hyperlink.HyperlinkFormatErrorKind (List HyperlinkPartView × Bool) :=
  let rec go (st : hyperlink.parse_hyperlink_format.State)
      (parts : List HyperlinkPartView) (varName : List Char) :
      List Char → Except hyperlink.HyperlinkFormatErrorKind (List HyperlinkPartView × Bool)
    | [] =>
      match st with
      | .Verbatim =>
        match validateHyperlinkPartsPure parts with
        | .ok () => .ok (parts, hasPartView .line parts)
        | .error k => .error k
      | .VerbatimCloseVariable => .error .InvalidCloseVariable
      | .OpenVariable | .InVariable => .error .UnclosedVariable
    | ch :: rest =>
      match st with
      | .Verbatim =>
        if ch == '{' then go .OpenVariable parts varName rest
        else if ch == '}' then go .VerbatimCloseVariable parts varName rest
        else go .Verbatim (appendCharPartView parts ch) varName rest
      | .VerbatimCloseVariable =>
        if ch == '}' then go .Verbatim (appendCharPartView parts '}') varName rest
        else .error .InvalidCloseVariable
      | .OpenVariable =>
        if ch == '{' then go .Verbatim (appendCharPartView parts '{') varName rest
        else if ch == '}' then
          match lookupVarPartView [] with
          | .ok p => go .Verbatim (parts ++ [p]) [] rest
          | .error k => .error k
        else go .InVariable parts [ch] rest
      | .InVariable =>
        if ch == '}' then
          match lookupVarPartView varName with
          | .ok p => go .Verbatim (parts ++ [p]) varName rest
          | .error k => .error k
        else go .InVariable parts (varName ++ [ch]) rest
  go .Verbatim [] [] cs

/-- Shared postcondition predicate for `parse_hyperlink_format` and `HyperlinkFormat::from_str`. -/
def HyperlinkParsePost (cs : List Char)
    (res : PrinterRes hyperlink.HyperlinkFormat hyperlink.HyperlinkFormatError) : Prop :=
  match res, parseHyperlinkFormatPure cs with
  | .Ok fmt, .ok (expectedParts, expectedLineDep) =>
    let ps := fmt.parts
    ps.val.map hyperlinkPartViewOf = expectedParts ∧
    fmt.is_line_dependent = expectedLineDep
  | .Err err, .error expectedKind =>
    err.kind = expectedKind
  | _, _ => False

/-- Maximum valid length bound for `parse_hyperlink_format` (each input byte adds at most 1 part
and at most 1 byte to a literal segment, so `bytes.length ≤ Usize.max` guarantees no vector
capacity overflow). -/
def HyperlinkInputValid (s : Str) : Prop :=
  IsValidUtf8 s.val

/-- Pure view of a disabled (empty) `HyperlinkConfig`. -/
def IsDisabledHyperlinkConfig
    (arcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (cfg : hyperlink.HyperlinkConfig) : Prop :=
  (arcVal cfg).env = { host := none, wsl_prefix := none } ∧
  (arcVal cfg).format.parts.val = [] ∧
  (arcVal cfg).format.is_line_dependent = false

/-! ## Pure Domain Models: Stats, Summary, Path, & Builders -/

/-- Maximum representable `core::time::Duration` in ns (`u64::MAX` s + `999_999_999` ns). -/
def maxDurationNanos : Nat := U64.max * 1000000000 + 999999999

/-- All 7 fields of `Stats` are zero under the given `Duration` nanosecond view. -/
def StatsZeroPost (nanos : PrinterDuration → Nat) (s : PrinterStats) : Prop :=
  nanos s.elapsed = 0 ∧
  s.searches = 0#u64 ∧
  s.searches_with_match = 0#u64 ∧
  s.bytes_searched = 0#u64 ∧
  s.bytes_printed = 0#u64 ∧
  s.matched_lines = 0#u64 ∧
  s.«matches» = 0#u64

/-- Representability preconditions for componentwise `Stats` addition (`Add` / `AddAssign`). -/
def StatsAddBounds (nanos : PrinterDuration → Nat) (a b : PrinterStats) : Prop :=
  nanos a.elapsed + nanos b.elapsed ≤ maxDurationNanos ∧
  a.searches.val + b.searches.val ≤ U64.max ∧
  a.searches_with_match.val + b.searches_with_match.val ≤ U64.max ∧
  a.bytes_searched.val + b.bytes_searched.val ≤ U64.max ∧
  a.bytes_printed.val + b.bytes_printed.val ≤ U64.max ∧
  a.matched_lines.val + b.matched_lines.val ≤ U64.max ∧
  a.«matches».val + b.«matches».val ≤ U64.max

/-- Componentwise sum postcondition for `Stats` addition (`Add` / `AddAssign`). -/
def StatsSumPost (nanos : PrinterDuration → Nat) (a b out : PrinterStats) : Prop :=
  nanos out.elapsed = nanos a.elapsed + nanos b.elapsed ∧
  out.searches.val = a.searches.val + b.searches.val ∧
  out.searches_with_match.val = a.searches_with_match.val + b.searches_with_match.val ∧
  out.bytes_searched.val = a.bytes_searched.val + b.bytes_searched.val ∧
  out.bytes_printed.val = a.bytes_printed.val + b.bytes_printed.val ∧
  out.matched_lines.val = a.matched_lines.val + b.matched_lines.val ∧
  out.«matches».val = a.«matches».val + b.«matches».val

/-- Pure `SummaryKind::requires_path` predicate. -/
def summaryKindRequiresPath : summary.SummaryKind → Bool
  | .PathWithMatch | .PathWithoutMatch => true
  | .Count | .CountMatches | .QuietWithMatch | .QuietWithoutMatch => false

/-- Pure `SummaryKind::requires_stats` predicate. -/
def summaryKindRequiresStats : summary.SummaryKind → Bool
  | .CountMatches => true
  | .Count | .PathWithMatch | .PathWithoutMatch | .QuietWithMatch | .QuietWithoutMatch => false

/-- Pure `SummaryKind::quit_early` predicate. -/
def summaryKindQuitEarly : summary.SummaryKind → Bool
  | .PathWithMatch | .QuietWithMatch => true
  | .Count | .CountMatches | .PathWithoutMatch | .QuietWithoutMatch => false

/-- Pure `SummaryKind` match-inversion predicate (`PathWithoutMatch`, `QuietWithoutMatch`). -/
def summaryKindInvertsMatch : summary.SummaryKind → Bool
  | .PathWithoutMatch | .QuietWithoutMatch => true
  | .Count | .CountMatches | .PathWithMatch | .QuietWithMatch => false

/-- Pure Unix path-separator replacement (`'/'` -> `sep`, matching `cfg!(unix)`). -/
def replaceSeparatorBytes (sep : Option Std.U8) (bs : List Std.U8) : List Std.U8 :=
  match sep with
  | none => bs
  | some s => bs.map (fun b => if b == 47#u8 then s else b)

/-- Pure display-byte transformation performed by `PrinterPath::new` + `with_separator` +
`with_escape` on Unix. -/
def printerPathDisplayBytes (sep : Option Std.U8) (esc : Bool) (raw : List Std.U8) :
    List Std.U8 :=
  let sepBs := replaceSeparatorBytes sep raw
  if esc then replaceControlsBytes sepBs else sepBs

/-- Raw byte content of a `Cow<'_, [u8]>`. -/
def cowBytesOf (c : PrinterCowBytes) : List Std.U8 :=
  match c with
  | .Borrowed s => s.val
  | .Owned v => v.val

/-- Shared builder setter postcondition: updates the builder's config to `expectedCfg` and returns
the identity backward continuation. -/
def builderSetterPost {B C : Type _} (getCfg : B → C) (expectedCfg : C)
    (out : B) (back : B → B) : Prop :=
  getCfg out = expectedCfg ∧ ∀ b' : B, back b' = b'

/-! ## Writer Trace Model for `termcolor::WriteColor` -/

/-- Observable event recorded on a `termcolor::WriteColor` stream. -/
inductive WriteColorOp where
  | write (bytes : List Std.U8)
  | setColor (spec : PrinterColorSpec)
  | reset
  | setHyperlink (spec : termcolor.HyperlinkSpec)

/-- Extract the concatenated raw payload bytes from a `WriteColorOp` trace. -/
def traceBytes (ops : List WriteColorOp) : List Std.U8 :=
  (ops.map fun op => match op with | .write bs => bs | _ => []).flatten

/-- Semantic model for a `termcolor::WriteColor` writer `W`, capturing color/hyperlink support,
observable event trace, and error/prefix propagation across `write_all`, `set_color`, `reset`,
and `set_hyperlink`. -/
structure WriteColorTraceModel (W : Type _) (wInst : PrinterWriteColor W) where
  trace : W → List WriteColorOp
  supportsColor : W → Bool
  supportsHyperlinks : W → Bool
  supports_color_spec :
    ∀ w, wInst.supports_color w ⦃ (b : Bool) => b = supportsColor w ⦄
  supports_hyperlinks_spec :
    ∀ w, wInst.supports_hyperlinks w ⦃ (b : Bool) => b = supportsHyperlinks w ⦄
  write_all_spec :
    ∀ w (buf : Slice Std.U8),
      wInst.coreiowriteWriteInst.write_all w buf ⦃ (res, w') =>
        supportsColor w' = supportsColor w ∧
        supportsHyperlinks w' = supportsHyperlinks w ∧
        match res with
        | .Ok () => trace w' = trace w ++ [.write buf.val]
        | .Err _ => ∃ pre, pre.length ≤ buf.val.length ∧
            trace w' = trace w ++ (if pre.isEmpty then [] else [.write pre]) ⦄
  set_color_spec :
    ∀ w (cs : PrinterColorSpec),
      wInst.set_color w cs ⦃ (res, w') =>
        supportsColor w' = supportsColor w ∧
        supportsHyperlinks w' = supportsHyperlinks w ∧
        match res with
        | .Ok () => trace w' = trace w ++ [.setColor cs]
        | .Err _ => trace w' = trace w ⦄
  reset_spec :
    ∀ w,
      wInst.reset w ⦃ (res, w') =>
        supportsColor w' = supportsColor w ∧
        supportsHyperlinks w' = supportsHyperlinks w ∧
        match res with
        | .Ok () => trace w' = trace w ++ [.reset]
        | .Err _ => trace w' = trace w ⦄
  set_hyperlink_spec :
    ∀ w (hs : termcolor.HyperlinkSpec),
      wInst.set_hyperlink w hs ⦃ (res, w') =>
        supportsColor w' = supportsColor w ∧
        supportsHyperlinks w' = supportsHyperlinks w ∧
        match res with
        | .Ok () => trace w' = trace w ++ [.setHyperlink hs]
        | .Err _ => trace w' = trace w ⦄

/-! ## Parameterized Component Models -/

/-- Relational contract for `termcolor::ColorSpec` (all 8 fields observed by `is_none`, plus
`clone`), parameterized by `view : PrinterColorSpec → ColorSpecView`. -/
def ColorSpecOpsContract (view : PrinterColorSpec → ColorSpecView) : Prop :=
  (colorSpecDefault ⦃ (c : PrinterColorSpec) => view c = ColorSpecView.empty ⦄) ∧
  (∀ c, colorSpecClone c ⦃ (c' : PrinterColorSpec) => view c' = view c ⦄) ∧
  (∀ c, termcolor.ColorSpec.clear c ⦃ (c' : PrinterColorSpec) => view c' = ColorSpecView.empty ⦄) ∧
  (∀ c col, termcolor.ColorSpec.set_fg c col ⦃ (c', back) =>
    view c' = { view c with fg := col } ∧ ∀ x, view (back x) = view x ⦄) ∧
  (∀ c col, termcolor.ColorSpec.set_bg c col ⦃ (c', back) =>
    view c' = { view c with bg := col } ∧ ∀ x, view (back x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_bold c b ⦃ (c', back) =>
    view c' = { view c with bold := b } ∧ ∀ x, view (back x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_italic c b ⦃ (c', back) =>
    view c' = { view c with italic := b } ∧ ∀ x, view (back x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_underline c b ⦃ (c', back) =>
    view c' = { view c with underline := b } ∧ ∀ x, view (back x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_intense c b ⦃ (c', back) =>
    view c' = { view c with intense := b } ∧ ∀ x, view (back x) = view x ⦄) ∧
  (∀ c, termcolor.ColorSpec.is_none c ⦃ (b : Bool) => b = (view c).isNone ⦄)

/-- Relational contract for `termcolor::NoColor::new` preserving inner writer identity. -/
def NoColorModel {W : Type _} (wInst : PrinterWrite W)
    (inner : PrinterNoColor W → W) : Prop :=
  ∀ w : W, noColorNew wInst w ⦃ (nc : PrinterNoColor W) => inner nc = w ⦄

/-- Relational contract for `termcolor::Color::from_str` and `ParseColorError` projections. -/
def TermcolorParseColorModel
    (parseErrMsg : List Std.U8 → String) : Prop :=
  (∀ s : Str, IsValidUtf8 s.val →
    termcolorColorFromStr s ⦃ (res : PrinterRes PrinterColor PrinterParseColorErr) =>
      match res, parseTermcolorColorVal s.val with
      | .Ok c, some expected => c = expected
      | .Err e, none =>
        (termcolor.ParseColorError.invalid e ⦃ (inv : Str) => inv = s ⦄) ∧
        (parseColorErrToString e ⦃ (msg : String) => msg = parseErrMsg s.val ⦄)
      | _, _ => False ⦄)

/-- Relational model for `core::cell::RefCell<T>` (unaliased single-owner value container). -/
def RefCellOpsContract {T : Type _} (val : PrinterRefCell T → T) : Prop :=
  (∀ x : T, refCellNew x ⦃ (rc : PrinterRefCell T) => val rc = x ⦄) ∧
  (∀ rc : PrinterRefCell T,
    refCellBorrow rc ⦃ (r : PrinterRef T) => refDeref r ⦃ (v : T) => v = val rc ⦄ ⦄) ∧
  (∀ rc : PrinterRefCell T,
    refCellGetMut rc ⦃ (v, back) => v = val rc ∧ ∀ x' : T, val (back x') = x' ⦄) ∧
  (∀ rc : PrinterRefCell T, refCellIntoInner rc ⦃ (v : T) => v = val rc ⦄)

/-- Relational model for `alloc::sync::Arc<T>` (`new`, `deref`, `clone`, `default`). -/
def ArcOpsContract {T : Type _} (val : PrinterArc T → T) : Prop :=
  (∀ x : T, arcNew x ⦃ (a : PrinterArc T) => val a = x ⦄) ∧
  (∀ a : PrinterArc T, arcDeref a ⦃ (v : T) => v = val a ⦄) ∧
  (∀ a : PrinterArc T, arcClone a ⦃ (a' : PrinterArc T) => val a' = val a ⦄) ∧
  (∀ (defInst : core.default.Default T) (d : T),
    (defInst.default ⦃ (x : T) => x = d ⦄) →
    arcDefault defInst ⦃ (a : PrinterArc T) => val a = d ⦄)

/-- Faithful relational contract for `core::time::Duration` (`default`, `add`, `add_assign`),
including bounded nanosecond addition AND checked overflow panic (`= fail .panic`). -/
def DurationOpsContract (nanos : PrinterDuration → Nat) : Prop :=
  (durationDefault ⦃ (z : PrinterDuration) => nanos z = 0 ⦄) ∧
  (∀ a b : PrinterDuration,
    nanos a + nanos b ≤ maxDurationNanos →
    durationAdd a b ⦃ (c : PrinterDuration) => nanos c = nanos a + nanos b ⦄) ∧
  (∀ a b : PrinterDuration,
    maxDurationNanos < nanos a + nanos b →
    durationAdd a b = fail .panic) ∧
  (∀ a b : PrinterDuration,
    nanos a + nanos b ≤ maxDurationNanos →
    durationAddAssign a b ⦃ (c : PrinterDuration) => nanos c = nanos a + nanos b ⦄) ∧
  (∀ a b : PrinterDuration,
    maxDurationNanos < nanos a + nanos b →
    durationAddAssign a b = fail .panic)

/-- Relational contract for `core::str::Str::chars` + `IteratorChars::next` with explicit finite
character stream view (guaranteeing parser termination and exact character order). -/
def StrCharsIterModel (charsView : PrinterCharsIter → List Char) : Prop :=
  (∀ (s : Str) (cs : List Char), decodeUtf8Exact s.val = some cs →
    strChars s ⦃ (it : PrinterCharsIter) => charsView it = cs ⦄) ∧
  (∀ it : PrinterCharsIter,
    charsNext it ⦃ (opt, it') =>
      match charsView it with
      | [] => opt = none ∧ charsView it' = []
      | ch :: rest => opt = some ch ∧ charsView it' = rest ⦄)

/-- Relational contract for `alloc::string::String` mutation and `Str::to_lowercase` / `ToString`
operations used by the color and hyperlink parsers. -/
def StringAllocOpsModel
    (toLower : List Std.U8 → List Std.U8)
    (toStrFn : List Std.U8 → String) : Prop :=
  (rustStringNew ⦃ (s : String) => s = "" ⦄) ∧
  (∀ s : String, rustStringClear s ⦃ (s' : String) => s' = "" ⦄) ∧
  (∀ (s : String) (c : Char), rustStringPush s c ⦃ (s' : String) => s' = s.push c ⦄) ∧
  (∀ s : String, rustStringDeref s ⦃ (st : Str) => st.val = stringUtf8Bytes s ⦄) ∧
  (∀ s : Str, IsValidUtf8 s.val →
    strToLowercase s ⦃ (lo : String) => stringUtf8Bytes lo = toLower s.val ⦄) ∧
  (∀ bs : List Std.U8, (∀ b ∈ bs, b.val < 128) → toLower bs = asciiLowerBytes bs) ∧
  (∀ s : Str, IsValidUtf8 s.val →
    strToString s ⦃ (out : String) => out = toStrFn s.val ∧ out = utf8BytesToString s.val ⦄)

/-- Relational contract for `util::path_to_bytes_lossy` tied to a platform `pathBytes` view. -/
def PathBytesModel (pathBytes : PrinterPathT → List Std.U8) : Prop :=
  ∀ p : PrinterPathT, util.path_to_bytes_lossy p ⦃ (c : PrinterCowBytes) =>
    cowBytesOf c = pathBytes p ⦄

/-! ## Strict 1-Record-1-`Prop` External & Opaque Boundary Contracts -/

/-- External boundary contract for `ext-grep_printer-core`:
covers `core::time::Duration`, `core::option::Option` (`as_ref`, `default`, `clone`),
`core::cell::RefCell` / `Ref` / `OnceCell`, `core::slice::Slice` (`first`, `last_mut`,
`starts_with`), `core::str::Str` (`as_bytes`, `parse`, `chars`, `IteratorChars::next`), and
`core::char::methods::Char` (`is_control`, `encode_utf8`). -/
def GrepPrinterCoreContract : Prop :=
  (∃ nanos : PrinterDuration → Nat, DurationOpsContract nanos) ∧
  (∀ {T : Type} (o : Option T), optionAsRef o ⦃ (r : Option T) => r = o ⦄) ∧
  (∀ (T : Type), optionDefault T ⦃ (o : Option T) => o = none ⦄) ∧
  (∀ {T : Type} (cl : core.clone.Clone T) (o : Option T),
    (∀ x : T, cl.clone x ⦃ (x' : T) => x' = x ⦄) →
    optionClone cl o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ (T : Type), ∃ val : PrinterRefCell T → T, RefCellOpsContract val) ∧
  (∀ (T : Type), onceCellNew T ⦃ (_ : PrinterOnceCell T) => True ⦄) ∧
  (∀ {T F : Type} (fnInst : PrinterFnOnce F Unit T)
    (oc : PrinterOnceCell T) (f : F),
    (fnInst.call_once f () ⦃ (_ : T) => True ⦄) →
    onceCellGetOrInit fnInst oc f ⦃ (_ : T) => True ⦄) ∧
  (∀ {T : Type} (s : Slice T), sliceFirst s ⦃ (o : Option T) => o = s.val.head? ⦄) ∧
  (∀ {T : Type} (s : Slice T),
    sliceLastMut s ⦃ (o, back) =>
      o = s.val.getLast? ∧
      (∀ x : T, s.val ≠ [] → (back (some x)).val = s.val.dropLast ++ [x]) ∧
      (s.val = [] → (back none).val = []) ⦄) ∧
  (∀ (s pre : Slice Std.U8),
    sliceStartsWith core.cmp.PartialEqU8 s pre ⦃ (b : Bool) => b = pre.val.isPrefixOf s.val ⦄) ∧
  (∀ s : Str, strAsBytes s ⦃ (b : Slice Std.U8) => b = s ⦄) ∧
  (∀ {F E : Type} (inst : PrinterFromStr F E) (s : Str), strParse inst s = inst.from_str s) ∧
  (∃ charsView : PrinterCharsIter → List Char, StrCharsIterModel charsView) ∧
  (∀ c : Char, charIsControl c ⦃ (b : Bool) => b = isUnicodeControl c ⦄) ∧
  (∀ (c : Char) (buf : Slice Std.U8), 4 ≤ buf.val.length →
    charEncodeUtf8 c buf ⦃ (st, _) => st.val = charUtf8Bytes c ⦄)

/-- External boundary contract for `ext-grep_printer-alloc`:
covers `alloc::sync::Arc` (`new`, `deref`, `clone`, `default`), `alloc::borrow::Cow::deref`,
`alloc::vec::Vec` (`default`, `as_slice`), `alloc::string::String` (`new`, `clear`, `push`,
`deref`), `alloc::str::Str::to_lowercase`, and `ToString` for `Str`. -/
def GrepPrinterAllocContract : Prop :=
  (∀ (T : Type), ∃ val : PrinterArc T → T, ArcOpsContract val) ∧
  (∀ c : PrinterCowBytes, cowDerefBytes c ⦃ (s : Slice Std.U8) => s.val = cowBytesOf c ⦄) ∧
  (∀ (T : Type), vecDefault T ⦃ (v : alloc.vec.Vec T) => v.val = [] ⦄) ∧
  (∀ {T : Type} (v : alloc.vec.Vec T), vecAsSlice v ⦃ (s : Slice T) => s.val = v.val ⦄) ∧
  (∃ toLower toStrFn, StringAllocOpsModel toLower toStrFn)

/-- External boundary contract for `ext-grep_printer-std`:
covers `std::time::Instant` (`now`, `elapsed`), `std::path::Path` (`as_ref`, `new`, `as_os_str`,
`canonicalize`), `std::path::PathBuf::deref`, and Unix `OsStrExt` (`from_bytes`, `as_bytes`). -/
def GrepPrinterStdContract : Prop :=
  (instantNow ⦃ (_ : PrinterInstant) => True ⦄) ∧
  (∀ t : PrinterInstant, instantElapsed t ⦃ (_ : PrinterDuration) => True ⦄) ∧
  (∀ p : PrinterPathT, pathAsRef p ⦃ (q : PrinterPathT) => q = p ⦄) ∧
  (∀ s : Slice Std.U8,
    osStrFromBytes s ⦃ (os : PrinterOsStr) =>
      osStrAsBytes os ⦃ (s' : Slice Std.U8) => s' = s ⦄ ⦄) ∧
  (∀ os : PrinterOsStr,
    pathNew osStrAsRefInst os ⦃ (p : PrinterPathT) =>
      pathAsOsStr p ⦃ (os' : PrinterOsStr) => os' = os ⦄ ⦄) ∧
  (∀ p : PrinterPathT, pathCanonicalize p ⦃ (res : PrinterRes PrinterPathBuf PrinterIoErr) =>
    match res with
    | .Ok pb => pathBufDeref pb ⦃ (p' : PrinterPathT) =>
        pathAsOsStr p' ⦃ (os : PrinterOsStr) => osStrAsBytes os ⦃ (_ : Slice Std.U8) => True ⦄ ⦄ ⦄
    | .Err _ => True ⦄)

/-- External boundary contract for `ext-grep_printer-Str`:
covers `Str::eq`, UTF-8 character-boundary-guarded `Str::index`, and `Str::to_owned`.
Ranges splitting multi-byte UTF-8 code points (such as `"é"[0..1]`) are excluded by
`IsCharBoundary`, matching Rust `str` indexing panic semantics. -/
def GrepPrinterStrContract : Prop :=
  (∀ s1 s2 : Str, strEq s1 s2 ⦃ (b : Bool) => b = decide (s1.val = s2.val) ⦄) ∧
  (∀ (s : Str) (r : PrinterRange Std.Usize),
    IsValidUtf8 s.val →
    r.start.val ≤ r.«end».val →
    IsCharBoundary s.val r.start.val →
    IsCharBoundary s.val r.«end».val →
    strIndex strRangeIdxInst s r
      ⦃ (sub : Str) => sub.val = (s.val.drop r.start.val).take (r.«end».val - r.start.val) ⦄) ∧
  (∀ s : Str, IsValidUtf8 s.val →
    strToOwned s ⦃ (out : String) => out = utf8BytesToString s.val ⦄)

/-- External boundary contract for `ext-grep_printer-bstr`:
binds `bstr::utf8::decode` on byte slices to canonical RFC 3629 `decodeUtf8Step`. -/
def GrepPrinterBstrContract : Prop :=
  ∀ s : Slice Std.U8, s.val ≠ [] →
    utf8Decode sharedSliceU8AsRef s ⦃ (chOpt, sz) =>
      chOpt = (decodeUtf8Step s.val).1 ∧
      sz.val = (decodeUtf8Step s.val).2 ∧
      1 ≤ sz.val ∧ sz.val ≤ s.val.length ⦄

/-- External boundary contract for `ext-grep_printer-termcolor`:
covers `ColorSpec` (via `ColorSpecOpsContract`), `NoColor::new` (with inner writer identity),
`Color::from_str` / `ParseColorError` (via `TermcolorParseColorModel`), and
`HyperlinkSpec::{open, close}`. -/
def GrepPrinterTermcolorContract : Prop :=
  (∃ view : PrinterColorSpec → ColorSpecView, ColorSpecOpsContract view) ∧
  (∀ {W : Type} (wInst : PrinterWrite W),
    ∃ inner : PrinterNoColor W → W, NoColorModel wInst inner) ∧
  (∃ parseErrMsg : List Std.U8 → String, TermcolorParseColorModel parseErrMsg) ∧
  (∀ uri : Slice Std.U8,
    termcolor.HyperlinkSpec.open uri ⦃ (_ : termcolor.HyperlinkSpec) => True ⦄) ∧
  (termcolor.HyperlinkSpec.close ⦃ (_ : termcolor.HyperlinkSpec) => True ⦄)

/-- External boundary contract for `ext-grep_printer-Shared0T`:
identity `AsRef` blanket forwarding for shared references. -/
def GrepPrinterShared0TContract : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T),
    shared0TAsRef inst x = inst.as_ref x

/-- External boundary contract for `ext-grep_printer-Slice`:
identity `AsRef<[T]>` for `[T]` and `ToOwned` to `Vec<T>`. -/
def GrepPrinterSliceContract : Prop :=
  (∀ {T : Type} (s : Slice T),
    sliceAsRefSlice s ⦃ (s' : Slice T) => s' = s ⦄) ∧
  (∀ {T : Type} (cl : core.clone.Clone T) (s : Slice T),
    (∀ x : T, cl.clone x ⦃ (x' : T) => x' = x ⦄) →
    sliceToOwnedVec cl s ⦃ (v : alloc.vec.Vec T) => v.val = s.val ⦄)

/-- External boundary contract for `ext-grep_printer-Char`:
infallible widening conversion `char::from(u8)`. -/
def GrepPrinterCharContract : Prop :=
  ∀ b : Std.U8, charFromU8 b ⦃ (c : Char) => c.toNat = b.val ⦄

/-- External boundary contract for `ext-grep_printer-U32`:
infallible conversion `u32::from(char)`. -/
def GrepPrinterU32Contract : Prop :=
  ∀ c : Char, u32FromChar c ⦃ (u : Std.U32) => u.val = c.toNat ⦄

/-- External boundary contract for `ext-grep_printer-MutAT`:
forwarding of `WriteColor::supports_color` / `supports_hyperlinks` through `&mut W`. -/
def GrepPrinterMutATContract : Prop :=
  (∀ {W : Type} (wInst : PrinterWriteColor W) (w : W),
    mutSupportsColor wInst w = wInst.supports_color w) ∧
  (∀ {W : Type} (wInst : PrinterWriteColor W) (w : W),
    mutSupportsHyperlinks wInst w = wInst.supports_hyperlinks w)

/-- Opaque boundary contract for `opaque-050-grep_printer-counter-counter_write_all`:
writes `buf` through `CounterWriter`, preserving `total_count` (which is only updated on
`reset_count`) and advancing `count` by `buf.val.length` on `Ok ()` when representable, or by a
written prefix `≤ buf.val.length` on `Err _`. Fails with `.integerOverflow` if `count + buf.len`
exceeds `U64.max` when all bytes are written. -/
def GrepPrinterCounterWriteAllContract : Prop :=
  ∀ {W : Type} (wInst : PrinterWrite W) (cw : PrinterCounterWriter W) (buf : Slice Std.U8),
    (cw.count.val + buf.val.length ≤ U64.max →
      counter.counter_write_all wInst cw buf ⦃ (res, cw') =>
        cw'.total_count = cw.total_count ∧
        match res with
        | .Ok () => cw'.count.val = cw.count.val + buf.val.length
        | .Err _ => cw.count.val ≤ cw'.count.val ∧
            cw'.count.val ≤ cw.count.val + buf.val.length ⦄)

/-- Opaque boundary contract for `opaque-072-grep_printer-util-path_to_bytes_lossy`:
losslessly extracts the Unix byte representation of a `std::path::Path` into a `Cow<[u8]>`. -/
def GrepPrinterPathToBytesContract : Prop :=
  ∃ pathBytes : PrinterPathT → List Std.U8, PathBytesModel pathBytes

/-- Opaque boundary contract for `opaque-076-grep_printer-hyperlink-hyperlink_aliases`:
returns the exact 12-entry sorted Unix `HYPERLINK_PATTERN_ALIASES` table. -/
def GrepPrinterHyperlinkAliasesContract : Prop :=
  hyperlink.hyperlink_aliases ⦃ (v : alloc.vec.Vec hyperlink.HyperlinkAlias) =>
    v.val.length = unixHyperlinkAliases.length ∧
    ∀ (i : Nat) (h1 : i < v.val.length) (h2 : i < unixHyperlinkAliases.length),
      let a := v.val[i]'h1
      let e := unixHyperlinkAliases[i]'h2
      a.«name».val = stringUtf8Bytes e.aliasName ∧
      a.description.val = stringUtf8Bytes e.description ∧
      a.format.val = stringUtf8Bytes e.format ∧
      a.display_priority = e.displayPriority ⦄

/-- Opaque boundary contract for `opaque-077-grep_printer-hyperlink-find_alias_format`:
performs binary-search lookup against the same sorted Unix `unixHyperlinkAliases` table returned
by `hyperlink_aliases`. -/
def GrepPrinterFindAliasContract : Prop :=
  ∀ s : Str, hyperlink.find_alias_format s ⦃ (res : Option Str) =>
    match lookupUnixHyperlinkAlias s.val with
    | some fmt => ∃ r : Str, res = some r ∧ r.val = stringUtf8Bytes fmt
    | none => res = none ⦄

/-- Opaque boundary contract for `opaque-079-grep_printer-hyperlink-log_canon_err`:
nonfailure abstraction for logging a path-canonicalization error (the log sink trace itself is
outside the current theorem). -/
def GrepPrinterLogCanonErrContract : Prop :=
  ∀ (p : PrinterPathT) (e : PrinterIoErr), hyperlink.log_canon_err p e ⦃ (_ : Unit) => True ⦄

/-- Opaque boundary contract for `opaque-080-grep_printer-hyperlink-log_no_leading_slash`:
nonfailure abstraction for logging a canonicalized path lacking a leading `'/'` (the log sink
trace itself is outside the current theorem). -/
def GrepPrinterLogNoLeadingSlashContract : Prop :=
  ∀ (p1 p2 : PrinterPathT), hyperlink.log_no_leading_slash p1 p2 ⦃ (_ : Unit) => True ⦄

/-! ## Concrete `sorry`-Free Joint Returning Satisfiability Witnesses -/

/-- Concrete `sorry`-free witness for the full 8-field `ColorSpecOpsContract` (including
`default`, `clone`, `clear`, all 6 setters, and `is_none`), plus a dimmed-only non-empty example
confirming `dimmed = true` makes `isNone = false`. -/
theorem colorSpecOps_joint_witness :
    ∃ (defFn : Result ColorSpecView)
      (clFn clrFn : ColorSpecView → Result ColorSpecView)
      (setFg setBg : ColorSpecView → Option termcolor.Color →
        Result (ColorSpecView × (ColorSpecView → ColorSpecView)))
      (setBold setItal setUnder setInt : ColorSpecView → Bool →
        Result (ColorSpecView × (ColorSpecView → ColorSpecView)))
      (isNoneFn : ColorSpecView → Result Bool),
      (defFn ⦃ c => c = ColorSpecView.empty ⦄) ∧
      (∀ c, clFn c ⦃ c' => c' = c ⦄) ∧
      (∀ c, clrFn c ⦃ c' => c' = ColorSpecView.empty ⦄) ∧
      (∀ c col, setFg c col ⦃ (c', back) => c' = { c with fg := col } ∧ ∀ x, back x = x ⦄) ∧
      (∀ c col, setBg c col ⦃ (c', back) => c' = { c with bg := col } ∧ ∀ x, back x = x ⦄) ∧
      (∀ c b, setBold c b ⦃ (c', back) => c' = { c with bold := b } ∧ ∀ x, back x = x ⦄) ∧
      (∀ c b, setItal c b ⦃ (c', back) => c' = { c with italic := b } ∧ ∀ x, back x = x ⦄) ∧
      (∀ c b, setUnder c b ⦃ (c', back) => c' = { c with underline := b } ∧ ∀ x, back x = x ⦄) ∧
      (∀ c b, setInt c b ⦃ (c', back) => c' = { c with intense := b } ∧ ∀ x, back x = x ⦄) ∧
      (∀ c, isNoneFn c ⦃ b => b = c.isNone ⦄) ∧
      ({ ColorSpecView.empty with dimmed := true }.isNone = false) := by
  refine ⟨ok ColorSpecView.empty, fun c => ok c, fun _ => ok ColorSpecView.empty,
    fun c col => ok ({ c with fg := col }, id),
    fun c col => ok ({ c with bg := col }, id),
    fun c b => ok ({ c with bold := b }, id),
    fun c b => ok ({ c with italic := b }, id),
    fun c b => ok ({ c with underline := b }, id),
    fun c b => ok ({ c with intense := b }, id),
    fun c => ok c.isNone, ?_⟩
  refine ⟨by simp [WP.spec_ok], fun _ => by simp [WP.spec_ok], fun _ => by simp [WP.spec_ok],
    fun _ _ => by simp [WP.spec_ok], fun _ _ => by simp [WP.spec_ok],
    fun _ _ => by simp [WP.spec_ok], fun _ _ => by simp [WP.spec_ok],
    fun _ _ => by simp [WP.spec_ok], fun _ _ => by simp [WP.spec_ok],
    fun _ => by simp [WP.spec_ok], by decide⟩

/-- Concrete `sorry`-free witness for `RefCellOpsContract` on an inhabited carrier (`Nat`),
covering all 5 operations (`new`, `borrow`, `deref`, `get_mut`, `into_inner`). -/
theorem refCellOps_joint_witness :
    ∃ (mkFn : Nat → Result Nat)
      (borFn derefFn intoFn : Nat → Result Nat)
      (getMutFn : Nat → Result (Nat × (Nat → Nat))),
      (∀ x, mkFn x ⦃ rc => rc = x ⦄) ∧
      (∀ rc, borFn rc ⦃ r => derefFn r ⦃ v => v = rc ⦄ ⦄) ∧
      (∀ rc, getMutFn rc ⦃ (v, back) => v = rc ∧ ∀ x', back x' = x' ⦄) ∧
      (∀ rc, intoFn rc ⦃ v => v = rc ⦄) := by
  refine ⟨fun x => ok x, fun rc => ok rc, fun r => ok r, fun rc => ok rc,
    fun rc => ok (rc, id), ?_⟩
  refine ⟨fun _ => by simp [WP.spec_ok], fun _ => by simp [WP.spec_ok],
    fun _ => by simp [WP.spec_ok], fun _ => by simp [WP.spec_ok]⟩

/-- Concrete `sorry`-free witness for `ArcOpsContract` on an inhabited carrier (`Nat`),
covering all 4 operations (`new`, `deref`, `clone`, `default`). -/
theorem arcOps_joint_witness :
    ∃ (mkFn derefFn clFn : Nat → Result Nat)
      (defFn : Result Nat → Result Nat),
      (∀ x, mkFn x ⦃ a => a = x ⦄) ∧
      (∀ a, derefFn a ⦃ v => v = a ⦄) ∧
      (∀ a, clFn a ⦃ a' => a' = a ⦄) ∧
      (∀ (dOp : Result Nat) (d : Nat), (dOp ⦃ x => x = d ⦄) → defFn dOp ⦃ a => a = d ⦄) := by
  refine ⟨fun x => ok x, fun a => ok a, fun a => ok a, id, ?_⟩
  refine ⟨fun _ => by simp [WP.spec_ok], fun _ => by simp [WP.spec_ok],
    fun _ => by simp [WP.spec_ok], fun _ _ h => h⟩

/-- Concrete `sorry`-free witness for `DurationOpsContract` on `Nat` covering bounded addition,
zero identity, AND checked overflow (`= fail .panic`), with inhabited bounded and overflow
examples (`0 + 0 ≤ maxDurationNanos` and `maxDurationNanos < maxDurationNanos + 1`). -/
theorem durationOps_joint_witness :
    ∃ (z : Result Nat) (addFn addAsgnFn : Nat → Nat → Result Nat),
      (z ⦃ n => n = 0 ⦄) ∧
      (∀ a b, a + b ≤ maxDurationNanos → addFn a b ⦃ c => c = a + b ⦄) ∧
      (∀ a b, maxDurationNanos < a + b → addFn a b = fail .panic) ∧
      (∀ a b, a + b ≤ maxDurationNanos → addAsgnFn a b ⦃ c => c = a + b ⦄) ∧
      (∀ a b, maxDurationNanos < a + b → addAsgnFn a b = fail .panic) ∧
      (0 + 0 ≤ maxDurationNanos) ∧
      (maxDurationNanos < maxDurationNanos + 1) := by
  let checkedAdd : Nat → Nat → Result Nat := fun a b =>
    if a + b ≤ maxDurationNanos then ok (a + b) else fail .panic
  refine ⟨ok 0, checkedAdd, checkedAdd, ?_⟩
  refine ⟨by simp [WP.spec_ok], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; simp [checkedAdd, h, WP.spec_ok]
  · intro a b h
    have hnot : ¬ (a + b ≤ maxDurationNanos) := Nat.not_le_of_gt h
    simp [checkedAdd, hnot]
  · intro a b h; simp [checkedAdd, h, WP.spec_ok]
  · intro a b h
    have hnot : ¬ (a + b ≤ maxDurationNanos) := Nat.not_le_of_gt h
    simp [checkedAdd, hnot]
  · exact Nat.zero_le maxDurationNanos
  · exact Nat.lt_add_of_pos_right Nat.zero_lt_one

/-- Concrete `sorry`-free joint witness for `bstr::utf8::decode` + `Char::is_control` +
`replace_controls` capacity domain, verifying ESC (`[27]`) is neutralized to `U+FFFD` while
already-present `U+FFFD` (`[239, 191, 189]`) has `hasControlUnit = false`. -/
theorem bstrControl_joint_witness :
    ∃ (decFn : Slice Std.U8 → Result (Option Char × Std.Usize))
      (ctrlFn : Char → Result Bool),
      (∀ s : Slice Std.U8, s.val ≠ [] →
        decFn s ⦃ (chOpt, sz) =>
          chOpt = (decodeUtf8Step s.val).1 ∧
          sz.val = (decodeUtf8Step s.val).2 ∧
          1 ≤ sz.val ∧ sz.val ≤ s.val.length ⦄) ∧
      (∀ c : Char, ctrlFn c ⦃ b => b = isUnicodeControl c ⦄) ∧
      (hasControlUnit [27#u8] = true ∧ replaceControlsBytes [27#u8] = utf8ReplacementBytes) ∧
      (hasControlUnit utf8ReplacementBytes = false) := by
  let decFn : Slice Std.U8 → Result (Option Char × Std.Usize) := fun s =>
    if hne : s.val ≠ [] then
      let p := decodeUtf8Step s.val
      have hmax : p.2 < 2 ^ UScalarTy.Usize.numBits := by
        have h1 : p.2 ≤ Usize.max := Nat.le_trans (decodeUtf8Step_bounds s.val hne).2 s.property
        scalar_tac
      ok (p.1, UScalar.ofNatCore (ty := .Usize) p.2 hmax)
    else ok (none, 0#usize)
  refine ⟨decFn, fun c => ok (isUnicodeControl c), ?_, fun _ => by simp [WP.spec_ok],
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  intro s hne
  have hb := decodeUtf8Step_bounds s.val hne
  dsimp only [decFn]
  split
  · simp only [WP.spec_ok]
    exact ⟨rfl, UScalar.ofNatCore_val_eq _, hb.1, hb.2⟩
  · contradiction

/-- Concrete `sorry`-free joint witness for the full color parser boundary (`to_lowercase`,
`String.deref`, `Str.eq`, `ToString`, `termcolor::Color::from_str`, `Str.index`), evaluating the
4 Unix defaults plus `"path:fg:blue"`, `"bad:fg:red"`, `"path:fg"`, and checking UTF-8 boundary
exclusion on `"é"` (`[0xC3, 0xA9]`). -/
theorem colorParser_joint_witness :
    let parseCol : List Std.U8 → Except (String × String) termcolor.Color := fun bs =>
      match parseTermcolorColorVal bs with
      | some c => .ok c
      | none => .error (utf8BytesToString bs, "invalid color")
    (parseUserColorSpecPure asciiLowerBytes utf8BytesToString parseCol
      (stringUtf8Bytes "path:fg:magenta") =
      .ok { ty := .Path, value := .Fg .Magenta }) ∧
    (parseUserColorSpecPure asciiLowerBytes utf8BytesToString parseCol
      (stringUtf8Bytes "line:fg:green") =
      .ok { ty := .Line, value := .Fg .Green }) ∧
    (parseUserColorSpecPure asciiLowerBytes utf8BytesToString parseCol
      (stringUtf8Bytes "match:fg:red") =
      .ok { ty := .Match, value := .Fg .Red }) ∧
    (parseUserColorSpecPure asciiLowerBytes utf8BytesToString parseCol
      (stringUtf8Bytes "match:style:bold") =
      .ok { ty := .Match, value := .Style .Bold }) ∧
    (parseUserColorSpecPure asciiLowerBytes utf8BytesToString parseCol
      (stringUtf8Bytes "path:fg:blue") =
      .ok { ty := .Path, value := .Fg .Blue }) ∧
    (parseUserColorSpecPure asciiLowerBytes utf8BytesToString parseCol
      (stringUtf8Bytes "bad:fg:red") =
      .error (.UnrecognizedOutType "bad")) ∧
    (parseUserColorSpecPure asciiLowerBytes utf8BytesToString parseCol
      (stringUtf8Bytes "path:fg") =
      .error (.InvalidFormat "path:fg")) ∧
    (¬ IsCharBoundary [0xC3#u8, 0xA9#u8] 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro (h | ⟨_, h⟩)
  · exact absurd h (by decide)
  · change isUtf8Cont 0xA9#u8 = false at h
    have hc : isUtf8Cont 0xA9#u8 = true := by decide +kernel
    rw [hc] at h
    exact Bool.noConfusion h

/-- Concrete `sorry`-free joint witness for the hyperlink alias table, lookup, and pure parser:
verifies empty & `"none"` disabling, `"file"` expansion, escaped braces, missing `{line}`, and
malformed scheme rejection. -/
theorem hyperlinkParser_joint_witness :
    (unixHyperlinkAliases.length = 12) ∧
    (lookupUnixHyperlinkAlias (stringUtf8Bytes "none") = some "") ∧
    (lookupUnixHyperlinkAlias (stringUtf8Bytes "file") = some "file://{host}{path}") ∧
    (lookupUnixHyperlinkAlias (stringUtf8Bytes "unknown") = none) ∧
    (parseHyperlinkFormatPure "".toList = .ok ([], false)) ∧
    (parseHyperlinkFormatPure "file://{host}{path}".toList =
      .ok ([.text (stringUtf8Bytes "file://"), .host, .path], false)) ∧
    (parseHyperlinkFormatPure "foo://{path}:{column}".toList = .error .NoLineVariable) ∧
    (parseHyperlinkFormatPure "://{{x}}{path}".toList = .error .InvalidScheme) ∧
    (parseHyperlinkFormatPure "file://{{x}}{path}".toList =
      .ok ([.text (stringUtf8Bytes "file://{x}"), .path], false)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete `sorry`-free joint witness for `GrepPrinterCounterWriteAllContract` and
`WriteColorTraceModel` on an in-memory trace buffer (`List WriteColorOp`), proving the writer
trace, `NoColor` identity, and `CounterWriter` single-field `count` advancement are jointly
inhabited and returning. -/
theorem writerAndCounter_joint_witness :
    ∃ (cwWriteAll : (List Std.U8 × Std.U64 × Std.U64) → Slice Std.U8 →
        Result (PrinterRes Unit Unit × (List Std.U8 × Std.U64 × Std.U64)))
      (noColNew : List Std.U8 → Result (List Std.U8))
      (traceW : List WriteColorOp → Slice Std.U8 →
        Result (PrinterRes Unit Unit × List WriteColorOp)),
      (∀ (st : List Std.U8 × Std.U64 × Std.U64) (buf : Slice Std.U8),
        st.2.1.val + buf.val.length ≤ U64.max →
        cwWriteAll st buf ⦃ (res, st') =>
          res = .Ok () ∧
          st'.2.2 = st.2.2 ∧
          st'.2.1.val = st.2.1.val + buf.val.length ⦄) ∧
      (∀ w, noColNew w ⦃ nc => nc = w ⦄) ∧
      (∀ (ops : List WriteColorOp) (buf : Slice Std.U8),
        traceW ops buf ⦃ (res, ops') =>
          res = .Ok () ∧ ops' = ops ++ [.write buf.val] ⦄) := by
  let cwWriteAll : (List Std.U8 × Std.U64 × Std.U64) → Slice Std.U8 →
      Result (PrinterRes Unit Unit × (List Std.U8 × Std.U64 × Std.U64)) :=
    fun (bs, cnt, tot) buf =>
      if h : cnt.val + buf.val.length ≤ U64.max then
        have hlt : cnt.val + buf.val.length < 2 ^ UScalarTy.U64.numBits := by scalar_tac
        let n := UScalar.ofNatCore (ty := .U64) (cnt.val + buf.val.length) hlt
        ok (.Ok (), (bs ++ buf.val, n, tot))
      else fail .integerOverflow
  let traceW : List WriteColorOp → Slice Std.U8 →
      Result (PrinterRes Unit Unit × List WriteColorOp) :=
    fun ops buf => ok (.Ok (), ops ++ [.write buf.val])
  refine ⟨cwWriteAll, fun w => ok w, traceW, ?_, fun _ => by simp [WP.spec_ok],
    fun _ _ => by simp [traceW, WP.spec_ok]⟩
  intro ⟨bs, cnt, tot⟩ buf hle
  dsimp only [cwWriteAll]
  split
  · simp only [WP.spec_ok]
    exact ⟨rfl, rfl, UScalar.ofNatCore_val_eq _⟩
  · exact absurd hle ‹_›

end Specs.Defs.GrepPrinter
