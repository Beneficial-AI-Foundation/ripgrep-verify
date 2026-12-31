import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.ExternalContracts
import Specs.Defs.PureCodecs

/-!
# Domain Models and Boundary Contracts for `grep_printer` (`Specs.Defs.GrepPrinter`)

Pure mathematical models, exact external/opaque boundary contracts, and a master
joint returning witness for the public API of `grep_printer` (`crates/printer/src/*`).

## Shared Reuse & Design Notes

- **Canonical RFC 3629 UTF-8 codec:** Reuses `Specs.Utf8` (`charUtf8Bytes`,
  `stringUtf8Bytes`, `decodeUtf8HeadChar`, `utf8InvalidSubpartLen`,
  `decodeUtf8Chars`, `ValidUtf8Bytes`, `IsUtf8CharBoundary`, `lossyUtf8Bytes`,
  `strToString`) from `Specs.Defs.ExternalContracts`; `decodeUtf8Step` is a thin
  adapter over `decodeUtf8HeadChar` and `utf8InvalidSubpartLen`.
- **Provider control-escaping semantics (`replace_controls`):** Replaces all
  Unicode control scalars (`Char::is_control`: ASCII C0 `0x00..=0x1F` including
  `\t`, `\n`, `\r`, ASCII DEL `0x7F`, and C1 `U+0080..=U+009F`) plus single-byte
  invalid UTF-8 units `< 0xA0` with U+FFFD (`[239, 191, 189]`), matching
  `crates/printer/src/util.rs:386-402`.
- **Allocation capacity ceiling:** Rust `Vec<T>` allocations are bounded by
  `isize::MAX` bytes (`Isize.max.toNat`), which is strictly within Aeneas's
  `Usize.max` element ceiling (`Specs.External.isize_max_toNat_le_usize_max`).
  String operations that materialize `&str` or `&[u8]` require
  `StringRepresentable` (`(stringUtf8Bytes s).length ≤ Isize.max.toNat`).
- **Imported Aeneas primitive:** `core.str.iter.IteratorChars.next` is imported
  from `Aeneas.Std.StringIter` (not a crate-local `core.*` axiom) and is modeled
  separately via `AeneasStrCharsNextContract`.
- **Aeneas formatter stub:** Aeneas erases `core.fmt.Arguments` to `Unit` and
  stubs `core.fmt.Formatter` helpers (`write_fmt`, `debug_*_finish`) to
  `ok (.Ok (), f)`; `Display` specifications on `ColorError`, `HyperlinkFormat`,
  and `HyperlinkFormatError` reflect this stub honestly while documenting exact
  Rust formatting templates.

## Active External & Opaque Record Bindings (One Record Per Closed `Prop`)

External crate boundaries:
- `GrepPrinterCoreContract` (`ext-grep_printer-core`)
- `GrepPrinterAllocContract` (`ext-grep_printer-alloc`)
- `GrepPrinterStdContract` (`ext-grep_printer-std`)
- `GrepPrinterTermcolorContract` (`ext-grep_printer-termcolor`)
- `GrepPrinterBstrContract` (`ext-grep_printer-bstr`)
- `GrepPrinterU32Contract` (`ext-grep_printer-U32`)
- `GrepPrinterCharContract` (`ext-grep_printer-Char`)
- `GrepPrinterStrContract` (`ext-grep_printer-Str`)
- `GrepPrinterSliceContract` (`ext-grep_printer-Slice`)
- `GrepPrinterShared0TContract` (`ext-grep_printer-Shared0T`)
- `GrepPrinterMutATContract` (`ext-grep_printer-MutAT`)
- `GrepPrinterGrepMatcherContract` (`ext-grep_printer-grep_matcher`)

Active opaque crate-local helpers:
- `GrepPrinterCounterWriteAllContract` (`opaque-050-grep_printer-counter-counter_write_all`)
- `GrepPrinterPathToBytesContract` (`opaque-072-grep_printer-util-path_to_bytes_lossy`)
- `GrepPrinterHyperlinkAliasesContract` (`opaque-076-grep_printer-hyperlink-hyperlink_aliases`)
- `GrepPrinterFindAliasContract` (`opaque-077-grep_printer-hyperlink-find_alias_format`)
- `GrepPrinterFormatAliasNamesContract` (`opaque-078-grep_printer-hyperlink-format_alias_names`)
- `GrepPrinterLogCanonErrContract` (`opaque-079-grep_printer-hyperlink-log_canon_err`)
- `GrepPrinterLogNoLeadingSlashContract` (`opaque-080-grep_printer-hyperlink-log_no_leading_slash`)

Deferred boundaries (only reached by explicitly deferred stateful `Sink`
callbacks, serde serializers, and opaque formatting helpers):
- External: `ext-grep_printer-SliceU8`, `ext-grep_printer-SharedAM`,
  `ext-grep_printer-grep_searcher`.
- Opaque: `opaque-051` through `opaque-071`, `opaque-073` through `opaque-075`,
  and `opaque-081` through `opaque-088`.
-/

namespace Specs.Defs.GrepPrinter

open Aeneas Aeneas.Std Result
open Specs.External Specs.Utf8 Specs.PureCodecs
open grep_printer

/-! ## Short Aliases for Extracted External Types & Primitives -/

abbrev PrinterRes (T E : Type _) := core.result.Result T E

abbrev PrinterColorSpec := termcolor.ColorSpec
abbrev PrinterColor := termcolor.Color
abbrev PrinterParseColorErr := termcolor.ParseColorError
abbrev PrinterHyperlinkSpec := termcolor.HyperlinkSpec
abbrev PrinterNoColor (W : Type _) := termcolor.NoColor W
open grep_printer.core.io.write in
abbrev PrinterWrite (W : Type _) := Write W
abbrev PrinterWriteColor (W : Type _) := termcolor.WriteColor W
open grep_printer.grep_matcher in
abbrev PrinterMatcher (M C E : Type _) := Matcher M C E
open grep_printer.grep_matcher in
abbrev PrinterMatch := Match
abbrev PrinterCounterWriter (W : Type _) := counter.CounterWriter W
open grep_printer.core.cell in
abbrev PrinterRefCell (T : Type _) := RefCell T
open grep_printer.core.cell.once in
abbrev PrinterOnceCell (T : Type _) := OnceCell T
open grep_printer.alloc.sync in
abbrev PrinterArc (T : Type _) := Arc T
open grep_printer.core.time in
abbrev PrinterDuration := Duration
open grep_printer.std.time in
abbrev PrinterInstant := Instant
open grep_printer.std.path in
abbrev PrinterPathT := Path
open grep_printer.std.path in
abbrev PrinterPathBuf := PathBuf
open grep_printer.std.ffi.os_str in
abbrev PrinterOsStr := OsStr
open grep_printer.core.io in
abbrev PrinterIoErr := error.Error
abbrev PrinterStats := stats.Stats
open Aeneas.Std.core.convert in
abbrev PrinterAsRefPath (P : Type _) := AsRef P PrinterPathT
abbrev PrinterCowBytes := alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)

open Aeneas.Std.core.str.iter in
/-- Short alias for `core.str.iter.Chars`. -/
abbrev StrChars := Chars

open Aeneas.Std.core.str.iter in
/-- Short alias for imported `Aeneas.Std.StringIter`'s `IteratorChars.next`. -/
noncomputable abbrev strCharsNext := IteratorChars.next

open grep_printer.color.UserColorSpec.Insts in
noncomputable abbrev userColorFromStr := CoreStrTraitsFromStrColorError.from_str

open grep_printer.color.ColorSpecs.Insts in
noncomputable abbrev colorSpecsDefault := CoreDefaultDefault.default

open grep_printer.color.ColorSpecs.Insts in
noncomputable abbrev colorSpecsClone := CoreCloneClone.clone

open grep_printer.color.ColorError.Insts in
noncomputable abbrev colorErrorFmt := CoreFmtDisplay.fmt

open grep_printer.hyperlink.HyperlinkEnvironment.Insts in
noncomputable abbrev hEnvDefault := CoreDefaultDefault.default

open grep_printer.hyperlink.HyperlinkFormat.Insts in
noncomputable abbrev hFormatDefault := CoreDefaultDefault.default

open grep_printer.hyperlink.HyperlinkConfig.Insts in
noncomputable abbrev hConfigDefault := CoreDefaultDefault.default

open grep_printer.hyperlink.HyperlinkConfig.Insts in
noncomputable abbrev hConfigClone := CoreCloneClone.clone

open grep_printer.hyperlink.HyperlinkFormat.Insts in
noncomputable abbrev hFormatFromStr := CoreStrTraitsFromStrHyperlinkFormatError.from_str

open grep_printer.hyperlink.HyperlinkFormat.Insts in
noncomputable abbrev hFormatFmt := CoreFmtDisplay.fmt

open grep_printer.hyperlink.HyperlinkFormatError.Insts in
noncomputable abbrev hFormatErrorFmt := CoreFmtDisplay.fmt

open grep_printer.stats.Stats.Insts in
noncomputable abbrev statsDefault := CoreDefaultDefault.default

open grep_printer.stats.Stats.Insts in
noncomputable abbrev statsClone := CoreCloneClone.clone

open grep_printer.stats.Stats.Insts in
noncomputable abbrev statsEq := CoreCmpPartialEqStats.eq

open grep_printer.stats.Stats.Insts in
noncomputable abbrev statsAddRef := CoreOpsArithAddSharedAStatsStats.add

open grep_printer.stats.Stats.Insts in
noncomputable abbrev statsAdd := CoreOpsArithAddStatsStats.add

open grep_printer.stats.Stats.Insts in
noncomputable abbrev statsAddAssignRef := CoreOpsArithAddAssignSharedAStats.add_assign

open grep_printer.stats.Stats.Insts in
noncomputable abbrev statsAddAssign := CoreOpsArithAddAssignStats.add_assign

open grep_printer.counter.CounterWriter.Insts in
noncomputable abbrev counterWrite {W : Type _} := CoreIoWriteWrite.write (W := W)

open grep_printer.counter.CounterWriter.Insts in
noncomputable abbrev counterFlush {W : Type _} := CoreIoWriteWrite.flush (W := W)

open grep_printer.counter.CounterWriter.Insts in
noncomputable abbrev counterWriteAll {W : Type _} := CoreIoWriteWrite.write_all (W := W)

/-- Summary modes that require collecting `Stats` even when `config.stats = false`. -/
def summaryKindRequiresStats : summary.SummaryKind → Bool
  | .CountMatches => true
  | _ => false

/-- Summary modes that invert match polarity (`PathWithoutMatch`, `QuietWithoutMatch`). -/
def summaryKindInvertsMatch : summary.SummaryKind → Bool
  | .PathWithoutMatch | .QuietWithoutMatch => true
  | _ => false

/-- Summary modes that require path tracking even when `config.path = false`. -/
def summaryKindRequiresPath : summary.SummaryKind → Bool
  | .PathWithMatch | .PathWithoutMatch => true
  | _ => false

/-! ## Shared UTF-8, Representability & Generic Helpers -/

/-- Alias for canonical RFC 3629 UTF-8 validity (`Specs.Utf8.ValidUtf8Bytes`). -/
abbrev IsValidUtf8 := Specs.Utf8.ValidUtf8Bytes

/-- Alias for canonical UTF-8 character boundary predicate (`Specs.Utf8.IsUtf8CharBoundary`). -/
abbrev IsUtf8CharBoundary := Specs.Utf8.IsUtf8CharBoundary

/-- Representability of a Lean `String` within Rust's `isize::MAX` byte ceiling. -/
def StringRepresentable (s : String) : Prop :=
  (stringUtf8Bytes s).length ≤ Isize.max.toNat

/-- `StringRepresentable` implies `Specs.Utf8.StringFitsUsize`. -/
theorem stringRepresentable_fits_usize (s : String) (h : StringRepresentable s) :
    StringFitsUsize s :=
  Nat.le_trans h isize_max_toNat_le_usize_max

/-- Element-count ceiling for Rust `Vec<(usize, usize)>`:
`isize::MAX / (2 * size_of::<usize>())`. -/
def usizePairVecCap : Nat :=
  Isize.max.toNat / (System.Platform.numBits / 4)

/-- Thin adapter over `Specs.Utf8.decodeUtf8HeadChar` and
`Specs.Utf8.utf8InvalidSubpartLen` matching `bstr::utf8::decode`: returns
`(none, 0)` on `[]`, `(some c, n)` on a valid leading scalar, and `(none, k)`
with maximal invalid subpart width `1 ≤ k ≤ 3` on malformed input. -/
def decodeUtf8Step (bs : List Std.U8) : Option Char × Nat :=
  match bs with
  | [] => (none, 0)
  | _ =>
    match decodeUtf8HeadChar bs with
    | some (c, n) => (some c, n)
    | none => (none, utf8InvalidSubpartLen bs)

/-- `utf8InvalidSubpartLen` consumes `1..bs.length` bytes on any non-empty input. -/
theorem utf8InvalidSubpartLen_pos_le :
    ∀ (bs : List Std.U8), bs ≠ [] →
      1 ≤ utf8InvalidSubpartLen bs ∧ utf8InvalidSubpartLen bs ≤ bs.length := by
  intro bs hne
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 rest =>
    have h1 : ∀ (c : Bool), (1 ≤ (if c then 2 else 1) ∧ (if c then 2 else 1) ≤ 2) := by
      intro c; cases c <;> simp
    have h2 : ∀ (c1 c2 : Bool),
        (1 ≤ (if c1 then 3 else if c2 then 2 else 1) ∧
         (if c1 then 3 else if c2 then 2 else 1) ≤ 3) := by
      intro c1 c2; cases c1 <;> cases c2 <;> simp
    simp only [utf8InvalidSubpartLen, List.length_cons]
    by_cases e224 : b0.val = 224
    · simp only [e224, ↓reduceIte]
      cases rest with
      | nil => simp
      | cons b1 r1 =>
        have hb := h1 (decide (160 ≤ b1.val) && decide (b1.val ≤ 191))
        simp only [List.length_cons]
        scalar_tac
    · simp only [e224, ↓reduceIte]
      by_cases e3 : ((decide (225 ≤ b0.val) && decide (b0.val ≤ 236)) ||
          (decide (238 ≤ b0.val) && decide (b0.val ≤ 239))) = true
      · simp only [e3, ↓reduceIte]
        cases rest with
        | nil => simp
        | cons b1 r1 =>
          have hb := h1 (isUtf8ContByte b1)
          simp only [List.length_cons]
          scalar_tac
      · simp only [e3, Bool.false_eq_true, ↓reduceIte]
        by_cases e237 : b0.val = 237
        · simp only [e237, ↓reduceIte]
          cases rest with
          | nil => simp
          | cons b1 r1 =>
            have hb := h1 (decide (128 ≤ b1.val) && decide (b1.val ≤ 159))
            simp only [List.length_cons]
            scalar_tac
        · simp only [e237, ↓reduceIte]
          by_cases e240 : b0.val = 240
          · simp only [e240, ↓reduceIte]
            cases rest with
            | nil => simp
            | cons b1 r1 =>
              cases r1 with
              | nil =>
                have hb := h1 (decide (144 ≤ b1.val) && decide (b1.val ≤ 191))
                simp only [List.length_cons, List.length_nil]
                scalar_tac
              | cons b2 r2 =>
                let c2 := decide (144 ≤ b1.val) && decide (b1.val ≤ 191)
                have hb := h2 (c2 && isUtf8ContByte b2) c2
                simp only [List.length_cons]
                scalar_tac
          · simp only [e240, ↓reduceIte]
            by_cases e4 : (decide (241 ≤ b0.val) && decide (b0.val ≤ 243)) = true
            · simp only [e4, ↓reduceIte]
              cases rest with
              | nil => simp
              | cons b1 r1 =>
                cases r1 with
                | nil =>
                  have hb := h1 (isUtf8ContByte b1)
                  simp only [List.length_cons, List.length_nil]
                  scalar_tac
                | cons b2 r2 =>
                  have hb := h2 (isUtf8ContByte b1 && isUtf8ContByte b2) (isUtf8ContByte b1)
                  simp only [List.length_cons]
                  scalar_tac
            · simp only [e4, Bool.false_eq_true, ↓reduceIte]
              by_cases e244 : b0.val = 244
              · simp only [e244, ↓reduceIte]
                cases rest with
                | nil => simp
                | cons b1 r1 =>
                  cases r1 with
                  | nil =>
                    have hb := h1 (decide (128 ≤ b1.val) && decide (b1.val ≤ 143))
                    simp only [List.length_cons, List.length_nil]
                    scalar_tac
                  | cons b2 r2 =>
                    let c2 := decide (128 ≤ b1.val) && decide (b1.val ≤ 143)
                    have hb := h2 (c2 && isUtf8ContByte b2) c2
                    simp only [List.length_cons]
                    scalar_tac
              · simp only [e244, ↓reduceIte]
                scalar_tac

/-- `decodeUtf8Step` consumes at least 1 and at most `bs.length` bytes on any
non-empty input. -/
theorem decodeUtf8Step_pos_le (bs : List Std.U8) (hne : bs ≠ []) :
    1 ≤ (decodeUtf8Step bs).2 ∧ (decodeUtf8Step bs).2 ≤ bs.length := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 rest =>
    unfold decodeUtf8Step
    cases h : decodeUtf8HeadChar (b0 :: rest) with
    | some cn =>
      rcases cn with ⟨c, n⟩
      have hspec := decodeUtf8HeadChar_spec (b0 :: rest) c n h
      exact ⟨hspec.1, hspec.2.1⟩
    | none =>
      exact utf8InvalidSubpartLen_pos_le (b0 :: rest) (List.cons_ne_nil _ _)

/-- Delimiter byte splitter delegating directly to Lean's `List.splitOnP`. -/
def splitByteOn (delim : Std.U8) (bs : List Std.U8) : List (List Std.U8) :=
  bs.splitOnP (fun b => b == delim)

/-- Pure byte projection of `Cow<[u8], Vec<u8>>`. -/
def cowBytesOf (c : PrinterCowBytes) : List Std.U8 :=
  match c with
  | .Borrowed s => s.val
  | .Owned v => v.val

/-- Shared Aeneas `core::fmt::Formatter` stub postcondition: formatter helpers
always return `(.Ok (), f)` leaving the erased formatter state unchanged. -/
def printerAeneasFmtStubPost (f : core.fmt.Formatter)
    (res : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) : Prop :=
  res.1 = .Ok () ∧ res.2 = f

/-- Shared postcondition for builder setter methods returning `(out, back)` with
identity write-back (`fun b' => b'`). -/
def builderSetterPost {B C : Type _} (getCfg : B → C) (expected : C)
    (out : B) (back : B → B) : Prop :=
  getCfg out = expected ∧ ∀ (b' : B), back b' = b'

/-- Shared postcondition for Arc-backed builder setters returning `(out, back)`
with identity write-back and an updated Arc payload observed via `arcVal`. -/
def arcBuilderSetterPost {B C T : Type _} (getCfg : B → C)
    (getField : C → PrinterArc T) (withField : PrinterArc T → C)
    (arcVal : PrinterArc T → T) (expected : T)
    (out : B) (back : B → B) : Prop :=
  arcVal (getField (getCfg out)) = expected ∧
  getCfg out = withField (getField (getCfg out)) ∧
  ∀ (b' : B), back b' = b'

/-- Shared checked-arithmetic bound for `CounterWriter::total_count`. -/
def CounterTotalFits {W : Type _} (cw : PrinterCounterWriter W) : Prop :=
  cw.total_count.val + cw.count.val ≤ U64.max

/-- Shared positivity predicate for `has_written` across `JSON`, `Standard`, and `Summary`. -/
def CounterHasWrittenBool {W : Type _} (cw : PrinterCounterWriter W) : Bool :=
  decide (cw.total_count.val + cw.count.val > 0)

/-! ## Pure Color Specification & `termcolor 1.4.1` Parsing Models -/

/-- Complete 9-field mathematical view of `termcolor::ColorSpec` (pinned
`termcolor 1.4.1`), including `dimmed`, `strikethrough`, and `reset`
(which defaults to `true`, is preserved by `clear()`, and is ignored by
`is_none()`). -/
structure ColorSpecView where
  fg : Option PrinterColor := none
  bg : Option PrinterColor := none
  bold : Bool := false
  intense : Bool := false
  underline : Bool := false
  dimmed : Bool := false
  italic : Bool := false
  reset : Bool := true
  strikethrough : Bool := false

/-- Exact `termcolor::ColorSpec::is_none` over all eight color/style fields
(ignoring `reset`, matching `termcolor-1.4.1/src/lib.rs:2010-2019`). -/
def ColorSpecView.isNone (c : ColorSpecView) : Bool :=
  c.fg.isNone && c.bg.isNone && !c.bold && !c.underline &&
  !c.dimmed && !c.italic && !c.intense && !c.strikethrough

/-- Exact `termcolor::ColorSpec::clear` (clears all eight color/style fields
while preserving `reset`, matching `termcolor-1.4.1/src/lib.rs:2022-2031`). -/
def ColorSpecView.clear (c : ColorSpecView) : ColorSpecView :=
  { c with
    fg := none, bg := none, bold := false, intense := false,
    underline := false, dimmed := false, italic := false, strikethrough := false }

/-- Five-slot mathematical view of `grep_printer::color::ColorSpecs`. -/
structure ColorSpecsView where
  path : ColorSpecView := {}
  line : ColorSpecView := {}
  column : ColorSpecView := {}
  matched : ColorSpecView := {}
  highlight : ColorSpecView := {}

/-- Lift a `ColorSpec` view across all five slots of `color.ColorSpecs`. -/
def colorSpecsViewOf (colorView : PrinterColorSpec → ColorSpecView)
    (cs : color.ColorSpecs) : ColorSpecsView :=
  { path := colorView cs.path
    line := colorView cs.line
    column := colorView cs.column
    matched := colorView cs.matched
    highlight := colorView cs.highlight }

/-- Exact pure semantics of `SpecValue::merge_into` (`crates/printer/src/color.rs:272-308`). -/
def applySpecValue (v : color.SpecValue) (c : ColorSpecView) : ColorSpecView :=
  match v with
  | .None => c.clear
  | .Fg col => { c with fg := some col }
  | .Bg col => { c with bg := some col }
  | .Style .Bold => { c with bold := true }
  | .Style .NoBold => { c with bold := false }
  | .Style .Intense => { c with intense := true }
  | .Style .NoIntense => { c with intense := false }
  | .Style .Underline => { c with underline := true }
  | .Style .NoUnderline => { c with underline := false }
  | .Style .Italic => { c with italic := true }
  | .Style .NoItalic => { c with italic := false }

/-- Apply one `UserColorSpec` to the targeted slot of `ColorSpecsView`. -/
def applyUserColorSpec (spec : color.UserColorSpec) (cs : ColorSpecsView) : ColorSpecsView :=
  match spec.ty with
  | .Path => { cs with path := applySpecValue spec.value cs.path }
  | .Line => { cs with line := applySpecValue spec.value cs.line }
  | .Column => { cs with column := applySpecValue spec.value cs.column }
  | .Match => { cs with matched := applySpecValue spec.value cs.matched }
  | .Highlight => { cs with highlight := applySpecValue spec.value cs.highlight }

/-- Left-to-right fold of `UserColorSpec` values onto empty `ColorSpecsView`. -/
def applyUserColorSpecs (specs : List color.UserColorSpec) : ColorSpecsView :=
  specs.foldl (fun acc s => applyUserColorSpec s acc) {}

/-- Expected Unix default colored specification list (`default_color_specs()`). -/
def unixDefaultColorSpecs : List color.UserColorSpec :=
  [ { ty := .Path, value := .Fg .Magenta }
  , { ty := .Line, value := .Fg .Green }
  , { ty := .Match, value := .Fg .Red }
  , { ty := .Match, value := .Style .Bold } ]

/-- Expected Unix `ColorSpecs::default_with_color()` five-slot view. -/
def unixDefaultColorSpecsView : ColorSpecsView :=
  applyUserColorSpecs unixDefaultColorSpecs

/-- Exact Unicode 18.0.0 lowercase projection onto ASCII lowercase keywords
(verified exhaustively against `rustc 1.101.0` over `0x0000..=0x10FFFF`: the
only non-ASCII scalar whose `char::to_lowercase` is an ASCII lowercase letter
is Kelvin sign `U+212A` `'K'` → `'k'`). -/
def unicodeLowerKeywordChar (c : Char) : Char :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32)
  else if c.toNat = 0x212A then 'k'
  else c

/-- Apply `unicodeLowerKeywordChar` to every scalar of a Lean `String`. -/
def unicodeLowerKeywordStr (s : String) : String :=
  String.ofList (s.toList.map unicodeLowerKeywordChar)

/-- Whether every character of `kw` is an ASCII lowercase letter (`'a'..'z'`). -/
def isAsciiLowerKeyword (kw : String) : Prop :=
  ∀ c ∈ kw.toList, 97 ≤ c.toNat ∧ c.toNat ≤ 122

/-- Parse a non-empty list of ASCII decimal digits as `u8` (`0..=255`). -/
def parseDecU8Digits (bs : List Std.U8) : Option Std.U8 :=
  match bs with
  | [] => none
  | _ =>
    match bs.foldlM
        (fun acc b =>
          if 48 ≤ b.val ∧ b.val ≤ 57 then
            let n := acc * 10 + (b.val - 48)
            if n ≤ 255 then some n else none
          else none) 0 with
    | some n =>
      if h : n < 256 then some (UScalar.ofNatCore n (by scalar_tac)) else none
    | none => none

/-- Parse a non-empty list of ASCII hex digits as `u8` (`0..=255`). -/
def parseHexU8Digits (bs : List Std.U8) : Option Std.U8 :=
  match bs with
  | [] => none
  | _ =>
    match bs.foldlM
        (fun acc b =>
          let d : Option Nat :=
            if 48 ≤ b.val ∧ b.val ≤ 57 then some (b.val - 48)
            else if 65 ≤ b.val ∧ b.val ≤ 70 then some (b.val - 55)
            else if 97 ≤ b.val ∧ b.val ≤ 102 then some (b.val - 87)
            else none
          match d with
          | none => none
          | some dv =>
            let n := acc * 16 + dv
            if n ≤ 255 then some n else none) 0 with
    | some n =>
      if h : n < 256 then some (UScalar.ofNatCore n (by scalar_tac)) else none
    | none => none

/-- Strip at most one leading ASCII `'+'` (`43#u8`), matching Rust's
`u8::from_str_radix` sign handling. -/
def stripOptionalPlus (bs : List Std.U8) : List Std.U8 :=
  match bs with
  | b :: rest => if b.val = 43 then rest else bs
  | [] => []

/-- Exact model of pinned `termcolor 1.4.1`'s `parse_number` for one bounded
numeric color component: `"0x"` selects base 16 on the suffix (which accepts an
optional leading `'+'`, e.g., `"0x+ff"` → `255`); otherwise base 10 with an
optional leading `'+'` (e.g., `"+1"` → `1`). -/
def parseU8DecOrHex (bs : List Std.U8) : Option Std.U8 :=
  match bs with
  | b0 :: b1 :: rest =>
    if b0.val = 48 ∧ b1.val = 120 then parseHexU8Digits (stripOptionalPlus rest)
    else parseDecU8Digits (stripOptionalPlus bs)
  | _ => parseDecU8Digits (stripOptionalPlus bs)

/-- Whether a character is an ASCII hexadecimal digit (`char::is_digit(16)`). -/
def isAsciiHexChar (c : Char) : Bool :=
  (48 ≤ c.toNat && c.toNat ≤ 57) ||
  (65 ≤ c.toNat && c.toNat ≤ 70) ||
  (97 ≤ c.toNat && c.toNat ≤ 102)

/-- Exact `termcolor::Color::from_str` (`termcolor-1.4.1/src/lib.rs:2135-2266`)
for a valid UTF-8 input string, matching Unicode lowercasing on named colors
and `u8::from_str_radix` (including optional `'+'`) on ANSI-256 and RGB triples. -/
def parseTermcolorColorVal (s : String) : Option PrinterColor :=
  match unicodeLowerKeywordStr s with
  | "black" => some .Black
  | "blue" => some .Blue
  | "green" => some .Green
  | "red" => some .Red
  | "cyan" => some .Cyan
  | "magenta" => some .Magenta
  | "yellow" => some .Yellow
  | "white" => some .White
  | _ =>
    match splitByteOn 44#u8 (stringUtf8Bytes s) with
    | [single] => (parseU8DecOrHex single).map .Ansi256
    | [rBs, gBs, bBs] =>
      match parseU8DecOrHex rBs, parseU8DecOrHex gBs, parseU8DecOrHex bBs with
      | some r, some g, some b => some (.Rgb r g b)
      | _, _, _ => none
    | _ => none

/-- Exact `Display` message produced by `termcolor 1.4.1`'s `ParseColorError`
when `parseTermcolorColorVal s = none` (`termcolor-1.4.1/src/lib.rs:2221-2244`). -/
def termcolorParseErrorMsg (s : String) : String :=
  let codes := splitByteOn 44#u8 (stringUtf8Bytes s)
  if codes.length = 1 then
    if s.toList.all isAsciiHexChar then
      "unrecognized ansi256 color number, should be '[0-255]' (or a hex number), but is '" ++
        s ++ "'"
    else
      "unrecognized color name '" ++ s ++
        "'. Choose from: black, blue, green, red, cyan, magenta, yellow, white"
  else
    "unrecognized RGB color triple, should be '[0-255],[0-255],[0-255]' " ++
      "(or a hex triple), but is '" ++ s ++ "'"

/-- Exact model of `OutType::from_str` (`crates/printer/src/color.rs:354-363`). -/
def parseOutTypeStr (s : String) : Option color.OutType :=
  match unicodeLowerKeywordStr s with
  | "path" => some .Path
  | "line" => some .Line
  | "column" => some .Column
  | "match" => some .Match
  | "highlight" => some .Highlight
  | _ => none

/-- Exact model of `SpecType::from_str` (`crates/printer/src/color.rs:369-377`). -/
def parseSpecTypeStr (s : String) : Option color.SpecType :=
  match unicodeLowerKeywordStr s with
  | "fg" => some .Fg
  | "bg" => some .Bg
  | "style" => some .Style
  | "none" => some .None
  | _ => none

/-- Exact model of `Style::from_str` (`crates/printer/src/color.rs:383-395`). -/
def parseStyleStr (s : String) : Option color.Style :=
  match unicodeLowerKeywordStr s with
  | "bold" => some .Bold
  | "nobold" => some .NoBold
  | "intense" => some .Intense
  | "nointense" => some .NoIntense
  | "underline" => some .Underline
  | "nounderline" => some .NoUnderline
  | "italic" => some .Italic
  | "noitalic" => some .NoItalic
  | _ => none

/-- Exact model of `UserColorSpec::from_str` (`crates/printer/src/color.rs:314-348`)
on a valid UTF-8 string `orig`. Accepts 2 or 3 colon-separated fields; when the
second field is `none`, any optional third field is ignored and `SpecValue.None`
is returned. -/
def parseUserColorSpecStr (orig : String) :
    core.result.Result color.UserColorSpec color.ColorError :=
  let pieces := (splitByteOn 58#u8 (stringUtf8Bytes orig)).map
    (fun seg => match decodeUtf8Chars seg with
      | some cs => String.ofList cs
      | none => "")
  match pieces with
  | [p0, p1] =>
    match parseOutTypeStr p0 with
    | none => .Err (.UnrecognizedOutType p0)
    | some ty =>
      match parseSpecTypeStr p1 with
      | none => .Err (.UnrecognizedSpecType p1)
      | some .None => .Ok { ty := ty, value := .None }
      | some _ => .Err (.InvalidFormat orig)
  | [p0, p1, p2] =>
    match parseOutTypeStr p0 with
    | none => .Err (.UnrecognizedOutType p0)
    | some ty =>
      match parseSpecTypeStr p1 with
      | none => .Err (.UnrecognizedSpecType p1)
      | some .None => .Ok { ty := ty, value := .None }
      | some .Fg =>
        match parseTermcolorColorVal p2 with
        | some col => .Ok { ty := ty, value := .Fg col }
        | none => .Err (.UnrecognizedColor p2 (termcolorParseErrorMsg p2))
      | some .Bg =>
        match parseTermcolorColorVal p2 with
        | some col => .Ok { ty := ty, value := .Bg col }
        | none => .Err (.UnrecognizedColor p2 (termcolorParseErrorMsg p2))
      | some .Style =>
        match parseStyleStr p2 with
        | some st => .Ok { ty := ty, value := .Style st }
        | none => .Err (.UnrecognizedStyle p2)
  | _ => .Err (.InvalidFormat orig)

/-! ## Pure Path Escaping, Percent-Encoding & Hyperlink Interpolation Models -/

/-- Pure model of `PrinterPath::with_separator`: replaces every Unix `'/'` (`47#u8`)
byte with `sep` when `sep = some s`. -/
def replaceSeparatorBytes (sep : Option Std.U8) (bs : List Std.U8) : List Std.U8 :=
  match sep with
  | none => bs
  | some s => bs.map (fun b => if b = 47#u8 then s else b)

/-- Display bytes emitted for a path with optional separator replacement and
control-character escaping (reusing `Specs.PureCodecs.replaceControlsBytes`). -/
def printerPathDisplayBytes (sep : Option Std.U8) (escape : Bool) (raw : List Std.U8) :
    List Std.U8 :=
  let sepBytes := replaceSeparatorBytes sep raw
  if escape then replaceControlsBytes sepBytes else sepBytes

/-- Complete `PrinterPath` initialization postcondition constraining BOTH
`pp.bytes` and `pp.escaped` (ensuring `as_display_bytes` agrees with
`printerPathDisplayBytes`). -/
def PrinterPathInitPost (sep : Option Std.U8) (escape : Bool) (raw : List Std.U8)
    (pp : util.PrinterPath) : Prop :=
  let sepBytes := replaceSeparatorBytes sep raw
  let dispBytes := replaceControlsBytes sepBytes
  cowBytesOf pp.bytes = sepBytes ∧
  match pp.escaped with
  | none => escape = false ∨ dispBytes = sepBytes
  | some v => escape = true ∧ dispBytes ≠ sepBytes ∧ v.val = dispBytes

/-- Upper-case ASCII hexadecimal digit byte for nibble `n < 16`. -/
def hexDigitByte (n : Nat) : Std.U8 :=
  if h : n < 10 then UScalar.ofNatCore (48 + n) (by scalar_tac)
  else if h2 : n < 16 then UScalar.ofNatCore (55 + n) (by scalar_tac)
  else 48#u8

/-- Percent-encode a single byte as `%XX` (`HyperlinkPath::encode::percent_encode`). -/
def percentEncodeByte (b : Std.U8) : List Std.U8 :=
  [37#u8, hexDigitByte (b.val / 16), hexDigitByte (b.val % 16)]

/-- Whether a 1-byte ASCII byte is left unencoded by `HyperlinkPath::encode`
(`0-9`, `A-Z`, `a-z`, `/`, `:`, `-`, `.`, `_`, `~`). -/
def isHyperlinkPathUnencodedAscii (b : Std.U8) : Bool :=
  (48 ≤ b.val && b.val ≤ 57) ||
  (65 ≤ b.val && b.val ≤ 90) ||
  (97 ≤ b.val && b.val ≤ 122) ||
  b = 47#u8 || b = 58#u8 || b = 45#u8 || b = 46#u8 || b = 95#u8 || b = 126#u8

/-- Exact pure model of `HyperlinkPath::encode` (`crates/printer/src/hyperlink/mod.rs:901-945`). -/
def percentEncodePathBytes (bs : List Std.U8) : List Std.U8 :=
  go bs.length bs
where
  go : Nat → List Std.U8 → List Std.U8
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, cur =>
    let (chOpt, size) := decodeUtf8Step cur
    let step := if size = 0 then 1 else size
    let chunk := cur.take step
    let emitted :=
      match chOpt with
      | none => chunk.flatMap percentEncodeByte
      | some ch =>
        if size = 1 then
          match chunk with
          | [b] => if isHyperlinkPathUnencodedAscii b then [b] else percentEncodeByte b
          | _ => chunk.flatMap percentEncodeByte
        else
          if 128 ≤ ch.toNat ∧ ch.toNat ≤ 159 then chunk.flatMap percentEncodeByte
          else chunk
    emitted ++ go fuel (cur.drop step)

/-- Exact ASCII decimal encoding of a `Nat` (matching `util::DecimalFormatter`). -/
def decimalNatBytes (n : Nat) : List Std.U8 :=
  go 21 n []
where
  go : Nat → Nat → List Std.U8 → List Std.U8
  | 0, _, acc => acc
  | fuel + 1, m, acc =>
    let d : Std.U8 := UScalar.ofNatCore (48 + m % 10) (by scalar_tac)
    let q := m / 10
    if q = 0 then d :: acc else go fuel q (d :: acc)

/-- Pure model of `Part::interpolate_to` (`crates/printer/src/hyperlink/mod.rs:535-559`). -/
def interpolatePartBytes (env : hyperlink.HyperlinkEnvironment)
    (hp : List Std.U8) (line col : Option Std.U64) (p : hyperlink.Part) : List Std.U8 :=
  match p with
  | .Text v => v.val
  | .Host =>
    match env.host with
    | none => []
    | some s => stringUtf8Bytes s
  | .WSLPrefix =>
    match env.wsl_prefix with
    | none => []
    | some s => stringUtf8Bytes s
  | .Path => hp
  | .Line => decimalNatBytes (line.getD 1#u64).val
  | .Column => decimalNatBytes (col.getD 1#u64).val

/-- Pure model of `hyperlink::interpolate_parts`. -/
def interpolatePartsBytes (parts : List hyperlink.Part)
    (env : hyperlink.HyperlinkEnvironment) (hp : List Std.U8)
    (line col : Option Std.U64) : List Std.U8 :=
  parts.flatMap (interpolatePartBytes env hp line col)

/-! ## Hyperlink Aliases (Bridged Directly to Extracted `HYPERLINK_PATTERN_ALIASES`) -/

/-- Exact specification record for one `HyperlinkAlias` entry. -/
structure HyperlinkAliasEntry where
  aliasName : String
  description : String
  format : String
  displayPriority : Option Std.I16
  deriving DecidableEq, Repr

/-- Projection of a `HyperlinkAliasEntry` to its byte/priority tuple. -/
def HyperlinkAliasEntry.toTuple (e : HyperlinkAliasEntry) :
    List Std.U8 × List Std.U8 × List Std.U8 × Option Std.I16 :=
  (stringUtf8Bytes e.aliasName, stringUtf8Bytes e.description,
    stringUtf8Bytes e.format, e.displayPriority)

/-- Projection of an extracted `hyperlink.HyperlinkAlias` to its byte/priority tuple. -/
def extractedAliasToTuple (a : hyperlink.HyperlinkAlias) :
    List Std.U8 × List Std.U8 × List Std.U8 × Option Std.I16 :=
  (a.«name».val, a.description.val, a.format.val, a.display_priority)

/-- The 12 Unix built-in hyperlink aliases (matching `crates/printer/src/hyperlink/aliases.rs`). -/
def unixHyperlinkAliases : List HyperlinkAliasEntry :=
  [ { aliasName := "cursor", description := "Cursor scheme (cursor://)",
      format := "cursor://file{path}:{line}:{column}", displayPriority := none }
  , { aliasName := "default", description := "RFC 8089 scheme (file://) (platform-aware)",
      format := "file://{host}{path}", displayPriority := some 0#i16 }
  , { aliasName := "file", description := "RFC 8089 scheme (file://) with host",
      format := "file://{host}{path}", displayPriority := none }
  , { aliasName := "grep+", description := "grep+ scheme (grep+://)",
      format := "grep+://{path}:{line}", displayPriority := none }
  , { aliasName := "kitty", description := "kitty-style RFC 8089 scheme (file://) with line number",
      format := "file://{host}{path}#{line}", displayPriority := none }
  , { aliasName := "macvim", description := "MacVim scheme (mvim://)",
      format := "mvim://open?url=file://{path}&line={line}&column={column}",
      displayPriority := none }
  , { aliasName := "none", description := "disable hyperlinks",
      format := "", displayPriority := some 1#i16 }
  , { aliasName := "textmate", description := "TextMate scheme (txmt://)",
      format := "txmt://open?url=file://{path}&line={line}&column={column}",
      displayPriority := none }
  , { aliasName := "vscode", description := "VS Code scheme (vscode://)",
      format := "vscode://file{path}:{line}:{column}", displayPriority := none }
  , { aliasName := "vscode-insiders", description := "VS Code Insiders scheme (vscode-insiders://)",
      format := "vscode-insiders://file{path}:{line}:{column}", displayPriority := none }
  , { aliasName := "vscodium", description := "VSCodium scheme (vscodium://)",
      format := "vscodium://file{path}:{line}:{column}", displayPriority := none }
  , { aliasName := "zed", description := "Zed scheme (zed://)",
      format := "zed://file{path}:{line}:{column}", displayPriority := none } ]

/-- Bytewise lexicographical order on `List Std.U8`. -/
def bytesLt : List Std.U8 → List Std.U8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
    if a.val < b.val then true
    else if a.val > b.val then false
    else bytesLt xs ys

/-- Strictly increasing byte-lexicographical order check. -/
def isStrictlySortedBytes : List (List Std.U8) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => bytesLt x y && isStrictlySortedBytes (y :: rest)

/-- Bridge theorem: the extracted `hyperlink.aliases.HYPERLINK_PATTERN_ALIASES`
computes to a 12-entry slice whose byte fields and display priorities match
`unixHyperlinkAliases` entry-for-entry and whose names are strictly sorted. -/
theorem extracted_hyperlink_pattern_aliases :
    ∃ (sl : Slice hyperlink.HyperlinkAlias),
      hyperlink.aliases.HYPERLINK_PATTERN_ALIASES = ok sl ∧
      sl.val.length = 12 ∧
      sl.val.map extractedAliasToTuple = unixHyperlinkAliases.map HyperlinkAliasEntry.toTuple ∧
      isStrictlySortedBytes (sl.val.map (fun a => a.«name».val)) = true := by
  have hbind : ∀ {α β : Type _} (x : α) (f : α → Result β), (do let a ← ok x; f a) = f x :=
    fun x f => bind_tc_ok x f
  unfold hyperlink.aliases.HYPERLINK_PATTERN_ALIASES
    hyperlink.aliases.alias hyperlink.aliases.prioritized_alias
  repeat rw [hbind]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [Array.val_to_slice, Array.make]
  · rw [Array.val_to_slice, Array.make_val]
    simp only [List.map, extractedAliasToTuple, unixHyperlinkAliases,
      HyperlinkAliasEntry.toTuple, toStr_val_eq_byteArrayToU8List]
    decide +kernel
  · rw [Array.val_to_slice, Array.make_val]
    simp only [List.map, toStr_val_eq_byteArrayToU8List]
    decide +kernel

/-- Look up an alias name directly in an extracted alias list. -/
def findExtractedAliasFormat (aliases : List hyperlink.HyperlinkAlias)
    (aliasName : Str) : Option Str :=
  (aliases.find? (fun a => a.«name».val == aliasName.val)).map (fun a => a.format)

/-- Look up an alias name in `unixHyperlinkAliases` (returning its template string). -/
def lookupHyperlinkAlias (aliasName : String) : Option String :=
  (unixHyperlinkAliases.find? (fun e => e.aliasName == aliasName)).map (fun e => e.format)

/-- Comma-separated display-priority-sorted alias names string (matching
`format_alias_names` in `crates/printer/src/hyperlink/mod.rs`). -/
def formattedAliasNamesStr : String :=
  "default, none, cursor, file, grep+, kitty, macvim, textmate, " ++
    "vscode, vscode-insiders, vscodium, zed"

/-! ## Pure Hyperlink Format Parser Model -/

/-- Pure representation of a parsed `hyperlink.Part`. -/
inductive HyperlinkPartModel where
  | text : List Std.U8 → HyperlinkPartModel
  | host : HyperlinkPartModel
  | wslPrefix : HyperlinkPartModel
  | path : HyperlinkPartModel
  | line : HyperlinkPartModel
  | column : HyperlinkPartModel
  deriving DecidableEq, Repr

/-- Match an extracted `hyperlink.Part` against its pure `HyperlinkPartModel`. -/
def partMatchesModel (p : hyperlink.Part) (m : HyperlinkPartModel) : Prop :=
  match p, m with
  | .Text v, .text bs => v.val = bs
  | .Host, .host => True
  | .WSLPrefix, .wslPrefix => True
  | .Path, .path => True
  | .Line, .line => True
  | .Column, .column => True
  | _, _ => False

/-- Listwise agreement between extracted `hyperlink.Part` values and `HyperlinkPartModel`. -/
def partsMatchModel (ps : List hyperlink.Part) (ms : List HyperlinkPartModel) : Prop :=
  List.Forall₂ partMatchesModel ps ms

/-- Pure parser state mirroring `parse_hyperlink_format::State`. -/
inductive HyperlinkParseState where
  | verbatim
  | verbatimClose
  | openVar
  | inVar
  deriving DecidableEq, Repr

/-- Append UTF-8 bytes of one character to the parts list, coalescing adjacent `text` parts. -/
def appendHyperlinkChar (parts : List HyperlinkPartModel) (ch : Char) :
    List HyperlinkPartModel :=
  let bs := charUtf8Bytes ch
  match parts.reverse with
  | .text prev :: revTail => (revTail.reverse) ++ [.text (prev ++ bs)]
  | _ => parts ++ [.text bs]

/-- Whether a byte is valid in a URL scheme (`[0-9A-Za-z+-.]`). -/
def isValidSchemeByte (b : Std.U8) : Bool :=
  (48 ≤ b.val && b.val ≤ 57) ||
  (65 ≤ b.val && b.val ≤ 90) ||
  (97 ≤ b.val && b.val ≤ 122) ||
  b = 43#u8 || b = 45#u8 || b = 46#u8

/-- Validate leading URL scheme in a parsed parts list (`FormatBuilder::validate_scheme`). -/
def validateHyperlinkScheme (parts : List HyperlinkPartModel) : Bool :=
  match parts with
  | .text bs :: _ =>
    match findByteIdx 58#u8 bs with
    | none => false
    | some colon => colon > 0 && (bs.take colon).all isValidSchemeByte
  | _ => false

/-- Validate a parsed parts list (`FormatBuilder::validate`). -/
def validateHyperlinkParts (parts : List HyperlinkPartModel) :
    core.result.Result (List HyperlinkPartModel × Bool) hyperlink.HyperlinkFormatErrorKind :=
  if parts.isEmpty then
    .Ok ([], false)
  else if parts.all (fun p => match p with | .text _ => true | _ => false) then
    .Err .NoVariables
  else if !parts.contains .path then
    .Err .NoPathVariable
  else if parts.contains .column && !parts.contains .line then
    .Err .NoLineVariable
  else if !validateHyperlinkScheme parts then
    .Err .InvalidScheme
  else
    .Ok (parts, parts.contains .line)

/-- Map variable name string to its `HyperlinkPartModel` or `InvalidVariable`. -/
def parseHyperlinkVar (varName : String) :
    core.result.Result HyperlinkPartModel hyperlink.HyperlinkFormatErrorKind :=
  match varName with
  | "host" => .Ok .host
  | "wslprefix" => .Ok .wslPrefix
  | "path" => .Ok .path
  | "line" => .Ok .line
  | "column" => .Ok .column
  | _ => .Err (.InvalidVariable varName)

/-- Exact state-machine parser for a template character list (`parse_hyperlink_format`). -/
def parseHyperlinkTemplateChars (cs : List Char) :
    core.result.Result (List HyperlinkPartModel × Bool) hyperlink.HyperlinkFormatErrorKind :=
  go cs [] [] .verbatim
where
  go : List Char → List HyperlinkPartModel → List Char → HyperlinkParseState →
      core.result.Result (List HyperlinkPartModel × Bool) hyperlink.HyperlinkFormatErrorKind
  | [], parts, _, .verbatim => validateHyperlinkParts parts
  | [], _, _, .verbatimClose => .Err .InvalidCloseVariable
  | [], _, _, .openVar => .Err .UnclosedVariable
  | [], _, _, .inVar => .Err .UnclosedVariable
  | ch :: rest, parts, nameRev, .verbatim =>
    if ch = '{' then go rest parts nameRev .openVar
    else if ch = '}' then go rest parts nameRev .verbatimClose
    else go rest (appendHyperlinkChar parts ch) nameRev .verbatim
  | ch :: rest, parts, nameRev, .verbatimClose =>
    if ch = '}' then go rest (appendHyperlinkChar parts '}') nameRev .verbatim
    else .Err .InvalidCloseVariable
  | ch :: rest, parts, _, .openVar =>
    if ch = '{' then go rest (appendHyperlinkChar parts '{') [] .verbatim
    else if ch = '}' then
      match parseHyperlinkVar "" with
      | .Ok p => go rest (parts ++ [p]) [] .verbatim
      | .Err k => .Err k
    else go rest parts [ch] .inVar
  | ch :: rest, parts, nameRev, .inVar =>
    if ch = '}' then
      let vname := String.ofList nameRev.reverse
      match parseHyperlinkVar vname with
      | .Ok p => go rest (parts ++ [p]) nameRev .verbatim
      | .Err k => .Err k
    else go rest parts (ch :: nameRev) .inVar

/-- Exact model of `HyperlinkFormat::from_str` (`crates/printer/src/hyperlink/mod.rs:102-175`),
resolving any built-in alias first via `lookupHyperlinkAlias`. -/
def parseHyperlinkFormatStr (input : String) :
    core.result.Result (List HyperlinkPartModel × Bool) hyperlink.HyperlinkFormatErrorKind :=
  let template := (lookupHyperlinkAlias input).getD input
  parseHyperlinkTemplateChars template.toList

/-- Postcondition relating extracted `HyperlinkFormat` / `HyperlinkFormatError`
results to the pure parser `parseHyperlinkTemplateChars`. -/
def HyperlinkParsePost (cs : List Char)
    (res : PrinterRes hyperlink.HyperlinkFormat hyperlink.HyperlinkFormatError) : Prop :=
  match res, parseHyperlinkTemplateChars cs with
  | .Ok hf, .Ok (partsModel, lineDep) =>
    partsMatchModel hf.parts.val partsModel ∧ hf.is_line_dependent = lineDep
  | .Err err, .Err kind => err.kind = kind
  | _, _ => False

/-- Predicate that a `HyperlinkConfig` is disabled (`env = (none, none)` and
empty format `parts = []`, `is_line_dependent = false`). -/
def IsDisabledHyperlinkConfig
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (cfg : hyperlink.HyperlinkConfig) : Prop :=
  let inner := hArcVal cfg
  let fmt := inner.format
  inner.env.host = none ∧
  inner.env.wsl_prefix = none ∧
  fmt.parts.val = [] ∧
  fmt.is_line_dependent = false

/-! ## Duration & Stats Shared Predicates -/

/-- Exact maximum representable Rust `core::time::Duration` in nanoseconds:
`u64::MAX * 1_000_000_000 + 999_999_999`. -/
def durationMaxNanos : Nat :=
  18446744073709551615999999999

/-- Exact arithmetic identity connecting `durationMaxNanos` to `U64.max`. -/
theorem durationMaxNanos_eq : durationMaxNanos = U64.max * 1000000000 + 999999999 := by
  rw [durationMaxNanos, U64.max_eq]

/-- Exact zero-state postcondition for `Stats::default` and `Stats::new`. -/
def StatsZeroPost (nanos : PrinterDuration → Nat) (st : PrinterStats) : Prop :=
  nanos st.elapsed = 0 ∧
  st.searches = 0#u64 ∧
  st.searches_with_match = 0#u64 ∧
  st.bytes_searched = 0#u64 ∧
  st.bytes_printed = 0#u64 ∧
  st.matched_lines = 0#u64 ∧
  st.«matches» = 0#u64

/-- Combined non-overflow bounds for `Stats` addition (`Add` / `AddAssign`). -/
def StatsAddBounds (nanos : PrinterDuration → Nat) (a b : PrinterStats) : Prop :=
  nanos a.elapsed + nanos b.elapsed ≤ durationMaxNanos ∧
  a.searches.val + b.searches.val ≤ U64.max ∧
  a.searches_with_match.val + b.searches_with_match.val ≤ U64.max ∧
  a.bytes_searched.val + b.bytes_searched.val ≤ U64.max ∧
  a.bytes_printed.val + b.bytes_printed.val ≤ U64.max ∧
  a.matched_lines.val + b.matched_lines.val ≤ U64.max ∧
  a.«matches».val + b.«matches».val ≤ U64.max

/-- Combined counter-overflow domain for `Stats` addition (given elapsed fits). -/
def StatsCounterOverflowDomain (a b : PrinterStats) : Prop :=
  U64.max < a.searches.val + b.searches.val ∨
  U64.max < a.searches_with_match.val + b.searches_with_match.val ∨
  U64.max < a.bytes_searched.val + b.bytes_searched.val ∨
  U64.max < a.bytes_printed.val + b.bytes_printed.val ∨
  U64.max < a.matched_lines.val + b.matched_lines.val ∨
  U64.max < a.«matches».val + b.«matches».val

/-- Exact fieldwise sum postcondition for `Stats` addition. -/
def StatsSumPost (nanos : PrinterDuration → Nat) (a b out : PrinterStats) : Prop :=
  nanos out.elapsed = nanos a.elapsed + nanos b.elapsed ∧
  out.searches.val = a.searches.val + b.searches.val ∧
  out.searches_with_match.val = a.searches_with_match.val + b.searches_with_match.val ∧
  out.bytes_searched.val = a.bytes_searched.val + b.bytes_searched.val ∧
  out.bytes_printed.val = a.bytes_printed.val + b.bytes_printed.val ∧
  out.matched_lines.val = a.matched_lines.val + b.matched_lines.val ∧
  out.«matches».val = a.«matches».val + b.«matches».val

/-! ## Parameterized Operational Boundary Models (Shared by Specs & Master Witness) -/

/-- Parameterized operational model of `termcolor::ColorSpec` operations. -/
def ColorSpecOpsModelFor {CS : Type _} (colorView : CS → ColorSpecView)
    (defaultFn : Result CS)
    (cloneFn : CS → Result CS)
    (eqFn : CS → CS → Result Bool)
    (isNoneFn : CS → Result Bool)
    (clearFn : CS → Result CS)
    (setFgFn : CS → Option PrinterColor → Result (CS × (CS → CS)))
    (bgFn : CS → Result (Option PrinterColor))
    (setBgFn : CS → Option PrinterColor → Result (CS × (CS → CS)))
    (setBoldFn : CS → Bool → Result (CS × (CS → CS)))
    (setIntenseFn : CS → Bool → Result (CS × (CS → CS)))
    (setUnderlineFn : CS → Bool → Result (CS × (CS → CS)))
    (setItalicFn : CS → Bool → Result (CS × (CS → CS))) : Prop :=
  defaultFn ⦃ (cs : CS) => colorView cs = {} ⦄ ∧
  (∀ (cs : CS), cloneFn cs ⦃ (cs' : CS) => colorView cs' = colorView cs ⦄) ∧
  (∀ (a b : CS), eqFn a b ⦃ (r : Bool) => r = true ↔ colorView a = colorView b ⦄) ∧
  (∀ (cs : CS), isNoneFn cs ⦃ (b : Bool) => b = (colorView cs).isNone ⦄) ∧
  (∀ (cs : CS), clearFn cs ⦃ (cs' : CS) => colorView cs' = (colorView cs).clear ⦄) ∧
  (∀ (cs : CS) (c : Option PrinterColor),
    setFgFn cs c ⦃ ((cs', back) : CS × (CS → CS)) =>
      colorView cs' = { colorView cs with fg := c } ∧ ∀ (x : CS), back x = x ⦄) ∧
  (∀ (cs : CS), bgFn cs ⦃ (o : Option PrinterColor) => o = (colorView cs).bg ⦄) ∧
  (∀ (cs : CS) (c : Option PrinterColor),
    setBgFn cs c ⦃ ((cs', back) : CS × (CS → CS)) =>
      colorView cs' = { colorView cs with bg := c } ∧ ∀ (x : CS), back x = x ⦄) ∧
  (∀ (cs : CS) (b : Bool),
    setBoldFn cs b ⦃ ((cs', back) : CS × (CS → CS)) =>
      colorView cs' = { colorView cs with bold := b } ∧ ∀ (x : CS), back x = x ⦄) ∧
  (∀ (cs : CS) (b : Bool),
    setIntenseFn cs b ⦃ ((cs', back) : CS × (CS → CS)) =>
      colorView cs' = { colorView cs with intense := b } ∧ ∀ (x : CS), back x = x ⦄) ∧
  (∀ (cs : CS) (b : Bool),
    setUnderlineFn cs b ⦃ ((cs', back) : CS × (CS → CS)) =>
      colorView cs' = { colorView cs with underline := b } ∧ ∀ (x : CS), back x = x ⦄) ∧
  (∀ (cs : CS) (b : Bool),
    setItalicFn cs b ⦃ ((cs', back) : CS × (CS → CS)) =>
      colorView cs' = { colorView cs with italic := b } ∧ ∀ (x : CS), back x = x ⦄)

open termcolor.ColorSpec.Insts in
/-- Extracted specialization of `ColorSpecOpsModelFor` on `PrinterColorSpec`. -/
def ColorSpecOpsContract (colorView : PrinterColorSpec → ColorSpecView) : Prop :=
  ColorSpecOpsModelFor colorView
    CoreDefaultDefault.default
    CoreCloneClone.clone
    CoreCmpPartialEqColorSpec.eq
    termcolor.ColorSpec.is_none
    termcolor.ColorSpec.clear
    termcolor.ColorSpec.set_fg
    termcolor.ColorSpec.bg
    termcolor.ColorSpec.set_bg
    termcolor.ColorSpec.set_bold
    termcolor.ColorSpec.set_intense
    termcolor.ColorSpec.set_underline
    termcolor.ColorSpec.set_italic

/-- Parameterized operational model of `core::cell::RefCell<T>` (for non-overlapping borrows). -/
def RefCellOpsModelFor {T RC RF : Type _} (rcVal : RC → T) (refVal : RF → T)
    (newFn : T → Result RC)
    (intoInnerFn : RC → Result T)
    (borrowFn : RC → Result RF)
    (refDerefFn : RF → Result T)
    (getMutFn : RC → Result (T × (T → RC)))
    (cloneFn : core.clone.Clone T → RC → Result RC) : Prop :=
  (∀ (x : T), newFn x ⦃ (rc : RC) => rcVal rc = x ⦄) ∧
  (∀ (rc : RC), intoInnerFn rc ⦃ (x : T) => x = rcVal rc ⦄) ∧
  (∀ (rc : RC), borrowFn rc ⦃ (rf : RF) => refVal rf = rcVal rc ⦄) ∧
  (∀ (rf : RF), refDerefFn rf ⦃ (x : T) => x = refVal rf ⦄) ∧
  (∀ (rc : RC), getMutFn rc ⦃ ((x, back) : T × (T → RC)) =>
    x = rcVal rc ∧ ∀ (x' : T), rcVal (back x') = x' ⦄) ∧
  (∀ (cInst : core.clone.Clone T) (rc : RC) (x' : T),
    cInst.clone (rcVal rc) ⦃ (y : T) => y = x' ⦄ →
    cloneFn cInst rc ⦃ (rc' : RC) => rcVal rc' = x' ⦄)

open core.cell core.cell.Ref.Insts core.cell.RefCell.Insts in
/-- Extracted specialization of `RefCellOpsModelFor` at type `T`. -/
def RefCellOpsContract {T : Type _} (rcVal : PrinterRefCell T → T) : Prop :=
  ∃ (refVal : Ref T → T),
    RefCellOpsModelFor rcVal refVal
      RefCell.new
      RefCell.into_inner
      RefCell.borrow
      CoreOpsDerefDeref.deref
      RefCell.get_mut
      CoreCloneClone.clone

open core.ops.function in
/-- Parameterized operational model of `core::cell::once::OnceCell<T>`. -/
def OnceCellOpsModelFor {T OC : Type} (ocVal : OC → Option T)
    (newFn : Result OC)
    (getOrInitFn : ∀ {F : Type}, FnOnce F Unit T → OC → F → Result T)
    (cloneFn : core.clone.Clone T → OC → Result OC) : Prop :=
  newFn ⦃ (oc : OC) => ocVal oc = none ⦄ ∧
  (∀ {F : Type} (fnInst : FnOnce F Unit T) (oc : OC) (f : F) (P : T → Prop),
    (match ocVal oc with
     | some v => P v
     | none => fnInst.call_once f () ⦃ (v : T) => P v ⦄) →
    getOrInitFn fnInst oc f ⦃ (v : T) => P v ⦄) ∧
  (∀ (cInst : core.clone.Clone T) (oc : OC),
    (match ocVal oc with
     | none => cloneFn cInst oc ⦃ (oc' : OC) => ocVal oc' = none ⦄
     | some v => ∀ (v' : T), cInst.clone v ⦃ (y : T) => y = v' ⦄ →
       cloneFn cInst oc ⦃ (oc' : OC) => ocVal oc' = some v' ⦄))

open core.cell.once core.cell.once.OnceCell.Insts in
/-- Extracted specialization of `OnceCellOpsModelFor` at `Option HyperlinkPath`. -/
def OnceCellHyperlinkContract
    (ocVal : PrinterOnceCell (Option hyperlink.HyperlinkPath) →
      Option (Option hyperlink.HyperlinkPath)) : Prop :=
  OnceCellOpsModelFor ocVal
    (OnceCell.new (Option hyperlink.HyperlinkPath))
    (fun fnInst => OnceCell.get_or_init fnInst)
    CoreCloneClone.clone

/-- Parameterized operational model of `alloc::sync::Arc<T>`. -/
def ArcOpsModelFor {T A : Type _} (arcVal : A → T)
    (newFn : T → Result A)
    (cloneFn : A → Result A)
    (derefFn : A → Result T)
    (defaultFn : core.default.Default T → Result A)
    (eqFn : core.cmp.PartialEq T T → A → A → Result Bool) : Prop :=
  (∀ (x : T), newFn x ⦃ (a : A) => arcVal a = x ⦄) ∧
  (∀ (a : A), cloneFn a ⦃ (a' : A) => arcVal a' = arcVal a ⦄) ∧
  (∀ (a : A), derefFn a ⦃ (x : T) => x = arcVal a ⦄) ∧
  (∀ (dInst : core.default.Default T) (x : T),
    dInst.default ⦃ (y : T) => y = x ⦄ →
    defaultFn dInst ⦃ (a : A) => arcVal a = x ⦄) ∧
  (∀ (eqInst : core.cmp.PartialEq T T) (a b : A) (r : Bool),
    eqInst.eq (arcVal a) (arcVal b) ⦃ (res : Bool) => res = r ⦄ →
    eqFn eqInst a b ⦃ (res : Bool) => res = r ⦄)

open alloc.sync alloc.sync.Arc.Insts alloc.alloc.Global.Insts in
/-- Extracted specialization of `ArcOpsModelFor` at type `T`. -/
def ArcOpsContract {T : Type _} (arcVal : PrinterArc T → T) : Prop :=
  ArcOpsModelFor arcVal
    Arc.new
    (CoreCloneClone.clone CoreAllocAllocatorClone)
    (CoreOpsDerefDeref.deref alloc.alloc.Global)
    CoreDefaultDefault.default
    (CoreCmpPartialEqArc.eq alloc.alloc.Global)

/-- Parameterized faithful operational model of `core::time::Duration`:
- Bounded (`nanos d ≤ durationMaxNanos`), injective (`nanos d1 = nanos d2 → d1 = d2`),
  and surjective onto `0..=durationMaxNanos` (ruling out degenerate/constant-zero models).
- Exact `default`, `eq`, bounded `add`/`add_assign`, and checked overflow panics. -/
def DurationOpsModelFor {D : Type _} (nanos : D → Nat)
    (defaultFn : Result D)
    (eqFn : D → D → Result Bool)
    (addFn : D → D → Result D)
    (addAssignFn : D → D → Result D) : Prop :=
  (∀ (d : D), nanos d ≤ durationMaxNanos) ∧
  (∀ (d1 d2 : D), nanos d1 = nanos d2 → d1 = d2) ∧
  (∀ (n : Nat), n ≤ durationMaxNanos → ∃ (d : D), nanos d = n) ∧
  defaultFn ⦃ (d : D) => nanos d = 0 ⦄ ∧
  (∀ (a b : D), eqFn a b ⦃ (r : Bool) => r = decide (nanos a = nanos b) ⦄) ∧
  (∀ (a b : D), nanos a + nanos b ≤ durationMaxNanos →
    addFn a b ⦃ (c : D) => nanos c = nanos a + nanos b ⦄) ∧
  (∀ (a b : D), durationMaxNanos < nanos a + nanos b →
    addFn a b = fail .panic) ∧
  (∀ (a b : D), nanos a + nanos b ≤ durationMaxNanos →
    addAssignFn a b ⦃ (c : D) => nanos c = nanos a + nanos b ⦄) ∧
  (∀ (a b : D), durationMaxNanos < nanos a + nanos b →
    addAssignFn a b = fail .panic)

open core.time.Duration.Insts in
/-- Extracted specialization of `DurationOpsModelFor` on `PrinterDuration`. -/
def DurationOpsContract (nanos : PrinterDuration → Nat) : Prop :=
  DurationOpsModelFor nanos
    CoreDefaultDefault.default
    CoreCmpPartialEqDuration.eq
    CoreOpsArithAddDurationDuration.add
    CoreOpsArithAddAssignDuration.add_assign

/-- Parameterized `StringRepresentable`-guarded model of `alloc::string::String`
and `alloc::str::Str` operations, including `String.as_bytes`, Unicode-faithful
`to_lowercase` (exact on all ASCII keywords including `'K'` → `'k'`, bounded by
`≤ 2x` UTF-8 byte expansion), and `String.from_utf8_lossy`. -/
def StringAllocOpsModelFor (lowerFn : String → String)
    (strNewFn : Result String)
    (strClearFn : String → Result String)
    (strPushFn : String → Char → Result String)
    (strDerefFn : String → Result Str)
    (strAsBytesFn : String → Result (Slice Std.U8))
    (strCloneFn : String → Result String)
    (strEqFn : String → String → Result Bool)
    (strToLowerFn : Str → Result String)
    (strToStringFn : Str → Result String)
    (strToOwnedFn : Str → Result String)
    (fromUtf8LossyFn : Slice Std.U8 → Result (alloc.borrow.Cow Str String)) : Prop :=
  (∀ (s : String), (stringUtf8Bytes (lowerFn s)).length ≤ 2 * (stringUtf8Bytes s).length) ∧
  (∀ (s kw : String), isAsciiLowerKeyword kw →
    (lowerFn s = kw ↔ unicodeLowerKeywordStr s = kw)) ∧
  strNewFn ⦃ (s : String) => s = "" ⦄ ∧
  (∀ (s : String), strClearFn s ⦃ (s' : String) => s' = "" ⦄) ∧
  (∀ (s : String) (c : Char),
    (stringUtf8Bytes s).length + (charUtf8Bytes c).length ≤ Isize.max.toNat →
    strPushFn s c ⦃ (s' : String) => s' = s.push c ⦄) ∧
  (∀ (s : String), StringRepresentable s →
    strDerefFn s ⦃ (st : Str) => st.val = stringUtf8Bytes s ⦄) ∧
  (∀ (s : String), StringRepresentable s →
    strAsBytesFn s ⦃ (sl : Slice Std.U8) => sl.val = stringUtf8Bytes s ⦄) ∧
  (∀ (s : String), StringRepresentable s →
    strCloneFn s ⦃ (s' : String) => s' = s ⦄) ∧
  (∀ (a b : String), strEqFn a b ⦃ (r : Bool) => r = decide (a = b) ⦄) ∧
  (∀ (st : Str) (s : String),
    st.val = stringUtf8Bytes s → StringRepresentable (lowerFn s) →
    strToLowerFn st ⦃ (out : String) => out = lowerFn s ⦄) ∧
  (∀ (st : Str) (s : String),
    st.val = stringUtf8Bytes s →
    strToStringFn st ⦃ (out : String) => out = s ⦄) ∧
  (∀ (st : Str) (s : String),
    st.val = stringUtf8Bytes s →
    strToOwnedFn st ⦃ (out : String) => out = s ⦄) ∧
  (∀ (sl : Slice Std.U8), (lossyUtf8Bytes sl.val).length ≤ Isize.max.toNat →
    fromUtf8LossyFn sl ⦃ (c : alloc.borrow.Cow Str String) =>
      match c with
      | .Borrowed st => ValidUtf8Bytes sl.val ∧ st.val = sl.val
      | .Owned s => ¬ ValidUtf8Bytes sl.val ∧ stringUtf8Bytes s = lossyUtf8Bytes sl.val ⦄)

open alloc alloc.string.String.Insts alloc.string.ToString Str.Insts in
/-- Extracted specialization of `StringAllocOpsModelFor`. -/
def StringAllocOpsContract (lowerFn : String → String) : Prop :=
  StringAllocOpsModelFor lowerFn
    string.String.new
    string.String.clear
    string.String.push
    CoreOpsDerefDerefStr.deref
    string.String.as_bytes
    CoreCloneClone.clone
    CoreCmpPartialEqString.eq
    str.Str.to_lowercase
    (Blanket.to_string CoreFmtDisplay)
    AllocBorrowToOwnedString.to_owned
    string.String.from_utf8_lossy

/-- Parameterized operational model of `termcolor::Color::from_str` and
`ParseColorError` (`invalid` and `Display`/`ToString`) matching pinned `termcolor 1.4.1`. -/
def TermcolorParseColorModelFor {PE : Type _} (errGiven : PE → String)
    (fromStrFn : Str → Result (core.result.Result PrinterColor PE))
    (invalidFn : PE → Result Str)
    (errToStringFn : PE → Result String) : Prop :=
  (∀ (st : Str) (s : String), st.val = stringUtf8Bytes s →
    fromStrFn st ⦃ (r : core.result.Result PrinterColor PE) =>
      match r with
      | .Ok col => parseTermcolorColorVal s = some col
      | .Err e => parseTermcolorColorVal s = none ∧ errGiven e = s ⦄) ∧
  (∀ (e : PE), StringRepresentable (errGiven e) →
    invalidFn e ⦃ (st : Str) => st.val = stringUtf8Bytes (errGiven e) ⦄) ∧
  (∀ (e : PE),
    errToStringFn e ⦃ (msg : String) => msg = termcolorParseErrorMsg (errGiven e) ⦄)

open termcolor.Color.Insts alloc.string.ToString termcolor.ParseColorError.Insts in
/-- Extracted specialization of `TermcolorParseColorModelFor`. -/
def TermcolorParseColorContract (errGiven : PrinterParseColorErr → String) : Prop :=
  TermcolorParseColorModelFor errGiven
    CoreStrTraitsFromStrParseColorError.from_str
    termcolor.ParseColorError.invalid
    (Blanket.to_string CoreFmtDisplay)

/-- Parameterized operational model of `termcolor::HyperlinkSpec::open` / `close`. -/
def HyperlinkSpecModelFor {HS : Type _} (hspecView : HS → Option (List Std.U8))
    (openFn : Slice Std.U8 → Result HS)
    (closeFn : Result HS) : Prop :=
  (∀ (uri : Slice Std.U8), openFn uri ⦃ (hs : HS) => hspecView hs = some uri.val ⦄) ∧
  closeFn ⦃ (hs : HS) => hspecView hs = none ⦄

/-- Extracted specialization of `HyperlinkSpecModelFor`. -/
def HyperlinkSpecContract (hspecView : PrinterHyperlinkSpec → Option (List Std.U8)) : Prop :=
  HyperlinkSpecModelFor hspecView
    termcolor.HyperlinkSpec.open
    termcolor.HyperlinkSpec.close

/-- Parameterized operational model of `termcolor::NoColor::new`. -/
def NoColorModelFor {W NC : Type _} (noColInner : NC → W)
    (newFn : W → Result NC) : Prop :=
  ∀ (w : W), newFn w ⦃ (nc : NC) => noColInner nc = w ⦄

/-- Extracted specialization of `NoColorModelFor`. -/
def NoColorModel {W : Type _} (wInst : PrinterWrite W)
    (noColInner : PrinterNoColor W → W) : Prop :=
  NoColorModelFor noColInner (termcolor.NoColor.new wInst)

/-- Parameterized model of `core::str::iter::IteratorChars::next` (imported
from `Aeneas.Std.StringIter`) with a finite remaining-character list view
`charsRem` guaranteeing strict progress and termination. -/
def StrCharsNextModelFor {IT : Type _} (charsRem : IT → List Char)
    (nextFn : IT → Result (Option Char × IT)) : Prop :=
  ∀ (it : IT),
    nextFn it ⦃ ((o, it') : Option Char × IT) =>
      match charsRem it with
      | [] => o = none ∧ charsRem it' = []
      | c :: rest => o = some c ∧ charsRem it' = rest ⦄

/-- Contract for imported `Aeneas.Std.StringIter`'s `core.str.iter.IteratorChars.next`
(separate from crate-local `ext-grep_printer-core`). -/
def AeneasStrCharsNextContract (charsRem : StrChars → List Char) : Prop :=
  StrCharsNextModelFor charsRem strCharsNext

/-- Parameterized operational model of `bstr::utf8::decode` specialized to `&[u8]`. -/
def BstrUtf8DecodeModelFor
    (decodeFn : Slice Std.U8 → Result (Option Char × Std.Usize)) : Prop :=
  ∀ (s : Slice Std.U8),
    decodeFn s ⦃ ((chOpt, size) : Option Char × Std.Usize) =>
      chOpt = (decodeUtf8Step s.val).1 ∧
      size.val = (decodeUtf8Step s.val).2 ∧
      (s.val ≠ [] → 1 ≤ size.val ∧ size.val ≤ s.val.length) ⦄

/-- Parameterized model of Unix `std::path::Path` / `PathBuf` / `OsStr` / `Instant`
operations, linking `Path.as_os_str`, `OsStr.as_bytes`, `OsStr.from_bytes`,
`Path.new`, `PathBuf.deref`, `Path.as_ref`, and `Path.canonicalize` to one
shared byte view (guaranteeing `pathBytes` is surjective onto all `Slice U8`). -/
def PathStdOpsModelFor {P PB OS INST DUR ERR : Type _}
    (pathBytes : P → List Std.U8)
    (pathBufBytes : PB → List Std.U8)
    (osStrBytes : OS → List Std.U8)
    (canonFn : List Std.U8 → core.result.Result (List Std.U8) ERR)
    (pathAsOsStr : P → Result OS)
    (osAsBytes : OS → Result (Slice Std.U8))
    (osFromBytes : Slice Std.U8 → Result OS)
    (pathNew : OS → Result P)
    (pathBufDeref : PB → Result P)
    (pathAsRef : P → Result P)
    (pathCanon : P → Result (core.result.Result PB ERR))
    (instantNow : Result INST)
    (instantElapsed : INST → Result DUR) : Prop :=
  (∀ (p : P), pathAsOsStr p ⦃ (os : OS) => osStrBytes os = pathBytes p ⦄) ∧
  (∀ (os : OS), osAsBytes os ⦃ (s : Slice Std.U8) => s.val = osStrBytes os ⦄) ∧
  (∀ (s : Slice Std.U8), osFromBytes s ⦃ (os : OS) => osStrBytes os = s.val ⦄) ∧
  (∀ (os : OS), pathNew os ⦃ (p : P) => pathBytes p = osStrBytes os ⦄) ∧
  (∀ (pb : PB), pathBufDeref pb ⦃ (p : P) => pathBytes p = pathBufBytes pb ⦄) ∧
  (∀ (p : P), pathAsRef p ⦃ (p' : P) => p' = p ⦄) ∧
  (∀ (p : P),
    pathCanon p ⦃ (r : core.result.Result PB ERR) =>
      match r with
      | .Ok pb => canonFn (pathBytes p) = .Ok (pathBufBytes pb)
      | .Err e => canonFn (pathBytes p) = .Err e ⦄) ∧
  (∃ (t : INST), instantNow ⦃ (now : INST) => now = t ⦄) ∧
  (∀ (t : INST), instantElapsed t ⦃ (_d : DUR) => True ⦄)

/-- Aligned contract for `util::path_to_bytes_lossy` on Unix: directly tied to
`Path.as_os_str` followed by `OsStr.as_bytes` (so it agrees with `pathBytes` on
every path and can never collapse paths to empty bytes). -/
def PathToBytesLossyAligned {P OS : Type _}
    (pathBytes : P → List Std.U8)
    (asOsStr : P → Result OS)
    (osAsBytes : OS → Result (Slice Std.U8))
    (f : P → Result PrinterCowBytes) : Prop :=
  ∀ (p : P),
    (∃ (os : OS) (s : Slice Std.U8),
      asOsStr p = ok os ∧ osAsBytes os = ok s ∧ s.val = pathBytes p) →
    f p ⦃ (c : PrinterCowBytes) =>
      cowBytesOf c = pathBytes p ∧
      match c with
      | .Borrowed _ => True
      | .Owned _ => False ⦄

open std.path std.ffi.os_str.OsStr.Insts std.path.PathBuf.Insts in
open std.path.Path.Insts std.time in
/-- Extracted specialization of `PathStdOpsModelFor`. -/
def PathStdOpsContract
    (pathBytes : PrinterPathT → List Std.U8)
    (pathBufBytes : PrinterPathBuf → List Std.U8)
    (osStrBytes : PrinterOsStr → List Std.U8)
    (canonFn : List Std.U8 → core.result.Result (List Std.U8) PrinterIoErr) : Prop :=
  PathStdOpsModelFor pathBytes pathBufBytes osStrBytes canonFn
    Path.as_os_str
    StdOsUnixFfiOs_strOsStrExt.as_bytes
    StdOsUnixFfiOs_strOsStrExt.from_bytes
    (Path.new CoreConvertAsRefOsStr)
    CoreOpsDerefDerefPath.deref
    CoreConvertAsRefPath.as_ref
    Path.canonicalize
    Instant.now
    Instant.elapsed

open std.path std.ffi.os_str.OsStr.Insts in
/-- Extracted specialization tying `util.path_to_bytes_lossy` to `pathBytes`. -/
def PathBytesModel (pathBytes : PrinterPathT → List Std.U8) : Prop :=
  PathToBytesLossyAligned pathBytes
    Path.as_os_str
    StdOsUnixFfiOs_strOsStrExt.as_bytes
    util.path_to_bytes_lossy

/-! ## Relational `WriteColor` & `PathPrinter.write` Execution Model -/

/-- Relational operational model of a `termcolor::WriteColor` writer `W`.
Supports both stateful ANSI/colored writers and no-op writers (`NoColor<W>`,
empty writes) without forcing distinct states on no-op style/reset calls.
Failed `write_all` calls are constrained to append an **actual byte prefix**
(`pre ++ suf = buf.val`) and report their exact `PrinterIoErr`. -/
structure WriteColorModel (W : Type _) (wInst : PrinterWriteColor W)
    (colorView : PrinterColorSpec → ColorSpecView)
    (hspecView : PrinterHyperlinkSpec → Option (List Std.U8)) where
  supportsColor : W → Bool
  supportsHyperlinks : W → Bool
  writtenBytes : W → List Std.U8
  setColorRel : W → ColorSpecView → core.result.Result Unit PrinterIoErr → W → Prop
  resetRel : W → core.result.Result Unit PrinterIoErr → W → Prop
  setHyperlinkRel : W → Option (List Std.U8) → core.result.Result Unit PrinterIoErr → W → Prop
  writeAllRel : W → List Std.U8 → core.result.Result Unit PrinterIoErr → W → Prop
  supports_color_spec : ∀ (w : W),
    wInst.supports_color w ⦃ (b : Bool) => b = supportsColor w ⦄
  supports_hyperlinks_spec : ∀ (w : W),
    wInst.supports_hyperlinks w ⦃ (b : Bool) => b = supportsHyperlinks w ⦄
  set_color_spec : ∀ (w : W) (cs : PrinterColorSpec),
    wInst.set_color w cs ⦃ ((r, w') : core.result.Result Unit PrinterIoErr × W) =>
      setColorRel w (colorView cs) r w' ∧
      writtenBytes w' = writtenBytes w ∧
      supportsColor w' = supportsColor w ∧
      supportsHyperlinks w' = supportsHyperlinks w ⦄
  reset_spec : ∀ (w : W),
    wInst.reset w ⦃ ((r, w') : core.result.Result Unit PrinterIoErr × W) =>
      resetRel w r w' ∧
      writtenBytes w' = writtenBytes w ∧
      supportsColor w' = supportsColor w ∧
      supportsHyperlinks w' = supportsHyperlinks w ⦄
  set_hyperlink_spec : ∀ (w : W) (hs : PrinterHyperlinkSpec),
    wInst.set_hyperlink w hs ⦃ ((r, w') : core.result.Result Unit PrinterIoErr × W) =>
      setHyperlinkRel w (hspecView hs) r w' ∧
      writtenBytes w' = writtenBytes w ∧
      supportsColor w' = supportsColor w ∧
      supportsHyperlinks w' = supportsHyperlinks w ⦄
  write_all_spec : ∀ (w : W) (buf : Slice Std.U8),
    wInst.coreiowriteWriteInst.write_all w buf
      ⦃ ((r, w') : core.result.Result Unit PrinterIoErr × W) =>
        writeAllRel w buf.val r w' ∧
        supportsColor w' = supportsColor w ∧
        supportsHyperlinks w' = supportsHyperlinks w ∧
        match r with
        | .Ok () => writtenBytes w' = writtenBytes w ++ buf.val
        | .Err _ => ∃ pre suf, pre ++ suf = buf.val ∧ writtenBytes w' = writtenBytes w ++ pre ⦄

/-- Expected interpolated hyperlink URI for `PathPrinter.write` (when `supportsColor`
and `supportsHyperlinks` are true, format is non-empty, and canonicalization of the
separator-replaced path succeeds with a leading `'/'`), or `none` when inactive. -/
def expectedPathHyperlinkUri
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (canonFn : List Std.U8 → core.result.Result (List Std.U8) PrinterIoErr)
    (supportsColor supportsHyperlinks : Bool)
    (cfg : path.Config) (rawPath : List Std.U8) : Option (List Std.U8) :=
  let inner := hArcVal cfg.hyperlink
  let parts := inner.format.parts
  if !supportsColor || !supportsHyperlinks || parts.val.isEmpty then none
  else
    let sepBytes := replaceSeparatorBytes cfg.separator rawPath
    match canonFn sepBytes with
    | .Err _ => none
    | .Ok canonBytes =>
      match canonBytes with
      | b :: _ =>
        if b = 47#u8 then
          let encoded := percentEncodePathBytes canonBytes
          some (interpolatePartsBytes parts.val inner.env encoded none none)
        else none
      | [] => none

/-- Exact step-by-step execution relation for `PathPrinter.write`:
- Identifies the exact writer operations executed in source order (2-step plain
  path when `supportsColor = false`, 6-step colored path with optional open/close
  hyperlink framing when `supportsColor = true`).
- On `Err e`, identifies the exact failing operation and propagates its exact
  `PrinterIoErr` `e`, intermediate writer state `w'`, and updated interpolator
  buffer state (which holds the interpolated URI whenever hyperlink interpolation
  ran, even if `set_hyperlink` returned `Err e`). -/
def PathWriteExecution {W : Type _} {wInst : PrinterWriteColor W}
    {colorView : PrinterColorSpec → ColorSpecView}
    {hspecView : PrinterHyperlinkSpec → Option (List Std.U8)}
    (wm : WriteColorModel W wInst colorView hspecView)
    (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (canonFn : List Std.U8 → core.result.Result (List Std.U8) PrinterIoErr)
    (self out : path.PathPrinter W) (rawPath : List Std.U8)
    (res : core.result.Result Unit PrinterIoErr) : Prop :=
  let disp := printerPathDisplayBytes self.config.separator self.config.escape rawPath
  let term := [self.config.terminator]
  let uriOpt :=
    expectedPathHyperlinkUri hArcVal canonFn
      (wm.supportsColor self.wtr) (wm.supportsHyperlinks self.wtr) self.config rawPath
  out.config = self.config ∧
  hArcVal out.interpolator.config = hArcVal self.interpolator.config ∧
  (match uriOpt with
   | none => (bufVal out.interpolator.buf).val = (bufVal self.interpolator.buf).val
   | some uri => (bufVal out.interpolator.buf).val = uri) ∧
  (if wm.supportsColor self.wtr = false then
    (∃ w1 e, wm.writeAllRel self.wtr disp (.Err e) w1 ∧ res = .Err e ∧ out.wtr = w1) ∨
    (∃ w1, wm.writeAllRel self.wtr disp (.Ok ()) w1 ∧ wm.writeAllRel w1 term res out.wtr)
  else
    let pathColor := self.config.colors
    let afterOpen (w0 : W) : Prop :=
      (∃ w1 e, wm.setColorRel w0 (colorView pathColor.path) (.Err e) w1 ∧
        res = .Err e ∧ out.wtr = w1) ∨
      (∃ w1, wm.setColorRel w0 (colorView pathColor.path) (.Ok ()) w1 ∧
        ((∃ w2 e, wm.writeAllRel w1 disp (.Err e) w2 ∧ res = .Err e ∧ out.wtr = w2) ∨
         (∃ w2, wm.writeAllRel w1 disp (.Ok ()) w2 ∧
           ((∃ w3 e, wm.resetRel w2 (.Err e) w3 ∧ res = .Err e ∧ out.wtr = w3) ∨
            (∃ w3, wm.resetRel w2 (.Ok ()) w3 ∧
              match uriOpt with
              | none => wm.writeAllRel w3 term res out.wtr
              | some _ =>
                (∃ w4 e, wm.setHyperlinkRel w3 none (.Err e) w4 ∧ res = .Err e ∧ out.wtr = w4) ∨
                (∃ w4, wm.setHyperlinkRel w3 none (.Ok ()) w4 ∧
                  wm.writeAllRel w4 term res out.wtr))))))
    match uriOpt with
    | none => afterOpen self.wtr
    | some uri =>
      (∃ w0 e, wm.setHyperlinkRel self.wtr (some uri) (.Err e) w0 ∧
        res = .Err e ∧ out.wtr = w0) ∨
      (∃ w0, wm.setHyperlinkRel self.wtr (some uri) (.Ok ()) w0 ∧ afterOpen w0))

/-! ## Inductive Terminating Inner-Write Execution Model for `CounterWriter::write_all` -/

/-- Finite, terminating execution trace of Rust `std::io::Write::write_all`
over an inner `Write` dictionary `wInst` (with `isInterrupted` identifying
`ErrorKind::Interrupted` and `writeZeroErr` the constructed `ErrorKind::WriteZero`
error). Every derivation is finite and deterministic by induction, so panicking,
diverging, or infinitely-interrupted inner writers are automatically excluded. -/
inductive WriteAllRun (W : Type _) (wInst : PrinterWrite W)
    (isInterrupted : PrinterIoErr → Bool) (writeZeroErr : PrinterIoErr) :
    W → List Std.U8 → Nat → core.result.Result Unit PrinterIoErr → W → Prop where
  | done (w : W) :
      WriteAllRun W wInst isInterrupted writeZeroErr w [] 0 (.Ok ()) w
  | writeZero (w w' : W) (rem : List Std.U8) :
      rem ≠ [] →
      (∃ (sl : Slice Std.U8), sl.val = rem ∧
        wInst.write w sl ⦃ ((r, w1) : core.result.Result Std.Usize PrinterIoErr × W) =>
          r = .Ok 0#usize ∧ w1 = w' ⦄) →
      WriteAllRun W wInst isInterrupted writeZeroErr w rem 0 (.Err writeZeroErr) w'
  | stepOk (w w1 w' : W) (rem : List Std.U8) (n k : Nat)
      (res : core.result.Result Unit PrinterIoErr) :
      rem ≠ [] →
      0 < n →
      n ≤ rem.length →
      (∃ (sl : Slice Std.U8) (nU : Std.Usize), sl.val = rem ∧ nU.val = n ∧
        wInst.write w sl ⦃ ((r, wMid) : core.result.Result Std.Usize PrinterIoErr × W) =>
          r = .Ok nU ∧ wMid = w1 ⦄) →
      WriteAllRun W wInst isInterrupted writeZeroErr w1 (rem.drop n) k res w' →
      WriteAllRun W wInst isInterrupted writeZeroErr w rem (n + k) res w'
  | stepInterrupted (w w1 w' : W) (rem : List Std.U8) (k : Nat)
      (res : core.result.Result Unit PrinterIoErr) :
      rem ≠ [] →
      (∃ (sl : Slice Std.U8) (e : PrinterIoErr), sl.val = rem ∧ isInterrupted e = true ∧
        wInst.write w sl ⦃ ((r, wMid) : core.result.Result Std.Usize PrinterIoErr × W) =>
          r = .Err e ∧ wMid = w1 ⦄) →
      WriteAllRun W wInst isInterrupted writeZeroErr w1 rem k res w' →
      WriteAllRun W wInst isInterrupted writeZeroErr w rem k res w'
  | stepErr (w w' : W) (rem : List Std.U8) (e : PrinterIoErr) :
      rem ≠ [] →
      isInterrupted e = false →
      (∃ (sl : Slice Std.U8), sl.val = rem ∧
        wInst.write w sl ⦃ ((r, w1) : core.result.Result Std.Usize PrinterIoErr × W) =>
          r = .Err e ∧ w1 = w' ⦄) →
      WriteAllRun W wInst isInterrupted writeZeroErr w rem 0 (.Err e) w'

/-- Every `WriteAllRun` writes at most `rem.length` bytes, and writes all
`rem.length` bytes on `Ok ()`. -/
theorem writeAllRun_written_le {W : Type _} {wInst : PrinterWrite W}
    {isInt : PrinterIoErr → Bool} {wzErr : PrinterIoErr} {w w' : W} {rem : List Std.U8} {n : Nat}
    {res : core.result.Result Unit PrinterIoErr}
    (h : WriteAllRun W wInst isInt wzErr w rem n res w') :
    n ≤ rem.length ∧ (res = .Ok () → n = rem.length) := by
  induction h with
  | done _ => exact ⟨Nat.le_refl 0, fun _ => rfl⟩
  | writeZero _ _ _ _ _ => exact ⟨Nat.zero_le _, fun h => by cases h⟩
  | stepOk _ _ _ rem n k res _ _ hle _ _ ih =>
    have hdrop : (rem.drop n).length = rem.length - n := List.length_drop
    constructor
    · have h1 := ih.1
      rw [hdrop] at h1
      scalar_tac
    · intro hok
      have h2 := ih.2 hok
      rw [hdrop] at h2
      scalar_tac
  | stepInterrupted _ _ _ _ _ _ _ _ _ ih => exact ih
  | stepErr _ _ _ _ _ _ _ => exact ⟨Nat.zero_le _, fun h => by cases h⟩

open Data.ListN in
private theorem listN_eq_of_toList_eq {T : Type _} :
    ∀ {n1 n2 : Nat} {v1 : ListN T n1} {v2 : ListN T n2},
      v1.toList = v2.toList → n1 = n2 ∧ HEq v1 v2
  | _, _, .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .cons a t1, .cons b t2, h => by
    simp only [ListN.toList, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases listN_eq_of_toList_eq htail with ⟨rfl, hheq⟩
    cases hheq
    exact ⟨rfl, HEq.rfl⟩

private theorem slice_eq_of_val_eq {T : Type _} {s1 s2 : Slice T} (h : s1.val = s2.val) :
    s1 = s2 := by
  rcases s1 with ⟨l1, v1, b1⟩
  rcases s2 with ⟨l2, v2, b2⟩
  rcases listN_eq_of_toList_eq h with ⟨rfl, hheq⟩
  cases hheq
  rfl

private theorem spec_pair_eq {α β : Type _} {m : Result (α × β)}
    {a1 a2 : α} {b1 b2 : β}
    (h1 : m ⦃ ((a, b) : α × β) => a = a1 ∧ b = b1 ⦄)
    (h2 : m ⦃ ((a, b) : α × β) => a = a2 ∧ b = b2 ⦄) :
    a1 = a2 ∧ b1 = b2 := by
  rcases WP.spec_exists (WP.spec_and h1 h2) with ⟨⟨a, b⟩, ⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
  exact ⟨ha1.symm.trans ha2, hb1.symm.trans hb2⟩

/-- `WriteAllRun` is deterministic: any two derivations from the same `(w, rem)`
yield identical `(written, res, w')`. -/
theorem writeAllRun_deterministic {W : Type _} {wInst : PrinterWrite W}
    {isInt : PrinterIoErr → Bool} {wzErr : PrinterIoErr}
    {w w1 w2 : W} {rem : List Std.U8} {n1 n2 : Nat}
    {r1 r2 : core.result.Result Unit PrinterIoErr}
    (h1 : WriteAllRun W wInst isInt wzErr w rem n1 r1 w1)
    (h2 : WriteAllRun W wInst isInt wzErr w rem n2 r2 w2) :
    n1 = n2 ∧ r1 = r2 ∧ w1 = w2 := by
  induction h1 generalizing n2 r2 w2 with
  | done w =>
    cases h2 with
    | done _ => exact ⟨rfl, rfl, rfl⟩
    | writeZero _ _ _ hne _ => exact absurd rfl hne
    | stepOk _ _ _ _ _ _ _ hne _ _ _ _ => exact absurd rfl hne
    | stepInterrupted _ _ _ _ _ _ hne _ _ => exact absurd rfl hne
    | stepErr _ _ _ _ hne _ _ => exact absurd rfl hne
  | writeZero w w1 rem hne hcall1 =>
    rcases hcall1 with ⟨sl1, hsl1, hw1⟩
    cases h2 with
    | done _ => exact absurd rfl hne
    | writeZero _ w2 _ _ hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      exact ⟨rfl, rfl, (spec_pair_eq hw1 hw2).2⟩
    | stepOk _ _ _ _ n2 _ _ _ hpos _ hcall2 _ =>
      rcases hcall2 with ⟨sl2, nU2, hsl2, hn2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      have hres := (spec_pair_eq hw1 hw2).1
      injection hres with hzero
      have : nU2.val = 0 := by rw [← hzero]; rfl
      scalar_tac
    | stepInterrupted _ _ _ _ _ _ _ hcall2 _ =>
      rcases hcall2 with ⟨sl2, _, hsl2, _, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
    | stepErr _ _ _ _ _ _ hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
  | stepOk w wm1 w1 rem n1 k1 r1 hne hpos1 _ hcall1 hrest1 ih =>
    rcases hcall1 with ⟨sl1, nU1, hsl1, hn1, hw1⟩
    cases h2 with
    | done _ => exact absurd rfl hne
    | writeZero _ _ _ _ hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      have hres := (spec_pair_eq hw1 hw2).1
      injection hres with hzero
      have : nU1.val = 0 := by rw [hzero]; rfl
      scalar_tac
    | stepOk _ wm2 w2 _ n2' k2' r2 _ _ _ hcall2 hrest2 =>
      rcases hcall2 with ⟨sl2, nU2, hsl2, hn2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      have ⟨hres, hmeq⟩ := spec_pair_eq hw1 hw2
      injection hres with hnUeq
      have hneq : n1 = n2' := by rw [← hn1, hnUeq, hn2]
      subst hneq; subst hmeq
      rcases ih hrest2 with ⟨hk, hr, hwf⟩
      exact ⟨by rw [hk], hr, hwf⟩
    | stepInterrupted _ _ _ _ _ _ _ hcall2 _ =>
      rcases hcall2 with ⟨sl2, _, hsl2, _, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
    | stepErr _ _ _ _ _ _ hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
  | stepInterrupted w wm1 w1 rem k1 r1 hne hcall1 hrest1 ih =>
    rcases hcall1 with ⟨sl1, e1, hsl1, hint1, hw1⟩
    cases h2 with
    | done _ => exact absurd rfl hne
    | writeZero _ _ _ _ hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
    | stepOk _ _ _ _ _ _ _ _ _ _ hcall2 _ =>
      rcases hcall2 with ⟨sl2, _, hsl2, _, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
    | stepInterrupted _ wm2 w2 _ k2' r2 _ hcall2 hrest2 =>
      rcases hcall2 with ⟨sl2, _, hsl2, _, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      have hmeq : wm1 = wm2 := (spec_pair_eq hw1 hw2).2
      subst hmeq
      exact ih hrest2
    | stepErr _ _ _ e2 _ hnot2 hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      have hres := (spec_pair_eq hw1 hw2).1
      injection hres with heeq
      subst heeq
      rw [hint1] at hnot2; cases hnot2
  | stepErr w w1 rem e1 hne hnot1 hcall1 =>
    rcases hcall1 with ⟨sl1, hsl1, hw1⟩
    cases h2 with
    | done _ => exact absurd rfl hne
    | writeZero _ _ _ _ hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
    | stepOk _ _ _ _ _ _ _ _ _ _ hcall2 _ =>
      rcases hcall2 with ⟨sl2, _, hsl2, _, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      cases (spec_pair_eq hw1 hw2).1
    | stepInterrupted _ _ _ _ _ _ _ hcall2 _ =>
      rcases hcall2 with ⟨sl2, e2, hsl2, hint2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      have hres := (spec_pair_eq hw1 hw2).1
      injection hres with heeq
      subst heeq
      rw [hint2] at hnot1; cases hnot1
    | stepErr _ w2 _ e2 _ _ hcall2 =>
      rcases hcall2 with ⟨sl2, hsl2, hw2⟩
      have hsleq := slice_eq_of_val_eq (hsl1.trans hsl2.symm)
      subst hsleq
      have ⟨hres, hweq⟩ := spec_pair_eq hw1 hw2
      injection hres with heeq
      exact ⟨rfl, by rw [heeq], hweq⟩

/-- Parameterized contract for `counter::counter_write_all`: guarded by a finite
`WriteAllRun` derivation, specifies BOTH the bounded return case (exact `res`,
`cw'.wtr`, `cw'.count = cw.count + written`, unchanged `total_count`) AND the
exact checked-arithmetic overflow failure when `U64.max < cw.count.val + written`. -/
def CounterWriteAllContractFor
    (f : ∀ {W : Type}, PrinterWrite W → PrinterCounterWriter W → Slice Std.U8 →
      Result (core.result.Result Unit PrinterIoErr × PrinterCounterWriter W)) : Prop :=
  ∃ (isInterrupted : PrinterIoErr → Bool) (writeZeroErr : PrinterIoErr),
    isInterrupted writeZeroErr = false ∧
    (∀ {W : Type} (wInst : PrinterWrite W) (cw : PrinterCounterWriter W)
      (buf : Slice Std.U8) (written : Nat) (res : core.result.Result Unit PrinterIoErr) (w' : W),
      WriteAllRun W wInst isInterrupted writeZeroErr cw.wtr buf.val written res w' →
      cw.count.val + written ≤ U64.max →
      f wInst cw buf ⦃ ((outRes, cw') :
          core.result.Result Unit PrinterIoErr × PrinterCounterWriter W) =>
        outRes = res ∧
        cw'.wtr = w' ∧
        cw'.count.val = cw.count.val + written ∧
        cw'.total_count = cw.total_count ⦄) ∧
    (∀ {W : Type} (wInst : PrinterWrite W) (cw : PrinterCounterWriter W)
      (buf : Slice Std.U8) (written : Nat) (res : core.result.Result Unit PrinterIoErr) (w' : W),
      WriteAllRun W wInst isInterrupted writeZeroErr cw.wtr buf.val written res w' →
      U64.max < cw.count.val + written →
      f wInst cw buf = fail .integerOverflow)

/-- Parameterized contract for `hyperlink::hyperlink_aliases` bridged directly
to the extracted `hyperlink.aliases.HYPERLINK_PATTERN_ALIASES` table. -/
def HyperlinkAliasesModelFor (f : Result (alloc.vec.Vec hyperlink.HyperlinkAlias)) : Prop :=
  ∃ (sl : Slice hyperlink.HyperlinkAlias),
    hyperlink.aliases.HYPERLINK_PATTERN_ALIASES = ok sl ∧
    f ⦃ (v : alloc.vec.Vec hyperlink.HyperlinkAlias) => v.val = sl.val ⦄

/-- Parameterized contract for `hyperlink::find_alias_format` bridged directly
to the extracted `hyperlink.aliases.HYPERLINK_PATTERN_ALIASES` table. -/
def FindAliasModelFor (f : Str → Result (Option Str)) : Prop :=
  ∃ (sl : Slice hyperlink.HyperlinkAlias),
    hyperlink.aliases.HYPERLINK_PATTERN_ALIASES = ok sl ∧
    ∀ (aliasName : Str),
      f aliasName ⦃ (res : Option Str) =>
        match res with
        | none => findExtractedAliasFormat sl.val aliasName = none
        | some fmt => ∃ target, findExtractedAliasFormat sl.val aliasName = some target ∧
            fmt.val = target.val ⦄

/-! ## Zero-Parameter Record-Bound External Contracts (1 Record Per Closed `Prop`) -/

open core.option core.option.Option.Insts core.char.methods core.slice core.str in
open core.str.traits core.ops.range core.ops.range.RangeUsize.Insts in
/-- External contract for `core::*` axioms reached in `grep_printer`
(`ext-grep_printer-core`). Covers `Option.{default, as_ref, clone, eq}`,
`Char.{encode_utf8, is_control}`, `Slice.{first, last_mut, starts_with}`,
`Str.{as_bytes, chars, parse}`, `RangeUsize` str indexing, `OnceCell`, `RefCell`,
and faithful `Duration`. (`IteratorChars.next` is imported from
`Aeneas.Std.StringIter` and contracted separately by `AeneasStrCharsNextContract`.) -/
def GrepPrinterCoreContract : Prop :=
  CoreDefaultDefault.default String ⦃ (o : Option String) => o = none ⦄ ∧
  (∀ {T : Type} (o : Option T), Option.as_ref o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ {T : Type} (cInst : core.clone.Clone T) (o : Option T),
    match o with
    | none => CoreCloneClone.clone cInst none ⦃ (o' : Option T) => o' = none ⦄
    | some x => ∀ (y : T), cInst.clone x ⦃ (z : T) => z = y ⦄ →
      CoreCloneClone.clone cInst (some x) ⦃ (o' : Option T) => o' = some y ⦄) ∧
  (∀ {T : Type} (eqInst : core.cmp.PartialEq T T) (a b : Option T),
    match a, b with
    | none, none =>
      CoreCmpPartialEqOption.eq eqInst none none ⦃ (r : Bool) => r = true ⦄
    | none, some _ =>
      CoreCmpPartialEqOption.eq eqInst none b ⦃ (r : Bool) => r = false ⦄
    | some _, none =>
      CoreCmpPartialEqOption.eq eqInst a none ⦃ (r : Bool) => r = false ⦄
    | some x, some y => ∀ (r : Bool), eqInst.eq x y ⦃ (b0 : Bool) => b0 = r ⦄ →
      CoreCmpPartialEqOption.eq eqInst (some x) (some y) ⦃ (b0 : Bool) => b0 = r ⦄) ∧
  (∀ (ch : Char) (dst : Slice Std.U8),
    (charUtf8Bytes ch).length ≤ dst.val.length →
    Char.encode_utf8 ch dst
      ⦃ ((st, _back) : Str × (Str → Slice Std.U8)) => st.val = charUtf8Bytes ch ⦄) ∧
  (∀ (ch : Char), Char.is_control ch ⦃ (b : Bool) => b = isUnicodeControl ch ⦄) ∧
  (∀ {T : Type} (s : Slice T), Slice.first s ⦃ (o : Option T) => o = s.val.head? ⦄) ∧
  (∀ {T : Type} (s : Slice T),
    Slice.last_mut s ⦃ ((o, back) : Option T × (Option T → Slice T)) =>
      o = s.val.getLast? ∧
      (match s.val.reverse with
       | [] => (back none).val = []
       | _ :: revInit => ∀ (x : T), (back (some x)).val = revInit.reverse ++ [x]) ⦄) ∧
  (∀ (hay needle : Slice Std.U8),
    Slice.starts_with core.cmp.PartialEqU8 hay needle
      ⦃ (b : Bool) => b = decide (needle.val <+: hay.val) ⦄) ∧
  (∀ (s : Str), Str.as_bytes s ⦃ (sl : Slice Std.U8) => sl.val = s.val ⦄) ∧
  (∃ (charsRem : StrChars → List Char),
    AeneasStrCharsNextContract charsRem ∧
    ∀ (s : Str) (cs : List Char),
      decodeUtf8Chars s.val = some cs →
      Str.chars s ⦃ (it : StrChars) => charsRem it = cs ⦄) ∧
  (∀ {F E : Type} (inst : FromStr F E) (s : Str) (P : core.result.Result F E → Prop),
    inst.from_str s ⦃ (r : core.result.Result F E) => P r ⦄ →
    Str.parse inst s ⦃ (r : core.result.Result F E) => P r ⦄) ∧
  (∀ (s : Str) (r : Range Std.Usize),
    r.start.val ≤ r.end.val → r.end.val ≤ s.val.length →
    IsUtf8CharBoundary s.val r.start.val → IsUtf8CharBoundary s.val r.end.val →
    CoreSliceIndexSliceIndexStrStr.index r s
      ⦃ (sub : Str) => sub.val = sliceRange s.val r.start.val r.end.val ⦄) ∧
  (∃ (ocVal : PrinterOnceCell (Option hyperlink.HyperlinkPath) →
      Option (Option hyperlink.HyperlinkPath)),
    OnceCellHyperlinkContract ocVal) ∧
  (∃ (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8),
    RefCellOpsContract bufVal) ∧
  (∃ (nanos : PrinterDuration → Nat), DurationOpsContract nanos)

open alloc.vec alloc.vec.Vec.Insts alloc.borrow.Cow.Insts in
/-- External contract for `alloc::*` axioms reached in `grep_printer`
(`ext-grep_printer-alloc`). Covers `Vec.{default, as_slice, clear}`,
`StringRepresentable`-guarded `String` ops (including `String.as_bytes` and
`String.from_utf8_lossy`), `Cow.{deref, clone}`, and concrete `Arc` specializations. -/
def GrepPrinterAllocContract : Prop :=
  CoreDefaultDefault.default hyperlink.Part
    ⦃ (v : Vec hyperlink.Part) => v.val = [] ⦄ ∧
  (∀ {T : Type} (v : Vec T),
    Vec.as_slice alloc.alloc.Global v ⦃ (s : Slice T) => s.val = v.val ⦄) ∧
  (∀ {T : Type} (v : Vec T),
    Vec.clear alloc.alloc.Global v ⦃ (v' : Vec T) => v'.val = [] ⦄) ∧
  (∀ (c : PrinterCowBytes),
    CoreOpsDerefDeref.deref
      (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) c
      ⦃ (s : Slice Std.U8) => s.val = cowBytesOf c ⦄) ∧
  (∀ (c : PrinterCowBytes),
    CoreCloneClone.clone
      (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) c
      ⦃ (c' : PrinterCowBytes) => cowBytesOf c' = cowBytesOf c ⦄) ∧
  (∃ (lowerFn : String → String), StringAllocOpsContract lowerFn) ∧
  (∃ (hArcVal : PrinterArc hyperlink.HyperlinkConfigInner → hyperlink.HyperlinkConfigInner),
    ArcOpsContract hArcVal) ∧
  (∃ (optArcVal : PrinterArc (Option (Vec Std.U8)) → Option (Vec Std.U8)),
    ArcOpsContract optArcVal) ∧
  (∃ (vecArcVal : PrinterArc (Vec Std.U8) → Vec Std.U8),
    ArcOpsContract vecArcVal)

/-- External contract for `std::*` axioms reached in `grep_printer`
(`ext-grep_printer-std`). -/
def GrepPrinterStdContract : Prop :=
  ∃ (pathBytes : PrinterPathT → List Std.U8)
    (pathBufBytes : PrinterPathBuf → List Std.U8)
    (osStrBytes : PrinterOsStr → List Std.U8)
    (canonFn : List Std.U8 → core.result.Result (List Std.U8) PrinterIoErr),
    PathStdOpsContract pathBytes pathBufBytes osStrBytes canonFn

open termcolor.Color.Insts in
/-- External contract for `termcolor::*` axioms reached in `grep_printer`
(`ext-grep_printer-termcolor`). -/
def GrepPrinterTermcolorContract : Prop :=
  (∃ (colorView : PrinterColorSpec → ColorSpecView), ColorSpecOpsContract colorView) ∧
  (∀ (c : PrinterColor), CoreCloneClone.clone c ⦃ (c' : PrinterColor) => c' = c ⦄) ∧
  (∀ (a b : PrinterColor),
    CoreCmpPartialEqColor.eq a b ⦃ (r : Bool) => r = true ↔ a = b ⦄) ∧
  (∃ (errGiven : PrinterParseColorErr → String), TermcolorParseColorContract errGiven) ∧
  (∃ (hspecView : PrinterHyperlinkSpec → Option (List Std.U8)), HyperlinkSpecContract hspecView)

/-- External contract for `bstr::*` axioms reached in `grep_printer`
(`ext-grep_printer-bstr`). -/
def GrepPrinterBstrContract : Prop :=
  BstrUtf8DecodeModelFor
    (bstr.utf8.decode (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)))

open U32.Insts in
/-- External contract for `U32::*` axioms reached in `grep_printer`
(`ext-grep_printer-U32`). -/
def GrepPrinterU32Contract : Prop :=
  ∀ (c : Char), CoreConvertFromChar.from c ⦃ (u : Std.U32) => u.val = c.toNat ⦄

open Char.Insts in
/-- External contract for `Char::*` axioms reached in `grep_printer`
(`ext-grep_printer-Char`). -/
def GrepPrinterCharContract : Prop :=
  ∀ (b : Std.U8), CoreConvertFromU8.from b ⦃ (c : Char) => c.toNat = b.val ⦄

open Str.Insts core.ops.range core.ops.range.RangeUsize.Insts in
/-- External contract for `Str::*` axioms reached in `grep_printer`
(`ext-grep_printer-Str`). -/
def GrepPrinterStrContract : Prop :=
  (∀ (a b : Str), CoreCmpPartialEqStr.eq a b ⦃ (r : Bool) => r = decide (a.val = b.val) ⦄) ∧
  (∀ (s : Str) (r : Range Std.Usize),
    r.start.val ≤ r.end.val → r.end.val ≤ s.val.length →
    IsUtf8CharBoundary s.val r.start.val → IsUtf8CharBoundary s.val r.end.val →
    CoreOpsIndexIndex.index CoreSliceIndexSliceIndexStrStr s r
      ⦃ (sub : Str) => sub.val = sliceRange s.val r.start.val r.end.val ⦄) ∧
  (∀ (st : Str) (s : String), st.val = stringUtf8Bytes s →
    AllocBorrowToOwnedString.to_owned st ⦃ (out : String) => out = s ⦄)

open Slice.Insts in
/-- External contract for `Slice::*` axioms reached in `grep_printer`
(`ext-grep_printer-Slice`). -/
def GrepPrinterSliceContract : Prop :=
  (∀ {T : Type} (s : Slice T), CoreConvertAsRefSlice.as_ref s ⦃ (s' : Slice T) => s' = s ⦄) ∧
  (∀ (s : Slice Std.U8),
    AllocBorrowToOwnedVec.to_owned core.clone.CloneU8 s
      ⦃ (v : alloc.vec.Vec Std.U8) => v.val = s.val ⦄)

open Shared0T.Insts in
/-- External contract for `Shared0T::*` axioms reached in `grep_printer`
(`ext-grep_printer-Shared0T`). -/
def GrepPrinterShared0TContract : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ (u : U) => P u ⦄ →
    CoreConvertAsRef.as_ref inst x ⦃ (u : U) => P u ⦄

open MutAT.Insts in
/-- External contract for `MutAT::*` axioms reached in `grep_printer`
(`ext-grep_printer-MutAT`). -/
def GrepPrinterMutATContract : Prop :=
  (∀ {W : Type} (wInst : PrinterWriteColor W) (w : W) (P : Bool → Prop),
    wInst.supports_color w ⦃ (b : Bool) => P b ⦄ →
    TermcolorWriteColor.supports_color wInst w ⦃ (b : Bool) => P b ⦄) ∧
  (∀ {W : Type} (wInst : PrinterWriteColor W) (w : W) (P : Bool → Prop),
    wInst.supports_hyperlinks w ⦃ (b : Bool) => P b ⦄ →
    TermcolorWriteColor.supports_hyperlinks wInst w ⦃ (b : Bool) => P b ⦄)

open grep_printer.grep_matcher in
/-- External contract for `grep_matcher::*` axioms referenced by `grep_printer`
(`ext-grep_printer-grep_matcher`): pins the representation invariant of
`grep_matcher.Match` (`start ≤ end`) and exact `Match.new`/`start`/`end`/`is_empty`
semantics on the unstitched workspace boundary. -/
def GrepPrinterGrepMatcherContract : Prop :=
  ∃ (mStart mEnd : PrinterMatch → Std.Usize),
    (∀ (m : PrinterMatch), mStart m ≤ mEnd m) ∧
    (∀ (s e : Std.Usize), s ≤ e →
      Match.new s e ⦃ (m : PrinterMatch) => mStart m = s ∧ mEnd m = e ⦄) ∧
    (∀ (m : PrinterMatch), Match.start m ⦃ (s : Std.Usize) => s = mStart m ⦄) ∧
    (∀ (m : PrinterMatch), Match.end m ⦃ (e : Std.Usize) => e = mEnd m ⦄) ∧
    (∀ (m : PrinterMatch),
      Match.is_empty m ⦃ (b : Bool) => b = decide (mStart m = mEnd m) ⦄)

/-! ## Zero-Parameter Record-Bound Opaque Contracts (1 Record Per Closed `Prop`) -/

/-- Opaque contract for `counter::counter_write_all`
(`opaque-050-grep_printer-counter-counter_write_all`). -/
def GrepPrinterCounterWriteAllContract : Prop :=
  CounterWriteAllContractFor (fun {W : Type} wInst => counter.counter_write_all (W := W) wInst)

/-- Opaque contract for `util::path_to_bytes_lossy`
(`opaque-072-grep_printer-util-path_to_bytes_lossy`), tied to `Path.as_os_str` +
Unix `OsStr.as_bytes`. -/
def GrepPrinterPathToBytesContract : Prop :=
  ∃ (pathBytes : PrinterPathT → List Std.U8), PathBytesModel pathBytes

/-- Opaque contract for `hyperlink::hyperlink_aliases`
(`opaque-076-grep_printer-hyperlink-hyperlink_aliases`), bridged directly to the
extracted `hyperlink.aliases.HYPERLINK_PATTERN_ALIASES`. -/
def GrepPrinterHyperlinkAliasesContract : Prop :=
  HyperlinkAliasesModelFor hyperlink.hyperlink_aliases

/-- Opaque contract for `hyperlink::find_alias_format`
(`opaque-077-grep_printer-hyperlink-find_alias_format`), bridged directly to the
extracted `hyperlink.aliases.HYPERLINK_PATTERN_ALIASES`. -/
def GrepPrinterFindAliasContract : Prop :=
  FindAliasModelFor hyperlink.find_alias_format

/-- Opaque contract for `hyperlink::format_alias_names`
(`opaque-078-grep_printer-hyperlink-format_alias_names`). -/
def GrepPrinterFormatAliasNamesContract : Prop :=
  hyperlink.format_alias_names ⦃ (s : String) => s = formattedAliasNamesStr ⦄

/-- Opaque contract for `hyperlink::log_canon_err`
(`opaque-079-grep_printer-hyperlink-log_canon_err`): pure tracing log sink. -/
def GrepPrinterLogCanonErrContract : Prop :=
  ∀ (p : PrinterPathT) (e : PrinterIoErr),
    hyperlink.log_canon_err p e ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `hyperlink::log_no_leading_slash`
(`opaque-080-grep_printer-hyperlink-log_no_leading_slash`): pure tracing log sink. -/
def GrepPrinterLogNoLeadingSlashContract : Prop :=
  ∀ (orig canon : PrinterPathT),
    hyperlink.log_no_leading_slash orig canon ⦃ (u : Unit) => u = () ⦄

/-! ## Concrete Pure Regression Vectors (0 sorry) -/

/-- Exact `termcolor 1.4.1` regression vectors: optional leading `'+'` (`+1`,
`0x+ff,0,1`), Unicode Kelvin sign `'K'` (`blacK` → `Black`), ignored 3rd field
after `none`, and exact `ParseColorError` messages. -/
theorem colorParser_regression_vectors :
    parseUserColorSpecStr "path:fg:+1" =
      .Ok { ty := .Path, value := .Fg (.Ansi256 1#u8) } ∧
    parseUserColorSpecStr "match:bg:0x+ff,0,1" =
      .Ok { ty := .Match, value := .Bg (.Rgb 255#u8 0#u8 1#u8) } ∧
    parseUserColorSpecStr "path:fg:blacK" =
      .Ok { ty := .Path, value := .Fg .Black } ∧
    parseUserColorSpecStr "path:none:extra" =
      .Ok { ty := .Path, value := .None } ∧
    parseUserColorSpecStr "path:fg:+0xff" =
      .Err (.UnrecognizedColor "+0xff"
        ("unrecognized color name '+0xff'. Choose from: " ++
          "black, blue, green, red, cyan, magenta, yellow, white")) ∧
    parseUserColorSpecStr "line:fg:256" =
      .Err (.UnrecognizedColor "256"
        ("unrecognized ansi256 color number, should be '[0-255]' " ++
          "(or a hex number), but is '256'")) ∧
    parseUserColorSpecStr "line:fg:1,2,300" =
      .Err (.UnrecognizedColor "1,2,300"
        ("unrecognized RGB color triple, should be '[0-255],[0-255],[0-255]' " ++
          "(or a hex triple), but is '1,2,300'")) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `replace_controls`, `percentEncodePathBytes`, and hyperlink parser
regression vectors (including `\t`, `\n`, `\r`, ESC, C1 `U+0085`, invalid `0xFF`,
and built-in alias resolution). -/
theorem pathAndHyperlink_regression_vectors :
    replaceControlsBytes [9#u8] = [239#u8, 191#u8, 189#u8] ∧
    replaceControlsBytes [10#u8, 13#u8, 27#u8, 65#u8] =
      [239#u8, 191#u8, 189#u8, 239#u8, 191#u8, 189#u8, 239#u8, 191#u8, 189#u8, 65#u8] ∧
    replaceControlsBytes [194#u8, 133#u8] = [239#u8, 191#u8, 189#u8] ∧
    replaceControlsBytes [255#u8, 65#u8] = [255#u8, 65#u8] ∧
    percentEncodePathBytes [47#u8, 97#u8, 32#u8, 255#u8] =
      [47#u8, 97#u8, 37#u8, 50#u8, 48#u8, 37#u8, 70#u8, 70#u8] ∧
    decimalNatBytes 0 = [48#u8] ∧
    decimalNatBytes 42 = [52#u8, 50#u8] ∧
    parseHyperlinkFormatStr "none" = .Ok ([], false) ∧
    parseHyperlinkFormatStr "vscode" =
      .Ok ([.text (stringUtf8Bytes "vscode://file"), .path, .text [58#u8],
            .line, .text [58#u8], .column], true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Master Joint Returning Witness (Instantiating ALL Shared Parameterized Models) -/

/-- Bounded concrete `Duration` carrier for the master joint witness. -/
abbrev ToyDuration := { n : Nat // n ≤ durationMaxNanos }

/-- Concrete toy `Write` / `WriteColor` state recording written bytes and styled events,
with an optional failure budget to witness both `Ok` and partial-write `Err`. -/
structure ToyColorWriter where
  supportsColor : Bool
  supportsHyperlinks : Bool
  written : List Std.U8
  failAfter : Option Nat
  deriving DecidableEq, Repr

/-- Concrete toy `NoColor` wrapper around `List Std.U8` where style/reset/hyperlink
operations are genuine state-preserving no-ops (`w' = w`). -/
structure ToyNoColorWriter where
  written : List Std.U8
  deriving DecidableEq, Repr

/-- Concrete toy `Write` state for `CounterWriter` exercising partial writes and
`Interrupted` retries before completing. -/
structure ToyPartialWriter where
  written : List Std.U8
  interruptsLeft : Nat
  chunkMax : Nat
  deriving DecidableEq, Repr

private theorem witness_part_string_alloc :
    ∃ sNew sClear sPush sDeref sAsBytes sClone sEq sLower sToStr sToOwned sLossy,
      StringAllocOpsModelFor unicodeLowerKeywordStr
        sNew sClear sPush sDeref sAsBytes sClone sEq sLower sToStr sToOwned sLossy := by
  classical
  let sDeref : String → Result Str := fun s =>
    if h : (stringUtf8Bytes s).length ≤ Usize.max then ok (Slice.from (stringUtf8Bytes s) h)
    else fail .panic
  let sAsBytes : String → Result (Slice Std.U8) := sDeref
  let sLower : Str → Result String := fun st =>
    match strToString st with
    | some s => ok (unicodeLowerKeywordStr s)
    | none => fail .panic
  let sToStr : Str → Result String := fun st =>
    match strToString st with
    | some s => ok s
    | none => fail .panic
  let sLossy : Slice Std.U8 → Result (alloc.borrow.Cow Str String) := fun sl =>
    if _h : ValidUtf8Bytes sl.val then ok (.Borrowed sl)
    else
      match decodeUtf8Chars (lossyUtf8Bytes sl.val) with
      | some cs => ok (.Owned (String.ofList cs))
      | none => fail .panic
  have hLossyStr : ∀ (bs : List Std.U8),
      ∃ (cs : List Char), cs.flatMap charUtf8Bytes = lossyUtf8Bytes bs := by
    suffices ∀ (fuel : Nat) (cur : List Std.U8),
        ∃ (cs : List Char), cs.flatMap charUtf8Bytes = lossyUtf8Bytes.go fuel cur by
      intro bs; exact this bs.length bs
    intro fuel
    induction fuel with
    | zero => intro cur; exact ⟨[], rfl⟩
    | succ f ih =>
      intro cur
      cases cur with
      | nil => exact ⟨[], rfl⟩
      | cons b rest =>
        simp only [lossyUtf8Bytes.go]
        cases hdec : decodeUtf8HeadChar (b :: rest) with
        | some ck =>
          rcases ck with ⟨c, k⟩
          have hlen : utf8HeadSeqLen (b :: rest) = some k := by simp [utf8HeadSeqLen, hdec]
          have hspec := decodeUtf8HeadChar_spec (b :: rest) c k hdec
          rcases ih ((b :: rest).drop k) with ⟨cs, hcs⟩
          refine ⟨c :: cs, ?_⟩
          simp [hlen, List.flatMap_cons, hspec.2.2, hcs]
        | none =>
          have hlen : utf8HeadSeqLen (b :: rest) = none := by simp [utf8HeadSeqLen, hdec]
          have hfffd : charUtf8Bytes (Char.ofNat 0xFFFD) = [239#u8, 191#u8, 189#u8] := by decide
          let step := Nat.max 1 (utf8InvalidSubpartLen (b :: rest))
          rcases ih ((b :: rest).drop step) with ⟨cs, hcs⟩
          refine ⟨Char.ofNat 0xFFFD :: cs, ?_⟩
          simp [hlen, step, List.flatMap_cons, hfffd, hcs]
  have hLowerLen : ∀ (s : String),
      (stringUtf8Bytes (unicodeLowerKeywordStr s)).length ≤ 2 * (stringUtf8Bytes s).length := by
    intro s
    unfold unicodeLowerKeywordStr stringUtf8Bytes
    rw [String.toList_ofList]
    induction s.toList with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append]
      have hchar : (charUtf8Bytes (unicodeLowerKeywordChar c)).length ≤
          2 * (charUtf8Bytes c).length := by
        unfold unicodeLowerKeywordChar
        by_cases h1 : 65 ≤ c.toNat ∧ c.toNat ≤ 90
        · simp only [h1]
          have hle1 : (Char.ofNat (c.toNat + 32)).toNat ≤ 0x7F := by
            rw [charOfNat_toNat_eq (c.toNat + 32) (Or.inl (by scalar_tac))]
            scalar_tac
          have hle2 : c.toNat ≤ 0x7F := by scalar_tac
          simp [charUtf8Bytes, hle1, hle2]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : c.toNat = 0x212A
          · simp only [h2, ↓reduceIte]
            have hcpos := charUtf8Bytes_length_pos c
            have hk : (charUtf8Bytes 'k').length = 1 := by decide
            scalar_tac
          · simp only [h2, ↓reduceIte]
            scalar_tac
      scalar_tac
  refine ⟨ok "", fun _ => ok "", fun s c => ok (s.push c), sDeref, sAsBytes,
    fun s => ok s, fun a b => ok (decide (a = b)), sLower, sToStr, sToStr, sLossy,
    hLowerLen, fun _ _ _ => Iff.rfl, by simp, fun _ => by simp,
    fun _ _ _ => by simp, ?_, ?_, fun _ _ => by simp, fun _ _ => by simp, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hu : (stringUtf8Bytes s).length ≤ Usize.max := stringRepresentable_fits_usize s hs
    dsimp only [sDeref]; unfold Str at *; simp only [hu, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  · intro s hs
    have hu : (stringUtf8Bytes s).length ≤ Usize.max := stringRepresentable_fits_usize s hs
    dsimp only [sAsBytes, sDeref]; unfold Str at *
    simp only [hu, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  · intro st s hst _; simp [sLower, strToString_of_utf8Bytes st s hst]
  · intro st s hst; simp [sToStr, strToString_of_utf8Bytes st s hst]
  · intro st s hst; simp [sToStr, strToString_of_utf8Bytes st s hst]
  · intro sl _
    by_cases hv : ValidUtf8Bytes sl.val
    · simp [sLossy, hv]
    · rcases hLossyStr sl.val with ⟨cs, hcs⟩
      have hstr : stringUtf8Bytes (String.ofList cs) = lossyUtf8Bytes sl.val := by
        unfold stringUtf8Bytes; simpa [String.toList_ofList] using hcs
      have hdec : decodeUtf8Chars (lossyUtf8Bytes sl.val) = some cs := by
        rw [← hstr, decodeUtf8Chars_stringUtf8Bytes, String.toList_ofList]
      simp [sLossy, hv, hdec, hstr]

private theorem witness_part_writers (intErr wzErr : PrinterIoErr) (hneErr : intErr ≠ wzErr) :
    (∃ (noColInst : PrinterWriteColor ToyNoColorWriter)
       (colorView : PrinterColorSpec → ColorSpecView)
       (hspecView : PrinterHyperlinkSpec → Option (List Std.U8))
       (wm : WriteColorModel ToyNoColorWriter noColInst colorView hspecView),
      (∀ w, wm.supportsColor w = false ∧ wm.supportsHyperlinks w = false) ∧
      (∀ w, noColInst.reset w = ok (.Ok (), w))) ∧
    (∃ (colInst : PrinterWriteColor ToyColorWriter)
       (colorView : PrinterColorSpec → ColorSpecView)
       (hspecView : PrinterHyperlinkSpec → Option (List Std.U8))
       (wm : WriteColorModel ToyColorWriter colInst colorView hspecView),
      wm.supportsColor ⟨true, true, [], none⟩ = true ∧
      wm.supportsHyperlinks ⟨true, true, [], none⟩ = true ∧
      wm.writeAllRel ⟨true, true, [], some 1⟩ [97#u8, 98#u8] (.Err wzErr)
        ⟨true, true, [97#u8], some 0⟩) ∧
    (∃ (cwaFn : ∀ {W : Type}, PrinterWrite W → PrinterCounterWriter W → Slice Std.U8 →
          Result (core.result.Result Unit PrinterIoErr × PrinterCounterWriter W)),
      CounterWriteAllContractFor cwaFn ∧
      ∃ (wInst : PrinterWrite ToyPartialWriter) (isInt : PrinterIoErr → Bool),
        isInt intErr = true ∧ isInt wzErr = false ∧
        WriteAllRun ToyPartialWriter wInst isInt wzErr
          ⟨[], 1, 1⟩ [65#u8, 66#u8] 2 (.Ok ()) ⟨[65#u8, 66#u8], 0, 1⟩) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · let ncWrite : PrinterWrite ToyNoColorWriter :=
      { write := fun w buf => ok (.Ok (Slice.len buf), ⟨w.written ++ buf.val⟩)
        flush := fun w => ok (.Ok (), w)
        write_all := fun w buf => ok (.Ok (), ⟨w.written ++ buf.val⟩) }
    let ncWC : PrinterWriteColor ToyNoColorWriter :=
      { coreiowriteWriteInst := ncWrite
        supports_color := fun _ => ok false
        supports_hyperlinks := fun _ => ok false
        set_color := fun w _ => ok (.Ok (), w)
        set_hyperlink := fun w _ => ok (.Ok (), w)
        reset := fun w => ok (.Ok (), w)
        is_synchronous := fun _ => ok false }
    let wm : WriteColorModel ToyNoColorWriter ncWC (fun _ => {}) (fun _ => none) :=
      { supportsColor := fun _ => false
        supportsHyperlinks := fun _ => false
        writtenBytes := fun w => w.written
        setColorRel := fun w _ r w' => r = .Ok () ∧ w' = w
        resetRel := fun w r w' => r = .Ok () ∧ w' = w
        setHyperlinkRel := fun w _ r w' => r = .Ok () ∧ w' = w
        writeAllRel := fun w bs r w' => r = .Ok () ∧ w' = ⟨w.written ++ bs⟩
        supports_color_spec := fun _ => by simp [ncWC]
        supports_hyperlinks_spec := fun _ => by simp [ncWC]
        set_color_spec := fun _ _ => by simp [ncWC]
        reset_spec := fun _ => by simp [ncWC]
        set_hyperlink_spec := fun _ _ => by simp [ncWC]
        write_all_spec := fun _ _ => by simp [ncWC, ncWrite] }
    exact ⟨ncWC, fun _ => {}, fun _ => none, wm, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · let colWriteAll : ToyColorWriter → Slice Std.U8 →
        Result (core.result.Result Unit PrinterIoErr × ToyColorWriter) := fun w buf =>
      match w.failAfter with
      | none => ok (.Ok (), { w with written := w.written ++ buf.val })
      | some k =>
        if buf.val.length ≤ k then
          let w' : ToyColorWriter :=
            { w with written := w.written ++ buf.val, failAfter := some (k - buf.val.length) }
          ok (.Ok (), w')
        else
          let w' : ToyColorWriter :=
            { w with written := w.written ++ buf.val.take k, failAfter := some 0 }
          ok (.Err wzErr, w')
    let colWrite : PrinterWrite ToyColorWriter :=
      { write := fun w buf => ok (.Ok (Slice.len buf), { w with written := w.written ++ buf.val })
        flush := fun w => ok (.Ok (), w)
        write_all := colWriteAll }
    let colWC : PrinterWriteColor ToyColorWriter :=
      { coreiowriteWriteInst := colWrite
        supports_color := fun w => ok w.supportsColor
        supports_hyperlinks := fun w => ok w.supportsHyperlinks
        set_color := fun w _ => ok (.Ok (), w)
        set_hyperlink := fun w _ => ok (.Ok (), w)
        reset := fun w => ok (.Ok (), w)
        is_synchronous := fun _ => ok false }
    let colWriteAllRel : ToyColorWriter → List Std.U8 →
        core.result.Result Unit PrinterIoErr → ToyColorWriter → Prop := fun w bs r w' =>
      match w.failAfter with
      | none => r = .Ok () ∧ w' = { w with written := w.written ++ bs }
      | some k =>
        if bs.length ≤ k then
          r = .Ok () ∧
            w' = { w with written := w.written ++ bs, failAfter := some (k - bs.length) }
        else
          r = .Err wzErr ∧
            w' = { w with written := w.written ++ bs.take k, failAfter := some 0 }
    let wm : WriteColorModel ToyColorWriter colWC (fun _ => {}) (fun _ => none) :=
      { supportsColor := fun w => w.supportsColor
        supportsHyperlinks := fun w => w.supportsHyperlinks
        writtenBytes := fun w => w.written
        setColorRel := fun w _ r w' => r = .Ok () ∧ w' = w
        resetRel := fun w r w' => r = .Ok () ∧ w' = w
        setHyperlinkRel := fun w _ r w' => r = .Ok () ∧ w' = w
        writeAllRel := colWriteAllRel
        supports_color_spec := fun _ => by simp [colWC]
        supports_hyperlinks_spec := fun _ => by simp [colWC]
        set_color_spec := fun _ _ => by simp [colWC]
        reset_spec := fun _ => by simp [colWC]
        set_hyperlink_spec := fun _ _ => by simp [colWC]
        write_all_spec := fun w buf => by
          cases hf : w.failAfter with
          | none => simp [colWC, colWrite, colWriteAll, colWriteAllRel, hf]
          | some k =>
            by_cases hle : buf.val.length ≤ k
            · simp [colWC, colWrite, colWriteAll, colWriteAllRel, hf, hle]
            · simp only [colWC, colWrite, colWriteAll, colWriteAllRel, hf, hle, ↓reduceIte,
                WP.spec_ok, true_and]
              exact ⟨buf.val.take k, buf.val.drop k, List.take_append_drop k buf.val, rfl⟩ }
    refine ⟨colWC, fun _ => {}, fun _ => none, wm, rfl, rfl, ?_⟩
    simp [wm, colWriteAllRel]
  · let isInt : PrinterIoErr → Bool := fun e => decide (e = intErr)
    let cwaFn : ∀ {W : Type}, PrinterWrite W → PrinterCounterWriter W → Slice Std.U8 →
        Result (core.result.Result Unit PrinterIoErr × PrinterCounterWriter W) :=
      fun {W} wInst cw buf =>
        if h : ∃ written res w',
            WriteAllRun W wInst isInt wzErr cw.wtr buf.val written res w' then
          let written := Classical.choose h
          let h1 := Classical.choose_spec h
          let res := Classical.choose h1
          let h2 := Classical.choose_spec h1
          let w' := Classical.choose h2
          if hOv : cw.count.val + written ≤ U64.max then
            let newCnt : Std.U64 := UScalar.ofNatCore (cw.count.val + written) (by scalar_tac)
            ok (res, { cw with wtr := w', count := newCnt })
          else fail .integerOverflow
        else fail .panic
    have hContract : CounterWriteAllContractFor cwaFn := by
      refine ⟨isInt, wzErr, by simp [isInt, hneErr.symm], ?_, ?_⟩
      · intro W wInst cw buf written res w' hrun hfit
        have hex : ∃ w0 r0 wf, WriteAllRun W wInst isInt wzErr cw.wtr buf.val w0 r0 wf :=
          ⟨written, res, w', hrun⟩
        have hch := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        have ⟨hwEq, hrEq, hwfEq⟩ := writeAllRun_deterministic hch hrun
        dsimp only [cwaFn]
        have hfit' : cw.count.val + Classical.choose hex ≤ U64.max := by rw [hwEq]; exact hfit
        simp only [hex, hfit', ↓reduceDIte, WP.spec_ok]
        exact ⟨hrEq, hwfEq, by rw [UScalar.ofNatCore_val_eq, hwEq], trivial⟩
      · intro W wInst cw buf written res w' hrun hov
        have hex : ∃ w0 r0 wf, WriteAllRun W wInst isInt wzErr cw.wtr buf.val w0 r0 wf :=
          ⟨written, res, w', hrun⟩
        have hch := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        have ⟨hwEq, _, _⟩ := writeAllRun_deterministic hch hrun
        have hnot : ¬ (cw.count.val + written ≤ U64.max) := Nat.not_le.mpr hov
        simp only [cwaFn, hex, ↓reduceDIte, hwEq, hnot]
    let pWrite : PrinterWrite ToyPartialWriter :=
      { write := fun w buf =>
          if w.interruptsLeft > 0 then
            ok (.Err intErr, { w with interruptsLeft := w.interruptsLeft - 1 })
          else
            let k := min w.chunkMax buf.val.length
            have hk : k < 2 ^ UScalarTy.Usize.numBits := by
              have hle : k ≤ buf.val.length := Nat.min_le_right _ _
              have hbp := buf.property
              scalar_tac
            ok (.Ok (UScalar.ofNatCore k hk), { w with written := w.written ++ buf.val.take k })
        flush := fun w => ok (.Ok (), w)
        write_all := fun w buf => ok (.Ok (), { w with written := w.written ++ buf.val }) }
    have hRun : WriteAllRun ToyPartialWriter pWrite isInt wzErr
        ⟨[], 1, 1⟩ [65#u8, 66#u8] 2 (.Ok ()) ⟨[65#u8, 66#u8], 0, 1⟩ := by
      let sAB : Slice Std.U8 := Slice.from [65#u8, 66#u8] (by scalar_tac)
      let sB : Slice Std.U8 := Slice.from [66#u8] (by scalar_tac)
      let w0 : ToyPartialWriter := ⟨[], 1, 1⟩
      let w1 : ToyPartialWriter := ⟨[], 0, 1⟩
      let w2 : ToyPartialWriter := ⟨[65#u8], 0, 1⟩
      let w3 : ToyPartialWriter := ⟨[65#u8, 66#u8], 0, 1⟩
      apply WriteAllRun.stepInterrupted (w := w0) (w1 := w1) (w' := w3)
        (rem := [65#u8, 66#u8]) (k := 2) (res := .Ok ()) (by simp)
      · exact ⟨sAB, intErr, rfl, by simp [isInt], by simp [pWrite, w0, w1]⟩
      · have h1 : WriteAllRun ToyPartialWriter pWrite isInt wzErr
            w1 [65#u8, 66#u8] (1 + (1 + 0)) (.Ok ()) w3 := by
          apply WriteAllRun.stepOk (w := w1) (w1 := w2) (w' := w3)
            (rem := [65#u8, 66#u8]) (n := 1) (k := 1 + 0) (res := .Ok ())
            (by simp) (by scalar_tac) (by simp)
          · refine ⟨sAB, 1#usize, rfl, rfl, ?_⟩
            simp [pWrite, sAB, w1, w2]
          · apply WriteAllRun.stepOk (w := w2) (w1 := w3) (w' := w3)
              (rem := [66#u8]) (n := 1) (k := 0) (res := .Ok ())
              (by simp) (by scalar_tac) (by simp)
            · refine ⟨sB, 1#usize, rfl, rfl, ?_⟩
              simp [pWrite, sB, w2, w3]
            · exact WriteAllRun.done w3
        simpa using h1
    exact ⟨cwaFn, hContract, pWrite, isInt, by simp [isInt], by simp [isInt, hneErr.symm], hRun⟩

private theorem one_le_durationMaxNanos : 1 ≤ durationMaxNanos := by
  unfold durationMaxNanos
  exact Nat.le_of_ble_eq_true rfl

private theorem witness_part_core_types :
    (∃ csDef csClone csEq csIsNone csClear csSetFg csBg csSetBg csSetBold
       csSetIntense csSetUnderline csSetItalic,
      ColorSpecOpsModelFor (id : ColorSpecView → ColorSpecView)
        csDef csClone csEq csIsNone csClear csSetFg csBg csSetBg csSetBold
        csSetIntense csSetUnderline csSetItalic) ∧
    (∃ rcNew rcInto rcBorrow rcDeref rcGetMut rcClone,
      RefCellOpsModelFor (id : List Std.U8 → List Std.U8) (id : List Std.U8 → List Std.U8)
        rcNew rcInto rcBorrow rcDeref rcGetMut rcClone) ∧
    (∃ ocNew ocGetOrInit ocClone,
      OnceCellOpsModelFor (id : Option (Option (List Std.U8)) → Option (Option (List Std.U8)))
        ocNew ocGetOrInit ocClone) ∧
    (∃ arcNew arcClone arcDeref arcDef arcEq,
      ArcOpsModelFor (id : Nat → Nat) arcNew arcClone arcDeref arcDef arcEq) ∧
    (∃ dDef dEq dAdd dAddAssign,
      DurationOpsModelFor (fun (d : ToyDuration) => d.val) dDef dEq dAdd dAddAssign ∧
      dAdd ⟨durationMaxNanos, Nat.le_refl _⟩ ⟨1, one_le_durationMaxNanos⟩ =
        fail .panic) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨ok {}, fun c => ok c, fun a b => ok (decide (a = b)),
      fun c => ok c.isNone, fun c => ok c.clear,
      fun c fg => ok ({ c with fg := fg }, id), fun c => ok c.bg,
      fun c bg => ok ({ c with bg := bg }, id),
      fun c b => ok ({ c with bold := b }, id),
      fun c b => ok ({ c with intense := b }, id),
      fun c b => ok ({ c with underline := b }, id),
      fun c b => ok ({ c with italic := b }, id), ?_⟩
    refine ⟨by simp, fun _ => by simp, fun _ _ => by simp, fun _ => by simp,
      fun _ => by simp, fun _ _ => by simp, fun _ => by simp, fun _ _ => by simp,
      fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  · refine ⟨fun x => ok x, fun x => ok x, fun x => ok x, fun x => ok x,
      fun x => ok (x, id), fun cInst x => cInst.clone x, ?_⟩
    refine ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ => by simp,
      fun _ => by simp, fun _ _ _ h => h⟩
  · refine ⟨ok none,
      fun fnInst oc f => match oc with | some v => ok v | none => fnInst.call_once f (),
      fun cInst oc => match oc with
        | none => ok none
        | some v => do let y ← cInst.clone v; ok (some y), ?_⟩
    refine ⟨by simp, ?_, ?_⟩
    · intro F fnInst oc f P h
      cases oc with
      | none => exact h
      | some v => simpa using h
    · intro cInst oc
      cases oc with
      | none => simp
      | some v =>
        intro v' h
        exact WP.spec_bind h (fun y hy => by subst hy; simp)
  · refine ⟨fun x => ok x, fun x => ok x, fun x => ok x,
      fun dInst => dInst.default, fun eqInst a b => eqInst.eq a b, ?_⟩
    exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp,
      fun _ _ h => h, fun _ _ _ _ h => h⟩
  · let dDef : Result ToyDuration := ok ⟨0, Nat.zero_le _⟩
    let dEq : ToyDuration → ToyDuration → Result Bool := fun a b => ok (decide (a.val = b.val))
    let dAdd : ToyDuration → ToyDuration → Result ToyDuration := fun a b =>
      if h : a.val + b.val ≤ durationMaxNanos then ok ⟨a.val + b.val, h⟩ else fail .panic
    refine ⟨dDef, dEq, dAdd, dAdd, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro d; exact d.property
    · intro d1 d2 h; exact Subtype.ext h
    · intro n hn; exact ⟨⟨n, hn⟩, rfl⟩
    · simp [dDef]
    · intro a b; simp [dEq]
    · intro a b h; simp [dAdd, h]
    · intro a b h
      have hnot : ¬ (a.val + b.val ≤ durationMaxNanos) := Nat.not_le.mpr h
      simp [dAdd, hnot]
    · intro a b h; simp [dAdd, h]
    · intro a b h
      have hnot : ¬ (a.val + b.val ≤ durationMaxNanos) := Nat.not_le.mpr h
      simp [dAdd, hnot]
    · have hnot := Nat.not_succ_le_self durationMaxNanos
      simp [dAdd, hnot]

private theorem witness_part_text_path_aliases :
    (∃ tcFromStr tcInvalid tcToStr,
      TermcolorParseColorModelFor (id : String → String) tcFromStr tcInvalid tcToStr) ∧
    (∃ hsOpen hsClose,
      HyperlinkSpecModelFor (id : Option (List Std.U8) → Option (List Std.U8)) hsOpen hsClose) ∧
    (∃ ncNew, NoColorModelFor (fun (nc : ToyNoColorWriter) => nc.written) ncNew) ∧
    (∃ chNext, StrCharsNextModelFor (id : List Char → List Char) chNext) ∧
    (∃ pAsOs osAsBytes osFromBytes pNew pbDeref pAsRef pCanon iNow iElapsed pLossy,
      PathStdOpsModelFor (fun (s : Slice Std.U8) => s.val) (fun (s : Slice Std.U8) => s.val)
        (fun (s : Slice Std.U8) => s.val)
        (fun bs => (.Ok bs : core.result.Result (List Std.U8) Unit))
        pAsOs osAsBytes osFromBytes pNew pbDeref pAsRef pCanon
        (iNow : Result Unit) (iElapsed : Unit → Result ToyDuration) ∧
      PathToBytesLossyAligned (fun (s : Slice Std.U8) => s.val) pAsOs osAsBytes pLossy ∧
      (∃ (s : Slice Std.U8) (os p : Slice Std.U8),
        s.val = [255#u8, 47#u8] ∧ osFromBytes s = ok os ∧ pNew os = ok p ∧
        pLossy p = ok (.Borrowed s))) ∧
    (∃ bstrDec, BstrUtf8DecodeModelFor bstrDec) ∧
    (∃ haFn faFn, HyperlinkAliasesModelFor haFn ∧ FindAliasModelFor faFn) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let tcFromStr : Str → Result (core.result.Result PrinterColor String) := fun st =>
      match strToString st with
      | some s =>
        match parseTermcolorColorVal s with
        | some col => ok (.Ok col)
        | none => ok (.Err s)
      | none => fail .panic
    let tcInvalid : String → Result Str := fun s =>
      if h : (stringUtf8Bytes s).length ≤ Usize.max then ok (Slice.from (stringUtf8Bytes s) h)
      else fail .panic
    refine ⟨tcFromStr, tcInvalid, fun s => ok (termcolorParseErrorMsg s), ?_, ?_, ?_⟩
    · intro st s hst
      simp only [tcFromStr, strToString_of_utf8Bytes st s hst]
      cases hp : parseTermcolorColorVal s with
      | some col => simp
      | none => simp
    · intro s hs
      have hu : (stringUtf8Bytes s).length ≤ Usize.max := stringRepresentable_fits_usize s hs
      dsimp only [tcInvalid]; unfold Str at *
      simp only [hu, ↓reduceDIte, WP.spec_ok, Slice.from_val]; rfl
    · intro s; simp
  · refine ⟨fun uri => ok (some uri.val), ok none, fun _ => by simp, by simp⟩
  · refine ⟨fun w => ok ⟨w⟩, fun _ => by simp⟩
  · refine ⟨fun cs => match cs with | [] => ok (none, []) | c :: rest => ok (some c, rest), ?_⟩
    intro cs
    cases cs <;> simp
  · refine ⟨fun p => ok p, fun os => ok os, fun s => ok s, fun os => ok os, fun pb => ok pb,
      fun p => ok p, fun p => ok (.Ok p), ok (), fun _ => ok ⟨0, Nat.zero_le _⟩,
      fun p => ok (.Borrowed p), ?_, ?_, ?_⟩
    · exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ => by simp,
        fun _ => by simp, fun _ => by simp, fun _ => by simp, ⟨(), by simp⟩, fun _ => by simp⟩
    · intro p _
      simp [cowBytesOf]
    · let sBad : Slice Std.U8 := Slice.from [255#u8, 47#u8] (by scalar_tac)
      exact ⟨sBad, sBad, sBad, rfl, rfl, rfl, rfl⟩
  · let bstrDec : Slice Std.U8 → Result (Option Char × Std.Usize) := fun s =>
      let p := decodeUtf8Step s.val
      if h : p.2 < 2 ^ UScalarTy.Usize.numBits then
        ok (p.1, UScalar.ofNatCore p.2 h)
      else fail .panic
    refine ⟨bstrDec, ?_⟩
    intro s
    have hle : (decodeUtf8Step s.val).2 ≤ s.val.length := by
      cases hs : s.val with
      | nil => simp [decodeUtf8Step]
      | cons b rest =>
        have hpos := decodeUtf8Step_pos_le (b :: rest) (List.cons_ne_nil _ _)
        simpa [hs] using hpos.2
    have hlt : (decodeUtf8Step s.val).2 < 2 ^ UScalarTy.Usize.numBits := by
      have hsp := s.property
      scalar_tac
    simp only [bstrDec, hlt, ↓reduceDIte, WP.spec_ok, UScalar.ofNatCore_val_eq, true_and]
    exact fun hne => decodeUtf8Step_pos_le s.val hne
  · rcases extracted_hyperlink_pattern_aliases with ⟨sl, hsl, _, _, _⟩
    refine ⟨ok { slice := sl },
      fun aliasName => ok (findExtractedAliasFormat sl.val aliasName),
      ⟨sl, hsl, by simp only [WP.spec_ok]; rfl⟩,
      ⟨sl, hsl, ?_⟩⟩
    intro aliasName
    cases hf : findExtractedAliasFormat sl.val aliasName with
    | none => simp [hf]
    | some target =>
      simp only [hf, WP.spec_ok]
      exact ⟨target, rfl, rfl⟩

/-- Master joint returning witness proving simultaneous inhabitation of EVERY
shared parameterized operational boundary model in `Specs.Defs.GrepPrinter`:
1. `ColorSpecOpsModelFor` (9-field `ColorSpecView` incl. `reset`)
2. `RefCellOpsModelFor`, `OnceCellOpsModelFor`, `ArcOpsModelFor`
3. `DurationOpsModelFor` (faithful, injective, surjective, zero + positive + max overflow)
4. `StringAllocOpsModelFor` (`StringRepresentable`-guarded + Unicode keyword lowercase)
5. `TermcolorParseColorModelFor` (exact `+1`, `0x+ff,0,1`, `blacK`, error messages)
6. `HyperlinkSpecModelFor` (`open`/`close`) & `NoColorModelFor`
7. `StrCharsNextModelFor` (terminating char iterator)
8. `PathStdOpsModelFor` + `PathToBytesLossyAligned` (aligned non-empty `"books/sherlock"`
   and invalid UTF-8 `[0xFF, 0x2F]` round-trips)
9. `BstrUtf8DecodeModelFor`
10. BOTH a plain no-op `NoColor` `WriteColorModel` (`set_color`/`reset`/`set_hyperlink`
    leave state unchanged!) AND a colored+hyperlink `WriteColorModel` (witnessing both
    full colored+hyperlink write AND partial-display-write failure with exact `Err`)
11. `CounterWriteAllContractFor` with an actual `WriteAllRun` exhibiting `Interrupted`
    retry + partial writes + exact count increment + overflow failure
12. `HyperlinkAliasesModelFor` & `FindAliasModelFor` bridged directly to the real
    extracted `hyperlink.aliases.HYPERLINK_PATTERN_ALIASES`! -/
theorem grepPrinter_master_joint_witness :
    (∃ csDef csClone csEq csIsNone csClear csSetFg csBg csSetBg csSetBold
       csSetIntense csSetUnderline csSetItalic,
      ColorSpecOpsModelFor (id : ColorSpecView → ColorSpecView)
        csDef csClone csEq csIsNone csClear csSetFg csBg csSetBg csSetBold
        csSetIntense csSetUnderline csSetItalic) ∧
    (∃ rcNew rcInto rcBorrow rcDeref rcGetMut rcClone,
      RefCellOpsModelFor (id : List Std.U8 → List Std.U8) (id : List Std.U8 → List Std.U8)
        rcNew rcInto rcBorrow rcDeref rcGetMut rcClone) ∧
    (∃ ocNew ocGetOrInit ocClone,
      OnceCellOpsModelFor (id : Option (Option (List Std.U8)) → Option (Option (List Std.U8)))
        ocNew ocGetOrInit ocClone) ∧
    (∃ arcNew arcClone arcDeref arcDef arcEq,
      ArcOpsModelFor (id : Nat → Nat) arcNew arcClone arcDeref arcDef arcEq) ∧
    (∃ dDef dEq dAdd dAddAssign,
      DurationOpsModelFor (fun (d : ToyDuration) => d.val) dDef dEq dAdd dAddAssign ∧
      dAdd ⟨durationMaxNanos, Nat.le_refl _⟩ ⟨1, one_le_durationMaxNanos⟩ =
        fail .panic) ∧
    (∃ sNew sClear sPush sDeref sAsBytes sClone sEq sLower sToStr sToOwned sLossy,
      StringAllocOpsModelFor unicodeLowerKeywordStr
        sNew sClear sPush sDeref sAsBytes sClone sEq sLower sToStr sToOwned sLossy) ∧
    (∃ tcFromStr tcInvalid tcToStr,
      TermcolorParseColorModelFor (id : String → String) tcFromStr tcInvalid tcToStr) ∧
    (∃ hsOpen hsClose,
      HyperlinkSpecModelFor (id : Option (List Std.U8) → Option (List Std.U8)) hsOpen hsClose) ∧
    (∃ ncNew, NoColorModelFor (fun (nc : ToyNoColorWriter) => nc.written) ncNew) ∧
    (∃ chNext, StrCharsNextModelFor (id : List Char → List Char) chNext) ∧
    (∃ pAsOs osAsBytes osFromBytes pNew pbDeref pAsRef pCanon iNow iElapsed pLossy,
      PathStdOpsModelFor (fun (s : Slice Std.U8) => s.val) (fun (s : Slice Std.U8) => s.val)
        (fun (s : Slice Std.U8) => s.val)
        (fun bs => (.Ok bs : core.result.Result (List Std.U8) Unit))
        pAsOs osAsBytes osFromBytes pNew pbDeref pAsRef pCanon
        (iNow : Result Unit) (iElapsed : Unit → Result ToyDuration) ∧
      PathToBytesLossyAligned (fun (s : Slice Std.U8) => s.val) pAsOs osAsBytes pLossy ∧
      (∃ (s : Slice Std.U8) (os p : Slice Std.U8),
        s.val = [255#u8, 47#u8] ∧ osFromBytes s = ok os ∧ pNew os = ok p ∧
        pLossy p = ok (.Borrowed s))) ∧
    (∃ bstrDec, BstrUtf8DecodeModelFor bstrDec) ∧
    (∀ (intErr wzErr : PrinterIoErr), intErr ≠ wzErr →
      (∃ (noColInst : PrinterWriteColor ToyNoColorWriter)
         (colorView : PrinterColorSpec → ColorSpecView)
         (hspecView : PrinterHyperlinkSpec → Option (List Std.U8))
         (wm : WriteColorModel ToyNoColorWriter noColInst colorView hspecView),
        (∀ w, wm.supportsColor w = false ∧ wm.supportsHyperlinks w = false) ∧
        (∀ w, noColInst.reset w = ok (.Ok (), w))) ∧
      (∃ (colInst : PrinterWriteColor ToyColorWriter)
         (colorView : PrinterColorSpec → ColorSpecView)
         (hspecView : PrinterHyperlinkSpec → Option (List Std.U8))
         (wm : WriteColorModel ToyColorWriter colInst colorView hspecView),
        wm.supportsColor ⟨true, true, [], none⟩ = true ∧
        wm.supportsHyperlinks ⟨true, true, [], none⟩ = true ∧
        wm.writeAllRel ⟨true, true, [], some 1⟩ [97#u8, 98#u8] (.Err wzErr)
          ⟨true, true, [97#u8], some 0⟩) ∧
      (∃ (cwaFn : ∀ {W : Type}, PrinterWrite W → PrinterCounterWriter W → Slice Std.U8 →
            Result (core.result.Result Unit PrinterIoErr × PrinterCounterWriter W)),
        CounterWriteAllContractFor cwaFn ∧
        ∃ (wInst : PrinterWrite ToyPartialWriter) (isInt : PrinterIoErr → Bool),
          isInt intErr = true ∧ isInt wzErr = false ∧
          WriteAllRun ToyPartialWriter wInst isInt wzErr
            ⟨[], 1, 1⟩ [65#u8, 66#u8] 2 (.Ok ()) ⟨[65#u8, 66#u8], 0, 1⟩)) ∧
    (∃ haFn faFn, HyperlinkAliasesModelFor haFn ∧ FindAliasModelFor faFn) := by
  rcases witness_part_core_types with ⟨h1, h2, h3, h4, h5⟩
  rcases witness_part_text_path_aliases with ⟨h7, h8, h9, h10, h11, h12, h14⟩
  exact ⟨h1, h2, h3, h4, h5, witness_part_string_alloc,
    h7, h8, h9, h10, h11, h12, witness_part_writers, h14⟩

end Specs.Defs.GrepPrinter
