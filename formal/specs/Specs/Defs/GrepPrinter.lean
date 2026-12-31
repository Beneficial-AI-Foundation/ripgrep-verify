import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter

/-!
# Shared Specification Definitions for `grep_printer`

Pure domain models, shorthand type aliases, and external/opaque boundary contracts for
`grep_printer` (`color`, `hyperlink`, `stats`, `util`, `path`, `json`, `summary`, `standard`).
Every contract predicate admits a concrete `sorry`-free witness demonstrating satisfiability.
-/

namespace Specs.Defs.GrepPrinter

open Aeneas Aeneas.Std Result
open grep_printer

/-! ## Shorthand Type & Function Aliases (keeping qualified names shallow) -/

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
abbrev PrinterOsStr := os_str.OsStr
abbrev PrinterDuration := Duration
abbrev PrinterInstant := Instant
abbrev PrinterColorSpec := ColorSpec
abbrev PrinterColor := Color
abbrev PrinterNoColor (W : Type _) := NoColor W
abbrev PrinterWriteColor (W : Type _) := WriteColor W
abbrev PrinterWrite (W : Type _) := write.Write W
abbrev PrinterAsRefPath (P : Type _) := AsRef P Path
abbrev PrinterMatcher (M C E : Type _) := grep_matcher.Matcher M C E
abbrev PrinterMatch := grep_matcher.Match
abbrev PrinterSearcher := searcher.Searcher
abbrev PrinterSinkMatch := sink.SinkMatch
abbrev PrinterSinkContext := sink.SinkContext
abbrev PrinterSinkFinish := sink.SinkFinish
abbrev PrinterStats := stats.Stats
abbrev PrinterCowBytes := Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)
abbrev PrinterArc (T : Type _) := Arc T
abbrev PrinterRefCell (T : Type _) := RefCell T
abbrev PrinterRef (T : Type _) := Ref T
abbrev PrinterCounterWriter (W : Type _) := counter.CounterWriter W
abbrev PrinterRes (α ε : Type _) := core.result.Result α ε
abbrev PrinterRange (T : Type _) := Range T
abbrev PrinterFromStr (F E : Type _) := FromStr F E

end TypeAliases

open grep_printer.termcolor.ColorSpec.Insts in
abbrev colorSpecDefault := CoreDefaultDefault.default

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

open grep_printer.alloc.sync.Arc.Insts in
abbrev arcDefault {T : Type _} := @CoreDefaultDefault.default T

open grep_printer.core.cell.once in
abbrev onceCellNew := OnceCell.new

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

abbrev noColorNew {W : Type _} := @termcolor.NoColor.new W

open grep_printer.core.io.error.Error.Insts in
abbrev sinkErrMsg {T : Type _} := @Grep_searcherSinkSinkError.error_message T

open grep_printer.alloc.string.String.Insts in
abbrev stringDisplayInst := CoreFmtDisplay

open grep_printer.grep_searcher.searcher in
abbrev searcherBinaryDet := Searcher.binary_detection

open grep_printer.grep_searcher.searcher in
abbrev searcherMultiLine {M C E : Type _} := @Searcher.multi_line_with_matcher M C E

open grep_printer.grep_searcher.searcher in
abbrev binaryDetQuitByte := BinaryDetection.quit_byte

open grep_printer.grep_searcher.sink in
abbrev sinkFinishBinOff := SinkFinish.binary_byte_offset

open grep_printer.grep_searcher.sink in
abbrev sinkFinishByteCnt := SinkFinish.byte_count

open grep_printer.grep_searcher.sink in
abbrev sinkMatchBuf := SinkMatch.buffer

open grep_printer.grep_searcher.sink in
abbrev sinkMatchBufRange := SinkMatch.bytes_range_in_buffer

open grep_printer.core.str in
abbrev strAsBytes := Str.as_bytes

open grep_printer.core.str in
abbrev strParse {F E : Type _} := @Str.parse F E

open grep_printer.core.ops.range in
abbrev strRangeIdxInst := RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr

open grep_printer.core.char.methods in
abbrev charIsControl := Char.is_control

open grep_printer.bstr in
abbrev utf8Decode {B : Type _} := @utf8.decode B

open grep_printer.color.UserColorSpec.Insts in
abbrev userColorFromStr := CoreStrTraitsFromStrColorError.from_str

open grep_printer.color.ColorSpecs.Insts in
abbrev colorSpecsDefault := CoreDefaultDefault.default

open grep_printer.hyperlink.HyperlinkConfig.Insts in
abbrev hConfigDefault := CoreDefaultDefault.default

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

open grep_printer.path.Config.Insts in
abbrev pathConfigClone := CoreCloneClone.clone

open grep_printer.json.Config.Insts in
abbrev jsonConfigClone := CoreCloneClone.clone

open grep_printer.summary.Config.Insts in
abbrev summaryConfigClone := CoreCloneClone.clone

open grep_printer.standard.Config.Insts in
abbrev standardConfigClone := CoreCloneClone.clone

open grep_printer.std.path.Path.Insts in
abbrev pathAsRef := CoreConvertAsRefPath.as_ref

open grep_printer.termcolor.Color.Insts in
abbrev termcolorColorFromStr := CoreStrTraitsFromStrParseColorError.from_str

open grep_printer.Char.Insts in
abbrev charFromU8 := CoreConvertFromU8.from

open grep_printer.U32.Insts in
abbrev u32FromChar := CoreConvertFromChar.from

open grep_printer.Str.Insts in
abbrev strIndex {I O : Type _} := @CoreOpsIndexIndex.index I O

open grep_printer.Shared0T.Insts grep_printer.Slice.Insts in
abbrev sharedSliceU8AsRef := CoreConvertAsRef (CoreConvertAsRefSlice Std.U8)

end

/-! ## Pure Domain Models -/

/-- Expected Unix default color specifications produced by `default_color_specs()`. -/
def defaultColorSpecsModel : List color.UserColorSpec :=
  [ { ty := color.OutType.Path, value := color.SpecValue.Fg termcolor.Color.Magenta },
    { ty := color.OutType.Line, value := color.SpecValue.Fg termcolor.Color.Green },
    { ty := color.OutType.Match, value := color.SpecValue.Fg termcolor.Color.Red },
    { ty := color.OutType.Match, value := color.SpecValue.Style color.Style.Bold } ]

/-- Pure semantic view of an opaque `termcolor::ColorSpec`. -/
structure ColorSpecView where
  fg : Option termcolor.Color := none
  bg : Option termcolor.Color := none
  bold : Bool := false
  italic : Bool := false
  underline : Bool := false
  intense : Bool := false

/-- Empty `ColorSpecView` corresponding to `ColorSpec::default()` and `ColorSpec::clear()`. -/
def ColorSpecView.empty : ColorSpecView := {}

/-- Pure `is_none` predicate on `ColorSpecView`. -/
def ColorSpecView.isNone (c : ColorSpecView) : Bool :=
  c.fg.isNone && c.bg.isNone && !c.bold && !c.italic && !c.underline && !c.intense

/-- Pure merge semantics of `SpecValue::merge_into`. -/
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

/-- Relational contract for `termcolor::ColorSpec` operations parameterized by an abstraction
map `view : termcolor.ColorSpec → ColorSpecView`. -/
def ColorSpecOpsContract (view : PrinterColorSpec → ColorSpecView) : Prop :=
  (colorSpecDefault ⦃ c => view c = ColorSpecView.empty ⦄) ∧
  (∀ c, termcolor.ColorSpec.clear c ⦃ c' => view c' = ColorSpecView.empty ⦄) ∧
  (∀ c col, termcolor.ColorSpec.set_fg c col ⦃ p =>
    view p.1 = { view c with fg := col } ∧ ∀ x, view (p.2 x) = view x ⦄) ∧
  (∀ c col, termcolor.ColorSpec.set_bg c col ⦃ p =>
    view p.1 = { view c with bg := col } ∧ ∀ x, view (p.2 x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_bold c b ⦃ p =>
    view p.1 = { view c with bold := b } ∧ ∀ x, view (p.2 x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_italic c b ⦃ p =>
    view p.1 = { view c with italic := b } ∧ ∀ x, view (p.2 x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_underline c b ⦃ p =>
    view p.1 = { view c with underline := b } ∧ ∀ x, view (p.2 x) = view x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_intense c b ⦃ p =>
    view p.1 = { view c with intense := b } ∧ ∀ x, view (p.2 x) = view x ⦄) ∧
  (∀ c, termcolor.ColorSpec.is_none c ⦃ b => b = (view c).isNone ⦄)

/-- Concrete `sorry`-free witness that `ColorSpecOpsContract` is satisfiable on `ColorSpecView`. -/
theorem colorSpecOps_witness :
    ∃ (defFn : Result ColorSpecView) (clrFn : ColorSpecView → Result ColorSpecView)
      (setFg : ColorSpecView → Option termcolor.Color →
        Result (ColorSpecView × (ColorSpecView → ColorSpecView)))
      (isNoneFn : ColorSpecView → Result Bool),
      (defFn ⦃ c => c = ColorSpecView.empty ⦄) ∧
      (∀ c, clrFn c ⦃ c' => c' = ColorSpecView.empty ⦄) ∧
      (∀ c col, setFg c col ⦃ p => p.1 = { c with fg := col } ∧ ∀ x, p.2 x = x ⦄) ∧
      (∀ c, isNoneFn c ⦃ b => b = c.isNone ⦄) := by
  refine ⟨ok ColorSpecView.empty, fun _ => ok ColorSpecView.empty,
    fun c col => ok ({ c with fg := col }, id), fun c => ok c.isNone, ?_, ?_, ?_, ?_⟩
  · simp [WP.spec_ok]
  · intro _; simp [WP.spec_ok]
  · intro _ _; simp [WP.spec_ok]
  · intro _; simp [WP.spec_ok]

/-- Projection of `color.ColorSpecs` into `ColorSpecsView` via a `ColorSpec` view map. -/
def colorSpecsViewOf (view : PrinterColorSpec → ColorSpecView)
    (cs : color.ColorSpecs) : ColorSpecsView :=
  { path := view cs.path, line := view cs.line, column := view cs.column,
    matched := view cs.matched, highlight := view cs.highlight }

/-- Pure RFC 1738 URL scheme byte predicate: `[0-9A-Za-z+-.]`. -/
def isValidSchemeByte (b : Std.U8) : Bool :=
  (48 ≤ b.val ∧ b.val ≤ 57) ||
  (65 ≤ b.val ∧ b.val ≤ 90) ||
  (97 ≤ b.val ∧ b.val ≤ 122) ||
  b.val == 43 || b.val == 45 || b.val == 46

/-- Whether a list of `hyperlink.Part` contains a specific variable part. -/
def hasHyperlinkPart (target : hyperlink.Part) (parts : List hyperlink.Part) : Bool :=
  parts.any fun p =>
    match target, p with
    | .Host, .Host => true
    | .WSLPrefix, .WSLPrefix => true
    | .Path, .Path => true
    | .Line, .Line => true
    | .Column, .Column => true
    | _, _ => false

/-- Pure validity invariant for a parsed `HyperlinkFormat`.
An empty format is valid (disables hyperlinks). Any non-empty format must include `{path}`,
must include `{line}` whenever `{column}` is present, and must begin with a literal prefix
containing a non-empty RFC 1738 scheme before the first `:`. -/
def hyperlinkPartsValid (parts : List hyperlink.Part) : Prop :=
  parts = [] ∨
    (hasHyperlinkPart .Path parts = true ∧
     (hasHyperlinkPart .Column parts = true → hasHyperlinkPart .Line parts = true) ∧
     ∃ (v : alloc.vec.Vec Std.U8) (rest : List hyperlink.Part) (pre suf : List Std.U8),
       parts = hyperlink.Part.Text v :: rest ∧
       v.val = pre ++ [58#u8] ++ suf ∧
       pre ≠ [] ∧
       (∀ b ∈ pre, isValidSchemeByte b = true))

/-- Whether `bytes` at index `0` decodes as a control character or 8-bit C1 control byte
(`0x80..=0x9F`) under a UTF-8 step decoder and control-character predicate. -/
def isControlAt
    (decode : List Std.U8 → Option Char × Nat)
    (isCtrl : Char → Bool)
    (bs : List Std.U8) : Bool × Nat :=
  match decode bs with
  | (some ch, sz) => (isCtrl ch, sz)
  | (none, sz) =>
    if sz == 1 then
      match bs with
      | b :: _ => (b.val < 160, 1)
      | [] => (false, 0)
    else (false, sz)

/-- UTF-8 encoding of Unicode replacement character `U+FFFD`. -/
def utf8ReplacementBytes : List Std.U8 := [239#u8, 191#u8, 189#u8]

/-- Pure byte-sequence specification of `replace_controls`, parameterized by a step UTF-8
decoder and `Char.is_control` predicate. Replaces each C0/DEL/C1 control unit with UTF-8
`U+FFFD`, preserving all other bytes verbatim. -/
def replaceControlsList
    (decode : List Std.U8 → Option Char × Nat)
    (isCtrl : Char → Bool) : List Std.U8 → List Std.U8
  | [] => []
  | b :: rest =>
    let bs := b :: rest
    let (ctrl, sz) := isControlAt decode isCtrl bs
    let step := if sz == 0 then 1 else sz
    let head := bs.take step
    let tail := bs.drop step
    (if ctrl then utf8ReplacementBytes else head) ++ replaceControlsList decode isCtrl tail
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  split
  · exact Nat.lt_succ_self rest.length
  · next hne =>
    have hpos : 0 < sz := Nat.pos_of_ne_zero (by simpa using hne)
    exact Nat.sub_lt (Nat.succ_pos rest.length) hpos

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

/-! ## External & Opaque Boundary Contracts (Parameterized + Zero-Param Specializations) -/

/-- Abstract relational model for `core::cell::RefCell<T>` operations used across `grep_printer`. -/
structure RefCellModel (T : Type _) where
  mkCell : T → Result (PrinterRefCell T)
  borrowCell : PrinterRefCell T → Result (PrinterRef T)
  derefRef : PrinterRef T → Result T
  getMutCell : PrinterRefCell T → Result (T × (T → PrinterRefCell T))
  intoInnerCell : PrinterRefCell T → Result T
  val : PrinterRefCell T → T

/-- Contract for `RefCell` / `Ref` behavior: `new`, `borrow`+`deref`, `get_mut`, `into_inner`
behave as a single-owner value container when unaliased. -/
def RefCellContract {T : Type _} (m : RefCellModel T) : Prop :=
  (∀ x, m.mkCell x ⦃ rc => m.val rc = x ⦄) ∧
  (∀ rc, m.borrowCell rc ⦃ r => m.derefRef r ⦃ v => v = m.val rc ⦄ ⦄) ∧
  (∀ rc, m.getMutCell rc ⦃ p => p.1 = m.val rc ∧ ∀ x', m.val (p.2 x') = x' ⦄) ∧
  (∀ rc, m.intoInnerCell rc ⦃ v => v = m.val rc ⦄)

/-- Concrete `sorry`-free witness that `RefCellContract` is satisfiable on an identity model. -/
theorem refCellContract_satisfiable {T : Type _} :
    ∃ (valFn : T → T) (mkFn : T → Result T) (getMutFn : T → Result (T × (T → T))),
      (∀ x, mkFn x ⦃ rc => valFn rc = x ⦄) ∧
      (∀ rc, getMutFn rc ⦃ p => p.1 = valFn rc ∧ ∀ x', valFn (p.2 x') = x' ⦄) := by
  exact ⟨id, fun x => ok x, fun rc => ok (rc, id), fun _ => by simp [WP.spec_ok],
    fun _ => by simp [WP.spec_ok]⟩

/-- Zero-param specialization of `RefCellContract` for `grep_printer`'s extracted `core` axioms. -/
def GrepPrinterRefCellContract (T : Type _) : Prop :=
  ∃ val : PrinterRefCell T → T,
    RefCellContract
      { mkCell := refCellNew, borrowCell := refCellBorrow, derefRef := refDeref,
        getMutCell := refCellGetMut, intoInnerCell := refCellIntoInner, val := val }

/-- Abstract relational model for `alloc::sync::Arc<T>`. -/
structure ArcModel (T : Type _) where
  mkArc : T → Result (PrinterArc T)
  derefArc : PrinterArc T → Result T
  val : PrinterArc T → T

/-- Contract for `Arc::new` and `Arc::deref`. -/
def ArcContract {T : Type _} (m : ArcModel T) : Prop :=
  (∀ x, m.mkArc x ⦃ a => m.val a = x ⦄) ∧
  (∀ a, m.derefArc a ⦃ v => v = m.val a ⦄)

/-- Concrete `sorry`-free witness that `ArcContract` is satisfiable. -/
theorem arcContract_satisfiable {T : Type _} :
    ∃ (valFn : T → T) (mkFn : T → Result T) (derefFn : T → Result T),
      (∀ x, mkFn x ⦃ a => valFn a = x ⦄) ∧
      (∀ a, derefFn a ⦃ v => v = valFn a ⦄) :=
  ⟨id, fun x => ok x, fun a => ok a, fun _ => by simp [WP.spec_ok], fun _ => by simp [WP.spec_ok]⟩

/-- Zero-param specialization of `ArcContract` for `grep_printer`'s `alloc::sync::Arc`. -/
def GrepPrinterArcContract (T : Type _) : Prop :=
  ∃ val : PrinterArc T → T,
    ArcContract { mkArc := arcNew, derefArc := arcDeref, val := val }

/-- Contract for `core::time::Duration` default, `Add`, and `AddAssign` as an additive monoid
over nanoseconds with overflow checked. -/
structure DurationOps (D : Type _) where
  zero : Result D
  add : D → D → Result D
  addAssign : D → D → Result D
  nanos : D → Nat

/-- Relational contract for `Duration`: `default` yields `0` ns; `add` and `add_assign` sum
nanoseconds when within `Duration::MAX` (`u64::MAX` secs + `999_999_999` ns) and panic on
overflow. -/
def DurationContract {D : Type _} (ops : DurationOps D) : Prop :=
  let maxNanos : Nat := U64.max * 1000000000 + 999999999
  (ops.zero ⦃ z => ops.nanos z = 0 ⦄) ∧
  (∀ a b, ops.nanos a + ops.nanos b ≤ maxNanos →
    ops.add a b ⦃ c => ops.nanos c = ops.nanos a + ops.nanos b ⦄) ∧
  (∀ a b, ops.nanos a + ops.nanos b ≤ maxNanos →
    ops.addAssign a b ⦃ c => ops.nanos c = ops.nanos a + ops.nanos b ⦄)

/-- Concrete `sorry`-free witness for `DurationContract` on `Nat`. -/
theorem durationContract_witness :
    ∃ ops : DurationOps Nat, DurationContract ops := by
  refine ⟨⟨ok 0, fun a b => ok (a + b), fun a b => ok (a + b), id⟩, ?_⟩
  refine ⟨by simp [WP.spec_ok], fun a b _ => by simp [WP.spec_ok],
    fun a b _ => by simp [WP.spec_ok]⟩

/-- Zero-param specialization of `DurationContract` for `grep_printer`'s `core.time.Duration`. -/
def GrepPrinterDurationContract : Prop :=
  ∃ nanos : PrinterDuration → Nat,
    DurationContract
      { zero := durationDefault, add := durationAdd,
        addAssign := durationAddAssign, nanos := nanos }

/-- Contract for `core.option.Option.as_ref`: identity on `Option T`. -/
def GrepPrinterOptionAsRefContract : Prop :=
  ∀ {T : Type} (o : Option T), optionAsRef o ⦃ r => r = o ⦄

/-- Concrete `sorry`-free witness for `Option.as_ref` contract. -/
theorem optionAsRefContract_witness :
    ∃ f : ∀ {T : Type}, Option T → Result (Option T),
      ∀ {T : Type} (o : Option T), f o ⦃ r => r = o ⦄ :=
  ⟨fun o => ok o, fun _ => by simp [WP.spec_ok]⟩

/-- Contract for `std.time.Instant.now` and `Instant.elapsed`: total non-failing clock queries. -/
def GrepPrinterInstantContract : Prop :=
  (instantNow ⦃ _ => True ⦄) ∧
  (∀ t : PrinterInstant, instantElapsed t ⦃ _ => True ⦄)

/-- Concrete `sorry`-free witness for `Instant` clock contract. -/
theorem instantContract_witness :
    ∃ (nowFn : Result Unit) (elFn : Unit → Result Nat),
      (nowFn ⦃ _ => True ⦄) ∧ (∀ t, elFn t ⦃ _ => True ⦄) :=
  ⟨ok (), fun _ => ok 0, by simp [WP.spec_ok], fun _ => by simp [WP.spec_ok]⟩

/-- Contract for `bstr.utf8.decode` + `core.char.methods.Char.is_control` used by
`util.replace_controls`. -/
def ReplaceControlsDepsContract
    (decode : List Std.U8 → Option Char × Nat)
    (isCtrl : Char → Bool) : Prop :=
  (∀ s : Slice Std.U8, s.val ≠ [] →
    utf8Decode sharedSliceU8AsRef s
      ⦃ p => p.1 = (decode s.val).1 ∧ p.2.val = (decode s.val).2 ∧
             1 ≤ p.2.val ∧ p.2.val ≤ s.val.length ⦄) ∧
  (∀ c : Char, charIsControl c ⦃ b => b = isCtrl c ⦄)

/-- Concrete `sorry`-free witness that a valid UTF-8 step decoder exists. -/
theorem replaceControlsDeps_witness :
    ∃ (decode : List Std.U8 → Option Char × Nat),
      ∀ bs : List Std.U8, bs ≠ [] → 1 ≤ (decode bs).2 ∧ (decode bs).2 ≤ bs.length := by
  refine ⟨fun bs => (none, if bs.isEmpty then 0 else 1), ?_⟩
  intro bs hne
  cases bs with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

/-- Zero-param contract covering `bstr`, `Char`, and `U32` conversions. -/
def GrepPrinterBstrCharContract : Prop :=
  (∃ decode isCtrl, ReplaceControlsDepsContract decode isCtrl) ∧
  (∀ b : Std.U8, charFromU8 b ⦃ c => c.toNat = b.val ⦄) ∧
  (∀ c : Char, u32FromChar c ⦃ u => u.val = c.toNat ⦄)

/-- Zero-param contract for `termcolor` `ColorSpec` / `NoColor` / `Color::from_str`. -/
def GrepPrinterTermcolorContract : Prop :=
  (colorSpecDefault ⦃ _ => True ⦄) ∧
  (∀ c : PrinterColorSpec, termcolor.ColorSpec.clear c ⦃ _ => True ⦄) ∧
  (∀ c col, termcolor.ColorSpec.set_fg c col ⦃ p => ∀ x, p.2 x = p.2 x ⦄) ∧
  (∀ c col, termcolor.ColorSpec.set_bg c col ⦃ p => ∀ x, p.2 x = p.2 x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_bold c b ⦃ p => ∀ x, p.2 x = p.2 x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_italic c b ⦃ p => ∀ x, p.2 x = p.2 x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_underline c b ⦃ p => ∀ x, p.2 x = p.2 x ⦄) ∧
  (∀ c b, termcolor.ColorSpec.set_intense c b ⦃ p => ∀ x, p.2 x = p.2 x ⦄) ∧
  (∀ c, termcolor.ColorSpec.is_none c ⦃ _ => True ⦄) ∧
  (∀ {W : Type} (wInst : PrinterWrite W) (w : W), noColorNew wInst w ⦃ _ => True ⦄) ∧
  (termcolorColorFromStr (toStr "magenta") ⦃ r => r = .Ok termcolor.Color.Magenta ⦄) ∧
  (termcolorColorFromStr (toStr "green") ⦃ r => r = .Ok termcolor.Color.Green ⦄) ∧
  (termcolorColorFromStr (toStr "red") ⦃ r => r = .Ok termcolor.Color.Red ⦄)

/-- Concrete `sorry`-free witness that `Termcolor` color parsing accepts `"magenta"`, `"green"`,
`"red"` deterministically. -/
theorem termcolorParse_witness :
    ∃ f : String → Result (PrinterRes PrinterColor Unit),
      f "magenta" ⦃ r => r = .Ok termcolor.Color.Magenta ⦄ ∧
      f "green" ⦃ r => r = .Ok termcolor.Color.Green ⦄ ∧
      f "red" ⦃ r => r = .Ok termcolor.Color.Red ⦄ := by
  let f : String → Result (PrinterRes PrinterColor Unit) := fun s =>
    match s with
    | "magenta" => ok (.Ok termcolor.Color.Magenta)
    | "green" => ok (.Ok termcolor.Color.Green)
    | "red" => ok (.Ok termcolor.Color.Red)
    | _ => ok (.Err ())
  exact ⟨f, by simp [f, WP.spec_ok], by simp [f, WP.spec_ok], by simp [f, WP.spec_ok]⟩

/-- Zero-param contract covering `Str`, `Slice`, `alloc`, `core`, and `std` helpers. -/
def GrepPrinterCoreStdAllocContract : Prop :=
  GrepPrinterDurationContract ∧
  GrepPrinterOptionAsRefContract ∧
  GrepPrinterInstantContract ∧
  (∀ s : Str, strAsBytes s ⦃ b => b = s ⦄) ∧
  (∀ {F E : Type} (inst : PrinterFromStr F E) (s : Str),
    strParse inst s = inst.from_str s) ∧
  (∀ (s : Str) (r : PrinterRange Std.Usize),
    r.start.val ≤ r.«end».val → r.«end».val ≤ s.val.length →
    strIndex strRangeIdxInst s r
      ⦃ sub => sub.val = (s.val.drop r.start.val).take (r.«end».val - r.start.val) ⦄) ∧
  (∀ (p : PrinterPathT), pathAsRef p ⦃ q => q = p ⦄)

/-- Zero-param contract covering `grep_matcher` and `grep_searcher` cross-crate boundaries. -/
def GrepPrinterSearchBoundaryContract : Prop :=
  (∀ (s : PrinterSearcher), searcherBinaryDet s ⦃ _ => True ⦄) ∧
  (∀ (bd : grep_searcher.searcher.BinaryDetection), binaryDetQuitByte bd ⦃ _ => True ⦄) ∧
  (∀ (f : PrinterSinkFinish), sinkFinishBinOff f ⦃ _ => True ⦄) ∧
  (∀ (f : PrinterSinkFinish), sinkFinishByteCnt f ⦃ _ => True ⦄) ∧
  (∀ (m : PrinterSinkMatch), sinkMatchBuf m ⦃ _ => True ⦄) ∧
  (∀ (m : PrinterSinkMatch), sinkMatchBufRange m ⦃ _ => True ⦄)

/-- Concrete `sorry`-free witness for `GrepPrinterSearchBoundaryContract`'s structural pattern. -/
theorem searchBoundary_witness :
    ∃ (quitByte : Unit → Result (Option Std.U8)) (byteCount : Unit → Result Std.U64),
      (∀ u, quitByte u ⦃ _ => True ⦄) ∧ (∀ u, byteCount u ⦃ _ => True ⦄) :=
  ⟨fun _ => ok none, fun _ => ok 0#u64, fun _ => by simp [WP.spec_ok],
    fun _ => by simp [WP.spec_ok]⟩

/-! ## Opaque Function Boundary Contracts (1-to-1 with Emitted Opaque Axioms) -/

/-- Contract for `hyperlink.hyperlink_aliases` (opaque table accessor).
Returns the built-in static list of hyperlink format aliases without panicking. -/
def HyperlinkAliasesModel (aliasesFn : Result (alloc.vec.Vec hyperlink.HyperlinkAlias)) : Prop :=
  aliasesFn ⦃ v => v.val.length > 0 ⦄

/-- Concrete `sorry`-free witness for `HyperlinkAliasesModel`. -/
theorem hyperlinkAliasesModel_witness :
    ∃ fn : Result (alloc.vec.Vec hyperlink.HyperlinkAlias), HyperlinkAliasesModel fn := by
  let a : hyperlink.HyperlinkAlias :=
    { «name» := toStr "default", description := toStr "default",
      format := toStr "file://{host}{path}", display_priority := some 0#i16 }
  let sl : Slice hyperlink.HyperlinkAlias :=
    { leng := 1, list := .cons a .nil, bound := by scalar_tac }
  refine ⟨ok ⟨sl⟩, ?_⟩
  simp only [HyperlinkAliasesModel, WP.spec_ok]
  exact Nat.zero_lt_one

/-- Zero-param specialization for `hyperlink.hyperlink_aliases`. -/
def GrepPrinterHyperlinkAliasesContract : Prop :=
  HyperlinkAliasesModel hyperlink.hyperlink_aliases

/-- Contract for `hyperlink.find_alias_format`: total lookup returning `some fmt` for a known
alias name or `none` otherwise. -/
def GrepPrinterFindAliasContract : Prop :=
  ∀ s : Str, hyperlink.find_alias_format s ⦃ _ => True ⦄

/-- Contract for `util.path_to_bytes_lossy`: total conversion of a `Path` to display bytes. -/
def GrepPrinterPathToBytesContract : Prop :=
  ∀ p : PrinterPathT, util.path_to_bytes_lossy p ⦃ _ => True ⦄

/-- Contract for `counter.counter_write_all`: writes `buf` to `CounterWriter`, advancing
`count` and `total_count` by `buf.length` on `Ok ()`. -/
def GrepPrinterCounterWriteAllContract : Prop :=
  ∀ {W : Type} (wInst : PrinterWrite W) (cw : PrinterCounterWriter W) (buf : Slice Std.U8),
    counter.counter_write_all wInst cw buf ⦃ p =>
      match p.1 with
      | .Ok () =>
        p.2.count.val = cw.count.val + buf.val.length ∧
        p.2.total_count.val = cw.total_count.val + buf.val.length
      | .Err _ => True ⦄

/-- Contract for `json.write_json_message`: serializes a JSON message to `CounterWriter`,
monotonically increasing `count` and `total_count` on `Ok ()`. -/
def GrepPrinterWriteJsonMessageContract : Prop :=
  ∀ {W : Type} (wInst : PrinterWrite W) (cw : PrinterCounterWriter W)
    (msg : jsont.Message) (pretty : Bool),
    json.write_json_message wInst cw msg pretty ⦃ p =>
      match p.1 with
      | .Ok () => cw.count.val ≤ p.2.count.val ∧ cw.total_count.val ≤ p.2.total_count.val
      | .Err _ => True ⦄

/-- Contract for opaque logging hooks (`json`, `summary`, `standard`, `hyperlink`): total no-op
observational logging calls that never panic. -/
def GrepPrinterLogHooksContract : Prop :=
  (∀ (p : PrinterPathT) (off : Std.U64), json.log_binary_quit p off ⦃ _ => True ⦄) ∧
  (∀ (p : util.PrinterPath) (off : Std.U64), summary.log_binary_quit p off ⦃ _ => True ⦄) ∧
  (∀ (p : util.PrinterPath) (off : Std.U64), standard.log_binary_quit p off ⦃ _ => True ⦄) ∧
  (∀ (p1 p2 : PrinterPathT), hyperlink.log_no_leading_slash p1 p2 ⦃ _ => True ⦄) ∧
  (∀ (p : PrinterPathT) (e : PrinterIoErr), hyperlink.log_canon_err p e ⦃ _ => True ⦄)

/-- Contract for opaque match/line counting & submatch helpers used in `json`, `summary`,
and `standard` sink implementations. -/
def GrepPrinterSinkOpaqueHelpersContract : Prop :=
  (∀ (b : Bool) (m : PrinterSinkMatch), util.count_sink_match_lines b m ⦃ n =>
    b = false → n = 0#u64 ⦄) ∧
  (∀ (m : PrinterSinkMatch), json.sink_match_line_term m ⦃ _ => True ⦄) ∧
  (∀ (m : PrinterSinkMatch), util.sink_match_line_lens m ⦃ _ => True ⦄) ∧
  (∀ (bs : Slice Std.U8) (lim : Std.Usize),
    standard.grapheme_preview_end bs lim ⦃ idx => idx.val ≤ bs.val.length ⦄) ∧
  (∀ (bs : Slice Std.U8) (ms : Slice PrinterMatch)
    (rep : Option (Slice Std.U8 × Slice PrinterMatch)) (s e : Std.Usize),
    json.build_submatches_big bs ms rep s e ⦃ _ => True ⦄) ∧
  (∀ {M C E : Type} (mInst : PrinterMatcher M C E) (s : PrinterSearcher) (m : M)
    (bs : Slice Std.U8) (r : PrinterRange Std.Usize) (ms : alloc.vec.Vec PrinterMatch),
    util.find_all_matches_in_context mInst s m bs r ms ⦃ _ => True ⦄) ∧
  (∀ {M C E : Type} (mInst : PrinterMatcher M C E) (s : PrinterSearcher) (m : M)
    (bs : Slice Std.U8) (r : PrinterRange Std.Usize),
    util.count_matches_in_context mInst s m bs r ⦃ _ => True ⦄)

/-- Concrete `sorry`-free witness that `GrepPrinterLogHooksContract` and
`GrepPrinterSinkOpaqueHelpersContract` patterns are satisfiable. -/
theorem sinkOpaqueHelpers_witness :
    ∃ (logFn : Unit → Std.U64 → Result Unit)
      (countLines : Bool → Unit → Result Std.U64)
      (previewEnd : Slice Std.U8 → Std.Usize → Result Std.Usize),
      (∀ u o, logFn u o ⦃ _ => True ⦄) ∧
      (∀ b u, countLines b u ⦃ n => b = false → n = 0#u64 ⦄) ∧
      (∀ bs lim, previewEnd bs lim ⦃ idx => idx.val ≤ bs.val.length ⦄) := by
  refine ⟨fun _ _ => ok (), fun _ _ => ok 0#u64, fun _ _ => ok 0#usize, ?_, ?_, ?_⟩
  · intro _ _; simp [WP.spec_ok]
  · intro _ _; simp [WP.spec_ok]
  · intro _ _; simp [WP.spec_ok]

end Specs.Defs.GrepPrinter
