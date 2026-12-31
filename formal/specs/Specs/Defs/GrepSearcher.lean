import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.AeneasCommon
import Specs.Defs.MemchrModel

/-!
# Domain Models and Boundary Contracts for `grep_searcher` (`Specs.Defs.GrepSearcher`)

Shared semantic environment (`GsEnv`), RFC 3629 byte-level UTF-8 validation and
lossy decoding, BOM detection, independent direct-search execution relation,
strict 1-record-1-`Prop` boundary contracts parameterized by `GsEnv`, narrow
sub-clauses with projection lemmas, and carrier-polymorphic 0-`sorry` concrete
joint returning witnesses for `grep_searcher`.

Reuses `Specs.Defs.AeneasCommon` (UTF-8 encoding, `isizeMaxNat`, generic
`builderSetterPost`/`MutSetterReturns`/`LogHookReturns`) and `Specs.Memchr`
(`findByteIdx`, `findByteLastIdx`, `countByte`, `MemchrModel`, `MemrchrModel`,
`MemchrCountModel`, `memchrFull_witness`).

## Deferred Scope (Separated Explicitly)
1. **Aeneas `RefCell` interior-mutability erasure (`AR-0024`/`AR-0007`):**
   Under pinned Aeneas, `RefCell` mutations (`decode_buffer`, `line_buffer`,
   `multi_line_buffer`) are not threaded back into `Searcher`. Accordingly,
   `Searcher::set_binary_detection`, `Searcher::search_reader`,
   `Searcher::search_file`, `Searcher::search_path`, and the transcoding path
   of `Searcher::search_slice` (which delegates to `search_reader`) are
   deferred until stateful `RefCell` threading is available.
2. **Direct non-transcoding multiline `search_slice` (`AR-0012`):**
   Separated explicitly from the `RefCell` deferral because it calls
   `MultiLine::run` directly on `slice` without `RefCell`; deferred
   independently pending owner disposition on documented upstream Rust edge
   cases (final multiline match discarding sink stop before trailing context,
   multiline bypassing `stop_on_nonmatch`, and direct-slice `max_bytes` bypass).
3. **Opaque encoding constructor (`opaque-047`):**
   `Encoding::new` resides inside `encoding_opaque` (`UnknownEncoding` is a
   public type in `searcher/encoding.rs` without an extracted constructor call).
-/

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink grep_searcher.searcher
open grep_searcher.searcher.mmap grep_searcher.searcher.encoding_opaque
open grep_searcher.grep_matcher
open core.convert core.ops.range core.io core.ops.function
open core.str.converts core.str.error
open Specs.Defs.AeneasCommon
open Specs.Memchr
open scoped Classical

noncomputable section

namespace Specs.Defs.GrepSearcher

abbrev IoError := error.Error
abbrev UsizeRange := Range Usize
abbrev Utf8Err := Utf8Error
abbrev CoreResult := core.result.Result
abbrev DecodeBuilder := encoding_rs_io.DecodeReaderBytesBuilder
abbrev EncRsEncoding := encoding_rs.Encoding

/-- Observable `io::ErrorKind` projection for error-construction contracts. -/
inductive SimpleIoErrKind where
  | Other : SimpleIoErrKind
  | OtherKind : SimpleIoErrKind
  deriving DecidableEq

/-- Recognized BOM encoding tags in `encoding_rs::Encoding::for_bom`. -/
inductive BomEncodingKind where
  | Utf8
  | Utf16Be
  | Utf16Le
  | Other
  deriving DecidableEq

/-- Observable configuration state of `encoding_rs_io::DecodeReaderBytesBuilder`. -/
structure DecoderCfgView where
  encoding : Option Encoding
  utf8Passthru : Bool
  stripBom : Bool
  bomOverride : Bool
  bomSniffing : Bool

/-- Byte slice projection `bytes[s..e]` delegating directly to Aeneas `List.slice`. -/
abbrev byteSubslice (bytes : Slice U8) (s e : Nat) : List U8 :=
  List.slice s e bytes.val

/-- Cursor position `Nat` of a `LineIter`. -/
def iterPos (it : LineIter) : Nat :=
  let st := it.stepper
  st.pos.val

/-- End offset `Nat` of a `LineIter`. -/
def iterEnd (it : LineIter) : Nat :=
  let st := it.stepper
  st.end.val

section CloneAliases
open grep_matcher.LineTerminator.Insts
abbrev ltClone := CoreCloneClone.clone
end CloneAliases

section EncCloneAliases
open searcher.encoding_opaque.Encoding.Insts
abbrev encClone := CoreCloneClone.clone
end EncCloneAliases

section RangeCloneAliases
open core.ops.range.Range.Insts
abbrev rangeUsizeClone (r : UsizeRange) : Result UsizeRange :=
  CoreCloneClone.clone core.clone.CloneUsize r
end RangeCloneAliases

section OptAliases
open core.option.Option.Insts
open grep_searcher.core.option.Option
abbrev optClone {T : Type _} (inst : core.clone.Clone T) (o : Option T) :
    Result (Option T) := CoreCloneClone.clone inst o
abbrev gsOptAsRef {T : Type _} (o : Option T) : Result (Option T) := as_ref o
abbrev gsOptMapOr := @map_or
abbrev optEqUsize (a b : Option Usize) : Result Bool :=
  CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize a b
abbrev gsOptEqSliceU8 (a b : Option (Slice U8)) : Result Bool :=
  CoreCmpPartialEqOption.eq
    (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) a b
end OptAliases

section IoErrAlias
open core.io.error.Error.Insts
abbrev ioErrDisplay := CoreFmtDisplay
abbrev ioErrErrorIo := Grep_searcherSinkSinkError.error_io
abbrev ioErrErrorMsg := @Grep_searcherSinkSinkError.error_message
end IoErrAlias

section HelperAliases
open alloc.string.ToString
open grep_matcher.LineTerminator.Insts
open grep_matcher.LineTerminator
open alloc.string.String.Insts
open alloc
open alloc.borrow
open alloc.vec
open core.cell
open SliceU8.Insts
open Str.Insts
open Shared0T.Insts
open encoding_rs.Encoding.Insts
open memchr_1.memchr
open memchr_1.memchr.Memchr.Insts
abbrev toStringBlanket := @Blanket.to_string
abbrev utf8FromBytes := from_utf8
abbrev ltDefault := CoreDefaultDefault.default
abbrev ltEq := CoreCmpPartialEqLineTerminator.eq
abbrev sliceMatchIndex (bs : Slice U8) (m : Match) : Result (Slice U8) :=
  CoreOpsIndexIndexMatchSliceU8.index bs m
abbrev gsFromUtf8Lossy (bs : Slice U8) : Result (Cow Str String) :=
  string.String.from_utf8_lossy bs
abbrev gsCowIntoOwnedStr (c : Cow Str String) : Result String :=
  Cow.into_owned AllocBorrowToOwnedString c
abbrev gsStrDeref (s : String) : Result Str := CoreOpsDerefDerefStr.deref s
abbrev gsStrDisp : core.fmt.Display Str :=
  Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay
abbrev gsToStrStr (s : Str) : Result String := Blanket.to_string gsStrDisp s
abbrev gsToStrUtf8Err (e : Utf8Err) : Result String :=
  Blanket.to_string Utf8Error.Insts.CoreFmtDisplay e
abbrev gsRefCellNew {T : Type _} (x : T) : Result (RefCell T) := RefCell.new x
abbrev gsVecNew (T : Type _) : Vec T := Vec.new T
abbrev gsEncEq (a b : EncRsEncoding) : Result Bool :=
  CoreCmpPartialEqEncoding.eq a b
abbrev gsMemchrCount (it : Memchr) : Result Usize :=
  CoreIterTraitsIteratorIteratorUsize.count it
end HelperAliases

section DefaultAliases
open searcher.BinaryDetection.Insts
abbrev bdDefault := CoreDefaultDefault.default
end DefaultAliases

section BuilderDefaultAliases
open searcher.SearcherBuilder.Insts
abbrev sbDefault := CoreDefaultDefault.default
end BuilderDefaultAliases

section BoxSinkAliases
open Box.Insts
abbrev boxSinkMatched := @Grep_searcherSinkSink.matched
abbrev boxSinkContext := @Grep_searcherSinkSink.context
abbrev boxSinkContextBreak := @Grep_searcherSinkSink.context_break
abbrev boxSinkBinaryData := @Grep_searcherSinkSink.binary_data
abbrev boxSinkBegin := @Grep_searcherSinkSink.begin
abbrev boxSinkFinish := @Grep_searcherSinkSink.finish
end BoxSinkAliases

-- ============================================================================
-- Pure Models: RFC 3629 UTF-8 Validation & Lossy Decoding, BOM, Lines (0 sorry)
-- ============================================================================

/-- Conservative byte-capacity guard ensuring lossy UTF-8 decoding (which can
expand each invalid byte to 3-byte U+FFFD) fits within `isize::MAX`. -/
def lossyUtf8FitsIsize (bs : Slice U8) : Prop :=
  bs.val.length * 3 ≤ isizeMaxNat

/-- Whether `b` is a UTF-8 continuation byte `0x80..0xBF`. -/
def isContByte (b : U8) : Bool :=
  0x80 ≤ b.val && b.val ≤ 0xBF

/-- Whether `(b0, b1)` is a valid 2-byte prefix of a 3-byte UTF-8 sequence. -/
def isValid3Prefix (b0 b1 : U8) : Bool :=
  (b0.val == 0xE0 && 0xA0 ≤ b1.val && b1.val ≤ 0xBF) ||
  (((0xE1 ≤ b0.val && b0.val ≤ 0xEC) || (0xEE ≤ b0.val && b0.val ≤ 0xEF)) && isContByte b1) ||
  (b0.val == 0xED && 0x80 ≤ b1.val && b1.val ≤ 0x9F)

/-- Whether `(b0, b1)` is a valid 2-byte prefix of a 4-byte UTF-8 sequence. -/
def isValid4Prefix (b0 b1 : U8) : Bool :=
  (b0.val == 0xF0 && 0x90 ≤ b1.val && b1.val ≤ 0xBF) ||
  (0xF1 ≤ b0.val && b0.val ≤ 0xF3 && isContByte b1) ||
  (b0.val == 0xF4 && 0x80 ≤ b1.val && b1.val ≤ 0x8F)

/-- UTF-8 encoding of U+FFFD (`[0xEF, 0xBF, 0xBD]`). -/
def ufffdBytes : List U8 := [0xEF#u8, 0xBF#u8, 0xBD#u8]

/-- Pure RFC 3629 byte-level UTF-8 validity check. -/
def isValidUtf8BytesBool : List U8 → Bool
  | [] => true
  | b0 :: rest =>
    if b0.val < 0x80 then isValidUtf8BytesBool rest
    else if 0xC2 ≤ b0.val && b0.val ≤ 0xDF then
      match rest with
      | b1 :: r1 => isContByte b1 && isValidUtf8BytesBool r1
      | [] => false
    else if 0xE0 ≤ b0.val && b0.val ≤ 0xEF then
      match rest with
      | b1 :: b2 :: r2 => isValid3Prefix b0 b1 && isContByte b2 && isValidUtf8BytesBool r2
      | _ => false
    else if 0xF0 ≤ b0.val && b0.val ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        isValid4Prefix b0 b1 && isContByte b2 && isContByte b3 && isValidUtf8BytesBool r3
      | _ => false
    else false

/-- Pure RFC 3629 / WHATWG maximal-subpart lossy UTF-8 decoder matching Rust's
`String::from_utf8_lossy`: preserves every valid UTF-8 subsequence verbatim and
replaces each maximal invalid subpart with U+FFFD (`[0xEF, 0xBF, 0xBD]`). -/
def decodeUtf8LossyBytes : List U8 → List U8
  | [] => []
  | b0 :: rest =>
    if b0.val < 0x80 then b0 :: decodeUtf8LossyBytes rest
    else if 0xC2 ≤ b0.val && b0.val ≤ 0xDF then
      match rest with
      | b1 :: r1 =>
        if isContByte b1 then b0 :: b1 :: decodeUtf8LossyBytes r1
        else ufffdBytes ++ decodeUtf8LossyBytes (b1 :: r1)
      | [] => ufffdBytes
    else if 0xE0 ≤ b0.val && b0.val ≤ 0xEF then
      match rest with
      | b1 :: b2 :: r2 =>
        if isValid3Prefix b0 b1 && isContByte b2 then
          b0 :: b1 :: b2 :: decodeUtf8LossyBytes r2
        else if isValid3Prefix b0 b1 then
          ufffdBytes ++ decodeUtf8LossyBytes (b2 :: r2)
        else
          ufffdBytes ++ decodeUtf8LossyBytes (b1 :: b2 :: r2)
      | [b1] =>
        if isValid3Prefix b0 b1 then ufffdBytes
        else ufffdBytes ++ decodeUtf8LossyBytes [b1]
      | [] => ufffdBytes
    else if 0xF0 ≤ b0.val && b0.val ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if isValid4Prefix b0 b1 && isContByte b2 && isContByte b3 then
          b0 :: b1 :: b2 :: b3 :: decodeUtf8LossyBytes r3
        else if isValid4Prefix b0 b1 && isContByte b2 then
          ufffdBytes ++ decodeUtf8LossyBytes (b3 :: r3)
        else if isValid4Prefix b0 b1 then
          ufffdBytes ++ decodeUtf8LossyBytes (b2 :: b3 :: r3)
        else
          ufffdBytes ++ decodeUtf8LossyBytes (b1 :: b2 :: b3 :: r3)
      | [b1, b2] =>
        if isValid4Prefix b0 b1 && isContByte b2 then ufffdBytes
        else if isValid4Prefix b0 b1 then ufffdBytes ++ decodeUtf8LossyBytes [b2]
        else ufffdBytes ++ decodeUtf8LossyBytes [b1, b2]
      | [b1] =>
        if isValid4Prefix b0 b1 then ufffdBytes
        else ufffdBytes ++ decodeUtf8LossyBytes [b1]
      | [] => ufffdBytes
    else
      ufffdBytes ++ decodeUtf8LossyBytes rest

/-- Exact BOM prefix recognition matching `encoding_rs::Encoding::for_bom`
(UTF-8 `EF BB BF`, UTF-16BE `FE FF`, UTF-16LE `FF FE`). -/
def detectBomPrefix : List U8 → Option (BomEncodingKind × Nat)
  | b0 :: b1 :: b2 :: _ =>
    if b0 == 0xEF#u8 && b1 == 0xBB#u8 && b2 == 0xBF#u8 then some (.Utf8, 3)
    else if b0 == 0xFE#u8 && b1 == 0xFF#u8 then some (.Utf16Be, 2)
    else if b0 == 0xFF#u8 && b1 == 0xFE#u8 then some (.Utf16Le, 2)
    else none
  | [b0, b1] =>
    if b0 == 0xFE#u8 && b1 == 0xFF#u8 then some (.Utf16Be, 2)
    else if b0 == 0xFF#u8 && b1 == 0xFE#u8 then some (.Utf16Le, 2)
    else none
  | _ => none

/-- Pure source-level no-transcoding condition matching
`Searcher::slice_needs_transcoding = false`. -/
def noTranscodingRequired (cfg : Config) (bs : List U8) : Prop :=
  cfg.encoding = none ∧
  (cfg.bom_sniffing = true → detectBomPrefix bs = none)

/-- Exact next line range `(start, end)` yielded by `LineStep::next` on `bytes`
when `pos < endPos ≤ bytes.length`, delegating to `Specs.Memchr.findByteIdx`. -/
def nextLineRange (lineTerm : U8) (pos endPos : Nat) (bytes : List U8) :
    Option (Nat × Nat) :=
  if pos < endPos then
    let seg := List.slice pos endPos bytes
    match findByteIdx lineTerm seg with
    | some k => some (pos, pos + k + 1)
    | none => some (pos, endPos)
  else
    none

/-- Pure line-location computation mirroring `lines::locate` using exact
forward `findByteIdx` and reverse `findByteLastIdx`. -/
def locateLinePure (lineTerm : U8) (bytes : List U8) (lo hi : Nat) : Nat × Nat :=
  let lineStart := match findByteLastIdx lineTerm (bytes.take lo) with
    | some k => k + 1
    | none => 0
  let lineEnd :=
    if hi > lineStart && bytes[hi - 1]! == lineTerm then hi
    else
      match findByteIdx lineTerm (bytes.drop hi) with
      | some k => hi + k + 1
      | none => bytes.length
  (lineStart, lineEnd)

/-- Default `searcher::Config` given the default LF `LineTerminator`. -/
def defaultSearcherConfig (lt : LineTerminator) : Config :=
  { line_term := lt
    invert_match := false
    after_context := 0#usize
    before_context := 0#usize
    passthru := false
    line_number := true
    heap_limit := none
    mmap := .Never
    binary := .None
    multi_line := false
    encoding := none
    bom_sniffing := true
    stop_on_nonmatch := false
    max_matches := none
    max_bytes := none }

/-- Effective `Config` stored inside a built `Searcher`: when `passthru = true`,
both `before_context` and `after_context` are forced to `0`. -/
def effectiveBuiltConfig (cfg : Config) : Config :=
  if cfg.passthru then
    { cfg with after_context := 0#usize, before_context := 0#usize }
  else
    cfg

/-- Builder-setter postcondition instantiated from `AeneasCommon.builderSetterPost`. -/
abbrev searcherSetterPost (expected : Config)
    (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) : Prop :=
  builderSetterPost SearcherBuilder.config expected res back

/-- Factored postcondition for default `Sink` callbacks returning `Ok true`
and leaving `self` unchanged. -/
def defaultSinkOkPost {S E : Type _} (self : S)
    (res : CoreResult Bool E) (self1 : S) : Prop :=
  res = .Ok true ∧ self1 = self

-- ============================================================================
-- Shared Semantic Environment (`GsEnv`) and Canonical Views
-- ============================================================================

/-- Shared semantic environment unifying `LineTerminator` singleton/CRLF
representation, `ByteSet` membership, `Match` endpoints, independent `IoError`
kind/message observations, `DecodeReaderBytesBuilder` & `RefCell` buffer state,
`Utf8Error` messages, and `encoding_rs` BOM kinds across all `grep_searcher`
contracts. -/
structure GsEnv where
  /-- Whether a `LineTerminator` is CRLF (`[13, 10]`) vs singleton `[ltByte]`. -/
  ltIsCrlf : LineTerminator → Bool
  /-- Primary byte of a `LineTerminator` (`10#u8` for LF/CRLF). -/
  ltByte : LineTerminator → U8
  /-- Byte membership of `grep_matcher::ByteSet`. -/
  bsContains : ByteSet → U8 → Bool
  /-- Exact ordered `(start, end)` endpoints of `grep_matcher::Match`. -/
  matchBounds : Match → Usize × Usize
  /-- Ordering invariant on `matchBounds`. -/
  matchBounds_le : ∀ m, (matchBounds m).1.val ≤ (matchBounds m).2.val
  /-- Independent `io::ErrorKind` observation. -/
  ioErrKind : IoError → SimpleIoErrKind
  /-- Independent formatted message observation of `io::Error`. -/
  ioErrMsg : IoError → String
  /-- Observable configuration state of `DecodeReaderBytesBuilder`. -/
  decCfg : DecodeBuilder → DecoderCfgView
  /-- Initialized contents of the 8 KiB decode scratch `RefCell`. -/
  decodeCellBytes : core.cell.RefCell (alloc.vec.Vec U8) → List U8
  /-- Initialized `LineBuffer` inside `Searcher.line_buffer`. -/
  lineBufCell : core.cell.RefCell line_buffer.LineBuffer → line_buffer.LineBuffer
  /-- Initialized contents of `Searcher.multi_line_buffer`. -/
  mlBufCell : core.cell.RefCell (alloc.vec.Vec U8) → List U8
  /-- Formatted message of `Utf8Error`. -/
  utf8ErrMsg : Utf8Err → String
  /-- Recognized encoding kind for `encoding_rs::Encoding`. -/
  encKind : EncRsEncoding → BomEncodingKind

/-- Exact byte slice representation of `lt` (`[13, 10]` if CRLF, `[b]` otherwise). -/
def ltBytesModel (env : GsEnv) (lt : LineTerminator) : List U8 :=
  if env.ltIsCrlf lt then [13#u8, 10#u8] else [env.ltByte lt]

/-- Factored default singleton LF `LineTerminator` property (`is_crlf = false`,
`as_byte = 10#u8`, `as_bytes = [10#u8]`). -/
def isDefaultLfTerm (env : GsEnv) (lt : LineTerminator) : Prop :=
  ltDefault = ok lt ∧ env.ltIsCrlf lt = false ∧ env.ltByte lt = 10#u8

/-- Canonical `LineTerminator::as_byte` value via `Option.ofResult`. -/
def ltByteView (lt : LineTerminator) : Option U8 :=
  Option.ofResult (LineTerminator.as_byte lt)

/-- Canonical `ByteSet::contains` Boolean via `Option.ofResult`. -/
def byteSetContainsView (bs : ByteSet) (b : U8) : Option Bool :=
  Option.ofResult (ByteSet.contains bs b)

/-- Canonical `(start, end)` endpoints of a `grep_matcher::Match`. -/
def matchBoundsView (m : Match) : Option (Usize × Usize) :=
  match Option.ofResult (Match.start m), Option.ofResult (Match.end m) with
  | some s, some e => some (s, e)
  | _, _ => none

/-- Canonical `from_utf8` view via `Option.ofResult`. -/
def utf8FromBytesView (bs : Slice U8) : Option (CoreResult Str Utf8Err) :=
  Option.ofResult (utf8FromBytes bs)

/-- Canonical `ToString::to_string` view via `Option.ofResult`. -/
def toStringView {T : Type _} (disp : core.fmt.Display T) (x : T) : Option String :=
  Option.ofResult (toStringBlanket disp x)

/-- Independent `io_error_other` observation via `env.ioErrKind` and `env.ioErrMsg`. -/
def ioErrIsOther (env : GsEnv) (e : IoError) (msg : String) : Prop :=
  env.ioErrKind e = .Other ∧ env.ioErrMsg e = msg

/-- Independent `alloc_error` observation via `env.ioErrKind` and `env.ioErrMsg`
(containing the decimal limit). -/
def ioErrIsAllocLimit (env : GsEnv) (e : IoError) (lim : Usize) : Prop :=
  env.ioErrKind e = .Other ∧ env.ioErrMsg e =
    "exceeded maximum line length of " ++ toString lim.val ++ " bytes"

/-- Factored missing-line-number error postcondition shared by
`sinks::{UTF8, Lossy, Bytes}`. -/
def missingLineNumberErrPost {S : Type _} (env : GsEnv) (self : S)
    (res : CoreResult Bool IoError) (self1 : S) : Prop :=
  self1 = self ∧
  ∃ e : IoError, res = .Err e ∧ ioErrIsOther env e "line numbers not enabled"

/-- Whether `bs` contains no internal occurrence of `ltByte` prior to its last
byte (the single-line property for non-multiline `SinkMatch` and all
`SinkContext` events). -/
def isSingleLineBytes (ltByte : U8) (bs : List U8) : Prop :=
  0 < bs.length ∧ ∀ i, i + 1 < bs.length → bs[i]! ≠ ltByte

/-- Producer invariant for reachable `SinkMatch` events emitted by `srch` on
direct slice `slice`: non-empty, single-line when `!srch.config.multi_line`,
matching `line_term` and `line_number` configuration, and valid buffer subrange. -/
def validSinkMatchFor (env : GsEnv) (srch : Searcher) (slice : Slice U8)
    (mat : SinkMatch) : Prop :=
  let rng := mat.bytes_range_in_buffer
  0 < mat.bytes.length ∧
  (srch.config.multi_line = false →
    isSingleLineBytes (env.ltByte srch.config.line_term) mat.bytes.val) ∧
  mat.line_term = srch.config.line_term ∧
  mat.line_number.isSome = srch.config.line_number ∧
  mat.buffer.val = slice.val ∧
  rng.start.val ≤ rng.«end».val ∧
  rng.«end».val ≤ mat.buffer.length ∧
  mat.bytes.val = byteSubslice mat.buffer rng.start.val rng.«end».val

/-- Producer invariant for reachable `SinkContext` events emitted by `srch`:
single non-empty line with consistent `line_number` metadata. -/
def validSinkContextFor (env : GsEnv) (srch : Searcher) (ctx : SinkContext) : Prop :=
  isSingleLineBytes (env.ltByte srch.config.line_term) ctx.bytes.val ∧
  ctx.line_number.isSome = srch.config.line_number

/-- Exact pure decision of `Searcher::multi_line_with_matcher` from observed
matcher metadata (`ltOpt`, `nmbOpt`) and `GsEnv`. -/
def multiLineDecision (env : GsEnv) (cfg : Config) (ltOpt : Option LineTerminator)
    (nmbOpt : Option ByteSet) : Bool :=
  if !cfg.multi_line then false
  else
    let sameTerm := match ltOpt with
      | some mlt => decide (mlt = cfg.line_term)
      | none => false
    if sameTerm then false
    else
      match nmbOpt with
      | some bs => !(env.bsContains bs (env.ltByte cfg.line_term))
      | none => true

/-- Exact `Searcher::check_config` outcome from `cfg` and matcher's
`line_terminator` metadata (`ltOpt`). -/
def checkConfigOutcome (cfg : Config) (ltOpt : Option LineTerminator) :
    CoreResult Unit ConfigError :=
  let zeroHeap := cfg.heap_limit == some 0#usize
  let mmapOff := match cfg.mmap with | .Never => true | .Auto => false
  if zeroHeap && mmapOff then
    .Err .SearchUnavailable
  else
    match ltOpt with
    | some mlt =>
      if decide (mlt = cfg.line_term) then .Ok ()
      else .Err (.MismatchedLineTerminators mlt cfg.line_term)
    | none => .Ok ()

/-- Full construction invariant established by `SearcherBuilder::build` and
`Searcher::new`, binding `s.config`, the configured `DecodeReaderBytesBuilder`
(`encoding`, `utf8Passthru = true`, `stripBom = bom_sniffing`,
`bomOverride = true`, `bomSniffing = bom_sniffing`), the 8 KiB zeroed
`decode_buffer`, `line_buffer`, and empty `multi_line_buffer`. -/
def searcherBuiltInvariant (env : GsEnv) (srcCfg : Config) (s : Searcher) : Prop :=
  s.config = effectiveBuiltConfig srcCfg ∧
  (srcCfg.passthru = true →
    s.config.before_context = 0#usize ∧ s.config.after_context = 0#usize) ∧
  env.decCfg s.decode_builder =
    { encoding := srcCfg.encoding
      utf8Passthru := true
      stripBom := srcCfg.bom_sniffing
      bomOverride := true
      bomSniffing := srcCfg.bom_sniffing } ∧
  env.decodeCellBytes s.decode_buffer = List.replicate 8192 0#u8 ∧
  (∃ lb : line_buffer.LineBuffer,
    Config.line_buffer srcCfg = ok lb ∧ env.lineBufCell s.line_buffer = lb) ∧
  env.mlBufCell s.multi_line_buffer = []

-- ============================================================================
-- Independent Direct-Search Event Model (`DirectLineSearchSpec`)
-- ============================================================================

/-- Observable sink callback event emitted during direct line-by-line search. -/
inductive SearchEvent where
  | begin
  | binaryData (offset : U64)
  | contextBreak
  | context (ctx : SinkContext)
  | matched (mat : SinkMatch)
  | finish (sf : SinkFinish)

/-- Pure structural validity of an ordered event trace `evs` emitted by a
direct non-transcoding `SliceByLine` search of `slice` under `srch` yielding
result `res : CoreResult Unit SE`:
- starts with `begin`;
- every `matched` / `context` event satisfies `validSinkMatchFor` / `validSinkContextFor`;
- `finish` occurs iff `res = .Ok ()`, appears at most once and strictly as the
  final event, with `sf.byte_count ≤ slice.length`;
- match event count respects `srch.config.max_matches` when set;
- on `Err e`, no `finish` event is emitted and `e` arises either from a sink
  callback error or from a matcher error converted via `mInst.corefmtDisplayInst`. -/
def validDirectSearchTrace (env : GsEnv) {SE : Type _}
    (srch : Searcher) (slice : Slice U8) (evs : List SearchEvent)
    (res : CoreResult Unit SE) : Prop :=
  (match evs with | .begin :: _ => True | _ => False) ∧
  (∀ ev ∈ evs, match ev with
    | .matched mat => validSinkMatchFor env srch slice mat
    | .context ctx => validSinkContextFor env srch ctx
    | .finish sf => sf.byte_count.val ≤ slice.length
    | _ => True) ∧
  (match srch.config.max_matches with
   | none => True
   | some lim =>
     (evs.filter (fun ev => match ev with | .matched _ => true | _ => false)).length ≤ lim.val) ∧
  (match res with
   | .Ok () =>
     ∃ pre sf, evs = pre ++ [.finish sf] ∧
       (∀ ev ∈ pre, match ev with | .finish _ => False | _ => True) ∧
       sf.byte_count.val ≤ slice.length
   | .Err _ =>
     ∀ ev ∈ evs, match ev with | .finish _ => False | _ => True)

/-- Stateful replay checking that every event in `evs` corresponds to an actual
callback step on `(sInst, write_to, srch)`, stopping immediately after the
first `Ok false` (emitting only `finish`) or `Err e` (emitting no `finish`). -/
def sinkReplayValid {S SE : Type _} (sInst : Sink S SE) (srch : Searcher) :
    S → List SearchEvent → CoreResult Unit SE → Prop
  | _, [], .Ok () => False
  | _, [], .Err _ => True
  | s, [.finish sf], res =>
    ∃ s', sInst.finish s srch sf = ok (res, s')
  | s, .begin :: rest, res =>
    ∃ r s', sInst.begin s srch = ok (r, s') ∧
      match r with
      | .Err e => rest = [] ∧ res = .Err e
      | .Ok false => ∃ sf, rest = [.finish sf] ∧ sinkReplayValid sInst srch s' rest res
      | .Ok true => sinkReplayValid sInst srch s' rest res
  | s, .binaryData off :: rest, res =>
    ∃ r s', sInst.binary_data s srch off = ok (r, s') ∧
      match r with
      | .Err e => rest = [] ∧ res = .Err e
      | .Ok false => ∃ sf, rest = [.finish sf] ∧ sinkReplayValid sInst srch s' rest res
      | .Ok true => sinkReplayValid sInst srch s' rest res
  | s, .contextBreak :: rest, res =>
    ∃ r s', sInst.context_break s srch = ok (r, s') ∧
      match r with
      | .Err e => rest = [] ∧ res = .Err e
      | .Ok false => ∃ sf, rest = [.finish sf] ∧ sinkReplayValid sInst srch s' rest res
      | .Ok true => sinkReplayValid sInst srch s' rest res
  | s, .context ctx :: rest, res =>
    ∃ r s', sInst.context s srch ctx = ok (r, s') ∧
      match r with
      | .Err e => rest = [] ∧ res = .Err e
      | .Ok false => ∃ sf, rest = [.finish sf] ∧ sinkReplayValid sInst srch s' rest res
      | .Ok true => sinkReplayValid sInst srch s' rest res
  | s, .matched mat :: rest, res =>
    ∃ r s', sInst.matched s srch mat = ok (r, s') ∧
      match r with
      | .Err e => rest = [] ∧ res = .Err e
      | .Ok false => ∃ sf, rest = [.finish sf] ∧ sinkReplayValid sInst srch s' rest res
      | .Ok true => sinkReplayValid sInst srch s' rest res
  | _, .finish _ :: _ :: _, _ => False

-- ============================================================================
-- Caller Trait Contracts (Non-Empty Candidate Guard, Exact Matcher Display)
-- ============================================================================

/-- Metadata-only contract for a caller-supplied `Matcher` (sufficient for
`multi_line_with_matcher` and `check_config`). -/
def matcherMetadataWellBehaved {M C E : Type _} (inst : Matcher M C E) (m : M) : Prop :=
  (inst.line_terminator m ⦃ (_ : Option LineTerminator) => True ⦄) ∧
  (inst.non_matching_bytes m ⦃ (_ : Option ByteSet) => True ⦄)

/-- Full contract for a caller-supplied `Matcher` whose metadata and search
methods terminate cleanly, return strictly in-bounds ordered match offsets,
and ensure `Candidate off` identifies an actual byte inside `haystack`
(`off.val < haystack.length`, excluding terminal empty candidates `[len, len)`
on terminated haystacks such as `[10#u8]`). -/
def matcherWellBehaved (env : GsEnv) {M C E : Type _}
    (inst : Matcher M C E) (m : M) : Prop :=
  matcherMetadataWellBehaved inst m ∧
  (∀ (haystack : Slice U8) (atPos : Usize), atPos.val ≤ haystack.length →
    inst.find_at m haystack atPos ⦃ (res : CoreResult (Option Match) E) =>
      match res with
      | .Ok (some mat) =>
        let (lo, hi) := env.matchBounds mat
        atPos.val ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ haystack.length
      | .Ok none => True
      | .Err _ => True ⦄) ∧
  (∀ haystack : Slice U8,
    inst.find m haystack ⦃ (res : CoreResult (Option Match) E) =>
      match res with
      | .Ok (some mat) =>
        let (lo, hi) := env.matchBounds mat
        lo.val ≤ hi.val ∧ hi.val ≤ haystack.length
      | .Ok none => True
      | .Err _ => True ⦄) ∧
  (∀ haystack : Slice U8,
    inst.is_match m haystack ⦃ (res : CoreResult Bool E) =>
      match res with
      | .Ok _ => True
      | .Err _ => True ⦄) ∧
  (∀ haystack : Slice U8,
    inst.find_candidate_line m haystack
      ⦃ (res : CoreResult (Option LineMatchKind) E) =>
        match res with
        | .Ok (some (.Confirmed off)) => off.val ≤ haystack.length
        | .Ok (some (.Candidate off)) => off.val < haystack.length
        | .Ok none => True
        | .Err _ => True ⦄)

/-- Reusable semantic error-conversion contract for `SinkError::error_message`
parameterized by an abstract observation `errView : E → Option String`. -/
def sinkErrorMessageModel {E : Type _} (inst : SinkError E)
    (errView : E → Option String) : Prop :=
  ∀ {T : Type} (disp : core.fmt.Display T) (msg : T) (s : String),
    toStringView disp msg = some s →
    inst.error_message disp msg ⦃ (e : E) => errView e = some s ⦄

/-- Full contract for a caller-supplied `Sink` scoped strictly to reachable
producer events (`validSinkMatchFor`, `validSinkContextFor`) for `(srch, slice)`,
instantiated directly with the executed matcher's `mInst.corefmtDisplayInst`. -/
def sinkWellBehaved (env : GsEnv) {M C ME S SE : Type _}
    (mInst : Matcher M C ME) (sInst : Sink S SE)
    (srch : Searcher) (slice : Slice U8) : Prop :=
  (∀ (s : S), sInst.begin s srch ⦃ (_ : CoreResult Bool SE) (_ : S) => True ⦄) ∧
  (∀ (s : S) (mat : SinkMatch), validSinkMatchFor env srch slice mat →
    sInst.matched s srch mat ⦃ (_ : CoreResult Bool SE) (_ : S) => True ⦄) ∧
  (∀ (s : S) (ctx : SinkContext), validSinkContextFor env srch ctx →
    sInst.context s srch ctx ⦃ (_ : CoreResult Bool SE) (_ : S) => True ⦄) ∧
  (∀ (s : S), sInst.context_break s srch ⦃ (_ : CoreResult Bool SE) (_ : S) => True ⦄) ∧
  (∀ (s : S) (off : U64),
    sInst.binary_data s srch off ⦃ (_ : CoreResult Bool SE) (_ : S) => True ⦄) ∧
  (∀ (s : S) (sf : SinkFinish), sf.byte_count.val ≤ slice.length →
    sInst.finish s srch sf ⦃ (_ : CoreResult Unit SE) (_ : S) => True ⦄) ∧
  (∀ err : IoError, sInst.SinkErrorInst.error_io err ⦃ (_ : SE) => True ⦄) ∧
  (∀ err : ConfigError, sInst.SinkErrorInst.error_config err ⦃ (_ : SE) => True ⦄) ∧
  (∀ err : ME, sInst.SinkErrorInst.error_message mInst.corefmtDisplayInst err ⦃ (_ : SE) => True ⦄)

-- ============================================================================
-- Opaque & External Boundary Contracts (1-Record-1-Prop, Shared `GsEnv`)
-- ============================================================================

section Contracts
open memchr_1.memchr
open grep_matcher.LineTerminator.Insts

/-- External contract for `memchr::memchr`, exact reverse `memrchr` (greatest
index or absence), and exact `memchr_iter::count`.
Record: `ext-grep_searcher-memchr_1`. -/
def MemchrContract : Prop :=
  MemchrModel memchr ∧
  MemrchrModel memrchr ∧
  MemchrCountModel Memchr memchr_iter gsMemchrCount

/-- Narrow sub-clause for `memchr::memchr` only (projected from `MemchrContract`). -/
def MemchrForwardClause : Prop := MemchrModel memchr

theorem memchr_to_forward (h : MemchrContract) : MemchrForwardClause := h.1

-- Narrow sub-clauses of `SearcherGrepMatcherContract`

/-- Sub-clause for `LineTerminator::default` returning singleton LF (`is_crlf = false`,
`as_byte = 10#u8`, `as_bytes = [10#u8]`). -/
def LtDefaultLfClause (env : GsEnv) : Prop :=
  ltDefault ⦃ (lt : LineTerminator) =>
    env.ltIsCrlf lt = false ∧ env.ltByte lt = 10#u8 ∧
    LineTerminator.as_byte lt ⦃ (b : U8) => b = 10#u8 ⦄ ∧
    LineTerminator.as_bytes lt ⦃ (s : Slice U8) => s.val = [10#u8] ⦄ ⦄

/-- Sub-clause for `Match::new` on ordered bounds `lo ≤ hi`, preserving
exact `env.matchBounds`. -/
def SearcherMatchNewClause (env : GsEnv) : Prop :=
  ∀ lo hi : Usize, lo.val ≤ hi.val →
    Match.new lo hi ⦃ (m : Match) => env.matchBounds m = (lo, hi) ⦄

/-- Sub-clause for `LineTerminator` metadata (`as_byte`, `as_bytes`, `eq`,
`clone`) distinguishing singleton vs CRLF, plus `ByteSet::contains`. -/
def LtMetadataClause (env : GsEnv) : Prop :=
  (∀ lt : LineTerminator,
    LineTerminator.as_byte lt ⦃ (b : U8) => b = env.ltByte lt ⦄ ∧
    LineTerminator.as_bytes lt ⦃ (s : Slice U8) => s.val = ltBytesModel env lt ⦄) ∧
  (∀ a b : LineTerminator, ltEq a b ⦃ (r : Bool) => r = decide (a = b) ⦄) ∧
  (∀ lt : LineTerminator, ltClone lt ⦃ (lt' : LineTerminator) => lt' = lt ⦄) ∧
  (∀ (bs : ByteSet) (b : U8), ByteSet.contains bs b ⦃ (r : Bool) => r = env.bsContains bs b ⦄)

/-- External contract for workspace provider `grep_matcher` items reached by
`grep_searcher`: `LineTerminator::{default, as_byte, as_bytes, eq, clone}`,
`ByteSet::contains`, and `Match::{new, zero, start, end, is_empty, with_end
(on start ≤ e; panics when e < start), offset (on end + off ≤ Usize.max;
panics on overflow)}`.
Record: `ext-grep_searcher-grep_matcher`. -/
def SearcherGrepMatcherContract (env : GsEnv) : Prop :=
  LtDefaultLfClause env ∧
  LtMetadataClause env ∧
  SearcherMatchNewClause env ∧
  (∀ p : Usize, Match.zero p ⦃ (m : Match) => env.matchBounds m = (p, p) ⦄) ∧
  (∀ m : Match,
    let (lo, hi) := env.matchBounds m
    Match.start m ⦃ (s : Usize) => s = lo ⦄ ∧
    Match.end m ⦃ (e : Usize) => e = hi ⦄ ∧
    Match.is_empty m ⦃ (b : Bool) => b = decide (lo = hi) ⦄ ∧
    (∀ e : Usize, lo.val ≤ e.val →
      Match.with_end m e ⦃ (m' : Match) => env.matchBounds m' = (lo, e) ⦄) ∧
    (∀ e : Usize, e.val < lo.val → Match.with_end m e = fail .panic) ∧
    (∀ off : Usize, hi.val + off.val ≤ Usize.max →
      Match.offset m off ⦃ (m' : Match) =>
        (env.matchBounds m').1.val = lo.val + off.val ∧
        (env.matchBounds m').2.val = hi.val + off.val ⦄) ∧
    (∀ off : Usize, Usize.max < hi.val + off.val → Match.offset m off = fail .panic))

theorem gm_to_ltDefault {env} (h : SearcherGrepMatcherContract env) :
    LtDefaultLfClause env := h.1
theorem gm_to_ltMeta {env} (h : SearcherGrepMatcherContract env) :
    LtMetadataClause env := h.2.1
theorem gm_to_matchNew {env} (h : SearcherGrepMatcherContract env) :
    SearcherMatchNewClause env := h.2.2.1

/-- External contract for `<[u8] as Index<Match>>::index`: indexing `bs` with
a `Match` whose `env.matchBounds m = (lo, hi)` satisfies `hi ≤ bs.length`
yields `byteSubslice bs lo hi`.
Record: `ext-grep_searcher-SliceU8`. -/
def SearcherSliceU8Contract (env : GsEnv) : Prop :=
  ∀ (bs : Slice U8) (m : Match),
    let (lo, hi) := env.matchBounds m
    hi.val ≤ bs.length →
    sliceMatchIndex bs m ⦃ (sub : Slice U8) => sub.val = byteSubslice bs lo.val hi.val ⦄

/-- Narrow sub-clause for `Range<usize>::clone` identity. -/
def RangeUsizeCloneClause : Prop :=
  ∀ r : UsizeRange, rangeUsizeClone r ⦃ (r' : UsizeRange) => r' = r ⦄

/-- Narrow sub-clause for bidirectional RFC 3629 `core::str::converts::from_utf8`. -/
def Utf8FromBytesClause (env : GsEnv) : Prop :=
  ∀ bs : Slice U8, utf8FromBytes bs ⦃ (r : CoreResult Str Utf8Err) =>
    match r with
    | .Ok s => isValidUtf8BytesBool bs.val = true ∧ s.val = bs.val
    | .Err _ => isValidUtf8BytesBool bs.val = false ∧
        ∀ e, r = .Err e → env.utf8ErrMsg e ≠ "" ⦄

/-- External contract for `core` operations reached by `grep_searcher`:
`Range<usize>::clone`, `Option::{as_ref, clone, map_or, eq (Usize & Slice U8)}`,
`RefCell::new` (preserving initialized contents in `env`), and bidirectional
`core::str::converts::from_utf8`.
Record: `ext-grep_searcher-core`. -/
def SearcherCoreContract (env : GsEnv) : Prop :=
  RangeUsizeCloneClause ∧
  (∀ {T : Type} (o : Option T), gsOptAsRef o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ {T : Type} (inst : core.clone.Clone T) (o : Option T),
    (∀ x : T, o = some x → inst.clone x ⦃ (y : T) => y = x ⦄) →
    optClone inst o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ {T U F : Type} (inst : FnOnce F T U)
    (o : Option T) (d : U) (f : F),
    match o with
    | none => gsOptMapOr inst none d f ⦃ (r : U) => r = d ⦄
    | some x => ∀ P : U → Prop, inst.call_once f x ⦃ (r : U) => P r ⦄ →
        gsOptMapOr inst (some x) d f ⦃ (r : U) => P r ⦄) ∧
  (∀ a b : Option Usize, optEqUsize a b ⦃ (r : Bool) => r = decide (a = b) ⦄) ∧
  (∀ a b : Option (Slice U8), gsOptEqSliceU8 a b ⦃ (r : Bool) =>
    r = decide (a.map (·.val) = b.map (·.val)) ⦄) ∧
  (∀ v : alloc.vec.Vec U8, gsRefCellNew v ⦃ (rc : core.cell.RefCell (alloc.vec.Vec U8)) =>
    env.decodeCellBytes rc = v.val ∧ env.mlBufCell rc = v.val ⦄) ∧
  (∀ lb : line_buffer.LineBuffer,
    gsRefCellNew lb ⦃ (rc : core.cell.RefCell line_buffer.LineBuffer) =>
      env.lineBufCell rc = lb ⦄) ∧
  Utf8FromBytesClause env

theorem core_to_rangeClone {env} (h : SearcherCoreContract env) :
    RangeUsizeCloneClause := h.1
theorem core_to_utf8 {env} (h : SearcherCoreContract env) :
    Utf8FromBytesClause env := h.2.2.2.2.2.2.2.2

/-- Narrow sub-clause for `ToString::to_string` on `&str` (used by missing-line-number
errors in `sinks::{UTF8, Lossy, Bytes}`). -/
def ToStrStrClause : Prop :=
  ∀ (s : Str) (txt : String), ValidUtf8 s txt →
    gsToStrStr s ⦃ (r : String) => r = txt ⦄

/-- Narrow sub-clause for `ToString::to_string` on `Utf8Error` (used by `sinks::UTF8`). -/
def ToStrUtf8ErrClause (env : GsEnv) : Prop :=
  ∀ e : Utf8Err, gsToStrUtf8Err e ⦃ (r : String) => r = env.utf8ErrMsg e ⦄

/-- Narrow sub-clause for lossy UTF-8 decoding (`String::from_utf8_lossy` +
`Cow::into_owned` + `String::deref`), matching `decodeUtf8LossyBytes` on
representable inputs (`lossyUtf8FitsIsize`). -/
def LossyUtf8DecodeClause : Prop :=
  ∀ bs : Slice U8, lossyUtf8FitsIsize bs →
    gsFromUtf8Lossy bs ⦃ (c : alloc.borrow.Cow Str String) =>
      gsCowIntoOwnedStr c ⦃ (owned : String) =>
        stringUtf8Bytes owned = decodeUtf8LossyBytes bs.val ∧
        StringFitsUsize owned ∧
        gsStrDeref owned ⦃ (s : Str) => s.val = decodeUtf8LossyBytes bs.val ⦄ ⦄ ⦄

/-- External contract for `alloc` operations reached by `sinks::{UTF8, Lossy, Bytes}`:
`String::from_utf8_lossy` + `Cow::into_owned` + `String::deref` (matching
`decodeUtf8LossyBytes`) and `ToString::to_string` on `&str` and `Utf8Error`.
Record: `ext-grep_searcher-alloc`. -/
def SearcherAllocContract (env : GsEnv) : Prop :=
  LossyUtf8DecodeClause ∧ ToStrStrClause ∧ ToStrUtf8ErrClause env

theorem alloc_to_lossy {env} (h : SearcherAllocContract env) :
    LossyUtf8DecodeClause := h.1
theorem alloc_to_str {env} (h : SearcherAllocContract env) :
    ToStrStrClause := h.2.1
theorem alloc_to_utf8Err {env} (h : SearcherAllocContract env) :
    ToStrUtf8ErrClause env := h.2.2

open SharedAM.Insts in
/-- External contract for `SharedAM` (`<&M as Matcher>`) forwarding all
metadata and search methods identically to `M`.
Record: `ext-grep_searcher-SharedAM`. -/
def SearcherSharedMatcherContract : Prop :=
  ∀ {M C E : Type} (inst : Matcher M C E) (m : M),
    Grep_matcherMatcher.line_terminator inst m = inst.line_terminator m ∧
    Grep_matcherMatcher.non_matching_bytes inst m = inst.non_matching_bytes m ∧
    (∀ h, Grep_matcherMatcher.is_match inst m h = inst.is_match m h) ∧
    (∀ h, Grep_matcherMatcher.find inst m h = inst.find m h) ∧
    (∀ h p, Grep_matcherMatcher.find_at inst m h p = inst.find_at m h p) ∧
    (∀ h, Grep_matcherMatcher.find_candidate_line inst m h =
      inst.find_candidate_line m h)

/-- External contract for `encoding_rs` BOM lookup (`for_bom` recognizing exact
UTF-8 `EF BB BF`, UTF-16BE `FE FF`, and UTF-16LE `FF FE` prefixes, constants
`UTF_8`/`UTF_16BE`/`UTF_16LE`, and `Encoding::eq`).
Record: `ext-grep_searcher-encoding_rs`. -/
def SearcherEncodingRsContract (env : GsEnv) : Prop :=
  (encoding_rs.UTF_8 ⦃ (e : EncRsEncoding) => env.encKind e = .Utf8 ⦄) ∧
  (encoding_rs.UTF_16BE ⦃ (e : EncRsEncoding) => env.encKind e = .Utf16Be ⦄) ∧
  (encoding_rs.UTF_16LE ⦃ (e : EncRsEncoding) => env.encKind e = .Utf16Le ⦄) ∧
  (∀ bs : Slice U8, encoding_rs.Encoding.for_bom bs
    ⦃ (o : Option (EncRsEncoding × Usize)) =>
      match detectBomPrefix bs.val, o with
      | none, none => True
      | some (k, n), some (e, lenU) => env.encKind e = k ∧ lenU.val = n
      | _, _ => False ⦄) ∧
  (∀ a b : EncRsEncoding, gsEncEq a b ⦃ (r : Bool) =>
    r = decide (env.encKind a = env.encKind b) ⦄)

/-- External contract for `encoding_rs_io::DecodeReaderBytesBuilder`
(`new`, `utf8_passthru`, `strip_bom`, `bom_override`, `bom_sniffing`) tracking
the exact `DecoderCfgView` state updates.
Record: `ext-grep_searcher-encoding_rs_io`. -/
def EncodingRsIoContract (env : GsEnv) : Prop :=
  (encoding_rs_io.DecodeReaderBytesBuilder.new ⦃ (b : DecodeBuilder) =>
    env.decCfg b =
      { encoding := none, utf8Passthru := false, stripBom := false,
        bomOverride := false, bomSniffing := true } ⦄) ∧
  (∀ (b : DecodeBuilder) (yes : Bool),
    encoding_rs_io.DecodeReaderBytesBuilder.utf8_passthru b yes
      ⦃ (b' : DecodeBuilder) (back : DecodeBuilder → DecodeBuilder) =>
        env.decCfg (back b') = { env.decCfg b with utf8Passthru := yes } ⦄ ∧
    encoding_rs_io.DecodeReaderBytesBuilder.strip_bom b yes
      ⦃ (b' : DecodeBuilder) (back : DecodeBuilder → DecodeBuilder) =>
        env.decCfg (back b') = { env.decCfg b with stripBom := yes } ⦄ ∧
    encoding_rs_io.DecodeReaderBytesBuilder.bom_override b yes
      ⦃ (b' : DecodeBuilder) (back : DecodeBuilder → DecodeBuilder) =>
        env.decCfg (back b') = { env.decCfg b with bomOverride := yes } ⦄ ∧
    encoding_rs_io.DecodeReaderBytesBuilder.bom_sniffing b yes
      ⦃ (b' : DecodeBuilder) (back : DecodeBuilder → DecodeBuilder) =>
        env.decCfg (back b') = { env.decCfg b with bomSniffing := yes } ⦄)

/-- Opaque contract for `grep_searcher::searcher::encoding_opaque`
(`Encoding::clone` identity and `Encoding::apply_to` updating `decCfg.encoding`).
Record: `opaque-047-grep_searcher-searcher-encoding_opaque`. -/
def EncodingOpaqueContract (env : GsEnv) : Prop :=
  (∀ e : Encoding, encClone e ⦃ (e' : Encoding) => e' = e ⦄) ∧
  (∀ (b : DecodeBuilder) (enc : Option Encoding),
    Encoding.apply_to b enc ⦃ (b' : DecodeBuilder) =>
      env.decCfg b' = { env.decCfg b with encoding := enc } ⦄)

/-- Opaque contract for `grep_searcher::sink::io_error_other` constructing an
`io::ErrorKind::Other` error carrying exact `msg` in `env.ioErrMsg`.
Record: `opaque-037-grep_searcher-sink-io_error_other`. -/
def IoErrorOtherContract (env : GsEnv) : Prop :=
  ∀ msg : String, io_error_other msg ⦃ (e : IoError) => ioErrIsOther env e msg ⦄

/-- Opaque contract for `grep_searcher::line_buffer::alloc_error` constructing
an `io::ErrorKind::Other` allocation-limit error carrying decimal `limit`.
Record: `opaque-036-grep_searcher-line_buffer-alloc_error`. -/
def AllocErrorContract (env : GsEnv) : Prop :=
  ∀ limit : Usize, line_buffer.alloc_error limit ⦃ (e : IoError) =>
    ioErrIsAllocLimit env e limit ⦄

/-- Opaque trace-hook contract for `grep_searcher::searcher::core::trace_fast_line`.
Record: `opaque-044-grep_searcher-searcher-core-trace_fast_line`. -/
def TraceFastLineContract : Prop :=
  LogHookReturns searcher.core.trace_fast_line

/-- Opaque trace-hook contract for `grep_searcher::searcher::core::trace_slow_line`.
Record: `opaque-045-grep_searcher-searcher-core-trace_slow_line`. -/
def TraceSlowLineContract : Prop :=
  LogHookReturns searcher.core.trace_slow_line

/-- Opaque trace-hook contract for `grep_searcher::searcher::trace_opaque`
(`trace_slice_by_line`, `trace_bom`).
Record: `opaque-046-grep_searcher-searcher-trace_opaque`. -/
def TraceOpaqueSliceContract : Prop :=
  LogHookReturns searcher.trace_opaque.trace_slice_by_line ∧
  (∀ e : EncRsEncoding, LogHookReturns (searcher.trace_opaque.trace_bom e))

/-- Convenience bundle for `SearcherBuilder::build` / `Searcher::new` (no record
binding; each record is bound individually above; includes `Option::as_ref` via
`SearcherCoreContract`). -/
def SearcherBuildDeps (env : GsEnv) : Prop :=
  EncodingRsIoContract env ∧ EncodingOpaqueContract env ∧
  SearcherGrepMatcherContract env ∧ SearcherCoreContract env

/-- Convenience bundle for direct non-transcoding `SliceByLine` searches in
`Searcher::search_slice` (no record binding; each record is bound individually
above). -/
def SliceByLineDeps (env : GsEnv) : Prop :=
  MemchrContract ∧ SearcherGrepMatcherContract env ∧ SearcherSliceU8Contract env ∧
  SearcherCoreContract env ∧ SearcherSharedMatcherContract ∧
  SearcherEncodingRsContract env ∧ TraceFastLineContract ∧
  TraceSlowLineContract ∧ TraceOpaqueSliceContract

end Contracts

-- ============================================================================
-- Carrier-Polymorphic Operational Model & Concrete Joint Witnesses (0 sorry)
-- ============================================================================

/-- Carrier-polymorphic operational bundle simultaneously realizing EVERY live
`grep_searcher` contract family: full `memchr` (`memchr`, `memrchr`, exact
`count`), `LineTerminator` (LF + CRLF) & `ByteSet`, domain-guarded `Match`
(`new`, `zero`, `start`, `end`, `is_empty`, `with_end`, `offset`) + slice
indexing, `Core` (`Range::clone`, `Option::{as_ref, clone, map_or, eq}`,
bidirectional `from_utf8`), `Alloc` (`from_utf8_lossy` + `ToString`),
independent `IoError` kind/message (`io_error_other` + `alloc_error`),
exact `encoding_rs` BOM detection & `DecodeReaderBytesBuilder`, and all trace
hooks. -/
structure GsOps where
  It : Type
  LT : Type
  BS : Type
  M : Type
  ErrT : Type
  DecT : Type
  EncT : Type
  -- Memchr family
  fwdSearch : U8 → Slice U8 → Result (Option Usize)
  revSearch : U8 → Slice U8 → Result (Option Usize)
  mkIter : U8 → Slice U8 → Result It
  iterCount : It → Result Usize
  -- LineTerminator & ByteSet
  ltDef : Result LT
  ltCrlf : Result LT
  ltIsCrlf : LT → Bool
  ltByte : LT → U8
  ltAsByte : LT → Result U8
  ltAsBytes : LT → Result (List U8)
  ltClone : LT → Result LT
  bsContains : BS → U8 → Result Bool
  bsView : BS → U8 → Bool
  -- Match & SliceU8 index
  matchNew : Usize → Usize → Result M
  matchZero : Usize → Result M
  matchBounds : M → Usize × Usize
  matchWithEnd : M → Usize → Result M
  matchOffset : M → Usize → Result M
  matchIdx : Slice U8 → M → Result (Slice U8)
  -- Core & Alloc
  rangeClone : UsizeRange → Result UsizeRange
  optAsRef : {T : Type} → Option T → Result (Option T)
  optMapOr : {T U : Type} → Option T → U → (T → Result U) → Result U
  optEqSlice : Option (Slice U8) → Option (Slice U8) → Result Bool
  fromUtf8 : Slice U8 → Result (CoreResult (List U8) String)
  lossyUtf8 : Slice U8 → Result (List U8)
  -- IoError independent kind & message
  mkOther : String → Result ErrT
  mkAlloc : Usize → Result ErrT
  errKind : ErrT → SimpleIoErrKind
  errMsg : ErrT → String
  -- BOM & DecoderBuilder
  forBom : Slice U8 → Result (Option (EncT × Usize))
  encKind : EncT → BomEncodingKind
  decNew : Result DecT
  decApply : DecT → Option Encoding → Result DecT
  decSetFlag : DecT → Bool → Result DecT
  decView : DecT → DecoderCfgView
  -- All trace hooks
  traceFast : U32 → Result Unit
  traceSlow : U32 → Result Unit
  traceSlice : U32 → Result Unit
  traceBom : EncT → U32 → Result Unit

/-- Joint validity predicate requiring every live `grep_searcher` operational
family in `ops` to satisfy its exact specification simultaneously. -/
def GsOpsValid (ops : GsOps) : Prop :=
  -- 1. Full Memchr (forward, reverse, exact count)
  MemchrModel ops.fwdSearch ∧
  MemrchrModel ops.revSearch ∧
  MemchrCountModel ops.It ops.mkIter ops.iterCount ∧
  -- 2. LineTerminator (LF + CRLF) & ByteSet
  (ops.ltDef ⦃ (lt : ops.LT) =>
    ops.ltIsCrlf lt = false ∧ ops.ltByte lt = 10#u8 ∧
    ops.ltAsByte lt ⦃ (b : U8) => b = 10#u8 ⦄ ∧
    ops.ltAsBytes lt ⦃ (bs : List U8) => bs = [10#u8] ⦄ ⦄) ∧
  (ops.ltCrlf ⦃ (lt : ops.LT) =>
    ops.ltIsCrlf lt = true ∧ ops.ltByte lt = 10#u8 ∧
    ops.ltAsByte lt ⦃ (b : U8) => b = 10#u8 ⦄ ∧
    ops.ltAsBytes lt ⦃ (bs : List U8) => bs = [13#u8, 10#u8] ⦄ ⦄) ∧
  (∀ lt, ops.ltClone lt ⦃ (lt' : ops.LT) => lt' = lt ⦄) ∧
  (∀ bs b, ops.bsContains bs b ⦃ (r : Bool) => r = ops.bsView bs b ⦄) ∧
  -- 3. Domain-guarded Match & SliceU8 indexing
  (∀ lo hi : Usize, lo.val ≤ hi.val →
    ops.matchNew lo hi ⦃ (m : ops.M) => ops.matchBounds m = (lo, hi) ⦄) ∧
  (∀ p : Usize, ops.matchZero p ⦃ (m : ops.M) => ops.matchBounds m = (p, p) ⦄) ∧
  (∀ m e : _, let (lo, _) := ops.matchBounds m
    (lo.val ≤ e.val → ops.matchWithEnd m e ⦃ (m' : ops.M) => ops.matchBounds m' = (lo, e) ⦄) ∧
    (e.val < lo.val → ops.matchWithEnd m e = fail .panic)) ∧
  (∀ m off : _, let (lo, hi) := ops.matchBounds m
    (hi.val + off.val ≤ Usize.max →
      ops.matchOffset m off ⦃ (m' : ops.M) =>
        (ops.matchBounds m').1.val = lo.val + off.val ∧
        (ops.matchBounds m').2.val = hi.val + off.val ⦄) ∧
    (Usize.max < hi.val + off.val → ops.matchOffset m off = fail .panic)) ∧
  (∀ (bs : Slice U8) (m : ops.M),
    let (lo, hi) := ops.matchBounds m
    lo.val ≤ hi.val → hi.val ≤ bs.length →
    ops.matchIdx bs m ⦃ (sub : Slice U8) => sub.val = byteSubslice bs lo.val hi.val ⦄) ∧
  -- 4. Core & Alloc (Range::clone, Option::{as_ref, map_or, eq}, UTF-8 & lossy)
  (∀ r, ops.rangeClone r ⦃ (r' : UsizeRange) => r' = r ⦄) ∧
  (∀ {T : Type} (o : Option T), ops.optAsRef o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ {T U : Type} (o : Option T) (d : U) (f : T → Result U),
    match o with
    | none => ops.optMapOr none d f ⦃ (r : U) => r = d ⦄
    | some x => ∀ P : U → Prop, f x ⦃ (r : U) => P r ⦄ →
        ops.optMapOr (some x) d f ⦃ (r : U) => P r ⦄) ∧
  (∀ a b, ops.optEqSlice a b ⦃ (r : Bool) => r = decide (a.map (·.val) = b.map (·.val)) ⦄) ∧
  (∀ bs : Slice U8, ops.fromUtf8 bs ⦃ (r : CoreResult (List U8) String) =>
    match r with
    | .Ok out => isValidUtf8BytesBool bs.val = true ∧ out = bs.val
    | .Err msg => isValidUtf8BytesBool bs.val = false ∧ msg ≠ "" ⦄) ∧
  (∀ bs : Slice U8, lossyUtf8FitsIsize bs →
    ops.lossyUtf8 bs ⦃ (out : List U8) => out = decodeUtf8LossyBytes bs.val ⦄) ∧
  -- 5. Independent IoError kind & message
  (∀ msg, ops.mkOther msg ⦃ (e : ops.ErrT) =>
    ops.errKind e = .Other ∧ ops.errMsg e = msg ⦄) ∧
  (∀ lim, ops.mkAlloc lim ⦃ (e : ops.ErrT) =>
    ops.errKind e = .Other ∧
    ops.errMsg e = "exceeded maximum line length of " ++ toString lim.val ++ " bytes" ⦄) ∧
  -- 6. Exact BOM detection & DecoderBuilder
  (∀ bs : Slice U8, ops.forBom bs ⦃ (o : Option (ops.EncT × Usize)) =>
    match detectBomPrefix bs.val, o with
    | none, none => True
    | some (k, n), some (e, lenU) => ops.encKind e = k ∧ lenU.val = n
    | _, _ => False ⦄) ∧
  (ops.decNew ⦃ (d : ops.DecT) =>
    ops.decView d =
      { encoding := none, utf8Passthru := false, stripBom := false,
        bomOverride := false, bomSniffing := true } ⦄) ∧
  (∀ d enc, ops.decApply d enc ⦃ (d' : ops.DecT) =>
    ops.decView d' = { ops.decView d with encoding := enc } ⦄) ∧
  -- 7. All trace hooks together
  LogHookReturns ops.traceFast ∧ LogHookReturns ops.traceSlow ∧
  LogHookReturns ops.traceSlice ∧ (∀ e, LogHookReturns (ops.traceBom e))

/-- Helper producing a concrete `Usize` when `k < bs.length`. -/
private def mkIdxUsize (bs : Slice U8) (k : Nat) (hk : k < bs.val.length) : Usize :=
  UScalar.ofNatCore k (by have := bs.property; scalar_tac)

/-- Concrete `GsOps` witness simultaneously realizing all 7 operational
contract families on inhabited concrete types. -/
@[reducible]
def mkGsConcreteOps : GsOps :=
  { It := U8 × Slice U8
    LT := Bool × U8
    BS := U8 → Bool
    M := Usize × Usize
    ErrT := SimpleIoErrKind × String
    DecT := DecoderCfgView
    EncT := BomEncodingKind
    fwdSearch := fun needle haystack =>
      match h : findByteIdx needle haystack.val with
      | none => ok none
      | some k =>
        ok (some (mkIdxUsize haystack k ((findByteIdx_some_iff needle haystack.val k).mp h).1))
    revSearch := fun needle haystack =>
      match h : findByteLastIdx needle haystack.val with
      | none => ok none
      | some k =>
        ok (some (mkIdxUsize haystack k ((findByteLastIdx_some_iff needle haystack.val k).mp h).1))
    mkIter := fun needle haystack => ok (needle, haystack)
    iterCount := fun p =>
      ok (UScalar.ofNatCore (countByte p.1 p.2.val) (by
        have h1 := countByte_le_length p.1 p.2.val
        have h2 := p.2.property
        scalar_tac))
    ltDef := ok (false, 10#u8)
    ltCrlf := ok (true, 10#u8)
    ltIsCrlf := fun lt => lt.1
    ltByte := fun lt => lt.2
    ltAsByte := fun lt => ok lt.2
    ltAsBytes := fun lt => ok (if lt.1 then [13#u8, 10#u8] else [lt.2])
    ltClone := fun lt => ok lt
    bsContains := fun bs b => ok (bs b)
    bsView := fun bs b => bs b
    matchNew := fun lo hi => ok (lo, hi)
    matchZero := fun p => ok (p, p)
    matchBounds := fun m => m
    matchWithEnd := fun m e =>
      if m.1.val ≤ e.val then ok (m.1, e) else fail .panic
    matchOffset := fun m off =>
      if h : m.2.val + off.val ≤ Usize.max then
        if h1 : m.1.val + off.val ≤ Usize.max then
          ok (UScalar.ofNatCore (m.1.val + off.val) (by scalar_tac),
              UScalar.ofNatCore (m.2.val + off.val) (by scalar_tac))
        else fail .panic
      else fail .panic
    matchIdx := fun bs m =>
      let sub := byteSubslice bs m.1.val m.2.val
      if h : sub.length ≤ Usize.max then ok (Slice.from sub h) else fail .panic
    rangeClone := fun r => ok r
    optAsRef := fun o => ok o
    optMapOr := fun o d f => match o with | none => ok d | some x => f x
    optEqSlice := fun a b => ok (decide (a.map (·.val) = b.map (·.val)))
    fromUtf8 := fun bs =>
      if isValidUtf8BytesBool bs.val then ok (.Ok bs.val)
      else ok (.Err "invalid utf-8 sequence")
    lossyUtf8 := fun bs => ok (decodeUtf8LossyBytes bs.val)
    mkOther := fun msg => ok (.Other, msg)
    mkAlloc := fun lim =>
      ok (.Other, "exceeded maximum line length of " ++ toString lim.val ++ " bytes")
    errKind := fun e => e.1
    errMsg := fun e => e.2
    forBom := fun bs =>
      match detectBomPrefix bs.val with
      | none => ok none
      | some (k, n) =>
        if h : n ≤ Usize.max then ok (some (k, UScalar.ofNatCore n (by scalar_tac)))
        else fail .panic
    encKind := fun k => k
    decNew := ok { encoding := none, utf8Passthru := false, stripBom := false,
                   bomOverride := false, bomSniffing := true }
    decApply := fun d enc => ok { d with encoding := enc }
    decSetFlag := fun d b => ok { d with bomSniffing := b }
    decView := fun d => d
    traceFast := fun _ => ok ()
    traceSlow := fun _ => ok ()
    traceSlice := fun _ => ok ()
    traceBom := fun _ _ => ok () }

/-- 0-`sorry` joint returning witness proving `mkGsConcreteOps` realizes all 7
operational families simultaneously (excluding impossible panic domains). -/
theorem mkGsConcreteOps_valid :
    (∀ m : Usize × Usize, m.1.val ≤ m.2.val →
      (∀ off : Usize, m.2.val + off.val ≤ Usize.max →
        mkGsConcreteOps.matchOffset m off ⦃ (m' : Usize × Usize) =>
          m'.1.val = m.1.val + off.val ∧ m'.2.val = m.2.val + off.val ⦄) ∧
      (∀ off : Usize, Usize.max < m.2.val + off.val →
        mkGsConcreteOps.matchOffset m off = fail .panic)) ∧
    MemchrModel mkGsConcreteOps.fwdSearch ∧
    MemrchrModel mkGsConcreteOps.revSearch ∧
    MemchrCountModel mkGsConcreteOps.It mkGsConcreteOps.mkIter mkGsConcreteOps.iterCount ∧
    (mkGsConcreteOps.ltDef ⦃ (lt : Bool × U8) =>
      lt.1 = false ∧ lt.2 = 10#u8 ∧
      mkGsConcreteOps.ltAsBytes lt ⦃ (bs : List U8) => bs = [10#u8] ⦄ ⦄) ∧
    (mkGsConcreteOps.ltCrlf ⦃ (lt : Bool × U8) =>
      lt.1 = true ∧ lt.2 = 10#u8 ∧
      mkGsConcreteOps.ltAsBytes lt ⦃ (bs : List U8) => bs = [13#u8, 10#u8] ⦄ ⦄) ∧
    (∀ (bs : Slice U8) (m : Usize × Usize), m.1.val ≤ m.2.val → m.2.val ≤ bs.length →
      mkGsConcreteOps.matchIdx bs m ⦃ (sub : Slice U8) =>
        sub.val = byteSubslice bs m.1.val m.2.val ⦄) ∧
    (∀ {T : Type} (o : Option T), mkGsConcreteOps.optAsRef o ⦃ (o' : Option T) => o' = o ⦄) ∧
    (∀ {T U : Type} (o : Option T) (d : U) (f : T → Result U),
      match o with
      | none => mkGsConcreteOps.optMapOr none d f ⦃ (r : U) => r = d ⦄
      | some x => ∀ P : U → Prop, f x ⦃ (r : U) => P r ⦄ →
          mkGsConcreteOps.optMapOr (some x) d f ⦃ (r : U) => P r ⦄) ∧
    (∀ a b, mkGsConcreteOps.optEqSlice a b ⦃ (r : Bool) =>
      r = decide (a.map (·.val) = b.map (·.val)) ⦄) ∧
    (∀ bs : Slice U8, mkGsConcreteOps.fromUtf8 bs ⦃ (r : CoreResult (List U8) String) =>
      match r with
      | .Ok out => isValidUtf8BytesBool bs.val = true ∧ out = bs.val
      | .Err msg => isValidUtf8BytesBool bs.val = false ∧ msg ≠ "" ⦄) ∧
    (∀ bs : Slice U8, lossyUtf8FitsIsize bs →
      mkGsConcreteOps.lossyUtf8 bs ⦃ (out : List U8) => out = decodeUtf8LossyBytes bs.val ⦄) ∧
    (∀ msg, mkGsConcreteOps.mkOther msg ⦃ (e : SimpleIoErrKind × String) =>
      e.1 = .Other ∧ e.2 = msg ⦄) ∧
    (∀ lim, mkGsConcreteOps.mkAlloc lim ⦃ (e : SimpleIoErrKind × String) =>
      e.1 = .Other ∧
      e.2 = "exceeded maximum line length of " ++ toString lim.val ++ " bytes" ⦄) ∧
    (∀ bs : Slice U8, mkGsConcreteOps.forBom bs ⦃ (o : Option (BomEncodingKind × Usize)) =>
      match detectBomPrefix bs.val, o with
      | none, none => True
      | some (k, n), some (e, lenU) => e = k ∧ lenU.val = n
      | _, _ => False ⦄) ∧
    (mkGsConcreteOps.decNew ⦃ (d : DecoderCfgView) =>
      d = { encoding := none, utf8Passthru := false, stripBom := false,
            bomOverride := false, bomSniffing := true } ⦄) ∧
    LogHookReturns mkGsConcreteOps.traceFast ∧ LogHookReturns mkGsConcreteOps.traceSlow ∧
    LogHookReturns mkGsConcreteOps.traceSlice ∧
    (∀ e, LogHookReturns (mkGsConcreteOps.traceBom e)) := by
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_, fun o => by simp, ?_, fun a b => by simp,
    ?_, fun bs _ => by simp, fun msg => by simp, fun lim => by simp, ?_, by simp,
    fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ _ => by simp⟩
  · intro m hm
    refine ⟨?_, ?_⟩
    · intro off hoff
      have h1 : m.1.val + off.val ≤ Usize.max := by scalar_tac
      simp [hoff, h1]
    · intro off hoff
      have hnot : ¬ (m.2.val + off.val ≤ Usize.max) := by scalar_tac
      simp [hnot]
  · intro needle haystack
    dsimp only [mkGsConcreteOps]
    split
    · rename_i h; simp [h]
    · rename_i k h; simp [h, mkIdxUsize]
  · intro needle haystack
    dsimp only [mkGsConcreteOps]
    split
    · rename_i h; simp [h]
    · rename_i k h; simp [h, mkIdxUsize]
  · intro needle haystack; simp
  · intro bs m _ hhi
    have hsub : (byteSubslice bs m.1.val m.2.val).length ≤ Usize.max := by
      have hv := bs.property
      have hlen : (byteSubslice bs m.1.val m.2.val).length ≤ bs.val.length := by
        simp only [byteSubslice, List.slice, List.length_drop, List.length_take]
        scalar_tac
      scalar_tac
    simp [hsub]
  · intro T U o d f
    cases o with
    | none => simp
    | some x => intro P hfx; exact hfx
  · intro bs
    by_cases hv : isValidUtf8BytesBool bs.val = true
    · simp [hv]
    · simp [hv]
  · intro bs
    dsimp only [mkGsConcreteOps]
    cases h : detectBomPrefix bs.val with
    | none => simp
    | some p =>
      rcases p with ⟨k, n⟩
      have hn : n ≤ Usize.max := by
        cases h0 : bs.val with
        | nil => simp [h0, detectBomPrefix] at h
        | cons b0 r0 =>
          cases r0 with
          | nil => simp [h0, detectBomPrefix] at h
          | cons b1 r1 =>
            cases r1 with
            | nil =>
              simp only [h0, detectBomPrefix] at h
              split at h
              · cases h; scalar_tac
              · split at h
                · cases h; scalar_tac
                · cases h
            | cons b2 r2 =>
              simp only [h0, detectBomPrefix] at h
              split at h
              · cases h; scalar_tac
              · split at h
                · cases h; scalar_tac
                · split at h
                  · cases h; scalar_tac
                  · cases h
      simp [hn]

/-- 0-`sorry` regression suite verifying:
1. `AR-0054`: reverse search on `[97, 10, 98]` at pos `2` locates `[2, 3)`
   (strict forward progress past rejected candidate) and `countByte 10 [10, 97, 10] = 2`;
2. `AR-0002`: one-byte LF `[10]` with `Candidate 0` locates non-empty `[0, 1)`;
3. `AR-0026`: unlimited `max_matches = none` (`map_or` -> `false`) and
   short-CRLF line `[10]` vs `[13, 10]` (`false`);
4. `AR-0009`: UTF-8 validation & lossy decoding vectors: ASCII `[97, 98]`,
   invalid `[255]`, truncated `[0xE2, 0x98]`, and mixed `[97, 255, 98]`;
5. `AR-0056`: UTF-8 BOM `[0xEF, 0xBB, 0xBF, 97]` detected (excluded when
   `bom_sniffing = true`, admitted when `bom_sniffing = false`);
6. `nextLineRange`, `effectiveBuiltConfig` passthru normalization, and
   `checkConfigOutcome` `SearchUnavailable`. -/
theorem grep_searcher_regressions (lt : LineTerminator) :
    -- 1. `AR-0054` reverse search progress + exact count
    (locateLinePure 10#u8 [97#u8, 10#u8, 98#u8] 2 2 = (2, 3)) ∧
    (countByte 10#u8 [10#u8, 97#u8, 10#u8] = 2) ∧
    -- 2. `AR-0002` one-byte LF `[10]` candidate at 0 locates non-empty `[0, 1)`
    (locateLinePure 10#u8 [10#u8] 0 0 = (0, 1)) ∧
    -- 3. `AR-0026` unlimited `max_matches = none` and short-CRLF comparison
    (mkGsConcreteOps.optMapOr (none : Option U64) false (fun _ => ok true) = ok false) ∧
    (decide (some [10#u8] = some [13#u8, 10#u8]) = false) ∧
    -- 4. `AR-0009` UTF-8 validation & lossy decoding vectors
    (isValidUtf8BytesBool [97#u8, 98#u8] = true) ∧
    (decodeUtf8LossyBytes [97#u8, 98#u8] = [97#u8, 98#u8]) ∧
    (isValidUtf8BytesBool [255#u8] = false) ∧
    (decodeUtf8LossyBytes [255#u8] = ufffdBytes) ∧
    (isValidUtf8BytesBool [0xE2#u8, 0x98#u8] = false) ∧
    (decodeUtf8LossyBytes [0xE2#u8, 0x98#u8] = ufffdBytes) ∧
    (isValidUtf8BytesBool [97#u8, 255#u8, 98#u8] = false) ∧
    (decodeUtf8LossyBytes [97#u8, 255#u8, 98#u8] = 97#u8 :: ufffdBytes ++ [98#u8]) ∧
    -- 5. `AR-0056` UTF-8 BOM detection & no-transcoding guard
    (detectBomPrefix [0xEF#u8, 0xBB#u8, 0xBF#u8, 97#u8] = some (.Utf8, 3)) ∧
    (¬ noTranscodingRequired (defaultSearcherConfig lt) [0xEF#u8, 0xBB#u8, 0xBF#u8, 97#u8]) ∧
    noTranscodingRequired { defaultSearcherConfig lt with bom_sniffing := false }
      [0xEF#u8, 0xBB#u8, 0xBF#u8, 97#u8] ∧
    -- 6. Line stepping, passthru normalization, config rejection
    (nextLineRange 10#u8 0 3 [97#u8, 10#u8, 98#u8] = some (0, 2)) ∧
    (nextLineRange 10#u8 2 3 [97#u8, 10#u8, 98#u8] = some (2, 3)) ∧
    (nextLineRange 10#u8 3 3 [97#u8, 10#u8, 98#u8] = none) ∧
    (effectiveBuiltConfig
      { defaultSearcherConfig lt with
        passthru := true, before_context := 3#usize, after_context := 5#usize }).before_context
      = 0#usize ∧
    checkConfigOutcome
      { defaultSearcherConfig lt with heap_limit := some 0#usize, mmap := .Never } none
      = .Err .SearchUnavailable := by
  refine ⟨by decide, by decide, by decide, rfl, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_, ?_, by decide, by decide, by decide, rfl, ?_⟩
  · rintro ⟨_, hbom⟩
    have h := hbom rfl
    simp [detectBomPrefix] at h
  · exact ⟨rfl, fun h => by cases h⟩
  · simp [checkConfigOutcome]

end Specs.Defs.GrepSearcher
end
