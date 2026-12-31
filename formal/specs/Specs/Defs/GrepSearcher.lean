import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.MemchrModel

/-!
# Domain Models and Boundary Contracts for `grep_searcher` (`Specs.Defs.GrepSearcher`)

Pure models, canonical abstract views, strict 1-record-1-`Prop` boundary
contracts, narrow sub-clauses with projection lemmas, and concrete 0-`sorry`
joint returning witnesses for `grep_searcher`.

Reuses `Specs.Defs.MemchrModel` (`findByteIdx`, `MemchrModel`,
`memchrModel_witness`) without duplicating the byte-search specification.

## Deferred Interior-Mutability Scope
Under pinned Aeneas, `RefCell` interior-mutability updates (`decode_buffer`,
`line_buffer`, `multi_line_buffer`) are not threaded back into `Searcher`.
Accordingly, `Searcher::set_binary_detection`, `Searcher::search_reader`,
`Searcher::search_file`, `Searcher::search_path`, and the transcoding/multiline
`RefCell` paths of `Searcher::search_slice` are honestly deferred, while full
exact/conditional specifications are provided for `Lines`, `Mmap`, `Sink`
(including `Box<S>` forwarding and `UTF8`/`Lossy`/`Bytes`), `BinaryDetection`,
`SearcherBuilder`, `Searcher` accessors/strategy, and the non-RefCell
`check_config` / `SliceByLine` direct-slice paths of `Searcher::search_slice`.
-/

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink grep_searcher.searcher
open grep_searcher.searcher.mmap grep_searcher.searcher.encoding_opaque
open grep_searcher.grep_matcher
open core.convert core.io alloc.io.read core.ops.range std.fs
open core.str.converts core.str.error
open Specs.Memchr
open scoped Classical

noncomputable section

namespace Specs.Defs.GrepSearcher

/-- Maximum Rust allocation size (`isize::MAX`) as `Nat` (`Usize.max / 2`). -/
def isizeMaxNat : Nat := Usize.max / 2

abbrev IoError := error.Error
abbrev FsFile := File
abbrev FsPath := std.path.Path
abbrev IoRead := Read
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

/-- Byte slice projection `bytes[s..e]` as a list of `U8` bytes. -/
def byteSubslice (bytes : Slice U8) (s e : Nat) : List U8 :=
  (bytes.val.take e).drop s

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

section OptCloneAliases
open core.option.Option.Insts
abbrev optClone {T : Type _} (inst : core.clone.Clone T) (o : Option T) :
    Result (Option T) := CoreCloneClone.clone inst o
end OptCloneAliases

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
open core.option.Option.Insts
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
abbrev optEqUsize (a b : Option Usize) : Result Bool :=
  CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize a b
abbrev sliceMatchIndex (bs : Slice U8) (m : Match) : Result (Slice U8) :=
  CoreOpsIndexIndexMatchSliceU8.index bs m
abbrev gsFromUtf8Lossy (bs : Slice U8) : Result (Cow Str String) :=
  string.String.from_utf8_lossy bs
abbrev gsCowIntoOwnedStr (c : Cow Str String) : Result String :=
  Cow.into_owned AllocBorrowToOwnedString c
abbrev gsStrDeref (s : String) : Result Str := CoreOpsDerefDerefStr.deref s
abbrev gsToStrStr (s : Str) : Result String :=
  Blanket.to_string (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) s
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
-- Pure Models (0 sorry)
-- ============================================================================

/-- Pure RFC 3629 UTF-8 byte encoding of a Unicode scalar value. -/
def charUtf8Bytes (c : Char) : List U8 :=
  let n := c.toNat
  if h1 : n ≤ 0x7F then
    [UScalar.ofNatCore n (by scalar_tac)]
  else if h2 : n ≤ 0x7FF then
    [UScalar.ofNatCore (0xC0 + n / 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else if h3 : n ≤ 0xFFFF then
    [UScalar.ofNatCore (0xE0 + n / 4096) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else
    [UScalar.ofNatCore (0xF0 + (n / 262144) % 8) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 4096) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]

/-- UTF-8 byte sequence of a Lean `String`. -/
def stringBytes (s : String) : List U8 :=
  s.toList.flatMap charUtf8Bytes

/-- Valid UTF-8 witness for a `Str` byte slice. -/
def ValidUtf8 (s : Str) (str : String) : Prop :=
  stringBytes str = s.val

/-- Representability guard for Lean `String` fitting in `Str`. -/
def StringFitsUsize (s : String) : Prop :=
  (stringBytes s).length ≤ Usize.max

/-- Conservative byte-capacity guard ensuring lossy UTF-8 decoding (which can
expand each invalid byte to 3-byte U+FFFD) fits within `isize::MAX`. -/
def lossyUtf8FitsIsize (bs : Slice U8) : Prop :=
  bs.val.length * 3 ≤ isizeMaxNat

/-- Exact next line range `(start, end)` yielded by `LineStep::next` on `bytes`
when `pos < endPos ≤ bytes.length`, delegating directly to
`Specs.Defs.MemchrModel.findByteIdx`. -/
def nextLineRange (lineTerm : U8) (pos endPos : Nat) (bytes : List U8) :
    Option (Nat × Nat) :=
  if pos < endPos then
    let seg := (bytes.take endPos).drop pos
    match findByteIdx lineTerm seg with
    | some k => some (pos, pos + k + 1)
    | none => some (pos, endPos)
  else
    none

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

/-- Factored postcondition for pure single-field `SearcherBuilder` setters. -/
def searcherSetterPost (expected : Config)
    (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) : Prop :=
  res.config = expected ∧ back = id

/-- Producer invariant for reachable `SinkMatch` events emitted by `Searcher`:
line-oriented matches have non-empty `bytes`, and `bytes_range_in_buffer` is an
ordered sub-range of `buffer` matching `bytes`. -/
def validSinkMatch (mat : SinkMatch) : Prop :=
  let rng := mat.bytes_range_in_buffer
  0 < mat.bytes.length ∧
  rng.start.val ≤ rng.«end».val ∧
  rng.«end».val ≤ mat.buffer.length ∧
  mat.bytes.val = byteSubslice mat.buffer rng.start.val rng.«end».val

/-- Producer invariant for reachable `SinkContext` events emitted by `Searcher`:
contextual lines are always non-empty. -/
def validSinkContext (ctx : SinkContext) : Prop :=
  0 < ctx.bytes.length

-- ============================================================================
-- Canonical Abstract Views over Extracted External / Opaque Types
-- ============================================================================

/-- Extracts the unique returned value of an Aeneas `Result` when `r = ok x`. -/
def resultVal? {α : Type _} (r : Result α) : Option α :=
  letI := Classical.propDecidable (∃ x, r = ok x)
  if h : ∃ x, r = ok x then some (Classical.choose h) else none

/-- Canonical `LineTerminator::as_byte` value. -/
def ltByteView (lt : LineTerminator) : Option U8 :=
  resultVal? (LineTerminator.as_byte lt)

/-- Canonical `ByteSet::contains` Boolean. -/
def byteSetContainsView (bs : ByteSet) (b : U8) : Option Bool :=
  resultVal? (ByteSet.contains bs b)

/-- Canonical `(start, end)` endpoints of a `grep_matcher::Match`. -/
def matchBoundsView (m : Match) : Option (Usize × Usize) :=
  match resultVal? (Match.start m), resultVal? (Match.end m) with
  | some s, some e => some (s, e)
  | _, _ => none

/-- Canonical `from_utf8` view on a byte slice. -/
def utf8FromBytesView (bs : Slice U8) : Option (CoreResult Str Utf8Err) :=
  resultVal? (utf8FromBytes bs)

/-- Canonical lossy UTF-8 string view on a byte slice (exact UTF-8 when valid,
U+FFFD-replaced owned string when invalid). -/
def lossyUtf8StrView (bs : Slice U8) : Option Str :=
  match resultVal? (utf8FromBytes bs) with
  | some (.Ok s) => some s
  | some (.Err _) =>
    match resultVal? (gsFromUtf8Lossy bs) with
    | some c =>
      match resultVal? (gsCowIntoOwnedStr c) with
      | some owned => resultVal? (gsStrDeref owned)
      | none => none
    | none => none
  | none => none

/-- Canonical `io_error_other` kind/message observation: `ioErrIsOther e msg`
holds iff `e` was constructed as `io_error_other msg` (`ErrorKind::Other`). -/
def ioErrIsOther (e : IoError) (msg : String) : Prop :=
  io_error_other msg = ok e

/-- Canonical `alloc_error` observation: `ioErrIsAllocLimit e lim` holds iff
`e` was constructed via `line_buffer::alloc_error lim`. -/
def ioErrIsAllocLimit (e : IoError) (lim : Usize) : Prop :=
  line_buffer.alloc_error lim = ok e

/-- Canonical `ToString::to_string` view. -/
def toStringView {T : Type _} (disp : core.fmt.Display T) (x : T) : Option String :=
  resultVal? (toStringBlanket disp x)

/-- Exact pure decision of `Searcher::multi_line_with_matcher` from observed
matcher metadata (`ltOpt = matcher.line_terminator`, `nmbOpt = matcher.non_matching_bytes`). -/
def multiLineDecision (cfg : Config) (ltOpt : Option LineTerminator)
    (nmbOpt : Option ByteSet) : Bool :=
  if !cfg.multi_line then false
  else
    let sameTerm := match ltOpt with
      | some mlt => decide (mlt = cfg.line_term)
      | none => false
    if sameTerm then false
    else
      match nmbOpt, ltByteView cfg.line_term with
      | some bs, some b => !(byteSetContainsView bs b).getD false
      | _, _ => true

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

/-- Reusable construction invariant established by `SearcherBuilder::build` and
`Searcher::new` linking `s.config` to its initialized decoder and buffers. -/
def searcherBuiltInvariant (srcCfg : Config) (s : Searcher) : Prop :=
  s.config = effectiveBuiltConfig srcCfg ∧
  (srcCfg.passthru = true →
    s.config.before_context = 0#usize ∧ s.config.after_context = 0#usize) ∧
  (∃ lb : line_buffer.LineBuffer,
    Config.line_buffer srcCfg = ok lb ∧ gsRefCellNew lb = ok s.line_buffer) ∧
  (gsRefCellNew (gsVecNew U8) = ok s.multi_line_buffer)

-- ============================================================================
-- Caller Trait Contracts (Bounded Offsets, Producer Invariants, Error Message)
-- ============================================================================

/-- Metadata-only contract for a caller-supplied `Matcher` (sufficient for
`multi_line_with_matcher` and `check_config` without assuming search methods). -/
def matcherMetadataWellBehaved {M C E : Type _} (inst : Matcher M C E) (m : M) : Prop :=
  (inst.line_terminator m ⦃ (_ : Option LineTerminator) => True ⦄) ∧
  (inst.non_matching_bytes m ⦃ (_ : Option ByteSet) => True ⦄)

/-- Full contract for a caller-supplied `Matcher` whose metadata and search
methods terminate cleanly and return strictly in-bounds ordered match offsets
and candidate positions (`lo ≤ hi ≤ haystack.length`, `off ≤ haystack.length`). -/
def matcherWellBehaved {M C E : Type _} (inst : Matcher M C E) (m : M) : Prop :=
  matcherMetadataWellBehaved inst m ∧
  (∀ (haystack : Slice U8) (atPos : Usize), atPos.val ≤ haystack.length →
    inst.find_at m haystack atPos ⦃ (res : CoreResult (Option Match) E) =>
      match res with
      | .Ok (some mat) =>
        ∃ lo hi : Usize, matchBoundsView mat = some (lo, hi) ∧
          atPos.val ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ haystack.length
      | _ => True ⦄) ∧
  (∀ haystack : Slice U8,
    inst.find m haystack ⦃ (res : CoreResult (Option Match) E) =>
      match res with
      | .Ok (some mat) =>
        ∃ lo hi : Usize, matchBoundsView mat = some (lo, hi) ∧
          lo.val ≤ hi.val ∧ hi.val ≤ haystack.length
      | _ => True ⦄) ∧
  (∀ haystack : Slice U8,
    inst.is_match m haystack ⦃ (_ : CoreResult Bool E) => True ⦄) ∧
  (∀ haystack : Slice U8,
    inst.find_candidate_line m haystack
      ⦃ (res : CoreResult (Option LineMatchKind) E) =>
        match res with
        | .Ok (some (.Confirmed off)) => off.val ≤ haystack.length
        | .Ok (some (.Candidate off)) => off.val ≤ haystack.length
        | _ => True ⦄)

/-- Reusable semantic error-conversion contract for `SinkError::error_message`
parameterized by an abstract observation `errView : E → Option String`. -/
def sinkErrorMessageModel {E : Type _} (inst : SinkError E)
    (errView : E → Option String) : Prop :=
  ∀ {T : Type} (disp : core.fmt.Display T) (msg : T) (s : String),
    toStringView disp msg = some s →
    inst.error_message disp msg ⦃ (e : E) => errView e = some s ⦄

/-- Full contract for a caller-supplied `Sink` scoped strictly to reachable
producer events (`validSinkMatch`, `validSinkContext`) and covering all three
`SinkError` constructors (`error_io`, `error_config`, and `error_message` for
matcher errors). -/
def sinkWellBehaved {S E ME : Type _} (inst : Sink S E)
    (mErrDisp : core.fmt.Display ME) : Prop :=
  (∀ (s : S) (srch : Searcher),
    inst.begin s srch ⦃ (_ : CoreResult Bool E) (_ : S) => True ⦄) ∧
  (∀ (s : S) (srch : Searcher) (mat : SinkMatch), validSinkMatch mat →
    inst.matched s srch mat ⦃ (_ : CoreResult Bool E) (_ : S) => True ⦄) ∧
  (∀ (s : S) (srch : Searcher) (ctx : SinkContext), validSinkContext ctx →
    inst.context s srch ctx ⦃ (_ : CoreResult Bool E) (_ : S) => True ⦄) ∧
  (∀ (s : S) (srch : Searcher),
    inst.context_break s srch ⦃ (_ : CoreResult Bool E) (_ : S) => True ⦄) ∧
  (∀ (s : S) (srch : Searcher) (off : U64),
    inst.binary_data s srch off ⦃ (_ : CoreResult Bool E) (_ : S) => True ⦄) ∧
  (∀ (s : S) (srch : Searcher) (sf : SinkFinish),
    inst.finish s srch sf ⦃ (_ : CoreResult Unit E) (_ : S) => True ⦄) ∧
  (∀ err : IoError, inst.SinkErrorInst.error_io err ⦃ (_ : E) => True ⦄) ∧
  (∀ err : ConfigError, inst.SinkErrorInst.error_config err ⦃ (_ : E) => True ⦄) ∧
  (∀ err : ME, inst.SinkErrorInst.error_message mErrDisp err ⦃ (_ : E) => True ⦄)

-- ============================================================================
-- Opaque & External Boundary Contracts (1-Record-1-Prop, Exact Full IDs)
-- ============================================================================

section Contracts
open memchr_1.memchr
open grep_matcher.LineTerminator.Insts

/-- External contract for `memchr::memchr`, `memrchr`, and `memchr_iter::count`.
Record: `ext-grep_searcher-memchr_1`. -/
def MemchrContract : Prop :=
  MemchrModel memchr ∧
  (∀ (needle : U8) (haystack : Slice U8),
    memrchr needle haystack ⦃ (res : Option Usize) =>
      match res with
      | none => True
      | some idx => idx.val < haystack.length ⦄) ∧
  (∀ (needle : U8) (haystack : Slice U8),
    memchr_iter needle haystack ⦃ (it : Memchr) =>
      gsMemchrCount it ⦃ (n : Usize) => n.val ≤ haystack.length ⦄ ⦄)

/-- Narrow sub-clause for `memchr::memchr` only (projected from `MemchrContract`). -/
def MemchrForwardClause : Prop := MemchrModel memchr

theorem memchr_to_forward (h : MemchrContract) : MemchrForwardClause := h.1

-- Narrow sub-clauses of `SearcherGrepMatcherContract`

/-- Sub-clause for `LineTerminator::default` returning LF (`as_byte = 10`). -/
def LtDefaultLfClause : Prop :=
  ltDefault ⦃ (lt : LineTerminator) => ltByteView lt = some 10#u8 ⦄

/-- Sub-clause for `Match::new` returning ordered `(lo, hi)` bounds. -/
def SearcherMatchNewClause : Prop :=
  ∀ lo hi : Usize, lo.val ≤ hi.val →
    Match.new lo hi ⦃ (m : Match) => matchBoundsView m = some (lo, hi) ⦄

/-- Sub-clause for `LineTerminator` metadata (`as_byte`, `eq`, `clone`) and
`ByteSet::contains`. -/
def LtMetadataClause : Prop :=
  (∀ lt : LineTerminator, LineTerminator.as_byte lt ⦃ (_ : U8) => True ⦄) ∧
  (∀ a b : LineTerminator, ltEq a b ⦃ (r : Bool) => r = decide (a = b) ⦄) ∧
  (∀ lt : LineTerminator, ltClone lt ⦃ (lt' : LineTerminator) => lt' = lt ⦄) ∧
  (∀ (bs : ByteSet) (b : U8), ByteSet.contains bs b ⦃ (_ : Bool) => True ⦄)

/-- External contract for workspace provider `grep_matcher` items referenced by
`grep_searcher`: `LineTerminator::{default (LF=10), as_byte, as_bytes, eq, clone}`,
`ByteSet::contains`, and `Match::{new, zero, start, end, with_end, offset, is_empty}`.
Record: `ext-grep_searcher-grep_matcher`. -/
def SearcherGrepMatcherContract : Prop :=
  LtDefaultLfClause ∧
  LtMetadataClause ∧
  (∀ lt : LineTerminator, LineTerminator.as_bytes lt ⦃ (_ : Slice U8) => True ⦄) ∧
  SearcherMatchNewClause ∧
  (∀ p : Usize, Match.zero p ⦃ (m : Match) => matchBoundsView m = some (p, p) ⦄) ∧
  (∀ m : Match,
    Match.start m ⦃ (_ : Usize) => True ⦄ ∧
    Match.end m ⦃ (_ : Usize) => True ⦄ ∧
    Match.is_empty m ⦃ (_ : Bool) => True ⦄ ∧
    (∀ e : Usize, Match.with_end m e ⦃ (_ : Match) => True ⦄) ∧
    (∀ off : Usize, Match.offset m off ⦃ (_ : Match) => True ⦄))

theorem gm_to_ltDefault (h : SearcherGrepMatcherContract) : LtDefaultLfClause := h.1
theorem gm_to_ltMeta (h : SearcherGrepMatcherContract) : LtMetadataClause := h.2.1
theorem gm_to_matchNew (h : SearcherGrepMatcherContract) : SearcherMatchNewClause := h.2.2.2.1

/-- External contract for `<[u8] as Index<Match>>::index`: indexing `bs` with
a `Match` whose bounds satisfy `lo ≤ hi ≤ bs.length` yields `byteSubslice bs lo hi`.
Record: `ext-grep_searcher-SliceU8`. -/
def SearcherSliceU8Contract : Prop :=
  ∀ (bs : Slice U8) (m : Match) (lo hi : Usize),
    matchBoundsView m = some (lo, hi) →
    lo.val ≤ hi.val → hi.val ≤ bs.length →
    sliceMatchIndex bs m ⦃ (sub : Slice U8) => sub.val = byteSubslice bs lo.val hi.val ⦄

/-- Narrow sub-clause for `Range<usize>::clone` identity. -/
def RangeUsizeCloneClause : Prop :=
  ∀ r : UsizeRange, rangeUsizeClone r ⦃ (r' : UsizeRange) => r' = r ⦄

/-- External contract for `core` operations reached by `grep_searcher`:
`Range<usize>::clone`, `Option::clone`, `Option<usize>::eq`, `RefCell::new`,
and `core::str::converts::from_utf8`.
Record: `ext-grep_searcher-core`. -/
def SearcherCoreContract : Prop :=
  RangeUsizeCloneClause ∧
  (∀ {T : Type} (inst : core.clone.Clone T) (o : Option T),
    (∀ x : T, o = some x → inst.clone x ⦃ (y : T) => y = x ⦄) →
    optClone inst o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ a b : Option Usize, optEqUsize a b ⦃ (r : Bool) => r = decide (a = b) ⦄) ∧
  (∀ {T : Type} (x : T), gsRefCellNew x ⦃ (_ : core.cell.RefCell T) => True ⦄) ∧
  (∀ bs : Slice U8, utf8FromBytes bs ⦃ (r : CoreResult Str Utf8Err) =>
    utf8FromBytesView bs = some r ∧
    ∀ s, r = .Ok s → s.val = bs.val ⦄)

theorem core_to_rangeClone (h : SearcherCoreContract) : RangeUsizeCloneClause := h.1

/-- External contract for `alloc` operations reached by `sinks::{UTF8, Lossy, Bytes}`
and `IoError::error_message`: `String::from_utf8_lossy` (under `lossyUtf8FitsIsize`),
`Cow::into_owned`, `String::deref`, and `ToString::to_string` on `Str` / `Utf8Error`.
Record: `ext-grep_searcher-alloc`. -/
def SearcherAllocContract : Prop :=
  (∀ bs : Slice U8, lossyUtf8FitsIsize bs →
    gsFromUtf8Lossy bs ⦃ (c : alloc.borrow.Cow Str String) =>
      gsCowIntoOwnedStr c ⦃ (owned : String) =>
        StringFitsUsize owned ∧
        gsStrDeref owned ⦃ (s : Str) => ValidUtf8 s owned ⦄ ⦄ ⦄) ∧
  (∀ s : Str, gsToStrStr s ⦃ (r : String) => toStringView
    (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) s = some r ⦄) ∧
  (∀ e : Utf8Err, gsToStrUtf8Err e ⦃ (r : String) =>
    toStringView Utf8Error.Insts.CoreFmtDisplay e = some r ⦄)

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

/-- External contract for `encoding_rs` BOM lookup (`for_bom`, `UTF_8`, `UTF_16BE`,
`UTF_16LE`, and `Encoding::eq`).
Record: `ext-grep_searcher-encoding_rs`. -/
def SearcherEncodingRsContract : Prop :=
  (encoding_rs.UTF_8 ⦃ (_ : EncRsEncoding) => True ⦄) ∧
  (encoding_rs.UTF_16BE ⦃ (_ : EncRsEncoding) => True ⦄) ∧
  (encoding_rs.UTF_16LE ⦃ (_ : EncRsEncoding) => True ⦄) ∧
  (∀ bs : Slice U8, encoding_rs.Encoding.for_bom bs
    ⦃ (_ : Option (EncRsEncoding × Usize)) => True ⦄) ∧
  (∀ a b : EncRsEncoding, gsEncEq a b ⦃ (r : Bool) => r = decide (a = b) ⦄)

/-- External contract for `encoding_rs_io::DecodeReaderBytesBuilder`
(`new`, `utf8_passthru`, `strip_bom`, `bom_override`, `bom_sniffing`, `clone`).
Record: `ext-grep_searcher-encoding_rs_io`. -/
def EncodingRsIoContract : Prop :=
  (encoding_rs_io.DecodeReaderBytesBuilder.new ⦃ (_ : DecodeBuilder) => True ⦄) ∧
  (∀ (b : DecodeBuilder) (yes : Bool),
    encoding_rs_io.DecodeReaderBytesBuilder.utf8_passthru b yes
      ⦃ (_ : DecodeBuilder) (_ : DecodeBuilder → DecodeBuilder) => True ⦄ ∧
    encoding_rs_io.DecodeReaderBytesBuilder.strip_bom b yes
      ⦃ (_ : DecodeBuilder) (_ : DecodeBuilder → DecodeBuilder) => True ⦄ ∧
    encoding_rs_io.DecodeReaderBytesBuilder.bom_override b yes
      ⦃ (_ : DecodeBuilder) (_ : DecodeBuilder → DecodeBuilder) => True ⦄ ∧
    encoding_rs_io.DecodeReaderBytesBuilder.bom_sniffing b yes
      ⦃ (_ : DecodeBuilder) (_ : DecodeBuilder → DecodeBuilder) => True ⦄)

/-- Opaque contract for `grep_searcher::searcher::encoding_opaque`
(`Encoding::clone` identity and `Encoding::apply_to` returning cleanly).
Record: `opaque-047-grep_searcher-searcher-encoding_opaque`. -/
def EncodingOpaqueContract : Prop :=
  (∀ e : Encoding, encClone e ⦃ (e' : Encoding) => e' = e ⦄) ∧
  (∀ (b : DecodeBuilder) (enc : Option Encoding),
    Encoding.apply_to b enc ⦃ (_ : DecodeBuilder) => True ⦄)

/-- Opaque contract for `grep_searcher::sink::io_error_other` constructing an
`io::ErrorKind::Other` error carrying `msg`.
Record: `opaque-037-grep_searcher-sink-io_error_other`. -/
def IoErrorOtherContract : Prop :=
  ∀ msg : String, io_error_other msg ⦃ (e : IoError) => ioErrIsOther e msg ⦄

/-- Opaque contract for `grep_searcher::line_buffer::alloc_error` constructing
an `io::ErrorKind::Other` allocation-limit error carrying `limit`.
Record: `opaque-036-grep_searcher-line_buffer-alloc_error`. -/
def AllocErrorContract : Prop :=
  ∀ limit : Usize, line_buffer.alloc_error limit ⦃ (e : IoError) =>
    ioErrIsAllocLimit e limit ⦄

/-- Opaque trace-hook contract for `grep_searcher::searcher::core::trace_fast_line`.
Record: `opaque-044-grep_searcher-searcher-core-trace_fast_line`. -/
def TraceFastLineContract : Prop :=
  ∀ n : U32, searcher.core.trace_fast_line n ⦃ (_ : Unit) => True ⦄

/-- Opaque trace-hook contract for `grep_searcher::searcher::core::trace_slow_line`.
Record: `opaque-045-grep_searcher-searcher-core-trace_slow_line`. -/
def TraceSlowLineContract : Prop :=
  ∀ n : U32, searcher.core.trace_slow_line n ⦃ (_ : Unit) => True ⦄

/-- Opaque trace-hook contract for `grep_searcher::searcher::trace_opaque`
(`trace_slice_by_line`, `trace_bom`).
Record: `opaque-046-grep_searcher-searcher-trace_opaque`. -/
def TraceOpaqueSliceContract : Prop :=
  (∀ n : U32, searcher.trace_opaque.trace_slice_by_line n ⦃ (_ : Unit) => True ⦄) ∧
  (∀ (e : EncRsEncoding) (n : U32), searcher.trace_opaque.trace_bom e n ⦃ (_ : Unit) => True ⦄)

/-- Convenience bundle for `SearcherBuilder::build` / `Searcher::new` (no record
binding; each record is bound individually above). -/
def SearcherBuildDeps : Prop :=
  EncodingRsIoContract ∧ EncodingOpaqueContract ∧
  SearcherGrepMatcherContract ∧ SearcherCoreContract

/-- Convenience bundle for direct non-transcoding `SliceByLine` searches in
`Searcher::search_slice` (no record binding; each record is bound individually above). -/
def SliceByLineDeps : Prop :=
  MemchrContract ∧ SearcherGrepMatcherContract ∧ SearcherSliceU8Contract ∧
  SearcherCoreContract ∧ SearcherSharedMatcherContract ∧
  SearcherEncodingRsContract ∧ TraceFastLineContract ∧
  TraceSlowLineContract ∧ TraceOpaqueSliceContract

end Contracts

-- ============================================================================
-- Concrete Joint Returning Witnesses (0 sorry, inhabited domains)
-- ============================================================================

/-- Parameterized `Match` + `[u8]` indexing model. -/
def MatchSliceIndexModel (M : Type)
    (mk : Usize → Usize → Result M)
    (idx : Slice U8 → M → Result (Slice U8)) : Prop :=
  ∀ (bs : Slice U8) (lo hi : Usize),
    lo.val ≤ hi.val → hi.val ≤ bs.length →
    mk lo hi ⦃ (m : M) => idx bs m ⦃ (sub : Slice U8) =>
      sub.val = byteSubslice bs lo.val hi.val ⦄ ⦄

/-- Parameterized `io_error_other` / `alloc_error` kind-and-message model. -/
def IoErrorConstructModel (E : Type)
    (mkOther : String → Result E) (mkAlloc : Usize → Result E)
    (kindOf : E → SimpleIoErrKind) (msgOf : E → String) : Prop :=
  (∀ msg : String, mkOther msg ⦃ (e : E) =>
    kindOf e = .Other ∧ msgOf e = msg ⦄) ∧
  (∀ lim : Usize, mkAlloc lim ⦃ (e : E) =>
    kindOf e = .Other ∧ msgOf e ≠ "" ⦄)

/-- Parameterized `Range<usize>::clone` identity model. -/
def RangeCloneModel (fn : UsizeRange → Result UsizeRange) : Prop :=
  ∀ r : UsizeRange, fn r ⦃ (r' : UsizeRange) => r' = r ⦄

/-- Concrete joint returning witness simultaneously realizing `MemchrModel`
(via `Specs.Defs.MemchrModel.memchrModel_witness`), `MatchSliceIndexModel`,
`IoErrorConstructModel`, `RangeCloneModel`, and bounded `LineTerminator` LF/CRLF
observations on concrete inhabited types. -/
theorem grep_searcher_joint_returning_witness :
    ∃ (memFn : U8 → Slice U8 → Result (Option Usize))
      (M : Type) (mkM : Usize → Usize → Result M) (idxM : Slice U8 → M → Result (Slice U8))
      (E : Type) (mkOther : String → Result E) (mkAlloc : Usize → Result E)
      (kindOf : E → SimpleIoErrKind) (msgOf : E → String)
      (rClone : UsizeRange → Result UsizeRange)
      (LT : Type) (ltDef : Result LT) (ltByte : LT → Result U8),
      MemchrModel memFn ∧
      MatchSliceIndexModel M mkM idxM ∧
      IoErrorConstructModel E mkOther mkAlloc kindOf msgOf ∧
      RangeCloneModel rClone ∧
      (ltDef ⦃ (lt : LT) => ltByte lt ⦃ (b : U8) => b = 10#u8 ⦄ ⦄) := by
  obtain ⟨memFn, hmem, _, _⟩ := memchrModel_witness
  let mkM : Usize → Usize → Result (Usize × Usize) := fun lo hi => ok (lo, hi)
  let idxM : Slice U8 → (Usize × Usize) → Result (Slice U8) := fun bs p =>
    let sub := byteSubslice bs p.1.val p.2.val
    if h : sub.length ≤ Usize.max then ok (Slice.from sub h) else fail .panic
  let mkOther : String → Result (SimpleIoErrKind × String) := fun s => ok (.Other, s)
  let mkAlloc : Usize → Result (SimpleIoErrKind × String) := fun _ => ok (.Other, "alloc")
  let rClone : UsizeRange → Result UsizeRange := fun r => ok r
  let ltDef : Result U8 := ok 10#u8
  let ltByte : U8 → Result U8 := fun b => ok b
  refine ⟨memFn, Usize × Usize, mkM, idxM, SimpleIoErrKind × String, mkOther, mkAlloc,
    Prod.fst, Prod.snd, rClone, U8, ltDef, ltByte, hmem, ?_, ?_, ?_, ?_⟩
  · intro bs lo hi _ hhi
    dsimp only [mkM, idxM]
    have hsub : (byteSubslice bs lo.val hi.val).length ≤ Usize.max := by
      have hv := bs.property
      have hlen : (byteSubslice bs lo.val hi.val).length ≤ bs.val.length := by
        unfold byteSubslice
        rw [List.length_drop, List.length_take]
        scalar_tac
      scalar_tac
    simp [hsub]
  · refine ⟨fun msg => by simp [mkOther], fun lim => by simp [mkAlloc]⟩
  · intro r; simp [rClone]
  · simp [ltDef, ltByte]

/-- Concrete pure witness covering `findByteIdx`, `nextLineRange`, and
`effectiveBuiltConfig` (including passthru context-count normalization). -/
theorem grep_searcher_pure_witness (lt : LineTerminator) :
    findByteIdx 10#u8 [97#u8, 10#u8, 98#u8] = some 1 ∧
    nextLineRange 10#u8 0 3 [97#u8, 10#u8, 98#u8] = some (0, 2) ∧
    nextLineRange 10#u8 2 3 [97#u8, 10#u8, 98#u8] = some (2, 3) ∧
    nextLineRange 10#u8 3 3 [97#u8, 10#u8, 98#u8] = none ∧
    (effectiveBuiltConfig
      { defaultSearcherConfig lt with
        passthru := true, before_context := 3#usize, after_context := 5#usize }).before_context
      = 0#usize ∧
    (effectiveBuiltConfig
      { defaultSearcherConfig lt with
        passthru := true, before_context := 3#usize, after_context := 5#usize }).after_context
      = 0#usize ∧
    checkConfigOutcome
      { defaultSearcherConfig lt with heap_limit := some 0#usize, mmap := .Never } none
      = .Err .SearchUnavailable := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, ?_⟩
  simp [checkConfigOutcome]

end Specs.Defs.GrepSearcher
end
