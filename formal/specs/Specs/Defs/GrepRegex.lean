import Aeneas
import Ripgrep.Extraction.GrepRegex.GrepRegex
import Specs.Defs.AeneasCommon

/-!
# Domain Models and Boundary Contracts for `grep_regex` (`Specs.Defs.GrepRegex`)

Shared semantic environment (`GrEnv`), pure models, strict 1-record-1-`Prop`
boundary contracts parameterized by `GrEnv`, narrow sub-clause projections, and
carrier-polymorphic 0-`sorry` concrete joint returning witnesses for
`grep_regex`.

## Reuse Note (`Specs.Defs.AeneasCommon`)
Shared UTF-8, ASCII, `isize::MAX`, generic setter, and list-iterator helpers
come from `Specs.Defs.AeneasCommon` (Aeneas-only, avoiding Aeneas's
root-namespace `instDiscriminantLineMatchKindIsize` collision between
`Specs.Defs.ExternalContracts` / `GrepMatcher` and `GrepRegex`).

## Formatting-Erasure Narrowing (`#157` Precedent)
In pinned Aeneas (`nightly-2026.11.09-5a392f4`), `core.fmt.Arguments` and
`core.fmt.rt.Argument` are erased to `Unit`, so `format!("(?:{})", ...)` in
`ConfiguredHIR::new_loop1` erases the pattern text before `alloc.fmt.format`
and `Parser::parse`, and `format!("compiled regex exceeds size limit of ...")`
erases the numeric limit in `Error::regex`. Consequently:
- Direct fixed-string literal compilation (`isFixedStringsPath = some true`)
  is **un-erased** (`Str::as_bytes -> Hir::literal -> Hir::alternation`).
- Parser-path compilation (`isFixedStringsPath = some false`) is **narrowed**
  to the erased Aeneas model; preserving the pattern string across
  `format!("(?:{})", ...)` and formatting the size-limit message remain
  source-level obligations outside the erased Lean extraction.

## Observer Boundary Disclosure (`opaque-089`..`opaque-093`)
The five diagnostic logging hooks (`debug_fixed_strings`, `trace_msg`,
`trace_seq`, `debug_fast_line`, `trace_final_regex`) extract as pure
`Result Unit` axioms. Log record emission, enabled/disabled logger checks, and
record ordering are **unproved observer obligations outside the Lean model**
flagged for owner ruling under Option 2.

## Registry Coverage (1-Record-1-`Prop`, Parameterized by Shared `GrEnv`)
- Opaque logging hooks: `DebugFixedStringsContract` (`opaque-089`),
  `TraceMsgContract` (`opaque-090`), `TraceSeqContract` (`opaque-091`),
  `DebugFastLineContract` (`opaque-092`), `TraceFinalRegexContract`
  (`opaque-093`).
- External dependencies: `GrepMatcherExtContract` (`ext-grep_regex-grep_matcher`),
  `RegexAutomataOpsContract` (`ext-grep_regex-regex_automata`),
  `RegexSyntaxOpsContract` (`ext-grep_regex-regex_syntax`),
  `GrepRegexCoreContract` (`ext-grep_regex-core`),
  `GrepRegexAllocContract` (`ext-grep_regex-alloc`),
  `GrepRegexCharContract` (`ext-grep_regex-Char`),
  `GrepRegexShared0TContract` (`ext-grep_regex-Shared0T`),
  `GrepRegexStrContract` (`ext-grep_regex-Str`),
  `GrepRegexBoxSliceContract` (`ext-grep_regex-BoxSlice`),
  `GrepRegexU32Contract` (`ext-grep_regex-U32`),
  `GrepRegexUsizeContract` (`ext-grep_regex-Usize`),
  `GrepRegexSliceContract` (`ext-grep_regex-Slice`),
  `GrepRegexBstrContract` (`ext-grep_regex-bstr`, `Error::fmt` only, excluded
  from `GrepRegexBuildDeps`).
-/

open Aeneas Aeneas.Std Result
open grep_regex grep_regex.config grep_regex.error grep_regex.matcher
open grep_regex.grep_matcher
open core.convert core.ops.function
open Specs.Defs.AeneasCommon

noncomputable section

namespace Specs.Defs.GrepRegex

section Aliases
open regex_automata.meta
open regex_automata.meta.regex
open regex_automata.meta.error
open regex_automata.util
open regex_syntax
open regex_syntax.hir
open regex_syntax.ast
open regex_syntax.ast.parse
open regex_syntax.hir.translate
open core.num.error
open core.mem.maybe_uninit
open core.slice.iter
open core.str.iter
open core.iter.traits.iterator
open core.iter.adapters.map

abbrev MetaRegex := Regex
abbrev MetaConfig := regex.Config
abbrev MetaBuilder := Builder
abbrev MetaBuildErr := BuildError
abbrev MetaFindMatches := FindMatches
abbrev AutoCaptures := captures.Captures
abbrev AutoGroupInfo := captures.GroupInfo
abbrev AutoInput := search.Input
abbrev AutoSpan := search.Span
abbrev AutoMatch := search.Match
abbrev AutoHalfMatch := search.HalfMatch
abbrev AutoPatID := primitives.PatternID
abbrev SyntaxHir := Hir
abbrev SyntaxAst := Ast
abbrev SyntaxParserBuilder := ParserBuilder
abbrev SyntaxParser := Parser
abbrev SyntaxAstErr := ast.Error
abbrev SyntaxTransBuilder := TranslatorBuilder
abbrev SyntaxTrans := Translator
abbrev SyntaxHirErr := hir.Error
abbrev SyntaxHirProps := Properties
abbrev SyntaxLookSet := LookSet
abbrev SyntaxErr := regex_syntax.error.Error
abbrev LiteralSeq := literal.Seq
abbrev LiteralLit := literal.Literal
abbrev ClsUni := hir.ClassUnicode
abbrev HirRep := hir.Repetition
abbrev HirCap := hir.Capture
abbrev ClsUniIter := ClassUnicodeIter
abbrev ClsUniRange := ClassUnicodeRange
abbrev ClsBytes := ClassBytes
abbrev ClsBytesIter := ClassBytesIter
abbrev ClsBytesRange := ClassBytesRange
abbrev Utf8Seqs := utf8.Utf8Sequences
abbrev Utf8Seq := utf8.Utf8Sequence
abbrev Utf8Rng := utf8.Utf8Range
abbrev TryFromIntErr := TryFromIntError
abbrev CoreResult := core.result.Result
abbrev GrMaybeUninit := MaybeUninit
abbrev GrSliceIter := Iter
abbrev GrStrChars := Chars
abbrev GrIterTrait := Iterator
abbrev GrIterMap := Map
end Aliases

section DirectCalls
open regex_automata.util.search
open regex_automata.util.captures
open regex_automata.util.primitives
open regex_automata.meta.regex
open regex_automata.meta.error
open regex_syntax.ast.parse
open regex_syntax.hir
open regex_syntax.hir.translate
open Slice.Insts
open Span.Insts
open Input.Insts
open FindMatches.Insts
open Shared0T.Insts
open Str.Insts
open BoxSlice.Insts
open U32.Insts
open Usize.Insts
open Char.Insts
open core
open core.option.Option.Insts
open core.option.IntoIter.Insts
open core.slice.iter.Iter.Insts
open alloc.string.String.Insts
open alloc.string.ToString.Blanket
open alloc.slice
open alloc.vec
open alloc.boxed
open core.num
open core.str
open core.char
open core.result
open bstr.bstr

abbrev makeInput (haystack : Slice U8) : Result AutoInput :=
  Input.new (CoreConvertAsRefSlice U8) haystack

abbrev spanInput (inp : AutoInput) (lo hi : Usize) : Result AutoInput :=
  Input.span (IntoFrom CoreConvertFromRangeUsize) inp { start := lo, «end» := hi }

/-- Shared span-preparation step used by `find_at`, `captures_at`, and
`shortest_match_at`: builds `Input::new(haystack)` and slices `atPos..len`. -/
def makeSpanInput (haystack : Slice U8) (atPos : Usize) : Result AutoInput := do
  let inp ← makeInput haystack
  spanInput inp atPos (Slice.len haystack)

abbrev regexFind (re : MetaRegex) (inp : AutoInput) : Result (Option AutoMatch) :=
  Regex.find (IntoFrom (FromSame AutoInput)) re inp

abbrev regexSearchHalf (re : MetaRegex) (inp : AutoInput) : Result (Option AutoHalfMatch) :=
  Regex.search_half re inp

abbrev regexCapturesLen (re : MetaRegex) : Result Usize :=
  Regex.captures_len re

abbrev regexSearchCaptures (re : MetaRegex) (inp : AutoInput) (c : AutoCaptures) :
    Result AutoCaptures :=
  Regex.search_captures re inp c

abbrev regexFindIter (re : MetaRegex) (haystack : Slice U8) : Result MetaFindMatches :=
  Regex.find_iter (IntoFrom (CoreConvertFromSharedHH (CoreConvertAsRefSlice U8)))
    re haystack

abbrev findMatchesNext (it : MetaFindMatches) :
    Result (Option AutoMatch × MetaFindMatches) :=
  CoreIterTraitsIteratorIteratorMatch.next it

abbrev autoMatchStart (m : AutoMatch) : Result Usize := Match.start m
abbrev autoMatchEnd (m : AutoMatch) : Result Usize := Match.end m
abbrev halfMatchOffset (hm : AutoHalfMatch) : Result Usize := HalfMatch.offset hm
abbrev capsIsMatchCall (c : AutoCaptures) : Result Bool := Captures.is_match c
abbrev capsGetGroup (c : AutoCaptures) (i : Usize) : Result (Option AutoSpan) :=
  Captures.get_group c i
abbrev capsGroupInfo (c : AutoCaptures) : Result AutoGroupInfo := Captures.group_info c
abbrev regexGroupInfo (re : MetaRegex) : Result AutoGroupInfo := Regex.group_info re
abbrev groupInfoLen (gi : AutoGroupInfo) : Result Usize := GroupInfo.all_group_len gi
abbrev groupInfoIndex (gi : AutoGroupInfo) (pid : AutoPatID) (nm : Str) :
    Result (Option Usize) := GroupInfo.to_index gi pid nm
abbrev patIdZero : Result AutoPatID := PatternID.ZERO

abbrev grU8IsAscii (b : U8) : Result Bool := U8.is_ascii b
abbrev grOptClone {T : Type _} (inst : core.clone.Clone T) (o : Option T) :
    Result (Option T) := CoreCloneClone.clone inst o
abbrev grOptEq {T : Type _} (inst : core.cmp.PartialEq T T) (a b : Option T) :
    Result Bool := CoreCmpPartialEqOption.eq inst a b
abbrev grOptIntoIterNext {A : Type _} (it : core.option.IntoIter A) :
    Result (Option A × core.option.IntoIter A) :=
  CoreIterTraitsIteratorIterator.next it
abbrev grStrAsBytes (s : Str) : Result (Slice U8) := Str.as_bytes s
abbrev grStrDeref (s : String) : Result Str := CoreOpsDerefDerefStr.deref s
abbrev grStrClone (s : String) : Result String := CoreCloneClone.clone s
abbrev grStrBorrow (s : String) : Result Str := CoreBorrowBorrowStr.borrow s
abbrev grToString {T : Type _} (inst : core.fmt.Display T) (x : T) : Result String :=
  to_string inst x
abbrev grVecPop {T : Type _} (v : Vec T) : Result (Option T × Vec T) :=
  Vec.pop alloc.alloc.Global v
abbrev grBoxNewUninit (T : Type _) : Result (GrMaybeUninit T) :=
  Box.new_uninit T
abbrev grBoxWrite {T : Type _} (m : GrMaybeUninit T) (v : T) : Result T :=
  BoxMaybeUninit.write alloc.alloc.Global m v
abbrev grSliceJoin (s : Slice String) (sep : Str) : Result String :=
  Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr) s sep
abbrev grSliceJoinDirect (s : Slice String) (sep : Str) : Result String :=
  AllocSliceJoinShared0StrString.join CoreBorrowBorrowStr s sep
abbrev grSharedAsRef {T U : Type _} (inst : AsRef T U) (x : T) : Result U :=
  CoreConvertAsRef.as_ref inst x
abbrev grStrAsRefStr (s : Str) : Result Str := CoreConvertAsRefStr.as_ref s
abbrev grSliceAsRefSlice {T : Type _} (s : Slice T) : Result (Slice T) :=
  CoreConvertAsRefSlice.as_ref s
abbrev grSliceIterAny {T F : Type _} (inst : FnMut F T Bool)
    (it : GrSliceIter T) (f : F) : Result (Bool × GrSliceIter T) :=
  CoreIterTraitsIteratorIteratorSharedAT.any inst it f
abbrev grBoxSliceFromU8 (s : Slice U8) : Result (Slice U8) :=
  CoreConvertFromShared0Slice.from core.clone.CloneU8 s
abbrev grU32FromChar (c : Char) : Result U32 := CoreConvertFromChar.from c
abbrev grUsizeTryFromU32 (n : U32) : Result (CoreResult Usize TryFromIntErr) :=
  CoreConvertTryFromU32TryFromIntError.try_from n
abbrev grCharFromU8 (b : U8) : Result Char := CoreConvertFromU8.from b
abbrev grCharIsUpper (c : Char) : Result Bool := methods.Char.is_uppercase c
abbrev grCharClone (c : Char) : Result Char := (Char.Insts.CoreCloneClone).clone c
abbrev grCharEq (a b : Char) : Result Bool := CoreCmpPartialEqChar.eq a b
abbrev grCharNe (a b : Char) : Result Bool := CoreCmpPartialEqChar.ne a b
abbrev grCharCmp (a b : Char) : Result (Option Ordering) :=
  CoreCmpPartialOrdChar.partial_cmp a b
abbrev grResIsErr {T E : Type _} (r : CoreResult T E) : Result Bool :=
  result.Result.is_err r
abbrev grBStrNew1 (arr : Array U8 1#usize) : Result BStr :=
  BStr.new (Array.Insts.CoreConvertAsRefSlice U8 1#usize) arr
abbrev grLtClone (lt : LineTerminator) : Result LineTerminator :=
  (LineTerminator.Insts.CoreCloneClone).clone lt
abbrev grRegexClone (re : MetaRegex) : Result MetaRegex :=
  (Regex.Insts.CoreCloneClone).clone re
section CloneCalls
open ByteSet.Insts
abbrev grByteSetClone (bs : ByteSet) : Result ByteSet := CoreCloneClone.clone bs
end CloneCalls
section HirCloneCalls
open regex_syntax.hir.Hir.Insts
abbrev grHirClone (h : SyntaxHir) : Result SyntaxHir := CoreCloneClone.clone h
end HirCloneCalls
section SeqCalls
open regex_syntax.hir.literal.Seq.Insts
abbrev grSeqClone (s : LiteralSeq) : Result LiteralSeq := CoreCloneClone.clone s
end SeqCalls
section IterNextCalls
open regex_syntax.hir.ClassUnicodeIter.Insts
open regex_syntax.hir.ClassBytesIter.Insts
open regex_syntax.utf8.Utf8Sequences.Insts
abbrev grClsUniNext (it : ClsUniIter) : Result (Option ClsUniRange × ClsUniIter) :=
  CoreIterTraitsIteratorIteratorSharedAClassUnicodeRange.next it
abbrev grClsBytesNext (it : ClsBytesIter) : Result (Option ClsBytesRange × ClsBytesIter) :=
  CoreIterTraitsIteratorIteratorSharedAClassBytesRange.next it
abbrev grUtf8SeqNext (it : Utf8Seqs) : Result (Option Utf8Seq × Utf8Seqs) :=
  CoreIterTraitsIteratorIteratorUtf8Sequence.next it
end IterNextCalls
abbrev grHirLitU8 (s : Slice U8) : Result SyntaxHir :=
  Hir.literal (IntoFrom (CoreConvertFromShared0Slice core.clone.CloneU8)) s
abbrev grHirLitBox (s : Slice U8) : Result SyntaxHir :=
  Hir.literal (IntoFrom (FromSame (Slice U8))) s
abbrev grLitExactVec (v : Vec U8) : Result LiteralLit :=
  literal.Literal.exact (IntoFrom (FromSame (Vec U8))) v
section LitFromCalls
open regex_syntax.hir.literal.Literal.Insts
abbrev grLitFromU8 (b : U8) : Result LiteralLit := CoreConvertFromU8.from b
abbrev grLitFromChar (c : Char) : Result LiteralLit := CoreConvertFromChar.from c
end LitFromCalls
section CharStepCalls
open Char.Insts
abbrev grCharFwdChk := CoreIterRangeStep.forward_checked
abbrev grCharBwdChk := CoreIterRangeStep.backward_checked
abbrev grCharFwdOvf := CoreIterRangeStep.forward_overflowing
abbrev grCharBwdOvf := CoreIterRangeStep.backward_overflowing
abbrev grCharStepsBtw := CoreIterRangeStep.steps_between
end CharStepCalls
section Utf8SeqCalls
open regex_syntax.utf8
abbrev grUtf8SeqsNew := Utf8Sequences.new
abbrev grUtf8SeqSlice := Utf8Sequence.as_slice
end Utf8SeqCalls
section IterHelperCalls
open core.iter.traits.iterator
open grep_regex.core.option.Option
open Usize.Insts
abbrev grOptMapOr := @map_or
abbrev grIterAnyChars {F : Type _} (inst : FnMut F Char Bool) :=
  Iterator.any.default IteratorChars inst
abbrev grIterMapSlice {T B F : Type _} (inst : FnMut F T B) :=
  Iterator.map.default (IteratorSliceIter T) inst
abbrev grIterSumUsize {I : Type _} (inst : Iterator I Usize) :=
  Iterator.sum.default inst CoreIterTraitsAccumSumUsize
abbrev grUsizeAccumSum {I : Type _} (inst : Iterator I Usize) :=
  CoreIterTraitsAccumSumUsize.sum inst
end IterHelperCalls
abbrev grClsUniNewOpt (o : Option ClsUniRange) : Result ClsUni :=
  ClassUnicode.new (CoreIterTraitsCollectIntoIteratorTIntoIter ClsUniRange) o
abbrev grClsBytesNewOpt (o : Option ClsBytesRange) : Result ClsBytes :=
  ClassBytes.new (CoreIterTraitsCollectIntoIteratorTIntoIter ClsBytesRange) o
abbrev grParserNew : Result SyntaxParserBuilder := ParserBuilder.new
abbrev grTransNew : Result SyntaxTransBuilder := TranslatorBuilder.new
abbrev grMetaCfg : Result MetaConfig := Regex.config
abbrev grMetaBuilder : Result MetaBuilder := Regex.builder
abbrev grBuildErrSize (e : MetaBuildErr) : Result (Option Usize) := BuildError.size_limit e
abbrev grBuildErrSyntax (e : MetaBuildErr) : Result (Option SyntaxErr) :=
  BuildError.syntax_error e
end DirectCalls

-- ============================================================================
-- Pure Models & Checked Allocation / Span Domains (0 sorry)
-- ============================================================================

/-- Representable Rust byte slice (`len ≤ isize::MAX`), guaranteeing
`haystack.length + 1 ≤ Usize.max` so the completed-search start boundary never
wraps, while leaving byte contents completely unrestricted by UTF-8. -/
def RepresentableHaystack (haystack : Slice U8) : Prop :=
  haystack.length ≤ isizeMaxNat

/-- Centralized valid-search-start domain for `find_at`, `captures_at`, and
`shortest_match_at`: representable byte haystack and `atPos ≤ len + 1`
(active `≤ len`, completed search `= len + 1`; `> len + 1` panics). -/
def ValidSearchStart (haystack : Slice U8) (atPos : Usize) : Prop :=
  RepresentableHaystack haystack ∧ atPos.val ≤ haystack.length + 1

/-- Checked byte-capacity guard for `Slice::join xs sep`: every element fits in
`Str` and the joined output bytes (elements plus `(n - 1)` separators) fit
within Rust's `isize::MAX` allocation ceiling. -/
def joinedBytesFitIsize (xs : List String) (sep : Str) : Prop :=
  (∀ s ∈ xs, StringFitsUsize s) ∧
  (xs.foldl (fun acc s => acc + (stringUtf8Bytes s).length) 0) +
    (xs.length - 1) * sep.val.length ≤ isizeMaxNat

/-- Conservative checked byte-capacity guard ensuring every pattern's escaped
and `(?:...)`-wrapped string, the `|`-joined alternation string (including
separators), and parser/translator intermediate `Vec` storage all fit within
Rust's `isize::MAX` byte ceiling. -/
def patternsFitIsize (pats : List String) : Prop :=
  (∀ s ∈ pats, StringFitsUsize s) ∧
  (pats.length + 1) * 64 ≤ isizeMaxNat ∧
  (pats.foldl (fun acc s => acc + 2 * (stringUtf8Bytes s).length + 7) 0) ≤ isizeMaxNat

/-- Default `grep_regex::config::Config` values (`size_limit = 100 MiB`,
`dfa_size_limit = 1000 MiB`, `nest_limit = 250`, `unicode = true`, all other
flags `false`/`none`). -/
def defaultRegexConfig : Config :=
  { case_insensitive := false
    case_smart := false
    multi_line := false
    dot_matches_new_line := false
    swap_greed := false
    ignore_whitespace := false
    unicode := true
    octal := false
    size_limit := 104857600#usize
    dfa_size_limit := 1048576000#usize
    nest_limit := 250#u32
    line_terminator := none
    ban := none
    crlf := false
    word := false
    fixed_strings := false
    whole_line := false }

/-- Single-update preservation of all non-`line_terminator` configuration fields
from builder `src` to compiled matcher `dst` (compilation only overrides
`line_terminator` via `ConfiguredHIR::line_terminator`). -/
def configPreservedNonTerm (src dst : Config) : Prop :=
  dst = { src with line_terminator := dst.line_terminator }

/-- Builder-setter postcondition instantiated from the generic
`AeneasCommon.builderSetterPost` helper. -/
abbrev regexSetterPost (expected : Config)
    (res : RegexMatcherBuilder)
    (back : RegexMatcherBuilder → RegexMatcherBuilder) : Prop :=
  builderSetterPost RegexMatcherBuilder.config expected res back

/-- Singleton `AsRef` instance used by `RegexMatcherBuilder::build`,
`RegexMatcher::new`, and `RegexMatcher::new_line_matcher`. -/
abbrev singletonStrAsRef : AsRef Str Str :=
  Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefStr

/-- Singleton `Slice Str` holding `[pattern]`, matching
`Array.to_slice (Array.make 1#usize [pattern])` in `build`. -/
def singletonStrSlice (pattern : Str) : Slice Str :=
  Array.to_slice (Array.make 1#usize [pattern])

/-- Effective configuration used by `RegexMatcher::new_line_matcher` for a
resolved `\n` (`10#u8`) line terminator. -/
def lfLineTermConfig (lt : LineTerminator) : Config :=
  { defaultRegexConfig with line_terminator := some lt }

/-- Pure fold modeling `try_find_iter` over a finite sequence of matches:
calls `step` on each match in order, stopping early on `Ok false` (returning
`Ok ()`) or propagating the first `Err e` immediately, and returning `Ok ()`
on exhaustion without invoking `step` on empty lists. -/
def foldFindMatches {F E M : Type _}
    (step : F → M → CoreResult Bool E × F) :
    List M → F → CoreResult Unit E × F
  | [], f => (.Ok (), f)
  | m :: ms, f =>
    match step f m with
    | (.Ok true, f') => foldFindMatches step ms f'
    | (.Ok false, f') => (.Ok (), f')
    | (.Err e, f') => (.Err e, f')

/-- Ordered, bounded, non-overlapping match sequence with strict progress
past empty matches (`lo = hi → hi + 1 ≤ nextLo`). -/
def validIterMatchesFrom (len minStart : Nat) : List (Usize × Usize) → Prop
  | [] => True
  | (lo, hi) :: rest =>
    minStart ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ len ∧
    validIterMatchesFrom len (if lo.val = hi.val then hi.val + 1 else hi.val) rest

/-- Non-overlapping match-sequence validity starting from offset `0`. -/
def ValidNonOverlappingMatches (len : Nat) (ms : List (Usize × Usize)) : Prop :=
  validIterMatchesFrom len 0 ms

/-- Capture-group metadata separating reported `Regex::captures_len` from
storage slot count `GroupInfo::all_group_len` (allowing sparse indices when
HIR simplification drops a zero-repetition capture, e.g. `(a){0}(?P<x>b)` has
`capturesLen = 2`, `allGroupLen = 3`, `namedIndex "x" = some 2`). -/
structure GroupSchema where
  capturesLen : Nat
  allGroupLen : Nat
  namedIndex : List U8 → Option Nat
  capturesLen_pos : 1 ≤ capturesLen
  capturesLen_le_all : capturesLen ≤ allGroupLen
  namedIndex_lt : ∀ nm idx, namedIndex nm = some idx → idx < allGroupLen

/-- Whether `b` is forbidden inside any matched span for line terminator
`(isCrlf, byte)`. -/
def isLineTermByte (isCrlf : Bool) (termByte b : U8) : Bool :=
  if isCrlf then (b == 13#u8) || (b == 10#u8) else b == termByte

/-- Exact single-character `NotAllowed` payload string for a line terminator:
`"\r"` or `"\n"` when CRLF, otherwise `String.singleton (Char.ofNat b.val)`. -/
def validNotAllowedPayload (isCrlf : Bool) (termByte : U8) (payload : String) : Prop :=
  if isCrlf then
    payload = String.singleton (Char.ofNat 13) ∨
    payload = String.singleton (Char.ofNat 10)
  else
    isAsciiByte termByte = true ∧
    payload = String.singleton (Char.ofNat termByte.val)

-- ============================================================================
-- Shared Semantic Environment (`GrEnv`) and Canonical Views
-- ============================================================================

/-- Shared semantic environment unifying observable endpoints, byte sets,
group schemas, reachable wrapper regexes, full capture-buffer provenance,
first/half/iter search relations, HIR match semantics, finite HIR traversal
measure, and fresh parser/translator state across all `grep_regex` contracts. -/
structure GrEnv where
  /-- Observable `(start, end)` endpoints of `grep_matcher::Match`. -/
  matchView : Match → Option (Usize × Usize)
  /-- Byte-membership semantics of `grep_matcher::ByteSet`. -/
  byteSetContains : ByteSet → U8 → Bool
  /-- Whether `re` is a single-pattern wrapper regex reachable from
  `grep_regex` compilation (excluding unsupported 0-pattern engine states). -/
  reachableRegex : MetaRegex → Prop
  /-- Group schema (`capturesLen`, `allGroupLen`, `namedIndex`) of a regex. -/
  schemaOf : MetaRegex → GroupSchema
  /-- Provenance relation asserting `c` is a full capture buffer created for
  `re`'s exact `GroupInfo` (excluding `Captures::empty` and foreign buffers). -/
  fullCapsFor : MetaRegex → AutoCaptures → Prop
  /-- Contextual first-match relation `(lo, hi)` starting at `atPos`. -/
  firstMatch : MetaRegex → List U8 → Nat → Option (Nat × Nat)
  /-- Contextual leftmost half-match end offset starting at `atPos`. -/
  halfMatch : MetaRegex → List U8 → Nat → Option Nat
  /-- Raw `Input::new(haystack)` half-match end offset. -/
  rawHalfMatch : MetaRegex → List U8 → Option Nat
  /-- Contextual participating capture slots after a successful search at `atPos`. -/
  capsSlots : MetaRegex → List U8 → Nat → Nat → Option (Nat × Nat)
  /-- Deterministic ordered non-overlapping match sequence for `find_iter`. -/
  iterMatches : MetaRegex → List U8 → List (Usize × Usize)
  /-- Language semantics of `SyntaxHir` over span `[lo, hi)` of `haystack`. -/
  hirMatches : SyntaxHir → List U8 → Nat → Nat → Prop
  /-- Strictly decreasing structural measure for finite HIR traversals. -/
  hirMeasure : SyntaxHir → Nat
  /-- Whether a `SyntaxParser` is in a clean/fresh state. -/
  freshParser : SyntaxParser → Prop
  /-- Pairing between source slice and AST produced by `Parser::parse`. -/
  parsedPair : Str → SyntaxAst → Prop
  /-- Whether a `SyntaxTrans` is fresh/reset (`TranslatorBuilder::build`). -/
  freshTranslator : SyntaxTrans → Prop
  /-- Whether `hir`'s `Properties::look_set` contains a haystack anchor. -/
  hirHasHaystackAnchor : SyntaxHir → Bool
  /-- Literal sequence view (`none` = infinite, `some lits` = finite). -/
  seqLits : LiteralSeq → Option (List (List U8))

/-- Canonical `is_crlf` observation of a `LineTerminator` via `Option.ofResult`. -/
def lineTermIsCrlf (lt : LineTerminator) : Option Bool :=
  Option.ofResult (LineTerminator.is_crlf lt)

/-- Canonical `as_byte` observation of a `LineTerminator` via `Option.ofResult`. -/
def lineTermByte (lt : LineTerminator) : Option U8 :=
  Option.ofResult (LineTerminator.as_byte lt)

/-- Observable `(start, end)` endpoints of a `grep_matcher::Match` tied to
`env.matchView` and `Match::new lo hi = ok m`. -/
def matchEndpoints (env : GrEnv) (m : Match) (lo hi : Usize) : Prop :=
  Match.new lo hi = ok m ∧ env.matchView m = some (lo, hi) ∧ lo.val ≤ hi.val

/-- Canonical `(start, end)` endpoints of an `AutoMatch`. -/
def autoMatchEndpoints (m : AutoMatch) : Option (Usize × Usize) :=
  match Option.ofResult (autoMatchStart m), Option.ofResult (autoMatchEnd m) with
  | some s, some e => some (s, e)
  | _, _ => none

/-- Canonical first-match span `(lo, hi)` returned by `Regex::find` on
`haystack[atPos..haystack.length]`. -/
def regexFindSpan (re : MetaRegex) (haystack : Slice U8) (atPos : Usize) :
    Option (Usize × Usize) :=
  match Option.ofResult (makeSpanInput haystack atPos) with
  | some inp =>
    match Option.ofResult (regexFind re inp) with
    | some (some m) => autoMatchEndpoints m
    | _ => none
  | none => none

/-- Canonical leftmost half-match end offset returned by `Regex::search_half`
on explicitly spanned `haystack[atPos..haystack.length]`. -/
def regexHalfMatchOffset (re : MetaRegex) (haystack : Slice U8) (atPos : Usize) :
    Option Usize :=
  match Option.ofResult (makeSpanInput haystack atPos) with
  | some inp =>
    match Option.ofResult (regexSearchHalf re inp) with
    | some (some hm) => Option.ofResult (halfMatchOffset hm)
    | _ => none
  | none => none

/-- Canonical leftmost half-match end offset returned by `Regex::search_half`
directly on raw `Input::new(haystack)` (as executed by `find_candidate_line`'s
`fast_line_regex` branch). -/
def regexRawHalfMatchOffset (re : MetaRegex) (haystack : Slice U8) : Option Usize :=
  match Option.ofResult (makeInput haystack) with
  | some inp =>
    match Option.ofResult (regexSearchHalf re inp) with
    | some (some hm) => Option.ofResult (halfMatchOffset hm)
    | _ => none
  | none => none

/-- Canonical reported group count of a `MetaRegex` (`Regex::captures_len`). -/
def regexGroupCount (re : MetaRegex) : Option Usize :=
  Option.ofResult (regexCapturesLen re)

/-- Canonical named capture group index for pattern 0 (`GroupInfo::to_index`). -/
def regexGroupIndex (re : MetaRegex) (groupName : Str) : Option Usize :=
  match Option.ofResult (regexGroupInfo re), Option.ofResult patIdZero with
  | some gi, some pid0 =>
    match Option.ofResult (groupInfoIndex gi pid0 groupName) with
    | some o => o
    | none => none
  | _, _ => none

/-- Canonical storage slot count of an `AutoCaptures` via `Captures::group_info`. -/
def capsGroupCount (c : AutoCaptures) : Option Usize :=
  match Option.ofResult (capsGroupInfo c) with
  | some gi => Option.ofResult (groupInfoLen gi)
  | none => none

/-- Canonical `is_match` Boolean of an `AutoCaptures`. -/
def capsIsMatchView (c : AutoCaptures) : Bool :=
  (Option.ofResult (capsIsMatchCall c)).getD false

/-- Canonical capture span for group `i` in `c`. -/
def capsGroupSpan (c : AutoCaptures) (i : Usize) : Option (Usize × Usize) :=
  match Option.ofResult (capsGetGroup c i) with
  | some (some sp) => some (sp.start, sp.«end»)
  | _ => none

/-- Provenance-backed compatibility between a reachable wrapper `re` and a
full `RegexCaptures` buffer `rc` created for `re`'s exact `GroupInfo`. -/
def capsCompatible (env : GrEnv) (re : MetaRegex) (rc : RegexCaptures) : Prop :=
  env.reachableRegex re ∧ env.fullCapsFor re rc.caps

/-- Canonical updated `AutoCaptures` after `Regex::search_captures`. -/
def regexSearchCapsView (re : MetaRegex) (haystack : Slice U8) (atPos : Usize)
    (c : AutoCaptures) : Option AutoCaptures :=
  match Option.ofResult (makeSpanInput haystack atPos) with
  | some inp => Option.ofResult (regexSearchCaptures re inp c)
  | none => none

/-- Stable, side-effect-free, UTF-8-valid `AsRef<str>` slice hypothesis:
every element `x` deterministically maps to `viewOf x`, ensuring
`is_fixed_strings` and `ConfiguredHIR::new` observe identical strings. -/
def asRefStrStable {P : Type _} (inst : AsRef P Str) (xs : Slice P)
    (viewOf : P → String) : Prop :=
  ∀ x ∈ xs.val,
    inst.as_ref x ⦃ (s : Str) => ValidUtf8 s (viewOf x) ⦄

/-- Whether `Config::is_fixed_strings` selects the direct literal fast path
(`some true`) vs the parser+translator path (`some false`). -/
def isFixedStringsPath {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) : Option Bool :=
  Option.ofResult (Config.is_fixed_strings inst cfg patterns)

section AstErrMapHelper
open ConfiguredHIR.new.closure.Insts
abbrev grAstErrMap {P : Type _} (inst : AsRef P Str) :=
  CoreOpsFunctionFnOnceTupleErrorError inst
end AstErrMapHelper

section HirErrMapHelper
open ConfiguredHIR.new.closure_1.Insts
abbrev grHirErrMap {P : Type _} (inst : AsRef P Str) :=
  CoreOpsFunctionFnOnceTupleErrorError inst
end HirErrMapHelper

section PrefixHelper
open core.slice alloc.vec core.result
open regex_syntax.ast.parse regex_syntax.hir.translate

/-- Exact parser-and-translator prefix of `ConfiguredHIR::new` on the
non-fixed-string path, stopping immediately before `ban::check` while keeping
the original `cfg` (including `cfg.line_terminator`) intact. -/
def hirParseTranslatePrefix {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) :
    Result (CoreResult SyntaxHir error.Error) := do
  let iter ← Slice.iter patterns
  let (cfg1, alts) ← ConfiguredHIR.new_loop1 inst iter cfg (Vec.new String)
  let s := Vec.deref alts
  let pattern ← grSliceJoin s (toStr "|")
  let pb ← grParserNew
  let (pb1, nest_b) ← ParserBuilder.nest_limit pb cfg1.nest_limit
  let (pb3, oct_b) ← ParserBuilder.octal (nest_b pb1) cfg1.octal
  let (pb5, ws_b) ← ParserBuilder.ignore_whitespace (oct_b pb3) cfg1.ignore_whitespace
  let p ← ParserBuilder.build (ws_b pb5)
  let s1 ← grStrDeref pattern
  let (r, _) ← Parser.parse p s1
  let r1 ← Result.map_err (grAstErrMap inst) r ()
  match r1 with
  | .Err e => ok (.Err e)
  | .Ok val =>
    let analysis ← ast.AstAnalysis.from_ast val
    let tb ← grTransNew
    let (tb1, u8_b) ← TranslatorBuilder.utf8 tb false
    let ci ← Config.is_case_insensitive cfg1 analysis
    let (tb3, ci_b) ← TranslatorBuilder.case_insensitive (u8_b tb1) ci
    let (tb5, ml_b) ← TranslatorBuilder.multi_line (ci_b tb3) cfg1.multi_line
    let (tb7, dot_b) ← TranslatorBuilder.dot_matches_new_line (ml_b tb5) cfg1.dot_matches_new_line
    let (tb9, crlf_b) ← TranslatorBuilder.crlf (dot_b tb7) cfg1.crlf
    let (tb11, sg_b) ← TranslatorBuilder.swap_greed (crlf_b tb9) cfg1.swap_greed
    let (tb13, uni_b) ← TranslatorBuilder.unicode (sg_b tb11) cfg1.unicode
    let t ← TranslatorBuilder.build (uni_b tb13)
    let (r2, _) ← Translator.translate t s1 val
    Result.map_err (grHirErrMap inst) r2 ()

end PrefixHelper

/-- Whether `ConfiguredHIR::new` reaches `ban::check` cleanly using the
original `cfg` (preserving `cfg.line_terminator` so earlier parse/translate
errors—such as terminator-forced `(?:...)` exceeding `nest_limit`—yield
`False`, and direct literal paths also yield `False`). -/
def reachesBanCheck {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) : Prop :=
  isFixedStringsPath inst cfg patterns = some false ∧
  ∃ hir : SyntaxHir, hirParseTranslatePrefix inst cfg patterns = ok (.Ok hir)

/-- Soundness invariant established on a compiled `RegexMatcher`:
(1) `m.regex` is a reachable wrapper regex;
(2) `m.non_matching_bytes` never marks any byte occurring inside a match of
    `m.regex` as non-matching;
(3) when `m.fast_line_regex = some fre`, `fre` is a no-false-negative prefilter
    for `m.regex` using raw `Input::new` half-search (`regexRawHalfMatchOffset`);
(4) when `m.config.line_terminator = some lt`, `lt` has defined `is_crlf` /
    `as_byte` observations and no match of `m.regex` spans a terminator byte. -/
def regexMatcherInvariant (env : GrEnv) (m : RegexMatcher) : Prop :=
  env.reachableRegex m.regex ∧
  (∀ (haystack : Slice U8) (lo hi : Nat),
    env.firstMatch m.regex haystack.val 0 = some (lo, hi) →
    ∀ i, lo ≤ i → i < hi →
      env.byteSetContains m.non_matching_bytes haystack.val[i]! = false) ∧
  (∀ (haystack : Slice U8),
    match m.fast_line_regex with
    | none => True
    | some fre =>
      (env.firstMatch m.regex haystack.val 0).isSome →
      (env.rawHalfMatch fre haystack.val).isSome) ∧
  (∀ (lt : LineTerminator), m.config.line_terminator = some lt →
    ∃ (crlfFlag : Bool) (tb : U8),
      lineTermIsCrlf lt = some crlfFlag ∧
      lineTermByte lt = some tb ∧
      ∀ (haystack : Slice U8) (lo hi : Nat),
        env.firstMatch m.regex haystack.val 0 = some (lo, hi) →
        ∀ i, lo ≤ i → i < hi →
          isLineTermByte crlfFlag tb haystack.val[i]! = false)

/-- Unified input-dependent success relation used by ALL FIVE compilation entry
points (`build_many`, `build`, `build_literals`, `new`, `new_line_matcher`):
preserves all non-terminator config fields, establishes `regexMatcherInvariant`,
and binds `m.regex`, `m.non_matching_bytes`, `m.fast_line_regex` (via
`InnerLiterals::new` + `one_regex`), and `m.config.line_terminator` directly to
the exact extracted pipeline (including `whole_line > word` precedence). -/
def compiledMatcherSpec (env : GrEnv) {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) (m : RegexMatcher) : Prop :=
  configPreservedNonTerm cfg m.config ∧
  regexMatcherInvariant env m ∧
  (∃ chir0 : ConfiguredHIR,
    ConfiguredHIR.new inst cfg patterns = ok (.Ok chir0) ∧
    ∃ chir : ConfiguredHIR,
      (if chir0.config.whole_line then ConfiguredHIR.into_whole_line chir0
       else if chir0.config.word then ConfiguredHIR.into_word chir0
       else ok chir0) = ok chir ∧
      ConfiguredHIR.to_regex chir = ok (.Ok m.regex) ∧
      ConfiguredHIR.non_matching_bytes chir = ok m.non_matching_bytes ∧
      (∃ il : literal.InnerLiterals,
        literal.InnerLiterals.new chir m.regex = ok il ∧
        literal.InnerLiterals.one_regex il = ok (.Ok m.fast_line_regex)) ∧
      ConfiguredHIR.line_terminator chir = ok m.config.line_terminator)

/-- Tight payload/branch validity invariant for a compilation `error.Error`,
requiring exact single-character `NotAllowed` payloads, non-ASCII non-CRLF
`InvalidLineTerminator`, and ASCII `Banned` bytes on the parser path only. -/
def regexBuildErrorValid (cfg : Config) (fixedPath : Bool)
    (err : error.Error) : Prop :=
  match err.kind with
  | .Regex _ => True
  | .NotAllowed s =>
    fixedPath = false ∧
    ∃ (lt : LineTerminator) (crlfFlag : Bool) (tb : U8),
      cfg.line_terminator = some lt ∧
      lineTermIsCrlf lt = some crlfFlag ∧
      lineTermByte lt = some tb ∧
      validNotAllowedPayload crlfFlag tb s
  | .InvalidLineTerminator b =>
    fixedPath = false ∧ isAsciiByte b = false ∧
    ∃ lt : LineTerminator, cfg.line_terminator = some lt ∧
      lineTermIsCrlf lt = some false ∧ lineTermByte lt = some b
  | .Banned b =>
    fixedPath = false ∧ isAsciiByte b = true ∧ cfg.ban = some b

/-- Stage-ordered compilation error specification used by ALL FIVE entry points:
ties `Err e` to the exact earliest failing stage of the extracted compilation
pipeline (`ConfiguredHIR::new` -> `to_regex` -> `InnerLiterals::one_regex`)
together with `regexBuildErrorValid`. -/
def compiledBuildErrorSpec {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) (err : error.Error) : Prop :=
  (∃ fp : Bool, isFixedStringsPath inst cfg patterns = some fp ∧
    regexBuildErrorValid cfg fp err) ∧
  (ConfiguredHIR.new inst cfg patterns = ok (.Err err) ∨
   ∃ chir0 chir : ConfiguredHIR,
     ConfiguredHIR.new inst cfg patterns = ok (.Ok chir0) ∧
     (if chir0.config.whole_line then ConfiguredHIR.into_whole_line chir0
      else if chir0.config.word then ConfiguredHIR.into_word chir0
      else ok chir0) = ok chir ∧
     (ConfiguredHIR.to_regex chir = ok (.Err err) ∨
      ∃ (re : MetaRegex) (il : literal.InnerLiterals),
        ConfiguredHIR.to_regex chir = ok (.Ok re) ∧
        literal.InnerLiterals.new chir re = ok il ∧
        literal.InnerLiterals.one_regex il = ok (.Err err)))

-- ============================================================================
-- Opaque Logging Boundary Contracts (1-Record-1-Prop, Exact Full Registry IDs)
-- ============================================================================

/-- Opaque diagnostic-log contract for `grep_regex::config::debug_fixed_strings`.
Log record emission and ordering are outside the pure `Result Unit` model.
Record: `opaque-089-grep_regex-config-debug_fixed_strings`. -/
def DebugFixedStringsContract : Prop :=
  LogHookReturns debug_fixed_strings

/-- Opaque diagnostic-log contract for `grep_regex::literal::trace_msg`.
Log record emission and ordering are outside the pure `Result Unit` model.
Record: `opaque-090-grep_regex-literal-trace_msg`. -/
def TraceMsgContract : Prop :=
  LogHookReturns literal.trace_msg

/-- Opaque diagnostic-log contract for `grep_regex::literal::trace_seq`.
Log record emission and ordering are outside the pure `Result Unit` model.
Record: `opaque-091-grep_regex-literal-trace_seq`. -/
def TraceSeqContract : Prop :=
  ∀ b : Bool, LogHookReturns (literal.trace_seq b)

/-- Opaque diagnostic-log contract for `grep_regex::literal::debug_fast_line`.
Log record emission and ordering are outside the pure `Result Unit` model.
Record: `opaque-092-grep_regex-literal-debug_fast_line`. -/
def DebugFastLineContract : Prop :=
  LogHookReturns literal.debug_fast_line

/-- Opaque diagnostic-log contract for `grep_regex::matcher::trace_final_regex`.
Log record emission and ordering are outside the pure `Result Unit` model.
Record: `opaque-093-grep_regex-matcher-trace_final_regex`. -/
def TraceFinalRegexContract : Prop :=
  LogHookReturns trace_final_regex

/-- Convenience bundle of the five diagnostic logging hooks (no record binding;
each individual record is bound above). -/
def GrepRegexLogHooks : Prop :=
  DebugFixedStringsContract ∧ TraceMsgContract ∧ TraceSeqContract ∧
  DebugFastLineContract ∧ TraceFinalRegexContract

-- ============================================================================
-- External Dependency Contracts (1-Record-1-Prop, Shared `GrEnv`)
-- ============================================================================

section Contracts
open regex_automata.meta.regex
open regex_automata.util.captures
open regex_syntax.ast.parse
open regex_syntax.hir
open regex_syntax.hir.translate

-- Narrow sub-clauses of `GrepMatcherExtContract` (no individual record citations)

/-- Sub-clause for `LineTerminator::byte` (distinct byte identity, `is_crlf = false`). -/
def LineTerminatorByteClause : Prop :=
  ∀ b : U8, LineTerminator.byte b ⦃ (lt : LineTerminator) =>
    LineTerminator.is_crlf lt ⦃ (c : Bool) => c = false ⦄ ∧
    LineTerminator.as_byte lt ⦃ (b' : U8) => b' = b ⦄ ⦄

/-- Sub-clause for `LineTerminator::crlf` (`is_crlf = true`, `as_byte = 10`). -/
def LineTerminatorCrlfClause : Prop :=
  LineTerminator.crlf ⦃ (lt : LineTerminator) =>
    LineTerminator.is_crlf lt ⦃ (c : Bool) => c = true ⦄ ∧
    LineTerminator.as_byte lt ⦃ (b' : U8) => b' = 10#u8 ⦄ ⦄

/-- Sub-clause for `LineTerminator::{is_crlf, as_byte, clone}` queries. -/
def LineTerminatorQueryClause : Prop :=
  (∀ lt : LineTerminator, grLtClone lt ⦃ (lt' : LineTerminator) => lt' = lt ⦄) ∧
  (∀ lt : LineTerminator,
    LineTerminator.is_crlf lt ⦃ (_ : Bool) => True ⦄ ∧
    LineTerminator.as_byte lt ⦃ (_ : U8) => True ⦄)

/-- Sub-clause for `Match::new` on ordered endpoints `lo ≤ hi`, preserving
observable endpoints via `env.matchView`. -/
def GrepMatchNewClause (env : GrEnv) : Prop :=
  ∀ lo hi : Usize, lo.val ≤ hi.val →
    Match.new lo hi ⦃ (m : Match) => matchEndpoints env m lo hi ⦄

/-- Sub-clause for `ByteSet::{full, remove, remove_all, clone}` bound to
`env.byteSetContains`. -/
def GrepByteSetClause (env : GrEnv) : Prop :=
  (ByteSet.full ⦃ (bs : ByteSet) => ∀ b : U8, env.byteSetContains bs b = true ⦄) ∧
  (∀ (bs : ByteSet) (b : U8), ByteSet.remove bs b ⦃ (bs' : ByteSet) =>
    ∀ x : U8, env.byteSetContains bs' x = (if x = b then false else env.byteSetContains bs x) ⦄) ∧
  (∀ (bs : ByteSet) (lo hi : U8), ByteSet.remove_all bs lo hi ⦃ (bs' : ByteSet) =>
    ∀ x : U8, env.byteSetContains bs' x =
      (if lo.val ≤ x.val ∧ x.val ≤ hi.val then false else env.byteSetContains bs x) ⦄) ∧
  (∀ bs : ByteSet, grByteSetClone bs ⦃ (bs' : ByteSet) => bs' = bs ⦄)

/-- External contract for workspace provider `grep_matcher` items reached by
`grep_regex`: `LineTerminator::{byte, crlf, is_crlf, as_byte, clone}`,
`Match::new`, and `ByteSet::{full, remove, remove_all, clone}`.
Uncovered unreached items: `NoError::fmt`, `LineTerminator::fmt`,
`ByteSet::fmt`, and `Matcher::*.default` trait defaults.
Record: `ext-grep_regex-grep_matcher`. -/
def GrepMatcherExtContract (env : GrEnv) : Prop :=
  LineTerminatorByteClause ∧ LineTerminatorCrlfClause ∧
  LineTerminatorQueryClause ∧ GrepMatchNewClause env ∧ GrepByteSetClause env

theorem gmExt_to_ltByte {env} (h : GrepMatcherExtContract env) :
    LineTerminatorByteClause := h.1
theorem gmExt_to_ltCrlf {env} (h : GrepMatcherExtContract env) :
    LineTerminatorCrlfClause := h.2.1
theorem gmExt_to_ltQuery {env} (h : GrepMatcherExtContract env) :
    LineTerminatorQueryClause := h.2.2.1
theorem gmExt_to_matchNew {env} (h : GrepMatcherExtContract env) :
    GrepMatchNewClause env := h.2.2.2.1

-- Narrow sub-clauses of `RegexAutomataOpsContract` (no individual record citations)

/-- Sub-clause for `Input::new` and 3-regime `Input::span` on representable
byte slices (`RepresentableHaystack haystack`, arbitrary non-UTF-8 bytes):
active `lo ≤ len`, completed-search `lo = len + 1`, and panic `lo > len + 1`. -/
def AutoSpanClause : Prop :=
  ∀ haystack : Slice U8, RepresentableHaystack haystack →
    makeInput haystack ⦃ (inp : AutoInput) =>
      (∀ lo : Usize, lo.val ≤ haystack.length + 1 →
        spanInput inp lo (Slice.len haystack) ⦃ (_ : AutoInput) => True ⦄) ∧
      (∀ lo : Usize, haystack.length + 1 < lo.val →
        spanInput inp lo (Slice.len haystack) = fail .panic) ⦄

/-- Shared contextual relation linking `firstMatch`, `halfMatch`, and raw
`Input::new` half-search (`rawHalfMatch`): existence agreement, valid bounds,
completed-search emptiness, and full-span equivalence (`raw = spanned at 0`). -/
def AutoSearchCoherence (env : GrEnv) : Prop :=
  ∀ (re : MetaRegex) (bs : List U8) (atPos : Nat),
    (atPos > bs.length → env.firstMatch re bs atPos = none ∧ env.halfMatch re bs atPos = none) ∧
    ((env.halfMatch re bs atPos).isSome ↔ (env.firstMatch re bs atPos).isSome) ∧
    (∀ lo hi, env.firstMatch re bs atPos = some (lo, hi) →
      atPos ≤ lo ∧ lo ≤ hi ∧ hi ≤ bs.length) ∧
    (∀ off, env.halfMatch re bs atPos = some off →
      atPos ≤ off ∧ off ≤ bs.length) ∧
    (env.rawHalfMatch re bs = env.halfMatch re bs 0)

/-- Sub-clause for `Regex::find` bound to `env.firstMatch` on valid search starts. -/
def AutoFindClause (env : GrEnv) : Prop :=
  AutoSpanClause ∧ AutoSearchCoherence env ∧
  (∀ (re : MetaRegex) (haystack : Slice U8) (atPos : Usize),
    ValidSearchStart haystack atPos →
    ∀ inp : AutoInput, makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ →
      regexFind re inp ⦃ (o : Option AutoMatch) =>
        match env.firstMatch re haystack.val atPos.val, o with
        | none, none => True
        | some (loN, hiN), some m =>
          ∃ lo hi : Usize,
            lo.val = loN ∧ hi.val = hiN ∧
            autoMatchStart m ⦃ (s : Usize) => s = lo ⦄ ∧
            autoMatchEnd m ⦃ (e : Usize) => e = hi ⦄
        | _, _ => False ⦄)

/-- Sub-clause for `Regex::search_half` on both spanned (`makeSpanInput`) and
raw (`Input::new`) inputs, unified via `AutoSearchCoherence` so
`regexRawHalfMatchOffset re haystack = regexHalfMatchOffset re haystack 0`. -/
def AutoHalfMatchClause (env : GrEnv) : Prop :=
  AutoSpanClause ∧ AutoSearchCoherence env ∧
  (∀ (re : MetaRegex) (haystack : Slice U8) (atPos : Usize),
    ValidSearchStart haystack atPos →
    ∀ inp : AutoInput, makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ →
      Regex.search_half re inp ⦃ (o : Option AutoHalfMatch) =>
        match env.halfMatch re haystack.val atPos.val, o with
        | none, none => True
        | some offN, some hm =>
          ∃ off : Usize, off.val = offN ∧ halfMatchOffset hm ⦃ (x : Usize) => x = off ⦄
        | _, _ => False ⦄) ∧
  (∀ (re : MetaRegex) (haystack : Slice U8),
    RepresentableHaystack haystack →
    ∀ inp : AutoInput, makeInput haystack ⦃ (i : AutoInput) => i = inp ⦄ →
      Regex.search_half re inp ⦃ (o : Option AutoHalfMatch) =>
        match env.rawHalfMatch re haystack.val, o with
        | none, none => True
        | some offN, some hm =>
          ∃ off : Usize, off.val = offN ∧ halfMatchOffset hm ⦃ (x : Usize) => x = off ⦄
        | _, _ => False ⦄)

/-- Narrow sub-clause for capture metadata accessors (`captures_len`,
`group_info`, `all_group_len`, `PatternID::ZERO`, `to_index`) scoped strictly
to reachable wrapper regexes and full capture buffers (`env.schemaOf`). -/
def AutoCapturesMetaClause (env : GrEnv) : Prop :=
  (patIdZero ⦃ (_ : AutoPatID) => True ⦄) ∧
  (∀ re : MetaRegex, env.reachableRegex re →
    Regex.captures_len re ⦃ (n : Usize) => n.val = (env.schemaOf re).capturesLen ⦄ ∧
    regexGroupInfo re ⦃ (gi : AutoGroupInfo) =>
      groupInfoLen gi ⦃ (n : Usize) => n.val = (env.schemaOf re).allGroupLen ⦄ ∧
      (∀ (pid : AutoPatID) (nm : Str),
        patIdZero ⦃ (p0 : AutoPatID) => p0 = pid ⦄ →
        groupInfoIndex gi pid nm ⦃ (o : Option Usize) =>
          match (env.schemaOf re).namedIndex nm.val, o with
          | none, none => True
          | some idxN, some idx => idx.val = idxN
          | _, _ => False ⦄) ⦄) ∧
  (∀ (re : MetaRegex) (c : AutoCaptures),
    env.reachableRegex re → env.fullCapsFor re c →
    capsGroupInfo c ⦃ (gi : AutoGroupInfo) =>
      groupInfoLen gi ⦃ (n : Usize) => n.val = (env.schemaOf re).allGroupLen ⦄ ⦄)

/-- Narrow sub-clause for `Captures::get_group` on full capture buffers
associated with a reachable wrapper regex. -/
def AutoCapturesGetClause (env : GrEnv) : Prop :=
  ∀ (re : MetaRegex) (c : AutoCaptures) (i : Usize),
    env.reachableRegex re → env.fullCapsFor re c →
    capsGetGroup c i ⦃ (o : Option AutoSpan) =>
      match o with
      | none => True
      | some sp => sp.start.val ≤ sp.«end».val ∧ i.val < (env.schemaOf re).allGroupLen ⦄

/-- Narrow sub-clause for `Regex::create_captures` on reachable wrapper regexes,
establishing `env.fullCapsFor re c` with empty match state. -/
def AutoCapturesNewClause (env : GrEnv) : Prop :=
  ∀ re : MetaRegex, env.reachableRegex re →
    Regex.create_captures re ⦃ (c : AutoCaptures) =>
      env.fullCapsFor re c ∧
      capsIsMatchCall c ⦃ (b : Bool) => b = false ⦄ ∧
      ∀ i : Usize, capsGetGroup c i ⦃ (o : Option AutoSpan) => o = none ⦄ ⦄

/-- Narrow sub-clause for `Regex::search_captures` and `Captures::is_match` on
reachable wrapper regexes and full capture buffers: preserves `fullCapsFor`,
binds group 0 and all participating subgroups to `env.capsSlots` within the
overall match `[lo, hi]` and haystack, and leaves non-zero slots unspecified
on failed searches (matching `grep_matcher::Matcher::captures_at`). -/
def AutoCapturesSearchClause (env : GrEnv) : Prop :=
  AutoSpanClause ∧ AutoSearchCoherence env ∧
  (∀ (re : MetaRegex) (c : AutoCaptures),
    env.reachableRegex re → env.fullCapsFor re c →
    capsIsMatchCall c ⦃ (b : Bool) => b = (capsGroupSpan c 0#usize).isSome ⦄) ∧
  (∀ (re : MetaRegex) (bs : List U8) (atPos : Nat),
    env.reachableRegex re →
    (∀ lo hi, env.firstMatch re bs atPos = some (lo, hi) →
      env.capsSlots re bs atPos 0 = some (lo, hi) ∧
      ∀ i s e, env.capsSlots re bs atPos i = some (s, e) →
        i < (env.schemaOf re).allGroupLen ∧ lo ≤ s ∧ s ≤ e ∧ e ≤ hi)) ∧
  (∀ (re : MetaRegex) (haystack : Slice U8) (atPos : Usize) (c : AutoCaptures),
    ValidSearchStart haystack atPos →
    env.reachableRegex re → env.fullCapsFor re c →
    ∀ inp : AutoInput, makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ →
      Regex.search_captures re inp c ⦃ (c' : AutoCaptures) =>
        env.fullCapsFor re c' ∧
        (match env.firstMatch re haystack.val atPos.val with
        | none =>
          capsIsMatchView c' = false ∧ capsGroupSpan c' 0#usize = none
        | some (lo, hi) =>
          capsIsMatchView c' = true ∧
          (∀ i : Usize,
            match env.capsSlots re haystack.val atPos.val i.val, capsGroupSpan c' i with
            | none, none => True
            | some (sN, eN), some (s, e) => s.val = sN ∧ e.val = eN
            | _, _ => False) ∧
          (∃ loU hiU : Usize, loU.val = lo ∧ hiU.val = hi ∧
            capsGroupSpan c' 0#usize = some (loU, hiU))) ⦄)

/-- Combined capture sub-clause of `RegexAutomataOpsContract`. -/
def AutoCapturesClause (env : GrEnv) : Prop :=
  AutoCapturesMetaClause env ∧ AutoCapturesGetClause env ∧
  AutoCapturesNewClause env ∧ AutoCapturesSearchClause env

/-- Sub-clause for `Regex::find_iter` and `FindMatches::next` tied in exact
order to the shared non-overlapping sequence `env.iterMatches re haystack.val`. -/
def AutoFindIterClause (env : GrEnv) : Prop :=
  ∃ remOf : MetaFindMatches → List AutoMatch,
    FindIterModel MetaFindMatches AutoMatch remOf findMatchesNext ∧
    (∀ (re : MetaRegex) (haystack : Slice U8),
      RepresentableHaystack haystack →
      ValidNonOverlappingMatches haystack.length (env.iterMatches re haystack.val) ∧
      regexFindIter re haystack ⦃ (it : MetaFindMatches) =>
        List.Forall₂
          (fun (p : Usize × Usize) (m : AutoMatch) =>
            autoMatchStart m ⦃ (s : Usize) => s = p.1 ⦄ ∧
            autoMatchEnd m ⦃ (e : Usize) => e = p.2 ⦄)
          (env.iterMatches re haystack.val) (remOf it) ⦄)

/-- Sub-clause for `regex_automata` meta-regex builder, config setters
(factored via `PureSetterReturns`/`MutSetterReturns`), and semantic HIR
compilation (`build_from_hir` with exhaustive `Ok`/`Err` outcome). -/
def AutoBuildClause (env : GrEnv) : Prop :=
  (grMetaCfg ⦃ (_ : MetaConfig) => True ⦄) ∧
  PureSetterReturns Config.utf8_empty ∧
  PureSetterReturns Config.nfa_size_limit ∧
  PureSetterReturns Config.onepass_size_limit ∧
  PureSetterReturns Config.dfa_size_limit ∧
  PureSetterReturns Config.dfa_state_limit ∧
  PureSetterReturns Config.hybrid_cache_capacity ∧
  PureSetterReturns Config.line_terminator ∧
  (grMetaBuilder ⦃ (_ : MetaBuilder) => True ⦄) ∧
  MutSetterReturns Builder.configure ∧
  (∀ (b : MetaBuilder) (h : SyntaxHir),
    Builder.build_from_hir b h ⦃ (r : CoreResult MetaRegex MetaBuildErr) =>
      match r with
      | .Ok re =>
        env.reachableRegex re ∧
        (∀ (bs : List U8) (atPos : Nat),
          (∀ lo hi, env.firstMatch re bs atPos = some (lo, hi) →
            env.hirMatches h bs lo hi) ∧
          ((∃ lo hi, atPos ≤ lo ∧ lo ≤ hi ∧ hi ≤ bs.length ∧ env.hirMatches h bs lo hi) →
            (env.firstMatch re bs atPos).isSome))
      | .Err _ => True ⦄) ∧
  (∀ e : MetaBuildErr,
    grBuildErrSize e ⦃ (_ : Option Usize) => True ⦄ ∧
    grBuildErrSyntax e ⦃ (_ : Option SyntaxErr) => True ⦄) ∧
  (∀ re : MetaRegex,
    Regex.is_accelerated re ⦃ (_ : Bool) => True ⦄ ∧
    grRegexClone re ⦃ (re' : MetaRegex) => re' = re ⦄)

/-- External contract for `regex_automata` items reached by `grep_regex`:
`Input::{new, span, from}`, `Span::from`, `Regex::{find, search_half,
search_captures, create_captures, captures_len, group_info, find_iter,
is_accelerated, clone, config, builder}`, `FindMatches::next`,
`Match::{start, end}`, `HalfMatch::offset`, `Captures::{is_match, get_group,
group_info}`, `GroupInfo::{all_group_len, to_index}`, `PatternID::ZERO`,
`Config::{utf8_empty, nfa_size_limit, onepass_size_limit, dfa_size_limit,
dfa_state_limit, hybrid_cache_capacity, line_terminator}`,
`Builder::{configure, build_from_hir}`, `BuildError::{size_limit, syntax_error}`.
Uncovered unreached items: `Debug`/`Display` formatters and `Captures::clone`.
Record: `ext-grep_regex-regex_automata`. -/
def RegexAutomataOpsContract (env : GrEnv) : Prop :=
  AutoFindClause env ∧ AutoHalfMatchClause env ∧ AutoCapturesClause env ∧
  AutoFindIterClause env ∧ AutoBuildClause env

theorem ra_to_find {env} (h : RegexAutomataOpsContract env) :
    AutoFindClause env := h.1
theorem ra_to_half {env} (h : RegexAutomataOpsContract env) :
    AutoHalfMatchClause env := h.2.1
theorem ra_to_caps {env} (h : RegexAutomataOpsContract env) :
    AutoCapturesClause env := h.2.2.1
theorem ra_to_iter {env} (h : RegexAutomataOpsContract env) :
    AutoFindIterClause env := h.2.2.2.1
theorem caps_to_meta {env} (h : AutoCapturesClause env) :
    AutoCapturesMetaClause env := h.1
theorem caps_to_get {env} (h : AutoCapturesClause env) :
    AutoCapturesGetClause env := h.2.1
theorem caps_to_new {env} (h : AutoCapturesClause env) :
    AutoCapturesNewClause env := h.2.2.1
theorem caps_to_search {env} (h : AutoCapturesClause env) :
    AutoCapturesSearchClause env := h.2.2.2

/-- Parser & translator prefix sub-clause of `RegexSyntaxOpsContract`,
restricting `Translator::translate` to fresh/reset translators paired with
source strings and ASTs produced by `Parser::parse`. -/
def SyntaxParseTranslateClause (env : GrEnv) : Prop :=
  (∀ (s : Str) (str : String), ValidUtf8 s str →
    (stringUtf8Bytes str).length * 2 ≤ isizeMaxNat →
    regex_syntax.escape s ⦃ (out : String) => StringFitsIsize out ⦄) ∧
  (∀ c : Char, regex_syntax.is_meta_character c ⦃ (_ : Bool) => True ⦄) ∧
  (grParserNew ⦃ (_ : SyntaxParserBuilder) => True ⦄) ∧
  MutSetterReturns ParserBuilder.nest_limit ∧
  MutSetterReturns ParserBuilder.octal ∧
  MutSetterReturns ParserBuilder.ignore_whitespace ∧
  (∀ pb : SyntaxParserBuilder,
    ParserBuilder.build pb ⦃ (p : SyntaxParser) => env.freshParser p ⦄) ∧
  (∀ (p : SyntaxParser) (s : Str), env.freshParser p →
    s.val.length ≤ isizeMaxNat →
    Parser.parse p s ⦃ (r : CoreResult SyntaxAst SyntaxAstErr) (p' : SyntaxParser) =>
      env.freshParser p' ∧
      match r with
      | .Ok ast => env.parsedPair s ast
      | .Err _ => True ⦄) ∧
  (grTransNew ⦃ (_ : SyntaxTransBuilder) => True ⦄) ∧
  MutSetterReturns TranslatorBuilder.utf8 ∧
  MutSetterReturns TranslatorBuilder.case_insensitive ∧
  MutSetterReturns TranslatorBuilder.multi_line ∧
  MutSetterReturns TranslatorBuilder.dot_matches_new_line ∧
  MutSetterReturns TranslatorBuilder.crlf ∧
  MutSetterReturns TranslatorBuilder.swap_greed ∧
  MutSetterReturns TranslatorBuilder.unicode ∧
  (∀ tb : SyntaxTransBuilder,
    TranslatorBuilder.build tb ⦃ (t : SyntaxTrans) => env.freshTranslator t ⦄) ∧
  (∀ (t : SyntaxTrans) (s : Str) (a : SyntaxAst),
    env.freshTranslator t → env.parsedPair s a →
    Translator.translate t s a ⦃ (r : CoreResult SyntaxHir SyntaxHirErr) (_ : SyntaxTrans) =>
      match r with
      | .Ok _ => True
      | .Err _ => True ⦄)

/-- HIR inspection, construction, finite traversal measure, properties, and
look-set sub-clause of `RegexSyntaxOpsContract`. -/
def SyntaxHirOpsClause (env : GrEnv) : Prop :=
  (Hir.empty ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ s : Slice U8, grHirLitU8 s ⦃ (h : SyntaxHir) =>
    ∀ bs lo hi, env.hirMatches h bs lo hi ↔
      (lo ≤ hi ∧ hi ≤ bs.length ∧ List.slice lo hi bs = s.val) ⦄) ∧
  (∀ s : Slice U8, grHirLitBox s ⦃ (h : SyntaxHir) =>
    ∀ bs lo hi, env.hirMatches h bs lo hi ↔
      (lo ≤ hi ∧ hi ≤ bs.length ∧ List.slice lo hi bs = s.val) ⦄) ∧
  (∀ c : Class, Hir.class c ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ l : Look, Hir.look l ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ r : HirRep, Hir.repetition r ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ c : HirCap, Hir.capture c ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ v : alloc.vec.Vec SyntaxHir,
    Hir.concat v ⦃ (_ : SyntaxHir) => True ⦄ ∧
    Hir.alternation v ⦃ (h : SyntaxHir) =>
      ∀ bs lo hi, env.hirMatches h bs lo hi ↔ ∃ e ∈ v.val, env.hirMatches e bs lo hi ⦄) ∧
  (∀ h : SyntaxHir,
    grHirClone h ⦃ (h' : SyntaxHir) => h' = h ⦄ ∧
    (Hir.kind h ⦃ (k : HirKind) =>
      match k with
      | .Repetition x => env.hirMeasure x.sub < env.hirMeasure h
      | .Capture x => env.hirMeasure x.sub < env.hirMeasure h
      | .Concat xs => ∀ e ∈ xs.val, env.hirMeasure e < env.hirMeasure h
      | .Alternation xs => ∀ e ∈ xs.val, env.hirMeasure e < env.hirMeasure h
      | _ => True ⦄) ∧
    (Hir.into_kind h ⦃ (k : HirKind) =>
      match k with
      | .Repetition x => env.hirMeasure x.sub < env.hirMeasure h
      | .Capture x => env.hirMeasure x.sub < env.hirMeasure h
      | .Concat xs => ∀ e ∈ xs.val, env.hirMeasure e < env.hirMeasure h
      | .Alternation xs => ∀ e ∈ xs.val, env.hirMeasure e < env.hirMeasure h
      | _ => True ⦄) ∧
    (Hir.properties h ⦃ (p : SyntaxHirProps) =>
      Properties.is_alternation_literal p ⦃ (_ : Bool) => True ⦄ ∧
      Properties.look_set p ⦃ (ls : SyntaxLookSet) =>
        LookSet.contains_anchor_haystack ls ⦃ (b : Bool) =>
          b = env.hirHasHaystackAnchor h ⦄ ∧
        LookSet.contains_word_unicode ls ⦃ (_ : Bool) => True ⦄ ⦄ ⦄))

/-- Class (`ClassUnicode`/`ClassBytes`), UTF-8 sequence, and finite iterator
progress sub-clause of `RegexSyntaxOpsContract`. -/
def SyntaxClassUtf8Clause : Prop :=
  (∃ (remU : ClsUniIter → List ClsUniRange)
     (remB : ClsBytesIter → List ClsBytesRange)
     (remS : Utf8Seqs → List Utf8Seq),
    FindIterModel ClsUniIter ClsUniRange remU grClsUniNext ∧
    FindIterModel ClsBytesIter ClsBytesRange remB grClsBytesNext ∧
    FindIterModel Utf8Seqs Utf8Seq remS grUtf8SeqNext) ∧
  (∀ o : Option ClsUniRange, grClsUniNewOpt o ⦃ (_ : ClsUni) => True ⦄) ∧
  (∀ c : ClsUni,
    ClassUnicode.iter c ⦃ (_ : ClsUniIter) => True ⦄ ∧
    ClassUnicode.ranges c ⦃ (_ : Slice ClsUniRange) => True ⦄ ∧
    ∀ d : ClsUni, ClassUnicode.difference c d ⦃ (_ : ClsUni) => True ⦄) ∧
  (∀ a b : Char, ClassUnicodeRange.new a b ⦃ (_ : ClsUniRange) => True ⦄) ∧
  (∀ r : ClsUniRange,
    ClassUnicodeRange.start r ⦃ (_ : Char) => True ⦄ ∧
    ClassUnicodeRange.end r ⦃ (_ : Char) => True ⦄ ∧
    ClassUnicodeRange.len r ⦃ (_ : Usize) => True ⦄) ∧
  (∀ o : Option ClsBytesRange, grClsBytesNewOpt o ⦃ (_ : ClsBytes) => True ⦄) ∧
  (∀ c : ClsBytes,
    ClassBytes.iter c ⦃ (_ : ClsBytesIter) => True ⦄ ∧
    ClassBytes.ranges c ⦃ (_ : Slice ClsBytesRange) => True ⦄ ∧
    ∀ d : ClsBytes, ClassBytes.difference c d ⦃ (_ : ClsBytes) => True ⦄) ∧
  (∀ a b : U8, ClassBytesRange.new a b ⦃ (_ : ClsBytesRange) => True ⦄) ∧
  (∀ r : ClsBytesRange,
    ClassBytesRange.start r ⦃ (_ : U8) => True ⦄ ∧
    ClassBytesRange.end r ⦃ (_ : U8) => True ⦄ ∧
    ClassBytesRange.len r ⦃ (_ : Usize) => True ⦄) ∧
  (∀ a b : Char, grUtf8SeqsNew a b ⦃ (_ : Utf8Seqs) => True ⦄) ∧
  (∀ sq : Utf8Seq, grUtf8SeqSlice sq ⦃ (_ : Slice Utf8Rng) => True ⦄)

/-- Literal-sequence (`literal.Seq` & `literal.Literal`) sub-clause of
`RegexSyntaxOpsContract`, covering `Seq.infinite` and all ops reachable from
`InnerLiterals::{new, one_regex}` and `Extractor`. -/
def SyntaxLiteralSeqClause (env : GrEnv) : Prop :=
  (literal.Seq.empty ⦃ (s : LiteralSeq) => env.seqLits s = some [] ⦄) ∧
  (literal.Seq.infinite ⦃ (s : LiteralSeq) => env.seqLits s = none ⦄) ∧
  (∀ l : LiteralLit,
    literal.Seq.singleton l ⦃ (_ : LiteralSeq) => True ⦄ ∧
    literal.Literal.as_bytes l ⦃ (_ : Slice U8) => True ⦄ ∧
    literal.Literal.len l ⦃ (_ : Usize) => True ⦄ ∧
    literal.Literal.is_empty l ⦃ (_ : Bool) => True ⦄) ∧
  (∀ v : alloc.vec.Vec U8, grLitExactVec v ⦃ (_ : LiteralLit) => True ⦄) ∧
  (∀ b : U8, grLitFromU8 b ⦃ (_ : LiteralLit) => True ⦄ ∧ literal.rank b ⦃ (_ : U8) => True ⦄) ∧
  (∀ c : Char, grLitFromChar c ⦃ (_ : LiteralLit) => True ⦄) ∧
  (∀ s : LiteralSeq,
    grSeqClone s ⦃ (s' : LiteralSeq) => s' = s ⦄ ∧
    literal.Seq.literals s ⦃ (o : Option (Slice LiteralLit)) =>
      o.isSome ↔ (env.seqLits s).isSome ⦄ ∧
    literal.Seq.make_inexact s ⦃ (_ : LiteralSeq) => True ⦄ ∧
    literal.Seq.make_infinite s ⦃ (s' : LiteralSeq) => env.seqLits s' = none ⦄ ∧
    literal.Seq.dedup s ⦃ (_ : LiteralSeq) => True ⦄ ∧
    literal.Seq.is_finite s ⦃ (b : Bool) => b = (env.seqLits s).isSome ⦄ ∧
    literal.Seq.is_empty s ⦃ (_ : Bool) => True ⦄ ∧
    literal.Seq.len s ⦃ (_ : Option Usize) => True ⦄ ∧
    literal.Seq.is_inexact s ⦃ (_ : Bool) => True ⦄ ∧
    literal.Seq.min_literal_len s ⦃ (_ : Option Usize) => True ⦄ ∧
    literal.Seq.optimize_for_prefix_by_preference s ⦃ (_ : LiteralSeq) => True ⦄ ∧
    (∀ l : LiteralLit, literal.Seq.push s l ⦃ (_ : LiteralSeq) => True ⦄) ∧
    (∀ n : Usize, literal.Seq.keep_first_bytes s n ⦃ (_ : LiteralSeq) => True ⦄) ∧
    (∀ s2 : LiteralSeq,
      literal.Seq.cross_forward s s2 ⦃ (_ : LiteralSeq) (_ : LiteralSeq) => True ⦄ ∧
      literal.Seq.union s s2 ⦃ (_ : LiteralSeq) (_ : LiteralSeq) => True ⦄ ∧
      literal.Seq.max_union_len s s2 ⦃ (_ : Option Usize) => True ⦄ ∧
      literal.Seq.max_cross_len s s2 ⦃ (_ : Option Usize) => True ⦄))

/-- External contract for `regex_syntax` items reached by `grep_regex`:
`escape`, `is_meta_character`, `ParserBuilder`/`Parser`, `TranslatorBuilder`/
`Translator` (fresh/paired domain), `Hir` constructors/`kind`/`into_kind`/
`properties`/`clone` (with finite traversal measure), `Properties`/
`LookSet`, `ClassUnicode`/`ClassBytes`/`Utf8Sequences` (with finite iterator
progress), and `literal::{Seq, Literal, rank}`.
Uncovered unreached dead-code items: `Seq::{new, sort, is_exact,
max_literal_len, from_iter}` and `Debug`/`Display` formatters.
Record: `ext-grep_regex-regex_syntax`. -/
def RegexSyntaxOpsContract (env : GrEnv) : Prop :=
  SyntaxParseTranslateClause env ∧ SyntaxHirOpsClause env ∧
  SyntaxClassUtf8Clause ∧ SyntaxLiteralSeqClause env

/-- External contract for `core` items reached by `grep_regex`:
`U8::is_ascii`, `Option::{clone, map_or, eq}`, `option::IntoIter::next`,
`Str::as_bytes`, `hint::must_use`, `Result::is_err` (via `Result.ok?`),
`Iterator::{any, map, sum}.default`, `Map::next`, and `slice::Iter::any`.
Uncovered unreached items: `Option::fmt`.
Record: `ext-grep_regex-core`. -/
def GrepRegexCoreContract : Prop :=
  U8IsAsciiModel grU8IsAscii ∧
  (∀ {T : Type} (inst : core.clone.Clone T) (o : Option T),
    (∀ x : T, o = some x → inst.clone x ⦃ (y : T) => y = x ⦄) →
    grOptClone inst o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ {T U F : Type} (inst : FnOnce F T U) (o : Option T) (d : U) (f : F),
    (∀ x : T, o = some x → inst.call_once f x ⦃ (_ : U) => True ⦄) →
    grOptMapOr inst o d f ⦃ (r : U) => o = none → r = d ⦄) ∧
  (∀ {T : Type} (inst : core.cmp.PartialEq T T) (a b : Option T),
    (∀ x y : T, a = some x → b = some y → inst.eq x y ⦃ (_ : Bool) => True ⦄) →
    grOptEq inst a b ⦃ (_ : Bool) => True ⦄) ∧
  (∀ {A : Type} (it : core.option.IntoIter A),
    grOptIntoIterNext it ⦃ (_ : Option A) (_ : core.option.IntoIter A) => True ⦄) ∧
  (∀ s : Str, grStrAsBytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄) ∧
  HintMustUseModel (fun {T} => @core.hint.must_use T) ∧
  (∀ {T E : Type} (r : CoreResult T E),
    grResIsErr r ⦃ (b : Bool) => b = !r.ok? ⦄) ∧
  (∀ {T F : Type} (inst : FnMut F T Bool)
    (it : GrSliceIter T) (f : F),
    (∀ (f0 : F) (x : T), inst.call_mut f0 x ⦃ (_ : Bool) (_ : F) => True ⦄) →
    grSliceIterAny inst it f ⦃ (_ : Bool) (_ : GrSliceIter T) => True ⦄) ∧
  (∀ {F : Type} (inst : FnMut F Char Bool) (it : GrStrChars) (f : F),
    (∀ (f0 : F) (c : Char), inst.call_mut f0 c ⦃ (_ : Bool) (_ : F) => True ⦄) →
    grIterAnyChars inst it f ⦃ (_ : Bool) (_ : GrStrChars) => True ⦄) ∧
  (∀ {T B F : Type} (inst : FnMut F T B) (it : GrSliceIter T) (f : F),
    grIterMapSlice inst it f ⦃ (_ : GrIterMap (GrSliceIter T) F) => True ⦄) ∧
  (∀ {I : Type} (inst : GrIterTrait I Usize) (it : I),
    grIterSumUsize inst it ⦃ (_ : Usize) => True ⦄)

/-- External contract for `alloc` items reached by `grep_regex`:
`String::{deref, clone, borrow}`, `Slice::join` (guarded by checked separator
and output size `joinedBytesFitIsize`), `alloc::fmt::format` (erased `Unit`
input, returning representable `String`), `ToString::to_string` (returning
exact single-character string for `Char`), `Vec::pop`, and
`Box::{new_uninit, write}`.
Uncovered unreached items: `String::{Display, Debug}`.
Record: `ext-grep_regex-alloc`. -/
def GrepRegexAllocContract : Prop :=
  (∀ s : String, StringFitsUsize s →
    grStrDeref s ⦃ (t : Str) => ValidUtf8 t s ⦄ ∧
    grStrBorrow s ⦃ (t : Str) => ValidUtf8 t s ⦄) ∧
  (∀ s : String, StringFitsIsize s →
    grStrClone s ⦃ (s' : String) => s' = s ⦄) ∧
  (∀ (xs : Slice String) (sep : Str), joinedBytesFitIsize xs.val sep →
    grSliceJoin xs sep ⦃ (out : String) => StringFitsIsize out ⦄) ∧
  (∀ a : core.fmt.Arguments,
    alloc.fmt.format a ⦃ (out : String) => StringFitsIsize out ⦄) ∧
  (∀ c : Char,
    grToString Char.Insts.CoreFmtDisplay c ⦃ (s : String) => s = String.singleton c ⦄) ∧
  (∀ {T : Type} (inst : core.fmt.Display T) (x : T),
    grToString inst x ⦃ (s : String) => StringFitsIsize s ⦄) ∧
  (∀ {T : Type} (v : alloc.vec.Vec T),
    grVecPop v ⦃ (o : Option T) (v' : alloc.vec.Vec T) =>
      match v.val.reverse with
      | [] => o = none ∧ v'.val = []
      | last :: revRest => o = some last ∧ v'.val = revRest.reverse ⦄) ∧
  (∀ (T : Type), grBoxNewUninit T ⦃ (m : GrMaybeUninit T) =>
    ∀ v : T, grBoxWrite m v ⦃ (r : T) => r = v ⦄ ⦄)

/-- External contract for `Char` items reached by `grep_regex`:
`From<u8>`, `is_uppercase`, `clone`, `eq`, `ne`, `partial_cmp`, and
`Step::{forward_checked, backward_checked, forward_overflowing,
backward_overflowing, steps_between}` (used by inclusive `Char` range loops in
`Extractor::extract_class_unicode`).
Uncovered unreached items: `Char::fmt`.
Record: `ext-grep_regex-Char`. -/
def GrepRegexCharContract : Prop :=
  (∀ b : U8, grCharFromU8 b ⦃ (c : Char) => c.toNat = b.val ⦄) ∧
  (∀ c : Char, grCharIsUpper c ⦃ (_ : Bool) => True ⦄) ∧
  (∀ c : Char, grCharClone c ⦃ (c' : Char) => c' = c ⦄) ∧
  (∀ a b : Char,
    grCharEq a b ⦃ (r : Bool) => r = (a == b) ⦄ ∧
    grCharNe a b ⦃ (r : Bool) => r = (a != b) ⦄ ∧
    grCharCmp a b ⦃ (_ : Option Ordering) => True ⦄) ∧
  (∀ (c : Char) (n : Usize),
    grCharFwdChk c n ⦃ (_ : Option Char) => True ⦄ ∧
    grCharBwdChk c n ⦃ (_ : Option Char) => True ⦄ ∧
    grCharFwdOvf c n ⦃ (_ : Char) (_ : Bool) => True ⦄ ∧
    grCharBwdOvf c n ⦃ (_ : Char) (_ : Bool) => True ⦄) ∧
  (∀ a b : Char, grCharStepsBtw a b ⦃ (_ : Usize) (_ : Option Usize) => True ⦄)

/-- External contract for `<&T as AsRef<U>>::as_ref` forwarding (instantiating
`AeneasCommon.SharedAsRefModel`). Uncovered unreached items: `Shared0T::fmt`.
Record: `ext-grep_regex-Shared0T`. -/
def GrepRegexShared0TContract : Prop :=
  SharedAsRefModel (fun {T U} => @grSharedAsRef T U)

/-- External contract for `<Str as AsRef<Str>>::as_ref` identity (instantiating
`AeneasCommon.StrAsRefModel`). Uncovered unreached items: `Str::fmt`.
Record: `ext-grep_regex-Str`. -/
def GrepRegexStrContract : Prop :=
  StrAsRefModel grStrAsRefStr

/-- External contract for `<Box<[u8]> as From<&[u8]>>::from` on representable
byte slices.
Record: `ext-grep_regex-BoxSlice`. -/
def GrepRegexBoxSliceContract : Prop :=
  ∀ s : Slice U8, RepresentableHaystack s →
    grBoxSliceFromU8 s ⦃ (r : Slice U8) => r.val = s.val ⦄

/-- External contract for `<u32 as From<char>>::from`.
Record: `ext-grep_regex-U32`. -/
def GrepRegexU32Contract : Prop :=
  ∀ c : Char, grU32FromChar c ⦃ (n : U32) => n.val = c.toNat ⦄

/-- External contract for `<usize as TryFrom<u32>>::try_from` (exhaustive
`Ok`/`Err` outcome) and `<usize as Sum<usize>>::sum`.
Record: `ext-grep_regex-Usize`. -/
def GrepRegexUsizeContract : Prop :=
  (∀ n : U32, grUsizeTryFromU32 n ⦃ (r : CoreResult Usize TryFromIntErr) =>
    match r with
    | .Ok u => n.val ≤ Usize.max ∧ u.val = n.val
    | .Err _ => Usize.max < n.val ⦄) ∧
  (∀ {I : Type} (inst : GrIterTrait I Usize) (it : I),
    grUsizeAccumSum inst it ⦃ (_ : Usize) => True ⦄)

/-- External contract for `<[T] as AsRef<[T]>>::as_ref` and
`<[String] as Join<&str>>::join` (guarded by `joinedBytesFitIsize`).
Record: `ext-grep_regex-Slice`. -/
def GrepRegexSliceContract : Prop :=
  (∀ {T : Type} (s : Slice T), grSliceAsRefSlice s ⦃ (r : Slice T) => r = s ⦄) ∧
  (∀ (xs : Slice String) (sep : Str), joinedBytesFitIsize xs.val sep →
    grSliceJoinDirect xs sep ⦃ (out : String) => StringFitsIsize out ⦄)

/-- External contract for `bstr::BStr::new` at the exact 1-byte array
specialization (`[u8; 1]`) called only in `Error::fmt` (excluded from
`GrepRegexBuildDeps`). Uncovered unreached items: `BStr::fmt`.
Record: `ext-grep_regex-bstr`. -/
def GrepRegexBstrContract : Prop :=
  ∀ arr : Array U8 1#usize, grBStrNew1 arr ⦃ (_ : bstr.bstr.BStr) => True ⦄

/-- Minimal dependency bundle required up to `ban::check` (used by
`build_many_non_ascii_ban_panic`, omitting `regex_automata`, `ByteSet`,
`strip`, `InnerLiterals`, `BoxSlice`, `U32`, `Usize`, and logging hooks). -/
def GrepRegexPrefixDeps (env : GrEnv) : Prop :=
  LineTerminatorQueryClause ∧ SyntaxParseTranslateClause env ∧
  GrepRegexCoreContract ∧ GrepRegexAllocContract ∧ GrepRegexCharContract ∧
  GrepRegexShared0TContract ∧ GrepRegexStrContract ∧ GrepRegexSliceContract

/-- Convenience bundle of all external & opaque build-pipeline contracts used
by `RegexMatcherBuilder::build*` and `RegexMatcher::new*` (no record binding;
every record is bound individually above; omits `GrepRegexBstrContract` which
is used only in `Error::fmt`). -/
def GrepRegexBuildDeps (env : GrEnv) : Prop :=
  GrepMatcherExtContract env ∧ RegexAutomataOpsContract env ∧
  RegexSyntaxOpsContract env ∧ GrepRegexCoreContract ∧ GrepRegexAllocContract ∧
  GrepRegexCharContract ∧ GrepRegexShared0TContract ∧ GrepRegexStrContract ∧
  GrepRegexBoxSliceContract ∧ GrepRegexU32Contract ∧ GrepRegexUsizeContract ∧
  GrepRegexSliceContract ∧ GrepRegexLogHooks

theorem buildDeps_to_prefixDeps {env} (h : GrepRegexBuildDeps env) :
    GrepRegexPrefixDeps env :=
  ⟨h.1.2.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Contracts

-- ============================================================================
-- Carrier-Polymorphic Operational Model & Concrete Joint Witnesses (0 sorry)
-- ============================================================================

/-- Carrier-polymorphic operational bundle mirroring EVERY live `grep_regex`
contract family (`LineTerminator`, `Match`, `ByteSet`, 3-regime `Span`,
`Find`+`HalfMatch` with raw/spanned equivalence, provenance-scoped `Captures`
with separate `capturesLen`/`allGroupLen`, `FindIter` bound to shared
`iterMatches` + `foldFindMatches`, all 5 logging hooks, and build/ban/error
pipeline). -/
structure GrOps where
  LT : Type
  BS : Type
  M : Type
  Re : Type
  Caps : Type
  It : Type
  Hir : Type
  SeqT : Type
  -- LineTerminator ops
  ltByte : U8 → Result LT
  ltCrlf : Result LT
  ltIsCrlf : LT → Result Bool
  ltAsByte : LT → Result U8
  ltClone : LT → Result LT
  -- Match & ByteSet ops
  matchNew : Usize → Usize → Result M
  matchView : M → Option (Usize × Usize)
  bsFull : Result BS
  bsRemove : BS → U8 → Result BS
  bsRemoveAll : BS → U8 → U8 → Result BS
  bsContains : BS → U8 → Bool
  -- 3-regime Span op on representable lengths (`len ≤ isizeMaxNat`)
  spanCheck : Nat → Nat → Result (Option Nat)
  -- Search / HalfMatch / Captures / FindIter ops & semantic views
  reachable : Re → Prop
  schemaOf : Re → GroupSchema
  fullCaps : Re → Caps → Prop
  firstMatch : Re → List U8 → Nat → Option (Nat × Nat)
  halfMatch : Re → List U8 → Nat → Option Nat
  rawHalfMatch : Re → List U8 → Option Nat
  capsSlots : Re → List U8 → Nat → Nat → Option (Nat × Nat)
  iterMatches : Re → List U8 → List (Usize × Usize)
  createCaps : Re → Result Caps
  capsLen : Re → Result Usize
  capsAllLen : Caps → Result Usize
  capsIndex : Re → List U8 → Result (Option Usize)
  capsIsMatch : Caps → Result Bool
  capsGet : Caps → Usize → Result (Option (Usize × Usize))
  searchCaps : Re → List U8 → Nat → Caps → Result Caps
  findIter : Re → List U8 → Result It
  remOf : It → List (Usize × Usize)
  iterNext : It → Result (Option (Usize × Usize) × It)
  -- All 5 diagnostic logging hooks
  logFixed : Usize → Result Unit
  logTraceMsg : U8 → Result Unit
  logTraceSeq : Bool → SeqT → Result Unit
  logFastLine : Hir → Result Unit
  logFinalRegex : Hir → Result Unit

/-- Joint validity predicate requiring every live operational family in `ops`
to satisfy its exact behavioral contract simultaneously. -/
def GrOpsValid (ops : GrOps) : Prop :=
  -- 1. LineTerminator (byte vs CRLF, clone)
  (∀ b : U8, ops.ltByte b ⦃ (lt : ops.LT) =>
    ops.ltIsCrlf lt ⦃ (c : Bool) => c = false ⦄ ∧
    ops.ltAsByte lt ⦃ (b' : U8) => b' = b ⦄ ⦄) ∧
  (ops.ltCrlf ⦃ (lt : ops.LT) =>
    ops.ltIsCrlf lt ⦃ (c : Bool) => c = true ⦄ ∧
    ops.ltAsByte lt ⦃ (b' : U8) => b' = 10#u8 ⦄ ⦄) ∧
  (∀ lt : ops.LT, ops.ltClone lt ⦃ (lt' : ops.LT) => lt' = lt ⦄) ∧
  -- 2. Match::new with observable endpoints
  (∀ lo hi : Usize, lo.val ≤ hi.val →
    ops.matchNew lo hi ⦃ (m : ops.M) => ops.matchView m = some (lo, hi) ⦄) ∧
  -- 3. ByteSet membership semantics
  (ops.bsFull ⦃ (bs : ops.BS) => ∀ b : U8, ops.bsContains bs b = true ⦄) ∧
  (∀ bs b, ops.bsRemove bs b ⦃ (bs' : ops.BS) =>
    ∀ x, ops.bsContains bs' x = (if x = b then false else ops.bsContains bs x) ⦄) ∧
  (∀ bs lo hi, ops.bsRemoveAll bs lo hi ⦃ (bs' : ops.BS) =>
    ∀ x, ops.bsContains bs' x =
      (if lo.val ≤ x.val ∧ x.val ≤ hi.val then false else ops.bsContains bs x) ⦄) ∧
  -- 4. 3-regime Span law on representable lengths (including isizeMaxNat boundary)
  (∀ lo hi : Nat, hi ≤ isizeMaxNat → lo ≤ hi →
    ops.spanCheck lo hi ⦃ (r : Option Nat) => r = some (hi - lo) ⦄) ∧
  (∀ hi : Nat, hi ≤ isizeMaxNat →
    ops.spanCheck (hi + 1) hi ⦃ (r : Option Nat) => r = none ⦄) ∧
  (∀ lo hi : Nat, hi ≤ isizeMaxNat → hi + 1 < lo →
    ops.spanCheck lo hi = fail .panic) ∧
  -- 5. Find + HalfMatch + Raw HalfMatch coherence
  (∀ re bs atPos,
    (atPos > bs.length → ops.firstMatch re bs atPos = none ∧ ops.halfMatch re bs atPos = none) ∧
    ((ops.halfMatch re bs atPos).isSome ↔ (ops.firstMatch re bs atPos).isSome) ∧
    (∀ lo hi, ops.firstMatch re bs atPos = some (lo, hi) →
      atPos ≤ lo ∧ lo ≤ hi ∧ hi ≤ bs.length) ∧
    (∀ off, ops.halfMatch re bs atPos = some off → atPos ≤ off ∧ off ≤ bs.length) ∧
    (ops.rawHalfMatch re bs = ops.halfMatch re bs 0)) ∧
  -- 6. Provenance-scoped Captures (separate capturesLen / allGroupLen, participating subgroups)
  (∀ re, ops.reachable re →
    ops.capsLen re ⦃ (n : Usize) => n.val = (ops.schemaOf re).capturesLen ⦄ ∧
    (∀ nm, ops.capsIndex re nm ⦃ (o : Option Usize) =>
      match (ops.schemaOf re).namedIndex nm, o with
      | none, none => True
      | some idxN, some idx => idx.val = idxN
      | _, _ => False ⦄) ∧
    ops.createCaps re ⦃ (c : ops.Caps) =>
      ops.fullCaps re c ∧
      ops.capsAllLen c ⦃ (n : Usize) => n.val = (ops.schemaOf re).allGroupLen ⦄ ∧
      ops.capsIsMatch c ⦃ (b : Bool) => b = false ⦄ ∧
      ∀ i : Usize, ops.capsGet c i ⦃ (o : Option (Usize × Usize)) => o = none ⦄ ⦄) ∧
  (∀ re bs atPos c, ops.reachable re → ops.fullCaps re c →
    bs.length ≤ isizeMaxNat → atPos ≤ bs.length + 1 →
    ops.searchCaps re bs atPos c ⦃ (c' : ops.Caps) =>
      ops.fullCaps re c' ∧
      match ops.firstMatch re bs atPos with
      | none => ops.capsIsMatch c' ⦃ (b : Bool) => b = false ⦄ ∧
                ops.capsGet c' 0#usize ⦃ (o : Option (Usize × Usize)) => o = none ⦄
      | some (lo, hi) =>
        ops.capsIsMatch c' ⦃ (b : Bool) => b = true ⦄ ∧
        (∀ i : Usize, ops.capsGet c' i ⦃ (o : Option (Usize × Usize)) =>
          match ops.capsSlots re bs atPos i.val, o with
          | none, none => True
          | some (sN, eN), some (s, e) =>
            s.val = sN ∧ e.val = eN ∧
            i.val < (ops.schemaOf re).allGroupLen ∧ lo ≤ sN ∧ sN ≤ eN ∧ eN ≤ hi
          | _, _ => False ⦄) ⦄) ∧
  -- 7. FindIter exact sequence correspondence + non-overlapping validity
  FindIterModel ops.It (Usize × Usize) ops.remOf ops.iterNext ∧
  (∀ re bs, bs.length ≤ isizeMaxNat →
    ValidNonOverlappingMatches bs.length (ops.iterMatches re bs) ∧
    ops.findIter re bs ⦃ (it : ops.It) => ops.remOf it = ops.iterMatches re bs ⦄) ∧
  -- 8. All 5 logging hooks together
  LogHookReturns ops.logFixed ∧ LogHookReturns ops.logTraceMsg ∧
  (∀ b : Bool, LogHookReturns (ops.logTraceSeq b)) ∧
  LogHookReturns ops.logFastLine ∧ LogHookReturns ops.logFinalRegex

/-- Concrete regex carrier realizing:
- `sparseB`: models `(a){0}(?P<x>b)` (`capturesLen = 2`, `allGroupLen = 3`,
  `namedIndex "x" = some 2`), matching byte `'b'` (`98#u8`) at offset 0;
- `emptyRegex`: unreachable zero-pattern engine regex (excluded from `reachable`). -/
inductive ConcreteRe where
  | sparseB
  | emptyRegex
  deriving DecidableEq

/-- Concrete capture buffer carrier distinguishing full buffers created for a
regex (`full owner isMatch slots`) from `Captures::empty` (`emptyNoOffsets`,
which has `is_match = true` and no offsets, excluded from `fullCaps`). -/
inductive ConcreteCaps where
  | full (owner : ConcreteRe) (matched : Bool) (slots : Nat → Option (Usize × Usize))
  | emptyNoOffsets

/-- Concrete group schema for `(a){0}(?P<x>b)`: `capturesLen = 2`,
`allGroupLen = 3`, `"x" ↦ some 2` (`2 = capturesLen < allGroupLen = 3`). -/
@[reducible]
def sparseBSchema : GroupSchema :=
  { capturesLen := 2
    allGroupLen := 3
    namedIndex := fun nm => if nm = [120#u8] then some 2 else none
    capturesLen_pos := by scalar_tac
    capturesLen_le_all := by scalar_tac
    namedIndex_lt := by
      intro nm idx h
      by_cases hnm : nm = [120#u8]
      · simp [hnm] at h; subst h; scalar_tac
      · simp [hnm] at h }

/-- Concrete `GrOps` witness simultaneously realizing all 8 operational
families, using `AeneasCommon.listNext` for `FindIter`. -/
@[reducible]
def mkGrConcreteOps : GrOps :=
  { LT := Bool × U8
    BS := U8 → Bool
    M := Usize × Usize
    Re := ConcreteRe
    Caps := ConcreteCaps
    It := List (Usize × Usize)
    Hir := Unit
    SeqT := Unit
    ltByte := fun b => ok (false, b)
    ltCrlf := ok (true, 10#u8)
    ltIsCrlf := fun lt => ok lt.1
    ltAsByte := fun lt => ok lt.2
    ltClone := fun lt => ok lt
    matchNew := fun lo hi => ok (lo, hi)
    matchView := fun m => some m
    bsFull := ok (fun _ => true)
    bsRemove := fun bs b => ok (fun x => if x = b then false else bs x)
    bsRemoveAll := fun bs lo hi =>
      ok (fun x => if lo.val ≤ x.val ∧ x.val ≤ hi.val then false else bs x)
    bsContains := fun bs b => bs b
    spanCheck := fun lo hi =>
      if lo ≤ hi then ok (some (hi - lo))
      else if lo = hi + 1 then ok none
      else fail .panic
    reachable := fun re => re = .sparseB
    schemaOf := fun _ => sparseBSchema
    fullCaps := fun re c =>
      re = .sparseB ∧ ∃ m s, c = .full .sparseB m s
    firstMatch := fun re bs atPos =>
      match re with
      | .sparseB =>
        if atPos = 0 ∧ bs = [98#u8] then some (0, 1) else none
      | .emptyRegex => none
    halfMatch := fun re bs atPos =>
      match re with
      | .sparseB =>
        if atPos = 0 ∧ bs = [98#u8] then some 1 else none
      | .emptyRegex => none
    rawHalfMatch := fun re bs =>
      match re with
      | .sparseB =>
        if bs = [98#u8] then some 1 else none
      | .emptyRegex => none
    capsSlots := fun re bs atPos i =>
      match re with
      | .sparseB =>
        if atPos = 0 ∧ bs = [98#u8] then
          if i = 0 ∨ i = 2 then some (0, 1) else none
        else none
      | .emptyRegex => none
    iterMatches := fun re bs =>
      match re with
      | .sparseB =>
        if bs = [98#u8] then [(0#usize, 1#usize)] else []
      | .emptyRegex => []
    createCaps := fun re => ok (.full re false (fun _ => none))
    capsLen := fun _ => ok 2#usize
    capsAllLen := fun _ => ok 3#usize
    capsIndex := fun _ nm => ok (if nm = [120#u8] then some 2#usize else none)
    capsIsMatch := fun c =>
      match c with
      | .full _ m _ => ok m
      | .emptyNoOffsets => ok true
    capsGet := fun c i =>
      match c with
      | .full _ _ s => ok (s i.val)
      | .emptyNoOffsets => ok none
    searchCaps := fun re bs atPos _ =>
      match re with
      | .sparseB =>
        if atPos = 0 ∧ bs = [98#u8] then
          ok (.full .sparseB true (fun i =>
            if i = 0 ∨ i = 2 then some (0#usize, 1#usize) else none))
        else
          ok (.full .sparseB false (fun _ => none))
      | .emptyRegex => ok (.full .emptyRegex false (fun _ => none))
    findIter := fun re bs =>
      match re with
      | .sparseB => ok (if bs = [98#u8] then [(0#usize, 1#usize)] else [])
      | .emptyRegex => ok []
    remOf := fun it => it
    iterNext := listNext
    logFixed := fun _ => ok ()
    logTraceMsg := fun _ => ok ()
    logTraceSeq := fun _ _ => ok ()
    logFastLine := fun _ => ok ()
    logFinalRegex := fun _ => ok () }

/-- 0-`sorry` joint returning witness proving `mkGrConcreteOps` satisfies all
8 operational contract families simultaneously, plus concrete regressions for:
(a) sparse-group `(a){0}(?P<x>b)` (`capturesLen = 2`, `allGroupLen = 3`,
    `capture_index "x" = some 2`, `search_captures` populating slots `0` and
    `2`, leaving slot `1 = none`);
(b) `Captures::empty` (`emptyNoOffsets`) excluded from `fullCaps`;
(c) `isizeMaxNat` upper span boundary (`spanCheck (isizeMaxNat + 1) isizeMaxNat`);
(d) `foldFindMatches` (empty, early `Ok false` stop, `Err 7` propagation);
(e) all 4 `ErrorKind` variants with genuine single-character `NotAllowed "\n"`. -/
theorem mkGrConcreteOps_valid : GrOpsValid mkGrConcreteOps := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; simp
  · simp
  · intro lt; simp
  · intro lo hi _; simp
  · simp
  · intro bs b; simp
  · intro bs lo hi; simp
  · intro lo hi _ hle; simp [hle]
  · intro hi _
    have hnot : ¬ (hi + 1 ≤ hi) := by scalar_tac
    simp [hnot]
  · intro lo hi _ hgt
    have h1 : ¬ (lo ≤ hi) := by scalar_tac
    have h2 : ¬ (lo = hi + 1) := by scalar_tac
    simp [h1, h2]
  · intro re bs atPos
    cases re with
    | sparseB =>
      by_cases h : atPos = 0 ∧ bs = [98#u8]
      · rcases h with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hgt; simp at hgt
        · simp
        · intro lo hi hm
          simp at hm
          rcases hm with ⟨rfl, rfl⟩
          simp
        · intro off hm
          simp at hm
          subst hm; simp
        · simp
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro _; simp [h]
        · simp [h]
        · intro lo hi hm; simp [h] at hm
        · intro off hm; simp [h] at hm
        · by_cases hbs : bs = [98#u8] <;> simp [hbs]
    | emptyRegex =>
      refine ⟨fun _ => ⟨rfl, rfl⟩, by simp,
        fun _ _ hm => by simp at hm,
        fun _ hm => by simp at hm,
        by simp⟩
  · intro re hreach
    simp only at hreach
    subst hreach
    refine ⟨by simp, ?_, ?_⟩
    · intro nm
      by_cases hnm : nm = [120#u8] <;> simp [hnm]
    · simp
  · intro re bs atPos c hreach _ _ _
    simp only at hreach
    subst hreach
    by_cases h : atPos = 0 ∧ bs = [98#u8]
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      simp
      intro i
      by_cases hi : i.val = 0 ∨ i.val = 2
      · simp only [hi, ↓reduceIte]
        simp
        rcases hi with h0 | h2
        · simp [h0]
        · simp [h2]
      · simp [hi]
    · simp [h]
  · exact listNext_satisfies_findIterModel (Usize × Usize)
  · intro re bs _
    cases re with
    | sparseB =>
      by_cases hbs : bs = [98#u8]
      · subst hbs
        refine ⟨?_, by simp⟩
        simp [ValidNonOverlappingMatches, validIterMatchesFrom]
      · refine ⟨?_, by simp [hbs]⟩
        simp [hbs, ValidNonOverlappingMatches, validIterMatchesFrom]
    | emptyRegex =>
      exact ⟨by simp [ValidNonOverlappingMatches, validIterMatchesFrom], by simp⟩
  · intro _; simp
  · intro _; simp
  · intro _ _; simp
  · intro _; simp
  · intro _; simp

/-- Concrete pure decision model simulating `is_fixed_strings` and the
pre-`ban::check` prefix for regression testing of:
- `AR-0002` terminator-only branch-switch (`fixed_strings=true`,
  `line_terminator=Some('a')`, `nest_limit=0`, `ban=Some(128)`, `pat="a"`):
  original config forces parser path -> `(?:a)` exceeds `nest_limit = 0` ->
  returns `Err Regex` BEFORE reaching `ban::check`;
- `AR-0005` empty pattern slice with `case_insensitive`/`case_smart` vs default;
- `AR-0006` direct literal path bypassing `ban` and absent non-ASCII terminator;
- `AR-0013` literal shortcut on `"a b"` under `ignore_whitespace = true`. -/
inductive SimPrefixOutcome where
  | directLiteral (pats : List String)
  | parseErr (msg : String)
  | reachesBan (nonAsciiBan : Bool)
  deriving DecidableEq

/-- Pure model of `is_fixed_strings` + `hirParseTranslatePrefix` on ASCII inputs. -/
def simCompilePrefix (caseInsensitive caseSmart fixedStrings _ignoreWs : Bool)
    (lineTerm ban : Option U8) (nestLimit : Nat) (pats : List String) :
    SimPrefixOutcome :=
  let hasMeta (s : String) : Bool :=
    s.toList.any (fun c => c == '(' || c == ')' || c == '[' || c == ']' || c == '*' || c == '?')
  let hasTerm (tb : U8) (s : String) : Bool :=
    (stringUtf8Bytes s).any (fun b => b == tb)
  let fixedPath : Bool :=
    if caseInsensitive || caseSmart then false
    else if fixedStrings then
      match lineTerm with
      | none => true
      | some tb => !pats.any (hasTerm tb)
    else
      !pats.any (fun p =>
        hasMeta p || match lineTerm with | none => false | some tb => hasTerm tb p)
  if fixedPath then .directLiteral pats
  else
    -- On parser path, every non-empty pattern is wrapped in `(?:...)` (nesting depth ≥ 1)
    let needsGroup := !pats.isEmpty
    let badSyntax := pats.any (fun p => p == "(")
    if badSyntax then .parseErr "unclosed group"
    else if needsGroup && nestLimit == 0 then .parseErr "nest limit exceeded"
    else
      match ban with
      | some b => .reachesBan (!isAsciiByte b)
      | none => .reachesBan false

open core.result in
/-- Concrete 0-`sorry` regression suite verifying:
1. Sparse group `(a){0}(?P<x>b)` (`capturesLen=2`, `allGroupLen=3`, `"x"↦2`,
   compatible search mutation, `emptyNoOffsets` excluded from `fullCaps`);
2. `isizeMaxNat` upper span boundary (`spanCheck (isizeMaxNat + 1) isizeMaxNat = ok none`);
3. `AR-0002` terminator-only branch-switch, malformed-pattern earlier error,
   direct-path bypass, and genuinely reached non-ASCII ban assertion;
4. `AR-0004` all 4 `ErrorKind` variants with genuine single-character `NotAllowed "\n"`;
5. `AR-0005` empty pattern slice with `case_insensitive`/`case_smart` vs default;
6. `AR-0006` direct literal bypass of ban and absent non-ASCII terminator;
7. `AR-0013` literal shortcut on `"a b"` regardless of `ignore_whitespace`;
8. `foldFindMatches` (empty, early stop, error propagation). -/
theorem grep_regex_regressions (lt10 lt128 : LineTerminator)
    (hc10 : lineTermIsCrlf lt10 = some false) (hb10 : lineTermByte lt10 = some 10#u8)
    (hc128 : lineTermIsCrlf lt128 = some false) (hb128 : lineTermByte lt128 = some 128#u8) :
    -- 1. Sparse group `(a){0}(?P<x>b)` + `Captures::empty` exclusion
    (mkGrConcreteOps.capsLen .sparseB = ok 2#usize) ∧
    (mkGrConcreteOps.capsIndex .sparseB [120#u8] = ok (some 2#usize)) ∧
    (mkGrConcreteOps.capsAllLen (.full .sparseB false (fun _ => none)) = ok 3#usize) ∧
    (¬ mkGrConcreteOps.fullCaps .sparseB .emptyNoOffsets) ∧
    -- 2. Upper span boundary at `isizeMaxNat`
    (mkGrConcreteOps.spanCheck (isizeMaxNat + 1) isizeMaxNat = ok none) ∧
    -- 3. `AR-0002` terminator-only branch-switch, malformed error, direct bypass, reached ban
    (simCompilePrefix false false true false (some 97#u8) (some 128#u8) 0 ["a"] =
      .parseErr "nest limit exceeded") ∧
    (simCompilePrefix false false false false none (some 128#u8) 250 ["("] =
      .parseErr "unclosed group") ∧
    (simCompilePrefix false false true false none (some 128#u8) 0 ["a"] =
      .directLiteral ["a"]) ∧
    (simCompilePrefix true false false false none (some 128#u8) 250 ["a"] =
      .reachesBan true) ∧
    -- 4. `AR-0004` genuine single-character `NotAllowed "\n"` + all 4 `ErrorKind` variants
    regexBuildErrorValid defaultRegexConfig false { kind := .Regex "syntax" } ∧
    regexBuildErrorValid { defaultRegexConfig with line_terminator := some lt10 } false
      { kind := .NotAllowed (String.singleton (Char.ofNat 10)) } ∧
    regexBuildErrorValid { defaultRegexConfig with line_terminator := some lt128 } false
      { kind := .InvalidLineTerminator 128#u8 } ∧
    regexBuildErrorValid { defaultRegexConfig with ban := some 0#u8 } false
      { kind := .Banned 0#u8 } ∧
    -- 5. `AR-0005` empty pattern set under case-insensitive/smart-case vs default
    (simCompilePrefix false false false false none none 250 [] = .directLiteral []) ∧
    (simCompilePrefix true false false false none none 250 [] = .reachesBan false) ∧
    (simCompilePrefix false true false false none none 250 [] = .reachesBan false) ∧
    -- 6. `AR-0006` direct literal bypass of ban and absent non-ASCII terminator
    (simCompilePrefix false false true false (some 128#u8) (some 97#u8) 250 ["a"] =
      .directLiteral ["a"]) ∧
    -- 7. `AR-0013` literal shortcut on `"a b"` with `ignore_whitespace = true`
    (simCompilePrefix false false false true none none 250 ["a b"] =
      .directLiteral ["a b"]) ∧
    -- 8. `foldFindMatches` (empty, early stop, error propagation)
    (foldFindMatches (E := Nat) (fun (n : Nat) (_ : Nat) => (Result.Ok true, n + 1)) [] 0 =
      (Result.Ok (), 0)) ∧
    (foldFindMatches (E := Nat) (fun (n : Nat) (x : Nat) =>
      if x = 2 then (Result.Ok false, n + 1) else (Result.Ok true, n + 1))
      [1, 2, 3] 0 = (Result.Ok (), 2)) ∧
    (foldFindMatches (E := Nat) (fun (n : Nat) (x : Nat) =>
      if x = 2 then (Result.Err 7, n) else (Result.Ok true, n + 1))
      [1, 2, 3] 0 = (Result.Err 7, 1)) := by
  refine ⟨rfl, by simp, rfl, ?_, ?_, by decide, by decide, by decide, by decide,
    trivial, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl⟩
  · rintro ⟨_, m, s, h⟩; cases h
  · have hnot : ¬ (isizeMaxNat + 1 ≤ isizeMaxNat) := by scalar_tac
    simp [hnot]
  · exact ⟨rfl, lt10, false, 10#u8, rfl, hc10, hb10, by decide, rfl⟩
  · exact ⟨rfl, by decide, lt128, rfl, hc128, hb128⟩
  · exact ⟨rfl, by decide, rfl⟩

end Specs.Defs.GrepRegex
end
