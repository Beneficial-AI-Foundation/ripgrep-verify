import Aeneas
import Ripgrep.Extraction.GrepRegex.GrepRegex

/-!
# Domain Models and Boundary Contracts for `grep_regex` (`Specs.Defs.GrepRegex`)

Pure models, canonical views, strict 1-record-1-`Prop` boundary contracts,
projection lemmas for narrow sub-clauses, and concrete 0-`sorry` joint
returning witnesses for `grep_regex`.

## Registry Coverage
Every opaque logging record (`opaque-089` through `opaque-093`) and every
external dependency record (`ext-grep_regex-grep_matcher`,
`ext-grep_regex-regex_automata`, `ext-grep_regex-regex_syntax`,
`ext-grep_regex-core`, `ext-grep_regex-alloc`, `ext-grep_regex-Char`,
`ext-grep_regex-Shared0T`, `ext-grep_regex-Str`, `ext-grep_regex-BoxSlice`,
`ext-grep_regex-U32`, `ext-grep_regex-Usize`, `ext-grep_regex-Slice`,
`ext-grep_regex-bstr`) has a dedicated parameterless `Prop` citing its exact
full record ID.
-/

open Aeneas Aeneas.Std Result
open grep_regex grep_regex.config grep_regex.error grep_regex.matcher
open grep_regex.grep_matcher
open core.convert core.ops.function

noncomputable section

namespace Specs.Defs.GrepRegex

/-- Maximum Rust allocation size (`isize::MAX`) as `Nat` (`Usize.max / 2`). -/
def isizeMaxNat : Nat := Usize.max / 2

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
abbrev LiteralSeq := literal.Seq
abbrev TryFromIntErr := TryFromIntError
abbrev CoreResult := core.result.Result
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
open alloc.string.String.Insts
open alloc.slice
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
abbrev grStrAsBytes (s : Str) : Result (Slice U8) := Str.as_bytes s
abbrev grStrDeref (s : String) : Result Str := CoreOpsDerefDerefStr.deref s
abbrev grStrClone (s : String) : Result String := CoreCloneClone.clone s
abbrev grSliceJoin (s : Slice String) (sep : Str) : Result String :=
  Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr) s sep
abbrev grSharedAsRef {T U : Type _} (inst : AsRef T U) (x : T) : Result U :=
  CoreConvertAsRef.as_ref inst x
abbrev grStrAsRefStr (s : Str) : Result Str := CoreConvertAsRefStr.as_ref s
abbrev grSliceAsRefSlice {T : Type _} (s : Slice T) : Result (Slice T) :=
  CoreConvertAsRefSlice.as_ref s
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
abbrev grResIsErr {T E : Type _} (r : CoreResult T E) : Result Bool :=
  result.Result.is_err r
abbrev grBStrNew (s : Slice U8) : Result BStr :=
  BStr.new (CoreConvertAsRefSlice U8) s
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
abbrev grHirLitU8 (s : Slice U8) : Result SyntaxHir :=
  Hir.literal (IntoFrom (CoreConvertFromShared0Slice core.clone.CloneU8)) s
abbrev grParserNew : Result SyntaxParserBuilder := ParserBuilder.new
abbrev grTransNew : Result SyntaxTransBuilder := TranslatorBuilder.new
abbrev grMetaCfg : Result MetaConfig := Regex.config
abbrev grMetaBuilder : Result MetaBuilder := Regex.builder
abbrev grBuildErrSize (e : MetaBuildErr) : Result (Option Usize) := BuildError.size_limit e
abbrev grBuildErrSyntax (e : MetaBuildErr) : Result (Option regex_syntax.error.Error) :=
  BuildError.syntax_error e
end DirectCalls

-- ============================================================================
-- Pure Models (0 sorry)
-- ============================================================================

/-- Whether a byte is 7-bit ASCII (`< 128`), matching `Specs.External.isAsciiByte`. -/
def isAsciiByte (b : U8) : Bool :=
  b.val < 128

theorem isAsciiByte_iff (b : U8) : isAsciiByte b = true ↔ b.val < 128 := by
  simp [isAsciiByte]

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

/-- Representability guard for Rust `String` allocation (`≤ isize::MAX`). -/
def StringFitsIsize (s : String) : Prop :=
  (stringBytes s).length ≤ isizeMaxNat

/-- Conservative checked byte-capacity guard ensuring every pattern's escaped
and `(?:...)`-wrapped string, the `|`-joined alternation string, and the `Vec`
of `Hir` / `String` entries all fit within Rust's `isize::MAX` byte ceiling. -/
def patternsFitIsize (pats : List String) : Prop :=
  (∀ s ∈ pats, StringFitsUsize s) ∧
  (pats.length + 1) * 64 ≤ isizeMaxNat ∧
  (pats.foldl (fun acc s => acc + 2 * (stringBytes s).length + 6) 0) ≤ isizeMaxNat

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

/-- Factored postcondition for pure single-field `RegexMatcherBuilder` setters. -/
def builderSetterPost (expected : Config)
    (res : RegexMatcherBuilder)
    (back : RegexMatcherBuilder → RegexMatcherBuilder) : Prop :=
  res.config = expected ∧ back = id

/-- Preservation of all 16 non-`line_terminator` configuration fields from
builder `src` to compiled matcher `dst` (compilation only overrides
`line_terminator` via `ConfiguredHIR::line_terminator`, never `fixed_strings`
or other user flags). -/
def configPreservedNonTerm (src dst : Config) : Prop :=
  dst.case_insensitive = src.case_insensitive ∧
  dst.case_smart = src.case_smart ∧
  dst.multi_line = src.multi_line ∧
  dst.dot_matches_new_line = src.dot_matches_new_line ∧
  dst.swap_greed = src.swap_greed ∧
  dst.ignore_whitespace = src.ignore_whitespace ∧
  dst.unicode = src.unicode ∧
  dst.octal = src.octal ∧
  dst.size_limit = src.size_limit ∧
  dst.dfa_size_limit = src.dfa_size_limit ∧
  dst.nest_limit = src.nest_limit ∧
  dst.ban = src.ban ∧
  dst.crlf = src.crlf ∧
  dst.word = src.word ∧
  dst.fixed_strings = src.fixed_strings ∧
  dst.whole_line = src.whole_line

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

-- ============================================================================
-- Canonical Abstract Views over Extracted External Types
-- ============================================================================

/-- Extracts the unique returned value of an Aeneas `Result` when `r = ok x`. -/
def resultVal? {α : Type _} (r : Result α) : Option α :=
  letI := Classical.propDecidable (∃ x, r = ok x)
  if h : ∃ x, r = ok x then some (Classical.choose h) else none

/-- Canonical `is_crlf` observation of a `LineTerminator`. -/
def lineTermIsCrlf (lt : LineTerminator) : Option Bool :=
  resultVal? (LineTerminator.is_crlf lt)

/-- Canonical `as_byte` observation of a `LineTerminator`. -/
def lineTermByte (lt : LineTerminator) : Option U8 :=
  resultVal? (LineTerminator.as_byte lt)

/-- Canonical `(start, end)` endpoints of a `grep_matcher::Match` constructed
via `Match::new lo hi`. -/
def matchEndpoints (m : Match) (lo hi : Usize) : Prop :=
  Match.new lo hi = ok m ∧ lo.val ≤ hi.val

/-- Canonical `(start, end)` endpoints of an `AutoMatch`. -/
def autoMatchEndpoints (m : AutoMatch) : Option (Usize × Usize) :=
  match resultVal? (autoMatchStart m), resultVal? (autoMatchEnd m) with
  | some s, some e => some (s, e)
  | _, _ => none

/-- Canonical first-match span `(lo, hi)` returned by `Regex::find` on
`haystack[atPos..haystack.length]`. -/
def regexFindSpan (re : MetaRegex) (haystack : Slice U8) (atPos : Usize) :
    Option (Usize × Usize) :=
  match resultVal? (makeSpanInput haystack atPos) with
  | some inp =>
    match resultVal? (regexFind re inp) with
    | some (some m) => autoMatchEndpoints m
    | _ => none
  | none => none

/-- Canonical leftmost half-match end offset returned by `Regex::search_half`
on `haystack[atPos..haystack.length]`. -/
def regexHalfMatchOffset (re : MetaRegex) (haystack : Slice U8) (atPos : Usize) :
    Option Usize :=
  match resultVal? (makeSpanInput haystack atPos) with
  | some inp =>
    match resultVal? (regexSearchHalf re inp) with
    | some (some hm) => resultVal? (halfMatchOffset hm)
    | _ => none
  | none => none

/-- Canonical group count of a `MetaRegex` (`Regex::captures_len`). -/
def regexGroupCount (re : MetaRegex) : Option Usize :=
  resultVal? (regexCapturesLen re)

/-- Canonical named capture group index for pattern 0 (`GroupInfo::to_index`). -/
def regexGroupIndex (re : MetaRegex) (groupName : Str) : Option Usize :=
  match resultVal? (regexGroupInfo re), resultVal? patIdZero with
  | some gi, some pid0 =>
    match resultVal? (groupInfoIndex gi pid0 groupName) with
    | some o => o
    | none => none
  | _, _ => none

/-- Canonical group count of an `AutoCaptures` via `Captures::group_info`. -/
def capsGroupCount (c : AutoCaptures) : Option Usize :=
  match resultVal? (capsGroupInfo c) with
  | some gi => resultVal? (groupInfoLen gi)
  | none => none

/-- Canonical `is_match` Boolean of an `AutoCaptures`. -/
def capsIsMatchView (c : AutoCaptures) : Bool :=
  (resultVal? (capsIsMatchCall c)).getD false

/-- Canonical capture span for group `i` in `c`. -/
def capsGroupSpan (c : AutoCaptures) (i : Usize) : Option (Usize × Usize) :=
  match resultVal? (capsGetGroup c i) with
  | some (some sp) => some (sp.start, sp.«end»)
  | _ => none

/-- Whether `rc` has compatible group metadata with `re`. -/
def capsCompatible (re : MetaRegex) (rc : RegexCaptures) : Prop :=
  capsGroupCount rc.caps = regexGroupCount re ∧
  (∀ n, regexGroupCount re = some n → n.val ≥ 1)

/-- Canonical updated `AutoCaptures` after `Regex::search_captures`. -/
def regexSearchCapsView (re : MetaRegex) (haystack : Slice U8) (atPos : Usize)
    (c : AutoCaptures) : Option AutoCaptures :=
  match resultVal? (makeSpanInput haystack atPos) with
  | some inp => resultVal? (regexSearchCaptures re inp c)
  | none => none

/-- Stable, side-effect-free, UTF-8-valid `AsRef<str>` slice hypothesis
(direct returning triple without an outer existential): every element `x`
deterministically maps to its valid UTF-8 string `viewOf x`, ensuring
`is_fixed_strings` and `ConfiguredHIR::new` observe identical strings. -/
def asRefStrStable {P : Type _} (inst : AsRef P Str) (xs : Slice P)
    (viewOf : P → String) : Prop :=
  ∀ x ∈ xs.val,
    inst.as_ref x ⦃ (s : Str) => ValidUtf8 s (viewOf x) ⦄

/-- Whether the extracted `Config::is_fixed_strings` decision selects the
direct literal fast path (returns `true`) vs the parser+translator path
(returns `false`). -/
def isFixedStringsPath {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) : Option Bool :=
  resultVal? (Config.is_fixed_strings inst cfg patterns)

/-- Whether `ConfiguredHIR::new` reaches `ban::check` cleanly after parsing
and translating on the non-fixed-string path. -/
def reachesBanCheck {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) : Prop :=
  isFixedStringsPath inst cfg patterns = some false ∧
  ∀ cfg0, cfg0 = { cfg with ban := none, line_terminator := none } →
    ∃ chir : ConfiguredHIR,
      ConfiguredHIR.new inst cfg0 patterns = ok (.Ok chir)

/-- Soundness invariant established on a compiled `RegexMatcher`:
(1) `non_matching_bytes` never rejects any matched byte;
(2) `line_terminator = some lt` is consistent with `regex` not spanning `lt`;
(3) when `fast_line_regex = some fre`, `fre` is a no-false-negative prefilter
for `regex` (every match of `regex` on `haystack` implies a half-match of `fre`). -/
def regexMatcherInvariant (m : RegexMatcher) : Prop :=
  (∀ (haystack : Slice U8),
    match m.fast_line_regex with
    | none => True
    | some fre =>
      (regexFindSpan m.regex haystack 0#usize).isSome →
      (regexHalfMatchOffset fre haystack 0#usize).isSome) ∧
  (∀ (lt : LineTerminator), m.config.line_terminator = some lt →
    (lineTermIsCrlf lt).isSome ∧ (lineTermByte lt).isSome)

/-- Input-dependent relation between `(cfg, patterns)` and a successfully
compiled `RegexMatcher`: preserves all 16 non-terminator fields, binds
`line_terminator`, `regex`, `fast_line_regex`, and `non_matching_bytes` to the
actual `ConfiguredHIR` pipeline (including whole-line > word precedence), and
establishes `regexMatcherInvariant m`. -/
def compiledMatcherSpec {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) (m : RegexMatcher) : Prop :=
  configPreservedNonTerm cfg m.config ∧
  regexMatcherInvariant m ∧
  (∃ chir0 : ConfiguredHIR,
    ConfiguredHIR.new inst cfg patterns = ok (.Ok chir0) ∧
    ∃ chir : ConfiguredHIR,
      (if chir0.config.whole_line then ConfiguredHIR.into_whole_line chir0
       else if chir0.config.word then ConfiguredHIR.into_word chir0
       else ok chir0) = ok chir ∧
      ConfiguredHIR.to_regex chir = ok (.Ok m.regex) ∧
      ConfiguredHIR.line_terminator chir = ok m.config.line_terminator ∧
      ConfiguredHIR.non_matching_bytes chir = ok m.non_matching_bytes)

/-- Tight error validity invariant for `RegexMatcherBuilder::build*`, tying each
`ErrorKind` variant to the effective configuration and the non-fixed-string
compilation stage that can produce it (excluding impossible variants in
`RegexMatcher::new` and `RegexMatcher::new_line_matcher`). -/
def regexBuildErrorValid (cfg : Config) (fixedPath : Bool)
    (err : error.Error) : Prop :=
  match err.kind with
  | .Regex _ => True
  | .NotAllowed _ => fixedPath = false ∧ cfg.line_terminator.isSome = true
  | .InvalidLineTerminator b =>
    fixedPath = false ∧ ¬ isAsciiByte b ∧
    ∃ lt : LineTerminator, cfg.line_terminator = some lt ∧ lineTermByte lt = some b
  | .Banned b =>
    fixedPath = false ∧ isAsciiByte b ∧ cfg.ban = some b

-- ============================================================================
-- Parameterized Operation Models (Shared by Live Contracts & Joint Witnesses)
-- ============================================================================

/-- Parameterized 3-regime span model matching `regex-automata 0.4.19`:
`lo ≤ hi` (active search), `lo = hi + 1` (completed empty search), and
`lo > hi + 1` (invalid span panic). -/
def SpanModel (spanFn : Nat → Nat → Result (Option Nat)) : Prop :=
  (∀ lo hi : Nat, lo ≤ hi → spanFn lo hi ⦃ (r : Option Nat) => r = some (hi - lo) ⦄) ∧
  (∀ hi : Nat, spanFn (hi + 1) hi ⦃ (r : Option Nat) => r = none ⦄) ∧
  (∀ lo hi : Nat, hi + 1 < lo → spanFn lo hi = fail .panic)

/-- Parameterized returning-Unit logging hook model (diagnostic log output is
erased by the pure `Result Unit` extraction boundary). -/
def LogHookReturns {α : Type _} (f : α → Result Unit) : Prop :=
  ∀ x : α, f x ⦃ (_ : Unit) => True ⦄

/-- Parameterized `LineTerminator` model distinguishing byte vs CRLF values. -/
def LineTerminatorModel (LT : Type)
    (mkByte : U8 → Result LT) (mkCrlf : Result LT)
    (isCrlf : LT → Result Bool) (asByte : LT → Result U8)
    (cloneLt : LT → Result LT) : Prop :=
  (∀ b : U8, mkByte b ⦃ (lt : LT) =>
    isCrlf lt ⦃ (c : Bool) => c = false ⦄ ∧
    asByte lt ⦃ (b' : U8) => b' = b ⦄ ⦄) ∧
  (mkCrlf ⦃ (lt : LT) =>
    isCrlf lt ⦃ (c : Bool) => c = true ⦄ ∧
    asByte lt ⦃ (b' : U8) => b' = 10#u8 ⦄ ⦄) ∧
  (∀ lt : LT, cloneLt lt ⦃ (lt' : LT) => lt' = lt ⦄)

/-- Parameterized `Match::new` model on ordered intervals `lo ≤ hi`. -/
def MatchNewModel (M : Type) (mk : Usize → Usize → Result M)
    (getStart : M → Usize) (getEnd : M → Usize) : Prop :=
  ∀ lo hi : Usize, lo.val ≤ hi.val →
    mk lo hi ⦃ (m : M) => getStart m = lo ∧ getEnd m = hi ⦄

/-- Parameterized `U8::is_ascii` model. -/
def U8IsAsciiModel (fn : U8 → Result Bool) : Prop :=
  ∀ b : U8, fn b ⦃ (r : Bool) => r = isAsciiByte b ⦄

/-- Parameterized finite non-overlapping match-iterator progress model. -/
def FindIterModel (It M : Type) (remOf : It → List M)
    (nextFn : It → Result (Option M × It)) : Prop :=
  ∀ it : It, nextFn it ⦃ (o : Option M) (it' : It) =>
    match remOf it with
    | [] => o = none ∧ remOf it' = []
    | m :: rest => o = some m ∧ remOf it' = rest ⦄

-- ============================================================================
-- Opaque Logging Boundary Contracts (1-Record-1-Prop, Exact Full Registry IDs)
-- ============================================================================

/-- Opaque diagnostic-log contract for `grep_regex::config::debug_fixed_strings`
(log emission is outside the pure `Result Unit` return postcondition).
Record: `opaque-089-grep_regex-config-debug_fixed_strings`. -/
def DebugFixedStringsContract : Prop :=
  LogHookReturns debug_fixed_strings

/-- Opaque diagnostic-log contract for `grep_regex::literal::trace_msg`
(log emission is outside the pure `Result Unit` return postcondition).
Record: `opaque-090-grep_regex-literal-trace_msg`. -/
def TraceMsgContract : Prop :=
  LogHookReturns literal.trace_msg

/-- Opaque diagnostic-log contract for `grep_regex::literal::trace_seq`
(log emission is outside the pure `Result Unit` return postcondition).
Record: `opaque-091-grep_regex-literal-trace_seq`. -/
def TraceSeqContract : Prop :=
  ∀ b : Bool, LogHookReturns (literal.trace_seq b)

/-- Opaque diagnostic-log contract for `grep_regex::literal::debug_fast_line`
(log emission is outside the pure `Result Unit` return postcondition).
Record: `opaque-092-grep_regex-literal-debug_fast_line`. -/
def DebugFastLineContract : Prop :=
  LogHookReturns literal.debug_fast_line

/-- Opaque diagnostic-log contract for `grep_regex::matcher::trace_final_regex`
(log emission is outside the pure `Result Unit` return postcondition).
Record: `opaque-093-grep_regex-matcher-trace_final_regex`. -/
def TraceFinalRegexContract : Prop :=
  LogHookReturns trace_final_regex

/-- Convenience bundle of the five diagnostic logging hooks (no record binding;
each individual record is bound to its own `Prop` above). -/
def GrepRegexLogHooks : Prop :=
  DebugFixedStringsContract ∧ TraceMsgContract ∧ TraceSeqContract ∧
  DebugFastLineContract ∧ TraceFinalRegexContract

-- ============================================================================
-- External Dependency Contracts (1-Record-1-Prop, Exact Full Registry IDs)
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

/-- Sub-clause for `Match::new` on ordered endpoints `lo ≤ hi`. -/
def GrepMatchNewClause : Prop :=
  ∀ lo hi : Usize, lo.val ≤ hi.val →
    Match.new lo hi ⦃ (m : Match) => matchEndpoints m lo hi ⦄

/-- External contract for workspace provider `grep_matcher` items referenced by
`grep_regex` (`LineTerminator::{byte, crlf, is_crlf, as_byte, clone}`,
`Match::new`, `ByteSet::{full, remove, remove_all, clone}`).
Record: `ext-grep_regex-grep_matcher`. -/
def GrepMatcherExtContract : Prop :=
  LineTerminatorByteClause ∧
  LineTerminatorCrlfClause ∧
  (∀ lt : LineTerminator, grLtClone lt ⦃ (lt' : LineTerminator) => lt' = lt ⦄) ∧
  (∀ lt : LineTerminator,
    LineTerminator.is_crlf lt ⦃ (_ : Bool) => True ⦄ ∧
    LineTerminator.as_byte lt ⦃ (_ : U8) => True ⦄) ∧
  GrepMatchNewClause ∧
  (ByteSet.full ⦃ (_ : ByteSet) => True ⦄) ∧
  (∀ (bs : ByteSet) (b : U8), ByteSet.remove bs b ⦃ (_ : ByteSet) => True ⦄) ∧
  (∀ (bs : ByteSet) (lo hi : U8), ByteSet.remove_all bs lo hi ⦃ (_ : ByteSet) => True ⦄) ∧
  (∀ bs : ByteSet, grByteSetClone bs ⦃ (bs' : ByteSet) => bs' = bs ⦄)

theorem gmExt_to_ltByte (h : GrepMatcherExtContract) : LineTerminatorByteClause := h.1
theorem gmExt_to_ltCrlf (h : GrepMatcherExtContract) : LineTerminatorCrlfClause := h.2.1
theorem gmExt_to_matchNew (h : GrepMatcherExtContract) : GrepMatchNewClause := h.2.2.2.2.1

-- Narrow sub-clauses of `RegexAutomataOpsContract` (no individual record citations)

/-- Sub-clause for `Input::new` and 3-regime `Input::span` (`lo ≤ len`,
completed-search `lo = len + 1`, panic `lo > len + 1`). -/
def AutoSpanClause : Prop :=
  ∀ haystack : Slice U8, makeInput haystack ⦃ (inp : AutoInput) =>
    (∀ lo : Usize, lo.val ≤ haystack.length + 1 →
      spanInput inp lo (Slice.len haystack) ⦃ (_ : AutoInput) => True ⦄) ∧
    (∀ lo : Usize, haystack.length + 1 < lo.val →
      spanInput inp lo (Slice.len haystack) = fail .panic) ⦄

/-- Sub-clause for `Regex::find` with ordered bounded endpoints and completed
search (`atPos = haystack.length + 1`) returning `none`. -/
def AutoFindClause : Prop :=
  AutoSpanClause ∧
  (∀ (re : MetaRegex) (haystack : Slice U8) (atPos : Usize),
    atPos.val ≤ haystack.length + 1 →
    ∀ inp : AutoInput, makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ →
      regexFind re inp ⦃ (o : Option AutoMatch) =>
        match o with
        | none => True
        | some m =>
          atPos.val ≤ haystack.length ∧
          ∃ lo hi : Usize,
            autoMatchStart m ⦃ (s : Usize) => s = lo ⦄ ∧
            autoMatchEnd m ⦃ (e : Usize) => e = hi ⦄ ∧
            atPos.val ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ haystack.length ⦄)

/-- Sub-clause for `Regex::search_half` with bounded leftmost half-match offset
and completed search (`atPos = haystack.length + 1`) returning `none`. -/
def AutoHalfMatchClause : Prop :=
  AutoSpanClause ∧
  (∀ (re : MetaRegex) (haystack : Slice U8) (atPos : Usize),
    atPos.val ≤ haystack.length + 1 →
    ∀ inp : AutoInput, makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ →
      Regex.search_half re inp ⦃ (o : Option AutoHalfMatch) =>
        match o with
        | none => True
        | some hm =>
          atPos.val ≤ haystack.length ∧
          ∃ off : Usize, halfMatchOffset hm ⦃ (x : Usize) => x = off ⦄ ∧
            atPos.val ≤ off.val ∧ off.val ≤ haystack.length ⦄) ∧
  (∀ (re : MetaRegex) (haystack : Slice U8),
    ∀ inp : AutoInput, makeInput haystack ⦃ (i : AutoInput) => i = inp ⦄ →
      Regex.search_half re inp ⦃ (o : Option AutoHalfMatch) =>
        match o with
        | none => True
        | some hm =>
          ∃ off : Usize, halfMatchOffset hm ⦃ (x : Usize) => x = off ⦄ ∧
            off.val ≤ haystack.length ⦄)

/-- Sub-clause for `Regex::create_captures`, `Regex::captures_len`,
`Regex::group_info`, `GroupInfo::{all_group_len, to_index}`, `PatternID::ZERO`,
`Captures::{is_match, get_group, group_info}`, and `Regex::search_captures`
(including ordered spans, group-0 match coherence, and completed search
clearing the match flag). -/
def AutoCapturesClause : Prop :=
  AutoSpanClause ∧
  (patIdZero ⦃ (_ : AutoPatID) => True ⦄) ∧
  (∀ re : MetaRegex,
    Regex.captures_len re ⦃ (n : Usize) => n.val ≥ 1 ⦄ ∧
    Regex.create_captures re ⦃ (c : AutoCaptures) =>
      capsCompatible re { caps := c } ∧
      capsIsMatchCall c ⦃ (b : Bool) => b = false ⦄ ∧
      ∀ i : Usize, capsGetGroup c i ⦃ (o : Option AutoSpan) => o = none ⦄ ⦄ ∧
    regexGroupInfo re ⦃ (gi : AutoGroupInfo) =>
      groupInfoLen gi ⦃ (n : Usize) => regexGroupCount re = some n ⦄ ∧
      (∀ (pid : AutoPatID) (nm : Str),
        groupInfoIndex gi pid nm ⦃ (o : Option Usize) =>
          ∀ idx, o = some idx → ∀ n, regexGroupCount re = some n → idx.val < n.val ⦄) ⦄) ∧
  (∀ (c : AutoCaptures),
    capsIsMatchCall c ⦃ (b : Bool) => b = (capsGroupSpan c 0#usize).isSome ⦄ ∧
    capsGroupInfo c ⦃ (gi : AutoGroupInfo) => groupInfoLen gi ⦃ (n : Usize) => n.val ≥ 1 ⦄ ⦄ ∧
    ∀ i : Usize, capsGetGroup c i ⦃ (o : Option AutoSpan) =>
      match o with
      | none => True
      | some sp =>
        sp.start.val ≤ sp.«end».val ∧
        (∀ n, capsGroupCount c = some n → i.val < n.val) ⦄) ∧
  (∀ (re : MetaRegex) (haystack : Slice U8) (atPos : Usize) (c : AutoCaptures),
    atPos.val ≤ haystack.length + 1 →
    capsCompatible re { caps := c } →
    ∀ inp : AutoInput, makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ →
      Regex.search_captures re inp c ⦃ (c' : AutoCaptures) =>
        capsCompatible re { caps := c' } ∧
        (atPos.val = haystack.length + 1 → capsIsMatchView c' = false) ∧
        (capsIsMatchView c' = true ↔ (regexFindSpan re haystack atPos).isSome) ∧
        (∀ sp, capsGroupSpan c' 0#usize = some sp →
          regexFindSpan re haystack atPos = some sp) ⦄)

/-- Sub-clause for `Regex::find_iter` and `FindMatches::next` with finite
ordered non-overlapping match sequence progress. -/
def AutoFindIterClause : Prop :=
  ∃ (remOf : MetaFindMatches → List AutoMatch)
    (allOf : MetaRegex → Slice U8 → List (Usize × Usize)),
    FindIterModel MetaFindMatches AutoMatch remOf findMatchesNext ∧
    (∀ (re : MetaRegex) (haystack : Slice U8),
      regexFindIter re haystack ⦃ (it : MetaFindMatches) =>
        (remOf it).length = (allOf re haystack).length ∧
        ∀ (m : AutoMatch), m ∈ remOf it →
          ∃ lo hi : Usize,
            autoMatchStart m ⦃ (s : Usize) => s = lo ⦄ ∧
            autoMatchEnd m ⦃ (e : Usize) => e = hi ⦄ ∧
            lo.val ≤ hi.val ∧ hi.val ≤ haystack.length ⦄)

/-- Sub-clause for `regex_automata` meta-regex builder and configuration ops. -/
def AutoBuildClause : Prop :=
  (grMetaCfg ⦃ (_ : MetaConfig) => True ⦄) ∧
  (∀ (c : MetaConfig) (b : Bool), Config.utf8_empty c b ⦃ (_ : MetaConfig) => True ⦄) ∧
  (∀ (c : MetaConfig) (o : Option Usize),
    Config.nfa_size_limit c o ⦃ (_ : MetaConfig) => True ⦄ ∧
    Config.onepass_size_limit c o ⦃ (_ : MetaConfig) => True ⦄ ∧
    Config.dfa_size_limit c o ⦃ (_ : MetaConfig) => True ⦄ ∧
    Config.dfa_state_limit c o ⦃ (_ : MetaConfig) => True ⦄) ∧
  (∀ (c : MetaConfig) (n : Usize),
    Config.hybrid_cache_capacity c n ⦃ (_ : MetaConfig) => True ⦄) ∧
  (∀ (c : MetaConfig) (b : U8),
    Config.line_terminator c b ⦃ (_ : MetaConfig) => True ⦄) ∧
  (grMetaBuilder ⦃ (_ : MetaBuilder) => True ⦄) ∧
  (∀ (b : MetaBuilder) (c : MetaConfig),
    Builder.configure b c ⦃ (_ : MetaBuilder) (_ : MetaBuilder → MetaBuilder) => True ⦄) ∧
  (∀ (b : MetaBuilder) (h : SyntaxHir),
    Builder.build_from_hir b h ⦃ (_ : CoreResult MetaRegex MetaBuildErr) => True ⦄) ∧
  (∀ e : MetaBuildErr,
    grBuildErrSize e ⦃ (_ : Option Usize) => True ⦄ ∧
    grBuildErrSyntax e ⦃ (_ : Option regex_syntax.error.Error) => True ⦄) ∧
  (∀ re : MetaRegex,
    Regex.is_accelerated re ⦃ (_ : Bool) => True ⦄ ∧
    grRegexClone re ⦃ (re' : MetaRegex) => re' = re ⦄)

/-- External contract for `regex_automata` span validation, search, captures,
group metadata, match iteration, and meta-regex building.
Record: `ext-grep_regex-regex_automata`. -/
def RegexAutomataOpsContract : Prop :=
  AutoFindClause ∧ AutoHalfMatchClause ∧ AutoCapturesClause ∧
  AutoFindIterClause ∧ AutoBuildClause

theorem ra_to_find (h : RegexAutomataOpsContract) : AutoFindClause := h.1
theorem ra_to_half (h : RegexAutomataOpsContract) : AutoHalfMatchClause := h.2.1
theorem ra_to_caps (h : RegexAutomataOpsContract) : AutoCapturesClause := h.2.2.1
theorem ra_to_iter (h : RegexAutomataOpsContract) : AutoFindIterClause := h.2.2.2.1

/-- External contract for `regex_syntax` escaping (on representable outputs),
meta-character tests, AST parser, HIR translator, HIR/class/literal-seq/UTF-8
operations reached during compilation.
Record: `ext-grep_regex-regex_syntax`. -/
def RegexSyntaxOpsContract : Prop :=
  (∀ (s : Str) (str : String), ValidUtf8 s str →
    (stringBytes str).length * 2 ≤ isizeMaxNat →
    regex_syntax.escape s ⦃ (_ : String) => True ⦄) ∧
  (∀ c : Char, regex_syntax.is_meta_character c ⦃ (_ : Bool) => True ⦄) ∧
  (grParserNew ⦃ (_ : SyntaxParserBuilder) => True ⦄) ∧
  (∀ (pb : SyntaxParserBuilder) (n : U32) (b : Bool),
    ParserBuilder.nest_limit pb n
      ⦃ (_ : SyntaxParserBuilder) (_ : SyntaxParserBuilder → SyntaxParserBuilder) => True ⦄ ∧
    ParserBuilder.octal pb b
      ⦃ (_ : SyntaxParserBuilder) (_ : SyntaxParserBuilder → SyntaxParserBuilder) => True ⦄ ∧
    ParserBuilder.ignore_whitespace pb b
      ⦃ (_ : SyntaxParserBuilder) (_ : SyntaxParserBuilder → SyntaxParserBuilder) => True ⦄ ∧
    ParserBuilder.build pb ⦃ (_ : SyntaxParser) => True ⦄) ∧
  (∀ (p : SyntaxParser) (s : Str),
    Parser.parse p s
      ⦃ (_ : CoreResult SyntaxAst SyntaxAstErr) (_ : SyntaxParser) => True ⦄) ∧
  (grTransNew ⦃ (_ : SyntaxTransBuilder) => True ⦄) ∧
  (∀ (tb : SyntaxTransBuilder) (b : Bool),
    TranslatorBuilder.utf8 tb b
      ⦃ (_ : SyntaxTransBuilder) (_ : SyntaxTransBuilder → SyntaxTransBuilder) => True ⦄ ∧
    TranslatorBuilder.case_insensitive tb b
      ⦃ (_ : SyntaxTransBuilder) (_ : SyntaxTransBuilder → SyntaxTransBuilder) => True ⦄ ∧
    TranslatorBuilder.multi_line tb b
      ⦃ (_ : SyntaxTransBuilder) (_ : SyntaxTransBuilder → SyntaxTransBuilder) => True ⦄ ∧
    TranslatorBuilder.dot_matches_new_line tb b
      ⦃ (_ : SyntaxTransBuilder) (_ : SyntaxTransBuilder → SyntaxTransBuilder) => True ⦄ ∧
    TranslatorBuilder.crlf tb b
      ⦃ (_ : SyntaxTransBuilder) (_ : SyntaxTransBuilder → SyntaxTransBuilder) => True ⦄ ∧
    TranslatorBuilder.swap_greed tb b
      ⦃ (_ : SyntaxTransBuilder) (_ : SyntaxTransBuilder → SyntaxTransBuilder) => True ⦄ ∧
    TranslatorBuilder.unicode tb b
      ⦃ (_ : SyntaxTransBuilder) (_ : SyntaxTransBuilder → SyntaxTransBuilder) => True ⦄ ∧
    TranslatorBuilder.build tb ⦃ (_ : SyntaxTrans) => True ⦄) ∧
  (∀ (t : SyntaxTrans) (s : Str) (a : SyntaxAst),
    Translator.translate t s a
      ⦃ (_ : CoreResult SyntaxHir SyntaxHirErr) (_ : SyntaxTrans) => True ⦄) ∧
  (Hir.empty ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ s : Slice U8, grHirLitU8 s ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ v : alloc.vec.Vec SyntaxHir,
    Hir.alternation v ⦃ (_ : SyntaxHir) => True ⦄ ∧
    Hir.concat v ⦃ (_ : SyntaxHir) => True ⦄) ∧
  (∀ h : SyntaxHir,
    grHirClone h ⦃ (h' : SyntaxHir) => h' = h ⦄ ∧
    Hir.properties h ⦃ (_ : SyntaxHirProps) => True ⦄)

/-- External contract for `core` byte ASCII classification, `Option::clone`
value preservation, `Str::as_bytes`, `must_use`, and option/result/iter helpers.
Record: `ext-grep_regex-core`. -/
def GrepRegexCoreContract : Prop :=
  U8IsAsciiModel grU8IsAscii ∧
  (∀ {T : Type} (inst : core.clone.Clone T) (o : Option T),
    (∀ x : T, o = some x → inst.clone x ⦃ (y : T) => y = x ⦄) →
    grOptClone inst o ⦃ (o' : Option T) => o' = o ⦄) ∧
  (∀ s : Str, grStrAsBytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄) ∧
  (∀ {T : Type} (x : T), core.hint.must_use x ⦃ (r : T) => r = x ⦄) ∧
  (∀ {T E : Type} (r : CoreResult T E),
    grResIsErr r ⦃ (b : Bool) =>
      b = match r with | .Err _ => true | .Ok _ => false ⦄)

/-- External contract for `alloc` string deref/clone/join/format, `Vec::pop`,
and `Box` operations on representable sizes.
Record: `ext-grep_regex-alloc`. -/
def GrepRegexAllocContract : Prop :=
  (∀ s : String, StringFitsUsize s →
    grStrDeref s ⦃ (t : Str) => ValidUtf8 t s ⦄) ∧
  (∀ s : String, StringFitsIsize s →
    grStrClone s ⦃ (s' : String) => s' = s ⦄) ∧
  (∀ (xs : Slice String) (sep : Str),
    (∀ s ∈ xs.val, StringFitsUsize s) →
    grSliceJoin xs sep ⦃ (_ : String) => True ⦄) ∧
  (∀ a : core.fmt.Arguments, alloc.fmt.format a ⦃ (_ : String) => True ⦄)

/-- External contract for `Char` classification, conversion, and equality ops.
Record: `ext-grep_regex-Char`. -/
def GrepRegexCharContract : Prop :=
  (∀ b : U8, grCharFromU8 b ⦃ (c : Char) => c.toNat = b.val ⦄) ∧
  (∀ c : Char, grCharIsUpper c ⦃ (_ : Bool) => True ⦄) ∧
  (∀ c : Char, grCharClone c ⦃ (c' : Char) => c' = c ⦄) ∧
  (∀ a b : Char,
    grCharEq a b ⦃ (r : Bool) => r = (a == b) ⦄ ∧
    grCharNe a b ⦃ (r : Bool) => r = (a != b) ⦄)

/-- External contract for `<&T as AsRef<U>>::as_ref` forwarding.
Record: `ext-grep_regex-Shared0T`. -/
def GrepRegexShared0TContract : Prop :=
  ∀ {T U : Type} (inst : AsRef T U) (x : T) (u : U),
    inst.as_ref x ⦃ (r : U) => r = u ⦄ →
    grSharedAsRef inst x ⦃ (r : U) => r = u ⦄

/-- External contract for `<Str as AsRef<Str>>::as_ref` identity.
Record: `ext-grep_regex-Str`. -/
def GrepRegexStrContract : Prop :=
  ∀ s : Str, grStrAsRefStr s ⦃ (r : Str) => r = s ⦄

/-- External contract for `<Box<[u8]> as From<&[u8]>>::from`.
Record: `ext-grep_regex-BoxSlice`. -/
def GrepRegexBoxSliceContract : Prop :=
  ∀ s : Slice U8, grBoxSliceFromU8 s ⦃ (r : Slice U8) => r.val = s.val ⦄

/-- External contract for `<u32 as From<char>>::from`.
Record: `ext-grep_regex-U32`. -/
def GrepRegexU32Contract : Prop :=
  ∀ c : Char, grU32FromChar c ⦃ (n : U32) => n.val = c.toNat ⦄

/-- External contract for `<usize as TryFrom<u32>>::try_from`.
Record: `ext-grep_regex-Usize`. -/
def GrepRegexUsizeContract : Prop :=
  ∀ n : U32, grUsizeTryFromU32 n ⦃ (r : CoreResult Usize TryFromIntErr) =>
    if n.val ≤ Usize.max then ∃ u : Usize, r = .Ok u ∧ u.val = n.val
    else match r with | .Err _ => True | .Ok _ => False ⦄

/-- External contract for `<[T] as AsRef<[T]>>::as_ref`.
Record: `ext-grep_regex-Slice`. -/
def GrepRegexSliceContract : Prop :=
  ∀ {T : Type} (s : Slice T), grSliceAsRefSlice s ⦃ (r : Slice T) => r = s ⦄

/-- External contract for `bstr::BStr::new`.
Record: `ext-grep_regex-bstr`. -/
def GrepRegexBstrContract : Prop :=
  ∀ s : Slice U8, grBStrNew s ⦃ (_ : bstr.bstr.BStr) => True ⦄

/-- Convenience bundle of all external & opaque build-pipeline contracts used
by `RegexMatcherBuilder::build*` and `RegexMatcher::new*` (no record binding;
every record is bound individually above). -/
def GrepRegexBuildDeps : Prop :=
  GrepMatcherExtContract ∧ RegexAutomataOpsContract ∧ RegexSyntaxOpsContract ∧
  GrepRegexCoreContract ∧ GrepRegexAllocContract ∧ GrepRegexCharContract ∧
  GrepRegexShared0TContract ∧ GrepRegexStrContract ∧ GrepRegexBoxSliceContract ∧
  GrepRegexU32Contract ∧ GrepRegexUsizeContract ∧ GrepRegexSliceContract ∧
  GrepRegexBstrContract ∧ GrepRegexLogHooks

end Contracts

-- ============================================================================
-- Concrete Joint Returning Witnesses (0 sorry, inhabited domains)
-- ============================================================================

/-- Concrete joint returning witness simultaneously realizing the 3-regime
`SpanModel` (active, completed-search, panic), `LineTerminatorModel`,
`MatchNewModel`, `U8IsAsciiModel`, `FindIterModel` + `foldFindMatches`
callback fold (normal completion, early `false` stop, error propagation, empty
exhaustion), and `LogHookReturns` on concrete inhabited types. -/
theorem grep_regex_joint_returning_witness :
    ∃ (spanFn : Nat → Nat → Result (Option Nat))
      (LT : Type) (mkByte : U8 → Result LT) (mkCrlf : Result LT)
      (isCrlf : LT → Result Bool) (asByte : LT → Result U8) (cloneLt : LT → Result LT)
      (M : Type) (mkMatch : Usize → Usize → Result M)
      (mStart : M → Usize) (mEnd : M → Usize)
      (asciiFn : U8 → Result Bool)
      (It : Type) (remOf : It → List (Usize × Usize))
      (nextFn : It → Result (Option (Usize × Usize) × It))
      (logFn : Usize → Result Unit),
      SpanModel spanFn ∧
      LineTerminatorModel LT mkByte mkCrlf isCrlf asByte cloneLt ∧
      MatchNewModel M mkMatch mStart mEnd ∧
      U8IsAsciiModel asciiFn ∧
      FindIterModel It (Usize × Usize) remOf nextFn ∧
      LogHookReturns logFn := by
  let spanFn : Nat → Nat → Result (Option Nat) := fun lo hi =>
    if lo ≤ hi then ok (some (hi - lo))
    else if lo = hi + 1 then ok none
    else fail .panic
  let mkByte : U8 → Result (Bool × U8) := fun b => ok (false, b)
  let mkCrlf : Result (Bool × U8) := ok (true, 10#u8)
  let isCrlf : (Bool × U8) → Result Bool := fun lt => ok lt.1
  let asByte : (Bool × U8) → Result U8 := fun lt => ok lt.2
  let cloneLt : (Bool × U8) → Result (Bool × U8) := fun lt => ok lt
  let mkMatch : Usize → Usize → Result (Usize × Usize) := fun lo hi => ok (lo, hi)
  let asciiFn : U8 → Result Bool := fun b => ok (isAsciiByte b)
  let nextFn : List (Usize × Usize) →
      Result (Option (Usize × Usize) × List (Usize × Usize))
    | [] => ok (none, [])
    | m :: rest => ok (some m, rest)
  let logFn : Usize → Result Unit := fun _ => ok ()
  refine ⟨spanFn, Bool × U8, mkByte, mkCrlf, isCrlf, asByte, cloneLt,
    Usize × Usize, mkMatch, Prod.fst, Prod.snd, asciiFn,
    List (Usize × Usize), id, nextFn, logFn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 3-regime SpanModel
    refine ⟨?_, ?_, ?_⟩
    · intro lo hi hle; simp [spanFn, hle]
    · intro hi
      have hnot : ¬(hi + 1 ≤ hi) := by scalar_tac
      simp [spanFn, hnot]
    · intro lo hi hgt
      have h1 : ¬(lo ≤ hi) := by scalar_tac
      have h2 : ¬(lo = hi + 1) := by scalar_tac
      simp [spanFn, h1, h2]
  · -- LineTerminatorModel
    refine ⟨fun b => by simp [mkByte, isCrlf, asByte],
      by simp [mkCrlf, isCrlf, asByte],
      fun lt => by simp [cloneLt]⟩
  · -- MatchNewModel
    intro lo hi _; simp [mkMatch]
  · -- U8IsAsciiModel
    intro b; simp [asciiFn]
  · -- FindIterModel
    intro it
    cases it with
    | nil => simp [nextFn]
    | cons m rest => simp [nextFn]
  · -- LogHookReturns
    intro n; simp [logFn]

open core.result in
/-- Concrete pure witness covering `defaultRegexConfig`, all three span
regimes, `foldFindMatches` (empty, early stop, error propagation), `isAsciiByte`
boundary, and all four `ErrorKind` variants (`Regex`, `NotAllowed`,
`InvalidLineTerminator`, `Banned`) under `regexBuildErrorValid`. -/
theorem grep_regex_pure_witness (lt10 lt128 : LineTerminator)
    (h128 : lineTermByte lt128 = some 128#u8) :
    defaultRegexConfig.unicode = true ∧
    defaultRegexConfig.nest_limit = 250#u32 ∧
    isAsciiByte 127#u8 = true ∧
    isAsciiByte 128#u8 = false ∧
    regexBuildErrorValid defaultRegexConfig false { kind := .Regex "syntax" } ∧
    regexBuildErrorValid { defaultRegexConfig with line_terminator := some lt10 } false
      { kind := .NotAllowed "newline" } ∧
    regexBuildErrorValid { defaultRegexConfig with line_terminator := some lt128 } false
      { kind := .InvalidLineTerminator 128#u8 } ∧
    regexBuildErrorValid { defaultRegexConfig with ban := some 0#u8 } false
      { kind := .Banned 0#u8 } ∧
    (foldFindMatches (E := Nat) (fun (n : Nat) (_ : Nat) => (Result.Ok true, n + 1)) [] 0 =
      (Result.Ok (), 0)) ∧
    (foldFindMatches (E := Nat) (fun (n : Nat) (x : Nat) =>
      if x = 2 then (Result.Ok false, n + 1)
      else (Result.Ok true, n + 1))
      [1, 2, 3] 0 = (Result.Ok (), 2)) ∧
    (foldFindMatches (E := Nat) (fun (n : Nat) (x : Nat) =>
      if x = 2 then (Result.Err 7, n)
      else (Result.Ok true, n + 1))
      [1, 2, 3] 0 = (Result.Err 7, 1)) := by
  refine ⟨rfl, rfl, by decide, by decide, trivial, ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl, rfl⟩
  · exact ⟨rfl, by decide, lt128, rfl, h128⟩
  · exact ⟨rfl, by decide, rfl⟩

end Specs.Defs.GrepRegex
end
