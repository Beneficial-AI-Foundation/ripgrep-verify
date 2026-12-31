import Aeneas
import Ripgrep.Extraction.GrepRegex.GrepRegex
import Specs.Defs.GrepRegex
import Proofs.GrepRegex.Error

open Aeneas Aeneas.Std Result
open grep_regex grep_regex.config grep_regex.error grep_regex.grep_matcher
open core.convert core.ops.function
open Specs.Defs.GrepRegex

namespace grep_regex.matcher
open RegexMatcherBuilder.Insts
open RegexCaptures.Insts
open RegexMatcher.Insts

-- ============================================================================
-- RegexMatcherBuilder constructors and 17 configuration setters
-- ============================================================================

/-- **Spec theorem for `grep_regex::RegexMatcherBuilder::new`**

Creates a builder initialized with `defaultRegexConfig` (`unicode = true`,
`size_limit = 100 MiB`, `dfa_size_limit = 1000 MiB`, `nest_limit = 250`).
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.new_spec :
    RegexMatcherBuilder.new ⦃ (result : RegexMatcherBuilder) =>
      result.config = defaultRegexConfig ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcherBuilder as Default>::default`**

Returns the same default builder configuration as `RegexMatcherBuilder::new`.
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.default_spec :
    CoreDefaultDefault.default ⦃ (result : RegexMatcherBuilder) =>
      result.config = defaultRegexConfig ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::case_insensitive`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.case_insensitive_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_insensitive self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with case_insensitive := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::case_smart`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.case_smart_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_smart self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with case_smart := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::multi_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.multi_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.multi_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with multi_line := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dot_matches_new_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dot_matches_new_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.dot_matches_new_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with dot_matches_new_line := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::swap_greed`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.swap_greed_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.swap_greed self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with swap_greed := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::ignore_whitespace`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.ignore_whitespace_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.ignore_whitespace self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with ignore_whitespace := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::unicode`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.unicode_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.unicode self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with unicode := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::octal`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.octal_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.octal self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with octal := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with size_limit := bytes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dfa_size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dfa_size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.dfa_size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with dfa_size_limit := bytes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::nest_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.nest_limit_spec
    (self : RegexMatcherBuilder) (limit : U32) :
    RegexMatcherBuilder.nest_limit self limit
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with nest_limit := limit } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::line_terminator`**

Sets `config.line_terminator` to `none` when `line_term = none`, or to
`some lt` via `LineTerminator::byte b` when `line_term = some b`.
Claim: `conditional` on `h_lt` (`GrepMatcherExtContract` / `ext-grep_regex-grep_matcher`). -/
@[step]
theorem RegexMatcherBuilder.line_terminator_spec
    (self : RegexMatcherBuilder) (line_term : Option U8)
    (h_lt : GrepMatcherExtContract) :
    RegexMatcherBuilder.line_terminator self line_term
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        (match line_term with
          | none => res.config = { self.config with line_terminator := none }
          | some b =>
            ∃ lt : LineTerminator,
              LineTerminator.byte b = ok lt ∧
              res.config = { self.config with line_terminator := some lt }) ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::ban_byte`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.ban_byte_spec
    (self : RegexMatcherBuilder) (byte : Option U8) :
    RegexMatcherBuilder.ban_byte self byte
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with ban := byte } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::crlf`**

When `yes = true`, sets `crlf = true` and `line_terminator = some crlf`; when
`yes = false`, sets `crlf = false` and clears `line_terminator = none`.
Claim: `conditional` on `h_lt` (`GrepMatcherExtContract`). -/
@[step]
theorem RegexMatcherBuilder.crlf_spec
    (self : RegexMatcherBuilder) (yes : Bool)
    (h_lt : GrepMatcherExtContract) :
    RegexMatcherBuilder.crlf self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        (if yes then
          ∃ lt : LineTerminator,
            LineTerminator.crlf = ok lt ∧
            res.config =
              { self.config with line_terminator := some lt, crlf := true }
        else
          res.config =
            { self.config with line_terminator := none, crlf := false }) ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::word`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.word_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.word self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with word := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::fixed_strings`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.fixed_strings_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.fixed_strings self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with fixed_strings := yes } ∧
        back = id ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::whole_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.whole_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.whole_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with whole_line := yes } ∧
        back = id ⦄ := by
  sorry

-- ============================================================================
-- RegexMatcherBuilder compilation & RegexMatcher constructors
-- ============================================================================

/-- **Spec theorem for `RegexMatcherBuilder::build_many`**

Compiles an alternation of patterns under `self.config` (requiring ASCII
`ban_byte < 128` when set so `ban::check` does not panic on non-ASCII bytes).
On `Ok m`, returns a compiled `RegexMatcher`; on `Err e`, `e.kind` is a valid
`ErrorKind` consistent with `self.config`.
Claim: `conditional` on `h_ban_ascii`, `h_as_ref`, and external/opaque
contracts (`ext-grep_regex-{grep_matcher,regex_automata,regex_syntax}`,
`opaque-089`..`093`). -/
@[step]
theorem RegexMatcherBuilder.build_many_spec {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (h_ban_ascii : ∀ b : U8, self.config.ban = some b → b.val < 128)
    (h_as_ref : asRefStrSliceSpec inst patterns)
    (h_gm : GrepMatcherExtContract)
    (h_ra : RegexAutomataOpsContract)
    (h_rs : RegexSyntaxOpsContract)
    (h_log1 : DebugFixedStringsContract)
    (h_log2 : TraceMsgContract)
    (h_log3 : TraceSeqContract)
    (h_log4 : DebugFastLineContract)
    (h_log5 : TraceFinalRegexContract) :
    RegexMatcherBuilder.build_many inst self patterns
      ⦃ (result : core.result.Result RegexMatcher error.Error) =>
        match result with
        | .Ok m => m.config.ban = self.config.ban
        | .Err e => regexBuildErrorValid self.config e ⦄ := by
  sorry

/-- **Panic path for `RegexMatcherBuilder::build_many` (non-ASCII `ban_byte`)**

When `ban_byte(Some(b))` has `b >= 128` and the non-fixed-string HIR path runs
(e.g. `case_insensitive = true` and `patterns` parses cleanly), `ban::check`
panics on `assert!(byte.is_ascii())`.
Claim: `conditional` on `h_non_ascii`, `h_ci`, `h_as_ref`, and compile contracts. -/
theorem RegexMatcherBuilder.build_many_non_ascii_ban_panic {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (b : U8)
    (h_ban : self.config.ban = some b)
    (h_non_ascii : 128 ≤ b.val)
    (h_ci : self.config.case_insensitive = true)
    (h_nonempty : patterns.val ≠ [])
    (h_as_ref : asRefStrSliceSpec inst patterns)
    (h_gm : GrepMatcherExtContract)
    (h_rs : RegexSyntaxOpsContract) :
    RegexMatcherBuilder.build_many inst self patterns = fail .assertionFailure := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build`**

Compiles a single regex pattern via `build_many` under `self.config`.
Claim: `conditional` on `h_ban_ascii` and external/opaque build contracts. -/
@[step]
theorem RegexMatcherBuilder.build_spec
    (self : RegexMatcherBuilder) (pattern : Str)
    (h_ban_ascii : ∀ b : U8, self.config.ban = some b → b.val < 128)
    (h_gm : GrepMatcherExtContract)
    (h_ra : RegexAutomataOpsContract)
    (h_rs : RegexSyntaxOpsContract)
    (h_log1 : DebugFixedStringsContract)
    (h_log2 : TraceMsgContract)
    (h_log3 : TraceSeqContract)
    (h_log4 : DebugFastLineContract)
    (h_log5 : TraceFinalRegexContract) :
    RegexMatcherBuilder.build self pattern
      ⦃ (result : core.result.Result RegexMatcher error.Error) =>
        match result with
        | .Ok m => m.config.ban = self.config.ban
        | .Err e => regexBuildErrorValid self.config e ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build_literals`**

Compiles an alternation of literal strings (enabling `fixed_strings = true`)
under `self.config`.
Claim: `conditional` on `h_ban_ascii`, `h_as_ref`, and build contracts. -/
@[step]
theorem RegexMatcherBuilder.build_literals_spec {B : Type _}
    (inst : AsRef B Str) (self : RegexMatcherBuilder) (literals : Slice B)
    (h_ban_ascii : ∀ b : U8, self.config.ban = some b → b.val < 128)
    (h_as_ref : asRefStrSliceSpec inst literals)
    (h_gm : GrepMatcherExtContract)
    (h_ra : RegexAutomataOpsContract)
    (h_rs : RegexSyntaxOpsContract)
    (h_log1 : DebugFixedStringsContract)
    (h_log2 : TraceMsgContract)
    (h_log3 : TraceSeqContract)
    (h_log4 : DebugFastLineContract)
    (h_log5 : TraceFinalRegexContract) :
    RegexMatcherBuilder.build_literals inst self literals
      ⦃ (result : core.result.Result RegexMatcher error.Error) =>
        match result with
        | .Ok m => m.config.fixed_strings = true ∧ m.config.ban = self.config.ban
        | .Err e => regexBuildErrorValid self.config e ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new`**

Compiles `pattern` with default `RegexMatcherBuilder` settings.
Claim: `conditional` on build contracts. -/
@[step]
theorem RegexMatcher.new_spec (pattern : Str)
    (h_gm : GrepMatcherExtContract)
    (h_ra : RegexAutomataOpsContract)
    (h_rs : RegexSyntaxOpsContract)
    (h_log1 : DebugFixedStringsContract)
    (h_log2 : TraceMsgContract)
    (h_log3 : TraceSeqContract)
    (h_log4 : DebugFastLineContract)
    (h_log5 : TraceFinalRegexContract) :
    RegexMatcher.new pattern
      ⦃ (result : core.result.Result RegexMatcher error.Error) =>
        match result with
        | .Ok m => m.config.ban = none
        | .Err e => regexBuildErrorValid defaultRegexConfig e ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new_line_matcher`**

Compiles `pattern` with default settings plus `line_terminator = Some(b'\n')`.
Claim: `conditional` on build contracts. -/
@[step]
theorem RegexMatcher.new_line_matcher_spec (pattern : Str)
    (h_gm : GrepMatcherExtContract)
    (h_ra : RegexAutomataOpsContract)
    (h_rs : RegexSyntaxOpsContract)
    (h_log1 : DebugFixedStringsContract)
    (h_log2 : TraceMsgContract)
    (h_log3 : TraceSeqContract)
    (h_log4 : DebugFastLineContract)
    (h_log5 : TraceFinalRegexContract) :
    RegexMatcher.new_line_matcher pattern
      ⦃ (result : core.result.Result RegexMatcher error.Error) =>
        match result with
        | .Ok m => m.config.ban = none
        | .Err _ => True ⦄ := by
  sorry

-- ============================================================================
-- RegexCaptures (`grep_matcher::Captures` impl)
-- ============================================================================

/-- **Spec theorem for `<RegexCaptures as Captures>::len`**

Forwards to `self.caps.group_info().all_group_len()`.
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::group_info`, `GroupInfo::all_group_len`; assumed contract:
`RegexAutomataOpsContract` / `ext-grep_regex-regex_automata`). -/
@[step]
theorem RegexCaptures.len_spec (self : RegexCaptures)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherCaptures.len self ⦃ (_ : Usize) => True ⦄ := by
  sorry

/-- **Spec theorem for `<RegexCaptures as Captures>::get`**

Forwards to `self.caps.get_group(i)` and maps any `Span` to `Match::new`.
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::get_group`, `Match::new`; assumed contracts:
`RegexAutomataOpsContract`, `GrepMatcherExtContract`). -/
@[step]
theorem RegexCaptures.get_spec (self : RegexCaptures) (i : Usize)
    (h_ra : RegexAutomataOpsContract) (h_gm : GrepMatcherExtContract) :
    Grep_matcherCaptures.get self i ⦃ (_ : Option Match) => True ⦄ := by
  sorry

-- ============================================================================
-- RegexMatcher (`grep_matcher::Matcher` impl — all 10 overridden methods)
-- ============================================================================

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_at`**

Searches `haystack[at..]` infallibly (`Ok`) whenever `at ≤ haystack.length`.
Claim: `conditional` on `h_at` and `RegexAutomataOpsContract` + `GrepMatcherExtContract`. -/
@[step]
theorem RegexMatcher.find_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : atPos.val ≤ haystack.length)
    (h_ra : RegexAutomataOpsContract) (h_gm : GrepMatcherExtContract) :
    Grep_matcherMatcherRegexCapturesNoError.find_at self haystack atPos
      ⦃ (result : core.result.Result (Option Match) NoError) =>
        match result with
        | .Ok _ => True
        | .Err _ => False ⦄ := by
  sorry

/-- **Panic path for `<RegexMatcher as Matcher>::find_at`**

Panics via `Input::span(at..haystack.len())` when `at > haystack.length`.
Claim: `conditional` on `h_oob` and `RegexAutomataOpsContract`. -/
theorem RegexMatcher.find_at_oob_panic (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_oob : haystack.length < atPos.val)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.find_at self haystack atPos =
      fail .panic := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::new_captures`**

Allocates fresh capture locations via `self.regex.create_captures()`, always
returning `Ok`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Regex::create_captures`; assumed contract: `RegexAutomataOpsContract`). -/
@[step]
theorem RegexMatcher.new_captures_spec (self : RegexMatcher)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.new_captures self
      ⦃ (result : core.result.Result RegexCaptures NoError) =>
        match result with
        | .Ok _ => True
        | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_count`**

Returns `self.regex.captures_len()`.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `Regex::captures_len`;
assumed contract: `RegexAutomataOpsContract`). -/
@[step]
theorem RegexMatcher.capture_count_spec (self : RegexMatcher)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.capture_count self
      ⦃ (_ : Usize) => True ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_index`**

Looks up named capture group `name` in pattern 0 via `GroupInfo::to_index`.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Regex::group_info`,
`GroupInfo::to_index`; assumed contract: `RegexAutomataOpsContract`). -/
@[step]
theorem RegexMatcher.capture_index_spec (self : RegexMatcher) (groupName : Str)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.capture_index self groupName
      ⦃ (_ : Option Usize) => True ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::try_find_iter`**

Iterates non-overlapping matches over `haystack`, invoking `matched` on each;
always returns outer `Ok` (infallible matcher), propagating any inner `Err e`
from `matched` or returning `Ok ()` when exhausted or stopped by `Ok false`.
Claim: `conditional` on `h_ra`, `h_gm`, and `h_cb` (callback terminates). -/
@[step]
theorem RegexMatcher.try_find_iter_spec {F E : Type _}
    (fnInst : FnMut F Match (core.result.Result Bool E))
    (self : RegexMatcher) (haystack : Slice U8) (matched : F)
    (h_ra : RegexAutomataOpsContract) (h_gm : GrepMatcherExtContract)
    (h_cb : ∀ (f : F) (m : Match),
      fnInst.call_mut f m ⦃ (_ : core.result.Result Bool E × F) => True ⦄) :
    Grep_matcherMatcherRegexCapturesNoError.try_find_iter fnInst self haystack matched
      ⦃ (result : core.result.Result (core.result.Result Unit E) NoError) =>
        match result with
        | .Ok inner =>
          match inner with
          | .Ok () => True
          | .Err _ => True
        | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::captures_at`**

Searches `haystack[at..]` and fills `caps`, returning infallible `Ok b` whenever
`at ≤ haystack.length`.
Claim: `conditional` on `h_at` and `RegexAutomataOpsContract`. -/
@[step]
theorem RegexMatcher.captures_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize) (caps : RegexCaptures)
    (h_at : atPos.val ≤ haystack.length)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.captures_at self haystack atPos caps
      ⦃ (res : core.result.Result Bool NoError) (_ : RegexCaptures) =>
        match res with
        | .Ok _ => True
        | .Err _ => False ⦄ := by
  sorry

/-- **Panic path for `<RegexMatcher as Matcher>::captures_at`**

Panics via `Input::span(at..haystack.len())` when `at > haystack.length`.
Claim: `conditional` on `h_oob` and `RegexAutomataOpsContract`. -/
theorem RegexMatcher.captures_at_oob_panic (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize) (caps : RegexCaptures)
    (h_oob : haystack.length < atPos.val)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.captures_at self haystack atPos caps =
      fail .panic := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::shortest_match_at`**

Returns the end offset of the shortest match in `haystack[at..]` infallibly
(`Ok`) whenever `at ≤ haystack.length`.
Claim: `conditional` on `h_at` and `RegexAutomataOpsContract`. -/
@[step]
theorem RegexMatcher.shortest_match_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : atPos.val ≤ haystack.length)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.shortest_match_at self haystack atPos
      ⦃ (result : core.result.Result (Option Usize) NoError) =>
        match result with
        | .Ok _ => True
        | .Err _ => False ⦄ := by
  sorry

/-- **Panic path for `<RegexMatcher as Matcher>::shortest_match_at`**

Panics via `Input::span(at..haystack.len())` when `at > haystack.length`.
Claim: `conditional` on `h_oob` and `RegexAutomataOpsContract`. -/
theorem RegexMatcher.shortest_match_at_oob_panic (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_oob : haystack.length < atPos.val)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.shortest_match_at self haystack atPos =
      fail .panic := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::non_matching_bytes`**

Always returns `some self.non_matching_bytes`.
Claim: `exact`. -/
@[step]
theorem RegexMatcher.non_matching_bytes_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.non_matching_bytes self
      ⦃ (result : Option ByteSet) =>
        result = some self.non_matching_bytes ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::line_terminator`**

Returns `self.config.line_terminator`.
Claim: `exact`. -/
@[step]
theorem RegexMatcher.line_terminator_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.line_terminator self
      ⦃ (result : Option LineTerminator) =>
        result = self.config.line_terminator ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_candidate_line`**

Returns infallible `Ok`: when `self.fast_line_regex = some _`, any match is
reported as `LineMatchKind::Candidate`; when `self.fast_line_regex = none`, any
match is reported as `LineMatchKind::Confirmed`.
Claim: `conditional` on `RegexAutomataOpsContract`. -/
@[step]
theorem RegexMatcher.find_candidate_line_spec (self : RegexMatcher)
    (haystack : Slice U8) (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.find_candidate_line self haystack
      ⦃ (result : core.result.Result (Option LineMatchKind) NoError) =>
        match result with
        | .Ok none => True
        | .Ok (some (.Candidate _)) => self.fast_line_regex.isSome = true
        | .Ok (some (.Confirmed _)) => self.fast_line_regex.isNone = true
        | .Err _ => False ⦄ := by
  sorry

end grep_regex.matcher
