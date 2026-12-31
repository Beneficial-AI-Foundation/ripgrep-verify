import Aeneas
import Ripgrep.Extraction.GrepRegex.GrepRegex
import Specs.Defs.GrepRegex
import Proofs.GrepRegex.Error

/-!
# Matcher Specifications for `grep_regex` (`Proofs.GrepRegex.Matcher`)

Covers `RegexMatcherBuilder` construction and all 17 configuration setters,
compilation (`build_many`, `build`, `build_literals`, `new`,
`new_line_matcher`, plus the reachable non-ASCII `ban_byte` panic path),
`RegexCaptures`, and all 10 overridden `grep_matcher::Matcher` methods.
-/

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
        builderSetterPost { self.config with case_insensitive := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::case_smart`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.case_smart_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_smart self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with case_smart := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::multi_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.multi_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.multi_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with multi_line := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dot_matches_new_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dot_matches_new_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.dot_matches_new_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with dot_matches_new_line := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::swap_greed`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.swap_greed_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.swap_greed self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with swap_greed := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::ignore_whitespace`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.ignore_whitespace_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.ignore_whitespace self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with ignore_whitespace := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::unicode`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.unicode_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.unicode self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with unicode := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::octal`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.octal_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.octal self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with octal := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with size_limit := bytes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dfa_size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dfa_size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.dfa_size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with dfa_size_limit := bytes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::nest_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.nest_limit_spec
    (self : RegexMatcherBuilder) (limit : U32) :
    RegexMatcherBuilder.nest_limit self limit
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with nest_limit := limit } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::line_terminator`**

Clears `line_terminator` to `none` with no external assumption when
`line_term = none`; sets `line_terminator := some lt` via
`LineTerminator::byte b` (with `is_crlf = false` and `as_byte = b`) when
`line_term = some b`.
Claim: `conditional` on `h_lt` (vacuous when `line_term = none`; needs only
`LineTerminatorByteClause` when `line_term = some b`). -/
@[step]
theorem RegexMatcherBuilder.line_terminator_spec
    (self : RegexMatcherBuilder) (line_term : Option U8)
    (h_lt : ∀ b : U8, line_term = some b → LineTerminatorByteClause) :
    RegexMatcherBuilder.line_terminator self line_term
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        (match line_term with
          | none => res.config = { self.config with line_terminator := none }
          | some b =>
            ∃ lt : LineTerminator,
              LineTerminator.byte b = ok lt ∧
              lineTermIsCrlf lt = some false ∧
              lineTermByte lt = some b ∧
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
        builderSetterPost { self.config with ban := byte } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::crlf`**

Clears `crlf = false` and `line_terminator = none` with no external assumption
when `yes = false`; sets `crlf = true` and `line_terminator = some lt` via
`LineTerminator::crlf` (with `is_crlf = true` and `as_byte = 10`) when
`yes = true`.
Claim: `conditional` on `h_lt` (vacuous when `yes = false`; needs only
`LineTerminatorCrlfClause` when `yes = true`). -/
@[step]
theorem RegexMatcherBuilder.crlf_spec
    (self : RegexMatcherBuilder) (yes : Bool)
    (h_lt : yes = true → LineTerminatorCrlfClause) :
    RegexMatcherBuilder.crlf self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        (if yes then
          ∃ lt : LineTerminator,
            LineTerminator.crlf = ok lt ∧
            lineTermIsCrlf lt = some true ∧
            lineTermByte lt = some 10#u8 ∧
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
        builderSetterPost { self.config with word := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::fixed_strings`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.fixed_strings_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.fixed_strings self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with fixed_strings := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::whole_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.whole_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.whole_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with whole_line := yes } res back ⦄ := by
  sorry

-- ============================================================================
-- RegexMatcherBuilder compilation & RegexMatcher constructors
-- ============================================================================

/-- **Spec theorem for `RegexMatcherBuilder::build_many`**

Compiles an alternation of stable UTF-8 patterns (`asRefStrStable` +
`patternsFitIsize`) under `self.config`. Requires ASCII `ban_byte` only when
the non-fixed-string parser/translator path runs (`isFixedStringsPath = some false`);
on the direct literal fast path, upstream skips `ban::check` and
`strip_from_match`. On `Ok m`, establishes `compiledMatcherSpec` (preserving
all 16 non-terminator config fields, whole-line > word precedence, and
`regexMatcherInvariant`); on `Err e`, establishes tight `regexBuildErrorValid`.

Notes on upstream implementation semantics:
- Case folding (`case_insensitive` / `case_smart`) forces the non-fixed-string
  path, turning an empty pattern slice into `""` (which matches empty strings)
  rather than an empty alternation.
- The direct literal fast path bypasses `ban_byte` and `line_terminator`
  validation and does not check `ignore_whitespace` on ordinary patterns.
- Diagnostic log records emitted by the five opaque `trace_*`/`debug_*` hooks
  are erased by the pure `Result Unit` extraction boundary.
Claim: `conditional` on `h_as_ref`, `h_cap`, `h_ban`, and `h_deps`. -/
@[step]
theorem RegexMatcherBuilder.build_many_spec {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (viewOf : P → String)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_ban : isFixedStringsPath inst self.config patterns = some false →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps) :
    RegexMatcherBuilder.build_many inst self patterns
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m => compiledMatcherSpec inst self.config patterns m
        | .Err e =>
          ∃ fp : Bool, isFixedStringsPath inst self.config patterns = some fp ∧
            regexBuildErrorValid self.config fp e ⦄ := by
  sorry

/-- **Panic path for `RegexMatcherBuilder::build_many` (non-ASCII `ban_byte`)**

When `ban_byte(Some(b))` has `¬ isAsciiByte b` AND compilation takes the
non-fixed-string path with AST parsing and HIR translation both succeeding
(`reachesBanCheck`), `ban::check` panics via `assert!(byte.is_ascii())`.
(If parsing or translation fails earlier, `build_many` returns `Ok (Err _)`
before reaching `ban::check`; if the direct literal fast path runs, `ban::check`
is bypassed.)
Claim: `conditional` on `h_ban`, `h_non_ascii`, `h_reach`, `h_as_ref`, `h_cap`,
and `h_deps`. -/
theorem RegexMatcherBuilder.build_many_non_ascii_ban_panic {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (viewOf : P → String) (b : U8)
    (h_ban : self.config.ban = some b)
    (h_non_ascii : isAsciiByte b = false)
    (h_reach : reachesBanCheck inst self.config patterns)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_deps : GrepRegexBuildDeps) :
    RegexMatcherBuilder.build_many inst self patterns = fail .assertionFailure := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build`**

Compiles a single valid UTF-8 `pattern` via `build_many` under `self.config`.
Claim: `conditional` on `h_utf8`, `h_cap`, `h_ban`, and `h_deps`. -/
@[step]
theorem RegexMatcherBuilder.build_spec
    (self : RegexMatcherBuilder) (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_ban : ∀ s : Slice Str, s.val = [pattern] →
      isFixedStringsPath
        (Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefStr)
        self.config s = some false →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps) :
    RegexMatcherBuilder.build self pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m =>
          configPreservedNonTerm self.config m.config ∧ regexMatcherInvariant m
        | .Err e =>
          ∃ fp : Bool, regexBuildErrorValid self.config fp e ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build_literals`**

Delegates directly to `RegexMatcherBuilder::build_many` under `self.config`.
Note (upstream doc-vs-code quirk): upstream `build_literals` forwards directly
to `build_many` without setting `self.config.fixed_strings = true` and thus
preserves the incoming `self.config.fixed_strings` flag verbatim (and takes the
direct literal fast path only when `Config::is_fixed_strings` returns `true`).
Claim: `conditional` on `h_as_ref`, `h_cap`, `h_ban`, and `h_deps`. -/
@[step]
theorem RegexMatcherBuilder.build_literals_spec {B : Type _}
    (inst : AsRef B Str) (self : RegexMatcherBuilder) (literals : Slice B)
    (viewOf : B → String)
    (h_as_ref : asRefStrStable inst literals viewOf)
    (h_cap : patternsFitIsize (literals.val.map viewOf))
    (h_ban : isFixedStringsPath inst self.config literals = some false →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps) :
    RegexMatcherBuilder.build_literals inst self literals
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m => compiledMatcherSpec inst self.config literals m
        | .Err e =>
          ∃ fp : Bool, isFixedStringsPath inst self.config literals = some fp ∧
            regexBuildErrorValid self.config fp e ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new`**

Compiles `pattern` with `defaultRegexConfig` (`ban = none`,
`line_terminator = none`): on `Ok m`, preserves all default non-terminator
fields and establishes `regexMatcherInvariant m`; on `Err e`, only
`ErrorKind.Regex _` can occur (`NotAllowed`, `InvalidLineTerminator`, and
`Banned` are impossible).
Claim: `conditional` on `h_utf8`, `h_cap`, and `h_deps`. -/
@[step]
theorem RegexMatcher.new_spec (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_deps : GrepRegexBuildDeps) :
    RegexMatcher.new pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m =>
          configPreservedNonTerm defaultRegexConfig m.config ∧
          m.config.line_terminator = none ∧
          regexMatcherInvariant m
        | .Err e =>
          match e.kind with
          | .Regex _ => True
          | _ => False ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new_line_matcher`**

Compiles `pattern` with `defaultRegexConfig` plus `line_terminator = Some('\n')`
(ASCII byte `10`, `ban = none`): on `Ok m`, preserves default non-terminator
fields and establishes `regexMatcherInvariant m`; on `Err e`, only
`ErrorKind.Regex _` or `ErrorKind.NotAllowed _` can occur (`InvalidLineTerminator`
and `Banned` are impossible).
Claim: `conditional` on `h_utf8`, `h_cap`, and `h_deps`. -/
@[step]
theorem RegexMatcher.new_line_matcher_spec (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_deps : GrepRegexBuildDeps) :
    RegexMatcher.new_line_matcher pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m =>
          configPreservedNonTerm defaultRegexConfig m.config ∧
          regexMatcherInvariant m
        | .Err e =>
          match e.kind with
          | .Regex _ | .NotAllowed _ => True
          | _ => False ⦄ := by
  sorry

-- ============================================================================
-- RegexCaptures (`grep_matcher::Captures` impl)
-- ============================================================================

/-- **Spec theorem for `<RegexCaptures as Captures>::len`**

Returns the capture-group count `capsGroupCount self.caps` (`≥ 1`), forwarding
to `Captures::group_info` and `GroupInfo::all_group_len`.
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::group_info`, `GroupInfo::all_group_len`; assumed clause:
`AutoCapturesClause` from `RegexAutomataOpsContract`). -/
@[step]
theorem RegexCaptures.len_spec (self : RegexCaptures)
    (h_caps : AutoCapturesClause) :
    Grep_matcherCaptures.len self ⦃ (result : Usize) =>
      capsGroupCount self.caps = some result ∧ result.val ≥ 1 ⦄ := by
  sorry

/-- **Spec theorem for `<RegexCaptures as Captures>::get`**

Looks up capture group `i` via `Captures::get_group` and constructs
`Match::new sp.start sp.end` (valid because `AutoCapturesClause` guarantees
`sp.start ≤ sp.end`); returns `none` for absent or out-of-range indices.
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::get_group`, `Match::new`; assumed clauses: `AutoCapturesClause`,
`GrepMatchNewClause`). -/
@[step]
theorem RegexCaptures.get_spec (self : RegexCaptures) (i : Usize)
    (h_caps : AutoCapturesClause) (h_m : GrepMatchNewClause) :
    Grep_matcherCaptures.get self i ⦃ (result : Option Match) =>
      match capsGroupSpan self.caps i, result with
      | none, none => True
      | some (lo, hi), some m => matchEndpoints m lo hi
      | _, _ => False ⦄ := by
  sorry

-- ============================================================================
-- RegexMatcher (`grep_matcher::Matcher` impl — all 10 overridden methods)
-- ============================================================================

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_at`**

Searches `haystack[atPos..haystack.length]` via `makeSpanInput` and
`Regex::find`, mapping any `AutoMatch` through `Match::{start, end}` and
`Match::new`. Handles both active searches (`atPos ≤ haystack.length`, yielding
ordered absolute offsets `atPos ≤ lo ≤ hi ≤ haystack.length`) and the valid
completed-search state (`atPos = haystack.length + 1`, returning `Ok none`);
starts `> haystack.length + 1` panic inside `Input::span`.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::find`, `Match::{start, end}`, `grep_matcher::Match::new`; assumed
clauses: `AutoFindClause`, `GrepMatchNewClause`). -/
@[step]
theorem RegexMatcher.find_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : atPos.val ≤ haystack.length + 1)
    (h_find : AutoFindClause) (h_m : GrepMatchNewClause) :
    Grep_matcherMatcherRegexCapturesNoError.find_at self haystack atPos
      ⦃ (result : CoreResult (Option Match) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          (atPos.val = haystack.length + 1 → o = none) ∧
          match regexFindSpan self.regex haystack atPos, o with
          | none, none => True
          | some (lo, hi), some m =>
            matchEndpoints m lo hi ∧
            atPos.val ≤ lo.val ∧ hi.val ≤ haystack.length
          | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::new_captures`**

Allocates a fresh, empty `RegexCaptures` buffer compatible with `self.regex`
(`capsCompatible`, `is_match = false`, all groups `none`).
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Regex::create_captures`; assumed clause: `AutoCapturesClause`). -/
@[step]
theorem RegexMatcher.new_captures_spec (self : RegexMatcher)
    (h_caps : AutoCapturesClause) :
    Grep_matcherMatcherRegexCapturesNoError.new_captures self
      ⦃ (result : CoreResult RegexCaptures NoError) =>
        match result with
        | .Err _ => False
        | .Ok rc =>
          capsCompatible self.regex rc ∧
          capsIsMatchView rc.caps = false ∧
          ∀ i : Usize, capsGroupSpan rc.caps i = none ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_count`**

Returns `regexGroupCount self.regex` (`≥ 1`), forwarding to
`Regex::captures_len`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Regex::captures_len`; assumed clause: `AutoCapturesClause`). -/
@[step]
theorem RegexMatcher.capture_count_spec (self : RegexMatcher)
    (h_caps : AutoCapturesClause) :
    Grep_matcherMatcherRegexCapturesNoError.capture_count self
      ⦃ (result : Usize) =>
        regexGroupCount self.regex = some result ∧ result.val ≥ 1 ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_index`**

Looks up named capture group `groupName` in pattern `PatternID::ZERO`,
returning `regexGroupIndex self.regex groupName` (bounded `< capture_count`
when `some`).
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Regex::group_info`,
`PatternID::ZERO`, `GroupInfo::to_index`; assumed clause: `AutoCapturesClause`). -/
@[step]
theorem RegexMatcher.capture_index_spec (self : RegexMatcher) (groupName : Str)
    (h_caps : AutoCapturesClause) :
    Grep_matcherMatcherRegexCapturesNoError.capture_index self groupName
      ⦃ (result : Option Usize) =>
        result = regexGroupIndex self.regex groupName ∧
        ∀ idx n, result = some idx → regexGroupCount self.regex = some n →
          idx.val < n.val ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::try_find_iter`**

Iterates the finite non-overlapping ordered match sequence yielded by
`Regex::find_iter` + `FindMatches::next`, folding the deterministic callback
transition `step` via `foldFindMatches`: returns `Ok (Ok ())` on exhaustion
(invoking zero callbacks when no matches exist) or on the first `Ok false`, and
propagates the exact `Ok (Err err)` on the first callback error.
Claim: `conditional` on `h_iter`, `h_m`, and `h_cb`. -/
@[step]
theorem RegexMatcher.try_find_iter_spec {F E : Type _}
    (fnInst : FnMut F Match (CoreResult Bool E))
    (self : RegexMatcher) (haystack : Slice U8) (matched : F)
    (step : F → Match → CoreResult Bool E × F)
    (h_iter : AutoFindIterClause) (h_m : GrepMatchNewClause)
    (h_cb : ∀ (f : F) (m : Match),
      fnInst.call_mut f m ⦃ (r : CoreResult Bool E) (f' : F) =>
        (r, f') = step f m ⦄) :
    Grep_matcherMatcherRegexCapturesNoError.try_find_iter fnInst self haystack matched
      ⦃ (result : CoreResult (CoreResult Unit E) NoError) =>
        match result with
        | .Err _ => False
        | .Ok inner =>
          ∃ ms : List Match,
            (∀ m ∈ ms, ∃ lo hi : Usize,
              matchEndpoints m lo hi ∧ hi.val ≤ haystack.length) ∧
            inner = (foldFindMatches step ms matched).1 ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::captures_at`**

Searches `haystack[atPos..haystack.length]` with compatible `caps`, returning
`(Ok b, caps')` where `caps'` is updated by `Regex::search_captures`,
`b = capsIsMatchView caps'.caps`, group 0 matches `regexFindSpan` whenever
`b = true`, and the completed-search state (`atPos = haystack.length + 1`)
returns `Ok false` with cleared match state.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::search_captures`, `Captures::is_match`; assumed clause:
`AutoCapturesClause`). -/
@[step]
theorem RegexMatcher.captures_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize) (caps : RegexCaptures)
    (h_at : atPos.val ≤ haystack.length + 1)
    (h_compat : capsCompatible self.regex caps)
    (h_caps : AutoCapturesClause) :
    Grep_matcherMatcherRegexCapturesNoError.captures_at self haystack atPos caps
      ⦃ (res : CoreResult Bool NoError) (caps' : RegexCaptures) =>
        match res with
        | .Err _ => False
        | .Ok b =>
          regexSearchCapsView self.regex haystack atPos caps.caps = some caps'.caps ∧
          capsCompatible self.regex caps' ∧
          b = capsIsMatchView caps'.caps ∧
          (atPos.val = haystack.length + 1 → b = false) ∧
          (b = true ↔ (regexFindSpan self.regex haystack atPos).isSome) ∧
          (∀ sp, capsGroupSpan caps'.caps 0#usize = some sp →
            regexFindSpan self.regex haystack atPos = some sp) ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::shortest_match_at`**

Returns the leftmost half-match end offset in `haystack[atPos..haystack.length]`
via `Regex::search_half` and `HalfMatch::offset` (note: per `grep_matcher::Matcher`
and `regex-automata`, this returns an end offset of the leftmost-first match,
not necessarily the globally shortest alternative). Handles both active
searches (`atPos ≤ haystack.length`, yielding `atPos ≤ off ≤ haystack.length`)
and the valid completed-search state (`atPos = haystack.length + 1`, returning
`Ok none`).
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::search_half`, `HalfMatch::offset`; assumed clause:
`AutoHalfMatchClause`). -/
@[step]
theorem RegexMatcher.shortest_match_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : atPos.val ≤ haystack.length + 1)
    (h_half : AutoHalfMatchClause) :
    Grep_matcherMatcherRegexCapturesNoError.shortest_match_at self haystack atPos
      ⦃ (result : CoreResult (Option Usize) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          (atPos.val = haystack.length + 1 → o = none) ∧
          o = regexHalfMatchOffset self.regex haystack atPos ∧
          (∀ off, o = some off → atPos.val ≤ off.val ∧ off.val ≤ haystack.length) ⦄ := by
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

When `self.fast_line_regex = some fre`, runs `fre.search_half` on `haystack`
and maps any half-match offset `off ≤ haystack.length` to
`LineMatchKind::Candidate off` (with no false negatives relative to `self.regex`
when `regexMatcherInvariant self` holds); when `self.fast_line_regex = none`,
delegates to `shortest_match_at self haystack 0` and maps any offset to
`LineMatchKind::Confirmed off`.
Claim: `conditional` on `h_half` (`AutoHalfMatchClause`). -/
@[step]
theorem RegexMatcher.find_candidate_line_spec (self : RegexMatcher)
    (haystack : Slice U8)
    (h_inv : regexMatcherInvariant self)
    (h_half : AutoHalfMatchClause) :
    Grep_matcherMatcherRegexCapturesNoError.find_candidate_line self haystack
      ⦃ (result : CoreResult (Option LineMatchKind) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          match self.fast_line_regex with
          | some fre =>
            o = (regexHalfMatchOffset fre haystack 0#usize).map .Candidate ∧
            (o = none → regexFindSpan self.regex haystack 0#usize = none) ∧
            (∀ off, o = some (.Candidate off) → off.val ≤ haystack.length)
          | none =>
            o = (regexHalfMatchOffset self.regex haystack 0#usize).map .Confirmed ∧
            (∀ off, o = some (.Confirmed off) → off.val ≤ haystack.length) ⦄ := by
  sorry

end grep_regex.matcher
