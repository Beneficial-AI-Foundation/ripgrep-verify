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
open Specs.Defs.AeneasCommon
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
        regexSetterPost { self.config with case_insensitive := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::case_smart`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.case_smart_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_smart self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with case_smart := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::multi_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.multi_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.multi_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with multi_line := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dot_matches_new_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dot_matches_new_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.dot_matches_new_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with dot_matches_new_line := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::swap_greed`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.swap_greed_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.swap_greed self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with swap_greed := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::ignore_whitespace`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.ignore_whitespace_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.ignore_whitespace self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with ignore_whitespace := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::unicode`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.unicode_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.unicode self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with unicode := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::octal`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.octal_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.octal self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with octal := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with size_limit := bytes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dfa_size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dfa_size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.dfa_size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with dfa_size_limit := bytes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::nest_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.nest_limit_spec
    (self : RegexMatcherBuilder) (limit : U32) :
    RegexMatcherBuilder.nest_limit self limit
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with nest_limit := limit } res back ⦄ := by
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
        regexSetterPost { self.config with ban := byte } res back ⦄ := by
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
        regexSetterPost { self.config with word := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::fixed_strings`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.fixed_strings_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.fixed_strings self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with fixed_strings := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::whole_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.whole_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.whole_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with whole_line := yes } res back ⦄ := by
  sorry

-- ============================================================================
-- RegexMatcherBuilder compilation & RegexMatcher constructors
-- ============================================================================

/-- **Spec theorem for `RegexMatcherBuilder::build_many`**

Compiles an alternation of stable UTF-8 patterns (`asRefStrStable` +
`patternsFitIsize`) under `self.config`. Requires ASCII `ban_byte` only when
the original-configuration parser+translator prefix actually reaches
`ban::check` (`reachesBanCheck`); direct literal paths and earlier parse or
translation errors return cleanly even with a non-ASCII `ban_byte`. On `Ok m`,
establishes `compiledMatcherSpec env` (binding `m.regex`, `m.fast_line_regex`,
`m.non_matching_bytes`, `m.config.line_terminator`, all non-terminator config
fields, and `regexMatcherInvariant env m`); on `Err e`, establishes
stage-ordered `compiledBuildErrorSpec`.

Formatting-erasure narrowing (`#157` precedent):
- Direct fixed-string literal compilation (`isFixedStringsPath = some true`)
  preserves exact literal byte sequences un-erased into `Hir::literal` /
  `Hir::alternation`.
- Parser-path compilation (`isFixedStringsPath = some false`) is narrowed to
  pinned Aeneas's erased `core.fmt.Arguments = Unit` model; preserving the
  pattern string across `format!("(?:{})", ...)` and formatting the size-limit
  value in `Error::regex` remain source-level obligations outside Lean.

Documented upstream Rust behaviors & observer boundary:
- Case folding (`case_insensitive` / `case_smart`) forces the parser path and
  turns an empty pattern slice into `""` rather than an empty alternation.
- The direct literal fast path bypasses `ban_byte` and `line_terminator`
  validation when the terminator byte is absent from the literals, and does not
  check `ignore_whitespace` on ordinary patterns without regex metacharacters.
- API is delimited to stable, side-effect-free `AsRef<str>` conversions
  (`asRefStrStable`).
- Diagnostic log records emitted by `opaque-089`..`opaque-093` are unproved
  observer obligations outside the pure `Result Unit` Lean model.
Claim: `conditional`, `narrowed` (on `h_as_ref`, `h_cap`, `h_ban`, `h_deps`,
and parser-path formatting erasure). -/
@[step]
theorem RegexMatcherBuilder.build_many_spec (env : GrEnv) {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (viewOf : P → String)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_ban : reachesBanCheck inst self.config patterns →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcherBuilder.build_many inst self patterns
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m => compiledMatcherSpec env inst self.config patterns m
        | .Err e => compiledBuildErrorSpec inst self.config patterns e ⦄ := by
  sorry

/-- **Panic path for `RegexMatcherBuilder::build_many` (non-ASCII `ban_byte`)**

When `ban_byte(Some(b))` has `isAsciiByte b = false` AND the original
configuration reaches `ban::check` (`reachesBanCheck`, keeping
`self.config.line_terminator` intact so earlier parse/translate failures do not
satisfy `h_reach`), `ban::check` panics via `assert!(byte.is_ascii())`.
Requires only the minimal prefix dependency bundle `GrepRegexPrefixDeps env`.
Claim: `conditional`, `narrowed` (on `h_ban`, `h_non_ascii`, `h_reach`,
`h_as_ref`, `h_cap`, `h_prefix`, and parser-path formatting erasure). -/
theorem RegexMatcherBuilder.build_many_non_ascii_ban_panic (env : GrEnv)
    {P : Type _} (inst : AsRef P Str) (self : RegexMatcherBuilder)
    (patterns : Slice P) (viewOf : P → String) (b : U8)
    (h_ban : self.config.ban = some b)
    (h_non_ascii : isAsciiByte b = false)
    (h_reach : reachesBanCheck inst self.config patterns)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_prefix : GrepRegexPrefixDeps env) :
    RegexMatcherBuilder.build_many inst self patterns = fail .assertionFailure := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build`**

Compiles a single valid UTF-8 `pattern` by wrapping it into
`singletonStrSlice pattern` and calling `build_many` with `singletonStrAsRef`,
establishing the same unified `compiledMatcherSpec env` /
`compiledBuildErrorSpec` postcondition as `build_many_spec`.
Formatting-erasure narrowing (`#157` precedent) applies on the parser path.
Claim: `conditional`, `narrowed` (on `h_utf8`, `h_cap`, `h_ban`, `h_deps`, and
parser-path formatting erasure). -/
@[step]
theorem RegexMatcherBuilder.build_spec (env : GrEnv)
    (self : RegexMatcherBuilder) (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_ban : reachesBanCheck singletonStrAsRef self.config (singletonStrSlice pattern) →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcherBuilder.build self pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m =>
          compiledMatcherSpec env singletonStrAsRef self.config (singletonStrSlice pattern) m
        | .Err e =>
          compiledBuildErrorSpec singletonStrAsRef self.config (singletonStrSlice pattern) e ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build_literals`**

Delegates directly to `RegexMatcherBuilder::build_many` under `self.config`
(preserving incoming `self.config.fixed_strings` verbatim without setting it to
`true`). Formatting-erasure narrowing (`#157` precedent) applies on the parser
path.
Claim: `conditional`, `narrowed` (on `h_as_ref`, `h_cap`, `h_ban`, `h_deps`,
and parser-path formatting erasure). -/
@[step]
theorem RegexMatcherBuilder.build_literals_spec (env : GrEnv) {B : Type _}
    (inst : AsRef B Str) (self : RegexMatcherBuilder) (literals : Slice B)
    (viewOf : B → String)
    (h_as_ref : asRefStrStable inst literals viewOf)
    (h_cap : patternsFitIsize (literals.val.map viewOf))
    (h_ban : reachesBanCheck inst self.config literals →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcherBuilder.build_literals inst self literals
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m => compiledMatcherSpec env inst self.config literals m
        | .Err e => compiledBuildErrorSpec inst self.config literals e ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new`**

Compiles `pattern` with `defaultRegexConfig` (`ban = none`,
`line_terminator = none`): establishes the unified `compiledMatcherSpec env`
(plus `m.config.line_terminator = none`) on `Ok m`, and
`compiledBuildErrorSpec` with `ErrorKind.Regex _` only on `Err e`.
Formatting-erasure narrowing (`#157` precedent) applies on the parser path.
Claim: `conditional`, `narrowed` (on `h_utf8`, `h_cap`, `h_deps`, and
parser-path formatting erasure). -/
@[step]
theorem RegexMatcher.new_spec (env : GrEnv) (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcher.new pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m =>
          compiledMatcherSpec env singletonStrAsRef defaultRegexConfig
            (singletonStrSlice pattern) m ∧
          m.config.line_terminator = none
        | .Err e =>
          compiledBuildErrorSpec singletonStrAsRef defaultRegexConfig
            (singletonStrSlice pattern) e ∧
          match e.kind with
          | .Regex _ => True
          | _ => False ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new_line_matcher`**

Compiles `pattern` with `lfLineTermConfig lt` where
`LineTerminator::byte 10#u8 = ok lt` (`is_crlf = false`, `as_byte = 10#u8`,
`ban = none`): establishes the unified `compiledMatcherSpec env` on `Ok m`, and
`compiledBuildErrorSpec` restricting `Err e` to `ErrorKind.Regex _` or
single-character `ErrorKind.NotAllowed "\n"`. Formatting-erasure narrowing
(`#157` precedent) applies on the parser path.
Claim: `conditional`, `narrowed` (on `h_utf8`, `h_cap`, `h_deps`, and
parser-path formatting erasure). -/
@[step]
theorem RegexMatcher.new_line_matcher_spec (env : GrEnv)
    (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcher.new_line_matcher pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        ∃ lt : LineTerminator,
          LineTerminator.byte 10#u8 = ok lt ∧
          lineTermIsCrlf lt = some false ∧
          lineTermByte lt = some 10#u8 ∧
          match result with
          | .Ok m =>
            compiledMatcherSpec env singletonStrAsRef (lfLineTermConfig lt)
              (singletonStrSlice pattern) m
          | .Err e =>
            compiledBuildErrorSpec singletonStrAsRef (lfLineTermConfig lt)
              (singletonStrSlice pattern) e ∧
            match e.kind with
            | .Regex _ => True
            | .NotAllowed s => s = String.singleton (Char.ofNat 10)
            | _ => False ⦄ := by
  sorry

-- ============================================================================
-- RegexCaptures (`grep_matcher::Captures` impl)
-- ============================================================================

/-- **Spec theorem for `<RegexCaptures as Captures>::len`**

Returns the capture storage slot count `(env.schemaOf re).allGroupLen` (`≥ 1`,
which may exceed `Regex::captures_len` when HIR simplification leaves sparse
capture indices such as `(a){0}(?P<x>b)`), forwarding to
`Captures::group_info` and `GroupInfo::all_group_len`. Scoped strictly to full
capture buffers created for reachable wrapper regexes (`capsCompatible`).
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::group_info`, `GroupInfo::all_group_len`; assumed clause:
`AutoCapturesMetaClause env`). -/
@[step]
theorem RegexCaptures.len_spec (env : GrEnv) (re : MetaRegex)
    (self : RegexCaptures)
    (h_compat : capsCompatible env re self)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherCaptures.len self ⦃ (result : Usize) =>
      result.val = (env.schemaOf re).allGroupLen ∧
      capsGroupCount self.caps = some result ∧
      result.val ≥ 1 ⦄ := by
  sorry

/-- **Spec theorem for `<RegexCaptures as Captures>::get`**

Looks up capture slot `i` via `Captures::get_group` on a full capture buffer
compatible with reachable `re` and constructs `Match::new sp.start sp.end`
preserving observable endpoints via `env.matchView`; returns `none` for absent
or out-of-range indices (including sparse placeholder indices).
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::get_group`, `Match::new`; assumed clauses: `AutoCapturesGetClause env`,
`GrepMatchNewClause env`). -/
@[step]
theorem RegexCaptures.get_spec (env : GrEnv) (re : MetaRegex)
    (self : RegexCaptures) (i : Usize)
    (h_compat : capsCompatible env re self)
    (h_get : AutoCapturesGetClause env) (h_m : GrepMatchNewClause env) :
    Grep_matcherCaptures.get self i ⦃ (result : Option Match) =>
      match capsGroupSpan self.caps i, result with
      | none, none => True
      | some (lo, hi), some m =>
        matchEndpoints env m lo hi ∧ i.val < (env.schemaOf re).allGroupLen
      | _, _ => False ⦄ := by
  sorry

-- ============================================================================
-- RegexMatcher (`grep_matcher::Matcher` impl — all 10 overridden methods)
-- ============================================================================

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_at`**

Searches `haystack[atPos..haystack.length]` on a valid search start
(`ValidSearchStart haystack atPos`: representable arbitrary byte slice with
`atPos ≤ len + 1`) via `makeSpanInput` and `Regex::find`, binding the result to
`env.firstMatch` and observable `matchEndpoints env m lo hi`. Completed searches
(`atPos = haystack.length + 1`) return `Ok none`; starts `> haystack.length + 1`
panic inside `Input::span`.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::find`, `Match::{start, end}`, `grep_matcher::Match::new`; assumed
clauses: `AutoFindClause env`, `GrepMatchNewClause env`). -/
@[step]
theorem RegexMatcher.find_at_spec (env : GrEnv) (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : ValidSearchStart haystack atPos)
    (h_find : AutoFindClause env) (h_m : GrepMatchNewClause env) :
    Grep_matcherMatcherRegexCapturesNoError.find_at self haystack atPos
      ⦃ (result : CoreResult (Option Match) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          (atPos.val = haystack.length + 1 → o = none) ∧
          match env.firstMatch self.regex haystack.val atPos.val, o with
          | none, none => regexFindSpan self.regex haystack atPos = none
          | some (loN, hiN), some m =>
            ∃ lo hi : Usize,
              lo.val = loN ∧ hi.val = hiN ∧
              regexFindSpan self.regex haystack atPos = some (lo, hi) ∧
              matchEndpoints env m lo hi ∧
              atPos.val ≤ lo.val ∧ hi.val ≤ haystack.length
          | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::new_captures`**

Allocates a fresh, empty full `RegexCaptures` buffer for reachable wrapper
`self.regex`, establishing `capsCompatible env self.regex rc`, `is_match = false`,
and all capture slots `none`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Regex::create_captures`; assumed clause: `AutoCapturesNewClause env`). -/
@[step]
theorem RegexMatcher.new_captures_spec (env : GrEnv) (self : RegexMatcher)
    (h_reach : env.reachableRegex self.regex)
    (h_new : AutoCapturesNewClause env) :
    Grep_matcherMatcherRegexCapturesNoError.new_captures self
      ⦃ (result : CoreResult RegexCaptures NoError) =>
        match result with
        | .Err _ => False
        | .Ok rc =>
          capsCompatible env self.regex rc ∧
          capsIsMatchView rc.caps = false ∧
          ∀ i : Usize, capsGroupSpan rc.caps i = none ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_count`**

Returns the reported capture count `(env.schemaOf self.regex).capturesLen`
(`≥ 1`), forwarding to `Regex::captures_len` (note: storage slot extent
`RegexCaptures::len` is `allGroupLen ≥ capturesLen` and may exceed
`capture_count` when HIR simplification leaves sparse indices).
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Regex::captures_len`; assumed clause: `AutoCapturesMetaClause env`). -/
@[step]
theorem RegexMatcher.capture_count_spec (env : GrEnv) (self : RegexMatcher)
    (h_reach : env.reachableRegex self.regex)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherMatcherRegexCapturesNoError.capture_count self
      ⦃ (result : Usize) =>
        result.val = (env.schemaOf self.regex).capturesLen ∧
        regexGroupCount self.regex = some result ∧
        result.val ≥ 1 ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_index`**

Looks up named capture group `groupName` in pattern `PatternID::ZERO`,
returning `regexGroupIndex self.regex groupName`, matching
`(env.schemaOf self.regex).namedIndex groupName.val`, and bounded strictly below
the storage extent `(env.schemaOf self.regex).allGroupLen` (accounting for
sparse group indices such as `(a){0}(?P<x>b)` where `"x"` has index `2` and
`capturesLen = 2 < allGroupLen = 3`).
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Regex::group_info`,
`PatternID::ZERO`, `GroupInfo::to_index`; assumed clause:
`AutoCapturesMetaClause env`). -/
@[step]
theorem RegexMatcher.capture_index_spec (env : GrEnv) (self : RegexMatcher)
    (groupName : Str)
    (h_reach : env.reachableRegex self.regex)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherMatcherRegexCapturesNoError.capture_index self groupName
      ⦃ (result : Option Usize) =>
        result = regexGroupIndex self.regex groupName ∧
        (match (env.schemaOf self.regex).namedIndex groupName.val, result with
         | none, none => True
         | some idxN, some idx =>
           idx.val = idxN ∧ idx.val < (env.schemaOf self.regex).allGroupLen
         | _, _ => False) ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::try_find_iter`**

Iterates the exact shared non-overlapping ordered match sequence
`env.iterMatches self.regex haystack.val` (satisfying
`ValidNonOverlappingMatches`, including empty-match progress), converting every
engine match in exact order via `Match::new` (observable `matchEndpoints env`)
and folding the deterministic callback transition `step` via `foldFindMatches`:
returns `Ok (Ok ())` on exhaustion or first `Ok false`, and propagates the
exact `Ok (Err err)` on first callback error.
Claim: `conditional` on `h_hay`, `h_iter`, `h_m`, and `h_cb`. -/
@[step]
theorem RegexMatcher.try_find_iter_spec (env : GrEnv) {F E : Type _}
    (fnInst : FnMut F Match (CoreResult Bool E))
    (self : RegexMatcher) (haystack : Slice U8) (matched : F)
    (step : F → Match → CoreResult Bool E × F)
    (h_hay : RepresentableHaystack haystack)
    (h_iter : AutoFindIterClause env) (h_m : GrepMatchNewClause env)
    (h_cb : ∀ (f : F) (m : Match),
      fnInst.call_mut f m ⦃ (r : CoreResult Bool E) (f' : F) =>
        (r, f') = step f m ⦄) :
    Grep_matcherMatcherRegexCapturesNoError.try_find_iter fnInst self haystack matched
      ⦃ (result : CoreResult (CoreResult Unit E) NoError) =>
        match result with
        | .Err _ => False
        | .Ok inner =>
          ValidNonOverlappingMatches haystack.length (env.iterMatches self.regex haystack.val) ∧
          ∃ ms : List Match,
            List.Forall₂
              (fun (p : Usize × Usize) (m : Match) => matchEndpoints env m p.1 p.2)
              (env.iterMatches self.regex haystack.val) ms ∧
            inner = (foldFindMatches step ms matched).1 ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::captures_at`**

Searches `haystack[atPos..haystack.length]` (`ValidSearchStart`) with a full
capture buffer compatible with reachable `self.regex`, returning `(Ok b, caps')`
preserving `capsCompatible`: on match (`b = true`), group `0` equals
`env.firstMatch` and every participating subgroup `i` equals `env.capsSlots`
within `[lo, hi]` and `< allGroupLen`; on non-match (`b = false`, including
completed search `atPos = haystack.length + 1`), group `0` is `none` and
non-zero slots remain unspecified per the `grep_matcher::Matcher` trait.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::search_captures`, `Captures::is_match`; assumed clause:
`AutoCapturesSearchClause env`). -/
@[step]
theorem RegexMatcher.captures_at_spec (env : GrEnv) (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize) (caps : RegexCaptures)
    (h_at : ValidSearchStart haystack atPos)
    (h_compat : capsCompatible env self.regex caps)
    (h_search : AutoCapturesSearchClause env) :
    Grep_matcherMatcherRegexCapturesNoError.captures_at self haystack atPos caps
      ⦃ (res : CoreResult Bool NoError) (caps' : RegexCaptures) =>
        match res with
        | .Err _ => False
        | .Ok b =>
          regexSearchCapsView self.regex haystack atPos caps.caps = some caps'.caps ∧
          capsCompatible env self.regex caps' ∧
          b = capsIsMatchView caps'.caps ∧
          (atPos.val = haystack.length + 1 → b = false) ∧
          match env.firstMatch self.regex haystack.val atPos.val with
          | none =>
            b = false ∧ capsGroupSpan caps'.caps 0#usize = none
          | some (lo, hi) =>
            b = true ∧
            (∃ loU hiU : Usize, loU.val = lo ∧ hiU.val = hi ∧
              capsGroupSpan caps'.caps 0#usize = some (loU, hiU)) ∧
            ∀ i : Usize,
              match env.capsSlots self.regex haystack.val atPos.val i.val,
                    capsGroupSpan caps'.caps i with
              | none, none => True
              | some (sN, eN), some (s, e) =>
                s.val = sN ∧ e.val = eN ∧
                i.val < (env.schemaOf self.regex).allGroupLen ∧
                lo ≤ sN ∧ sN ≤ eN ∧ eN ≤ hi
              | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::shortest_match_at`**

Returns the leftmost half-match end offset in `haystack[atPos..haystack.length]`
(`ValidSearchStart`) via `Regex::search_half` and `HalfMatch::offset`, bound to
`env.halfMatch` (existence-equivalent to `env.firstMatch`, preserving the
trait's allowed choice of end offset rather than asserting global minimality).
Completed searches (`atPos = haystack.length + 1`) return `Ok none`.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::search_half`, `HalfMatch::offset`; assumed clause:
`AutoHalfMatchClause env`). -/
@[step]
theorem RegexMatcher.shortest_match_at_spec (env : GrEnv) (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : ValidSearchStart haystack atPos)
    (h_half : AutoHalfMatchClause env) :
    Grep_matcherMatcherRegexCapturesNoError.shortest_match_at self haystack atPos
      ⦃ (result : CoreResult (Option Usize) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          (atPos.val = haystack.length + 1 → o = none) ∧
          o = regexHalfMatchOffset self.regex haystack atPos ∧
          (o.isSome ↔ (env.firstMatch self.regex haystack.val atPos.val).isSome) ∧
          match env.halfMatch self.regex haystack.val atPos.val, o with
          | none, none => True
          | some offN, some off =>
            off.val = offN ∧ atPos.val ≤ off.val ∧ off.val ≤ haystack.length
          | _, _ => False ⦄ := by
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

On a representable byte haystack (`h_hay`), when `self.fast_line_regex = some fre`,
runs `fre.search_half` directly on raw `Input::new(haystack)` (matching
`regexRawHalfMatchOffset fre haystack`, which also equals
`regexHalfMatchOffset fre haystack 0` by `AutoSearchCoherence`) and maps any
half-match offset `off ≤ haystack.length` to `LineMatchKind::Candidate off`
(with no false negatives relative to `env.firstMatch self.regex haystack.val 0`
by `h_inv`); when `self.fast_line_regex = none`, delegates to
`shortest_match_at self haystack 0` (explicitly spanned `0..len` half-search)
and maps any offset to `LineMatchKind::Confirmed off`.
Claim: `conditional`, `opaque-passthrough` (delegates to raw `Input::new` +
`Regex::search_half` on the fast branch and `shortest_match_at` on the fallback
branch; conditional on `h_hay`, `h_inv`, and `h_half`). -/
@[step]
theorem RegexMatcher.find_candidate_line_spec (env : GrEnv)
    (self : RegexMatcher) (haystack : Slice U8)
    (h_hay : RepresentableHaystack haystack)
    (h_inv : regexMatcherInvariant env self)
    (h_half : AutoHalfMatchClause env) :
    Grep_matcherMatcherRegexCapturesNoError.find_candidate_line self haystack
      ⦃ (result : CoreResult (Option LineMatchKind) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          match self.fast_line_regex with
          | some fre =>
            o = (regexRawHalfMatchOffset fre haystack).map .Candidate ∧
            o = (regexHalfMatchOffset fre haystack 0#usize).map .Candidate ∧
            (o = none → env.firstMatch self.regex haystack.val 0 = none) ∧
            (∀ off, o = some (.Candidate off) → off.val ≤ haystack.length)
          | none =>
            o = (regexHalfMatchOffset self.regex haystack 0#usize).map .Confirmed ∧
            (∀ off, o = some (.Confirmed off) → off.val ≤ haystack.length) ⦄ := by
  sorry

end grep_regex.matcher
