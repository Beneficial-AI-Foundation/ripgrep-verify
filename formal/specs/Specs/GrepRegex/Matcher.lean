import Proofs.GrepRegex.Matcher

open Aeneas Aeneas.Std Result
open grep_regex grep_regex.config grep_regex.error grep_regex.grep_matcher
open grep_regex.matcher
open core.convert core.ops.function
open Specs.Defs.GrepRegex
open RegexMatcherBuilder.Insts RegexCaptures.Insts RegexMatcher.Insts

namespace Specs.GrepRegex.Matcher

recall RegexMatcherBuilder.new_spec :
    RegexMatcherBuilder.new ⦃ (result : RegexMatcherBuilder) =>
      result.config = defaultRegexConfig ⦄

recall RegexMatcherBuilder.default_spec :
    CoreDefaultDefault.default ⦃ (result : RegexMatcherBuilder) =>
      result.config = defaultRegexConfig ⦄

recall RegexMatcherBuilder.case_insensitive_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_insensitive self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with case_insensitive := yes } res back ⦄

recall RegexMatcherBuilder.case_smart_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_smart self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with case_smart := yes } res back ⦄

recall RegexMatcherBuilder.multi_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.multi_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with multi_line := yes } res back ⦄

recall RegexMatcherBuilder.dot_matches_new_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.dot_matches_new_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with dot_matches_new_line := yes } res back ⦄

recall RegexMatcherBuilder.swap_greed_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.swap_greed self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with swap_greed := yes } res back ⦄

recall RegexMatcherBuilder.ignore_whitespace_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.ignore_whitespace self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with ignore_whitespace := yes } res back ⦄

recall RegexMatcherBuilder.unicode_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.unicode self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with unicode := yes } res back ⦄

recall RegexMatcherBuilder.octal_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.octal self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with octal := yes } res back ⦄

recall RegexMatcherBuilder.size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with size_limit := bytes } res back ⦄

recall RegexMatcherBuilder.dfa_size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.dfa_size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with dfa_size_limit := bytes } res back ⦄

recall RegexMatcherBuilder.nest_limit_spec
    (self : RegexMatcherBuilder) (limit : U32) :
    RegexMatcherBuilder.nest_limit self limit
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with nest_limit := limit } res back ⦄

recall RegexMatcherBuilder.line_terminator_spec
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
        back = id ⦄

recall RegexMatcherBuilder.ban_byte_spec
    (self : RegexMatcherBuilder) (byte : Option U8) :
    RegexMatcherBuilder.ban_byte self byte
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with ban := byte } res back ⦄

recall RegexMatcherBuilder.crlf_spec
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
        back = id ⦄

recall RegexMatcherBuilder.word_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.word self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with word := yes } res back ⦄

recall RegexMatcherBuilder.fixed_strings_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.fixed_strings self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with fixed_strings := yes } res back ⦄

recall RegexMatcherBuilder.whole_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.whole_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        builderSetterPost { self.config with whole_line := yes } res back ⦄

recall RegexMatcherBuilder.build_many_spec {P : Type _}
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
            regexBuildErrorValid self.config fp e ⦄

recall RegexMatcherBuilder.build_many_non_ascii_ban_panic {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (viewOf : P → String) (b : U8)
    (h_ban : self.config.ban = some b)
    (h_non_ascii : isAsciiByte b = false)
    (h_reach : reachesBanCheck inst self.config patterns)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_deps : GrepRegexBuildDeps) :
    RegexMatcherBuilder.build_many inst self patterns = fail .assertionFailure

recall RegexMatcherBuilder.build_spec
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
          ∃ fp : Bool, regexBuildErrorValid self.config fp e ⦄

recall RegexMatcherBuilder.build_literals_spec {B : Type _}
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
            regexBuildErrorValid self.config fp e ⦄

recall RegexMatcher.new_spec (pattern : Str) (patStr : String)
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
          | _ => False ⦄

recall RegexMatcher.new_line_matcher_spec (pattern : Str) (patStr : String)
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
          | _ => False ⦄

recall RegexCaptures.len_spec (self : RegexCaptures)
    (h_caps : AutoCapturesClause) :
    Grep_matcherCaptures.len self ⦃ (result : Usize) =>
      capsGroupCount self.caps = some result ∧ result.val ≥ 1 ⦄

recall RegexCaptures.get_spec (self : RegexCaptures) (i : Usize)
    (h_caps : AutoCapturesClause) (h_m : GrepMatchNewClause) :
    Grep_matcherCaptures.get self i ⦃ (result : Option Match) =>
      match capsGroupSpan self.caps i, result with
      | none, none => True
      | some (lo, hi), some m => matchEndpoints m lo hi
      | _, _ => False ⦄

recall RegexMatcher.find_at_spec (self : RegexMatcher)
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
          | _, _ => False ⦄

recall RegexMatcher.new_captures_spec (self : RegexMatcher)
    (h_caps : AutoCapturesClause) :
    Grep_matcherMatcherRegexCapturesNoError.new_captures self
      ⦃ (result : CoreResult RegexCaptures NoError) =>
        match result with
        | .Err _ => False
        | .Ok rc =>
          capsCompatible self.regex rc ∧
          capsIsMatchView rc.caps = false ∧
          ∀ i : Usize, capsGroupSpan rc.caps i = none ⦄

recall RegexMatcher.capture_count_spec (self : RegexMatcher)
    (h_caps : AutoCapturesClause) :
    Grep_matcherMatcherRegexCapturesNoError.capture_count self
      ⦃ (result : Usize) =>
        regexGroupCount self.regex = some result ∧ result.val ≥ 1 ⦄

recall RegexMatcher.capture_index_spec (self : RegexMatcher) (groupName : Str)
    (h_caps : AutoCapturesClause) :
    Grep_matcherMatcherRegexCapturesNoError.capture_index self groupName
      ⦃ (result : Option Usize) =>
        result = regexGroupIndex self.regex groupName ∧
        ∀ idx n, result = some idx → regexGroupCount self.regex = some n →
          idx.val < n.val ⦄

recall RegexMatcher.try_find_iter_spec {F E : Type _}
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
            inner = (foldFindMatches step ms matched).1 ⦄

recall RegexMatcher.captures_at_spec (self : RegexMatcher)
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
            regexFindSpan self.regex haystack atPos = some sp) ⦄

recall RegexMatcher.shortest_match_at_spec (self : RegexMatcher)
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
          (∀ off, o = some off → atPos.val ≤ off.val ∧ off.val ≤ haystack.length) ⦄

recall RegexMatcher.non_matching_bytes_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.non_matching_bytes self
      ⦃ (result : Option ByteSet) =>
        result = some self.non_matching_bytes ⦄

recall RegexMatcher.line_terminator_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.line_terminator self
      ⦃ (result : Option LineTerminator) =>
        result = self.config.line_terminator ⦄

recall RegexMatcher.find_candidate_line_spec (self : RegexMatcher)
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
            (∀ off, o = some (.Confirmed off) → off.val ≤ haystack.length) ⦄

end Specs.GrepRegex.Matcher
