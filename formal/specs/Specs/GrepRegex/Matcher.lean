import Proofs.GrepRegex.Matcher

open Aeneas Aeneas.Std Result
open grep_regex grep_regex.config grep_regex.error grep_regex.grep_matcher
open core.convert core.ops.function
open Specs.Defs.GrepRegex

namespace grep_regex.matcher
open RegexMatcherBuilder.Insts
open RegexCaptures.Insts
open RegexMatcher.Insts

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
        res.config = { self.config with case_insensitive := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.case_smart_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_smart self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with case_smart := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.multi_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.multi_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with multi_line := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.dot_matches_new_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.dot_matches_new_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with dot_matches_new_line := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.swap_greed_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.swap_greed self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with swap_greed := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.ignore_whitespace_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.ignore_whitespace self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with ignore_whitespace := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.unicode_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.unicode self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with unicode := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.octal_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.octal self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with octal := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with size_limit := bytes } ∧
        back = id ⦄

recall RegexMatcherBuilder.dfa_size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.dfa_size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with dfa_size_limit := bytes } ∧
        back = id ⦄

recall RegexMatcherBuilder.nest_limit_spec
    (self : RegexMatcherBuilder) (limit : U32) :
    RegexMatcherBuilder.nest_limit self limit
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with nest_limit := limit } ∧
        back = id ⦄

recall RegexMatcherBuilder.line_terminator_spec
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
        back = id ⦄

recall RegexMatcherBuilder.ban_byte_spec
    (self : RegexMatcherBuilder) (byte : Option U8) :
    RegexMatcherBuilder.ban_byte self byte
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with ban := byte } ∧
        back = id ⦄

recall RegexMatcherBuilder.crlf_spec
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
        back = id ⦄

recall RegexMatcherBuilder.word_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.word self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with word := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.fixed_strings_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.fixed_strings self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with fixed_strings := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.whole_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.whole_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        res.config = { self.config with whole_line := yes } ∧
        back = id ⦄

recall RegexMatcherBuilder.build_many_spec {P : Type _}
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
        | .Err e => regexBuildErrorValid self.config e ⦄

recall RegexMatcherBuilder.build_many_non_ascii_ban_panic {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (b : U8)
    (h_ban : self.config.ban = some b)
    (h_non_ascii : 128 ≤ b.val)
    (h_ci : self.config.case_insensitive = true)
    (h_nonempty : patterns.val ≠ [])
    (h_as_ref : asRefStrSliceSpec inst patterns)
    (h_gm : GrepMatcherExtContract)
    (h_rs : RegexSyntaxOpsContract) :
    RegexMatcherBuilder.build_many inst self patterns = fail .assertionFailure

recall RegexMatcherBuilder.build_spec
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
        | .Err e => regexBuildErrorValid self.config e ⦄

recall RegexMatcherBuilder.build_literals_spec {B : Type _}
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
        | .Err e => regexBuildErrorValid self.config e ⦄

recall RegexMatcher.new_spec (pattern : Str)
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
        | .Err e => regexBuildErrorValid defaultRegexConfig e ⦄

recall RegexMatcher.new_line_matcher_spec (pattern : Str)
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
        | .Err _ => True ⦄

recall RegexCaptures.len_spec (self : RegexCaptures)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherCaptures.len self ⦃ (_ : Usize) => True ⦄

recall RegexCaptures.get_spec (self : RegexCaptures) (i : Usize)
    (h_ra : RegexAutomataOpsContract) (h_gm : GrepMatcherExtContract) :
    Grep_matcherCaptures.get self i ⦃ (_ : Option Match) => True ⦄

recall RegexMatcher.find_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : atPos.val ≤ haystack.length)
    (h_ra : RegexAutomataOpsContract) (h_gm : GrepMatcherExtContract) :
    Grep_matcherMatcherRegexCapturesNoError.find_at self haystack atPos
      ⦃ (result : core.result.Result (Option Match) NoError) =>
        match result with
        | .Ok _ => True
        | .Err _ => False ⦄

recall RegexMatcher.find_at_oob_panic (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_oob : haystack.length < atPos.val)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.find_at self haystack atPos =
      fail .panic

recall RegexMatcher.new_captures_spec (self : RegexMatcher)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.new_captures self
      ⦃ (result : core.result.Result RegexCaptures NoError) =>
        match result with
        | .Ok _ => True
        | .Err _ => False ⦄

recall RegexMatcher.capture_count_spec (self : RegexMatcher)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.capture_count self
      ⦃ (_ : Usize) => True ⦄

recall RegexMatcher.capture_index_spec (self : RegexMatcher) (groupName : Str)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.capture_index self groupName
      ⦃ (_ : Option Usize) => True ⦄

recall RegexMatcher.try_find_iter_spec {F E : Type _}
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
        | .Err _ => False ⦄

recall RegexMatcher.captures_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize) (caps : RegexCaptures)
    (h_at : atPos.val ≤ haystack.length)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.captures_at self haystack atPos caps
      ⦃ (res : core.result.Result Bool NoError) (_ : RegexCaptures) =>
        match res with
        | .Ok _ => True
        | .Err _ => False ⦄

recall RegexMatcher.captures_at_oob_panic (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize) (caps : RegexCaptures)
    (h_oob : haystack.length < atPos.val)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.captures_at self haystack atPos caps =
      fail .panic

recall RegexMatcher.shortest_match_at_spec (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : atPos.val ≤ haystack.length)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.shortest_match_at self haystack atPos
      ⦃ (result : core.result.Result (Option Usize) NoError) =>
        match result with
        | .Ok _ => True
        | .Err _ => False ⦄

recall RegexMatcher.shortest_match_at_oob_panic (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_oob : haystack.length < atPos.val)
    (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.shortest_match_at self haystack atPos =
      fail .panic

recall RegexMatcher.non_matching_bytes_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.non_matching_bytes self
      ⦃ (result : Option ByteSet) =>
        result = some self.non_matching_bytes ⦄

recall RegexMatcher.line_terminator_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.line_terminator self
      ⦃ (result : Option LineTerminator) =>
        result = self.config.line_terminator ⦄

recall RegexMatcher.find_candidate_line_spec (self : RegexMatcher)
    (haystack : Slice U8) (h_ra : RegexAutomataOpsContract) :
    Grep_matcherMatcherRegexCapturesNoError.find_candidate_line self haystack
      ⦃ (result : core.result.Result (Option LineMatchKind) NoError) =>
        match result with
        | .Ok none => True
        | .Ok (some (.Candidate _)) => self.fast_line_regex.isSome = true
        | .Ok (some (.Confirmed _)) => self.fast_line_regex.isNone = true
        | .Err _ => False ⦄

end grep_regex.matcher
