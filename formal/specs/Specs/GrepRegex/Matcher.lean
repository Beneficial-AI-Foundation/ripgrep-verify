import Proofs.GrepRegex.Matcher

open Aeneas Aeneas.Std Result
open grep_regex grep_regex.config grep_regex.error grep_regex.grep_matcher
open grep_regex.matcher
open core.convert core.ops.function
open Specs.Defs.AeneasCommon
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
        regexSetterPost { self.config with case_insensitive := yes } res back ⦄

recall RegexMatcherBuilder.case_smart_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_smart self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with case_smart := yes } res back ⦄

recall RegexMatcherBuilder.multi_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.multi_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with multi_line := yes } res back ⦄

recall RegexMatcherBuilder.dot_matches_new_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.dot_matches_new_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with dot_matches_new_line := yes } res back ⦄

recall RegexMatcherBuilder.swap_greed_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.swap_greed self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with swap_greed := yes } res back ⦄

recall RegexMatcherBuilder.ignore_whitespace_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.ignore_whitespace self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with ignore_whitespace := yes } res back ⦄

recall RegexMatcherBuilder.unicode_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.unicode self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with unicode := yes } res back ⦄

recall RegexMatcherBuilder.octal_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.octal self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with octal := yes } res back ⦄

recall RegexMatcherBuilder.size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with size_limit := bytes } res back ⦄

recall RegexMatcherBuilder.dfa_size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.dfa_size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with dfa_size_limit := bytes } res back ⦄

recall RegexMatcherBuilder.nest_limit_spec
    (self : RegexMatcherBuilder) (limit : U32) :
    RegexMatcherBuilder.nest_limit self limit
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with nest_limit := limit } res back ⦄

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
        regexSetterPost { self.config with ban := byte } res back ⦄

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
        regexSetterPost { self.config with word := yes } res back ⦄

recall RegexMatcherBuilder.fixed_strings_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.fixed_strings self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with fixed_strings := yes } res back ⦄

recall RegexMatcherBuilder.whole_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.whole_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with whole_line := yes } res back ⦄

recall RegexMatcherBuilder.build_many_spec (env : GrEnv) {P : Type _}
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
        | .Err e => compiledBuildErrorSpec inst self.config patterns e ⦄

recall RegexMatcherBuilder.build_many_non_ascii_ban_panic (env : GrEnv)
    {P : Type _} (inst : AsRef P Str) (self : RegexMatcherBuilder)
    (patterns : Slice P) (viewOf : P → String) (b : U8)
    (h_ban : self.config.ban = some b)
    (h_non_ascii : isAsciiByte b = false)
    (h_reach : reachesBanCheck inst self.config patterns)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_prefix : GrepRegexPrefixDeps env) :
    RegexMatcherBuilder.build_many inst self patterns = fail .assertionFailure

recall RegexMatcherBuilder.build_spec (env : GrEnv)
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
          compiledBuildErrorSpec singletonStrAsRef self.config (singletonStrSlice pattern) e ⦄

recall RegexMatcherBuilder.build_literals_spec (env : GrEnv) {B : Type _}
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
        | .Err e => compiledBuildErrorSpec inst self.config literals e ⦄

recall RegexMatcher.new_spec (env : GrEnv) (pattern : Str) (patStr : String)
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
          | _ => False ⦄

recall RegexMatcher.new_line_matcher_spec (env : GrEnv)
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
            | _ => False ⦄

recall RegexCaptures.len_spec (env : GrEnv) (re : MetaRegex)
    (self : RegexCaptures)
    (h_compat : capsCompatible env re self)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherCaptures.len self ⦃ (result : Usize) =>
      result.val = (env.schemaOf re).allGroupLen ∧
      capsGroupCount self.caps = some result ∧
      result.val ≥ 1 ⦄

recall RegexCaptures.get_spec (env : GrEnv) (re : MetaRegex)
    (self : RegexCaptures) (i : Usize)
    (h_compat : capsCompatible env re self)
    (h_get : AutoCapturesGetClause env) (h_m : GrepMatchNewClause env) :
    Grep_matcherCaptures.get self i ⦃ (result : Option Match) =>
      match capsGroupSpan self.caps i, result with
      | none, none => True
      | some (lo, hi), some m =>
        matchEndpoints env m lo hi ∧ i.val < (env.schemaOf re).allGroupLen
      | _, _ => False ⦄

recall RegexMatcher.find_at_spec (env : GrEnv) (self : RegexMatcher)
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
          | _, _ => False ⦄

recall RegexMatcher.new_captures_spec (env : GrEnv) (self : RegexMatcher)
    (h_reach : env.reachableRegex self.regex)
    (h_new : AutoCapturesNewClause env) :
    Grep_matcherMatcherRegexCapturesNoError.new_captures self
      ⦃ (result : CoreResult RegexCaptures NoError) =>
        match result with
        | .Err _ => False
        | .Ok rc =>
          capsCompatible env self.regex rc ∧
          capsIsMatchView rc.caps = false ∧
          ∀ i : Usize, capsGroupSpan rc.caps i = none ⦄

recall RegexMatcher.capture_count_spec (env : GrEnv) (self : RegexMatcher)
    (h_reach : env.reachableRegex self.regex)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherMatcherRegexCapturesNoError.capture_count self
      ⦃ (result : Usize) =>
        result.val = (env.schemaOf self.regex).capturesLen ∧
        regexGroupCount self.regex = some result ∧
        result.val ≥ 1 ⦄

recall RegexMatcher.capture_index_spec (env : GrEnv) (self : RegexMatcher)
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
         | _, _ => False) ⦄

recall RegexMatcher.try_find_iter_spec (env : GrEnv) {F E : Type _}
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
            inner = (foldFindMatches step ms matched).1 ⦄

recall RegexMatcher.captures_at_spec (env : GrEnv) (self : RegexMatcher)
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
              | _, _ => False ⦄

recall RegexMatcher.shortest_match_at_spec (env : GrEnv) (self : RegexMatcher)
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
          | _, _ => False ⦄

recall RegexMatcher.non_matching_bytes_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.non_matching_bytes self
      ⦃ (result : Option ByteSet) =>
        result = some self.non_matching_bytes ⦄

recall RegexMatcher.line_terminator_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.line_terminator self
      ⦃ (result : Option LineTerminator) =>
        result = self.config.line_terminator ⦄

recall RegexMatcher.find_candidate_line_spec (env : GrEnv)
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
            (∀ off, o = some (.Confirmed off) → off.val ≤ haystack.length) ⦄

end Specs.GrepRegex.Matcher
