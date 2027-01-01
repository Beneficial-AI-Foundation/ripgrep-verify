import Proofs.Globset.Glob

open Aeneas Aeneas.Std Result
open globset globset.glob std.path core.convert
open Specs.Defs.Globset

namespace Specs.Globset.Glob
open globset.glob.Glob.Insts

recall GlobBuilder.new_spec (pat : Str) (sep : Bool)
    (h_char : CharOpsContract)
    (h_sep : is_separator '\\' ⦃ (b : Bool) => b = sep ⦄) :
    GlobBuilder.new pat ⦃ (result : GlobBuilder) =>
      result.pat = pat ∧ result.opts = defaultGlobOptions sep ⦄

recall GlobBuilder.case_insensitive_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.case_insensitive self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with case_insensitive := yes } res back ⦄

recall GlobBuilder.literal_separator_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.literal_separator self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with literal_separator := yes } res back ⦄

recall GlobBuilder.backslash_escape_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.backslash_escape self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with backslash_escape := yes } res back ⦄

recall GlobBuilder.empty_alternates_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.empty_alternates self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with empty_alternates := yes } res back ⦄

recall GlobBuilder.allow_unclosed_class_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.allow_unclosed_class self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with allow_unclosed_class := yes } res back ⦄

recall GlobBuilder.build_spec (self : GlobBuilder)
    (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 self.pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity self.opts isSep cs)
    (h_deps : GlobParserContracts) :
    GlobBuilder.build self ⦃ (result : core.result.Result Glob globset.Error) =>
      match parseGlobPure self.opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = self.pat.val ∧
        g.opts = self.opts ∧
        tokensMatchPure g.tokens toks ∧
        g.re = tokensToRegexPure self.opts toks ∧
        regexAnchored g.re self.opts.case_insensitive
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = self.pat.val) ∧
        e.kind = k
      | _, _ => False ⦄

recall Glob.new_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity (defaultGlobOptions (isSep '\\')) isSep cs)
    (h_deps : GlobParserContracts) :
    Glob.new pat ⦃ (result : core.result.Result Glob globset.Error) =>
      let opts := defaultGlobOptions (isSep '\\')
      match parseGlobPure opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = pat.val ∧
        g.opts = opts ∧
        tokensMatchPure g.tokens toks ∧
        g.re = tokensToRegexPure opts toks ∧
        regexAnchored g.re false
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = pat.val) ∧
        e.kind = k
      | _, _ => False ⦄

recall Glob.from_str_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity (defaultGlobOptions (isSep '\\')) isSep cs)
    (h_deps : GlobParserContracts) :
    CoreStrTraitsFromStrError.from_str pat
      ⦃ (result : core.result.Result Glob globset.Error) =>
        let opts := defaultGlobOptions (isSep '\\')
        match parseGlobPure opts isSep cs, result with
        | .ok toks, .Ok g =>
          stringBytes g.pat = pat.val ∧
          g.opts = opts ∧
          tokensMatchPure g.tokens toks ∧
          g.re = tokensToRegexPure opts toks ∧
          regexAnchored g.re false
        | .error k, .Err e =>
          (∃ s : String, e.glob = some s ∧ stringBytes s = pat.val) ∧
          e.kind = k
        | _, _ => False ⦄

recall Glob.glob_spec (self : Glob)
    (h_fit : StringFitsUsize self.pat) (h_alloc : AllocOpsContract) :
    Glob.glob self ⦃ (result : Str) => result.val = stringBytes self.pat ⦄

recall Glob.regex_spec (self : Glob)
    (h_fit : StringFitsUsize self.re) (h_alloc : AllocOpsContract) :
    Glob.regex self ⦃ (result : Str) => result.val = stringBytes self.re ⦄

recall Glob.as_ref_spec (self : Glob) :
    globAsRefSelf self ⦃ (result : Glob) => result = self ⦄

recall Glob.compile_matcher_spec (self : Glob)
    (toks : List PureTok) (eng : RegexEngineView)
    (h_fit : StringFitsUsize self.re)
    (h_re_src : self.re = tokensToRegexPure self.opts toks)
    (h_valid : tokensByteRegexValid self.opts toks = true)
    (h_alloc : AllocOpsContract)
    (h_ra : RegexAutomataContract eng)
    (h_ok : ∃ compiled : MetaRegex, eng.buildSingle (stringBytes self.re) = .Ok compiled) :
    Glob.compile_matcher self ⦃ (result : GlobMatcher) =>
      result.pat = self ∧
      ∀ bs : List U8, eng.reSem result.re bs = globMatchesBytes self.opts toks bs ⦄

recall Glob.compile_matcher_panic (self : Glob) (eng : RegexEngineView)
    (h_fit : StringFitsUsize self.re)
    (h_alloc : AllocOpsContract)
    (h_ra : RegexAutomataContract eng)
    (h_err : ∃ msg : String, eng.buildSingle (stringBytes self.re) = .Err msg) :
    Glob.compile_matcher self = fail .panic

recall GlobMatcher.glob_spec (self : GlobMatcher) :
    GlobMatcher.glob self ⦃ (result : Glob) => result = self.pat ⦄

recall GlobMatcher.is_match_candidate_spec (self : GlobMatcher)
    (path : Candidate) (toks : List PureTok) (eng : RegexEngineView)
    (h_ra : RegexAutomataContract eng)
    (h_sem : ∀ bs : List U8,
      eng.reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match_candidate self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (cowBytes path.path) ⦄

recall GlobMatcher.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobMatcher) (path : P) (p : Path)
    (pathBytes : Path → List U8) (toks : List PureTok) (eng : RegexEngineView)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_ra : RegexAutomataContract eng)
    (h_sem : ∀ bs : List U8,
      eng.reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match inst self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (pathBytes p) ⦄

end Specs.Globset.Glob
