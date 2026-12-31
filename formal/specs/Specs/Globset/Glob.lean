import Proofs.Globset.Glob

open Aeneas Aeneas.Std Result
open globset std.path core.convert
open Specs.Defs.Globset

namespace globset.glob
open Glob.Insts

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
    (h_cap : ∀ toks : List PureTok,
      parseGlobPure self.opts isSep cs = .ok toks →
      StringFitsIsize (tokensToRegexPure self.opts toks))
    (h_alloc : AllocOpsContract) (h_core : CoreOpsContract)
    (h_char : CharOpsContract) (h_u32 : U32FromCharContract)
    (h_rsyn : RegexSyntaxContract) :
    GlobBuilder.build self ⦃ (result : core.result.Result Glob globset.Error) =>
      match parseGlobPure self.opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = self.pat.val ∧
        g.opts = self.opts ∧
        g.re = tokensToRegexPure self.opts toks ∧
        regexAnchored g.re self.opts.case_insensitive
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = self.pat.val) ∧
        e.kind = k
      | _, _ => False ⦄

recall Glob.new_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : ∀ toks : List PureTok,
      parseGlobPure (defaultGlobOptions (isSep '\\')) isSep cs = .ok toks →
      StringFitsIsize (tokensToRegexPure (defaultGlobOptions (isSep '\\')) toks))
    (h_alloc : AllocOpsContract) (h_core : CoreOpsContract)
    (h_char : CharOpsContract) (h_u32 : U32FromCharContract)
    (h_rsyn : RegexSyntaxContract) :
    Glob.new pat ⦃ (result : core.result.Result Glob globset.Error) =>
      let opts := defaultGlobOptions (isSep '\\')
      match parseGlobPure opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = pat.val ∧
        g.opts = opts ∧
        g.re = tokensToRegexPure opts toks ∧
        regexAnchored g.re false
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = pat.val) ∧
        e.kind = k
      | _, _ => False ⦄

recall Glob.from_str_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : ∀ toks : List PureTok,
      parseGlobPure (defaultGlobOptions (isSep '\\')) isSep cs = .ok toks →
      StringFitsIsize (tokensToRegexPure (defaultGlobOptions (isSep '\\')) toks))
    (h_alloc : AllocOpsContract) (h_core : CoreOpsContract)
    (h_char : CharOpsContract) (h_u32 : U32FromCharContract)
    (h_rsyn : RegexSyntaxContract) :
    CoreStrTraitsFromStrError.from_str pat
      ⦃ (result : core.result.Result Glob globset.Error) =>
        let opts := defaultGlobOptions (isSep '\\')
        match parseGlobPure opts isSep cs, result with
        | .ok toks, .Ok g =>
          stringBytes g.pat = pat.val ∧
          g.opts = opts ∧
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
    (toks : List PureTok) (reSem : MetaRegex → List U8 → Bool)
    (h_fit : StringFitsUsize self.re)
    (h_re_src : self.re = tokensToRegexPure self.opts toks)
    (h_alloc : AllocOpsContract)
    (h_ra_match : ∀ (re : MetaRegex) (p : ByteCow),
      regexIsMatch re p ⦃ (b : Bool) => b = reSem re (cowBytes p) ⦄)
    (h_ok : ∀ s : Str, s.val = stringBytes self.re →
      new_regex s ⦃ (r : core.result.Result MetaRegex globset.Error) =>
        match r with
        | .Ok compiled => ∀ bs : List U8, reSem compiled bs = globMatchesBytes self.opts toks bs
        | .Err _ => False ⦄) :
    Glob.compile_matcher self ⦃ (result : GlobMatcher) =>
      result.pat = self ∧
      ∀ bs : List U8, reSem result.re bs = globMatchesBytes self.opts toks bs ⦄

recall Glob.compile_matcher_panic (self : Glob) (err : globset.Error)
    (h_fit : StringFitsUsize self.re)
    (h_alloc : AllocOpsContract)
    (h_regex_err : ∀ s : Str, s.val = stringBytes self.re →
      new_regex s ⦃ (r : core.result.Result MetaRegex globset.Error) =>
        match r with
        | .Ok _ => False
        | .Err e => e = err ⦄) :
    Glob.compile_matcher self = fail .panic

recall GlobMatcher.glob_spec (self : GlobMatcher) :
    GlobMatcher.glob self ⦃ (result : Glob) => result = self.pat ⦄

recall GlobMatcher.is_match_candidate_spec (self : GlobMatcher)
    (path : Candidate) (toks : List PureTok)
    (reSem : MetaRegex → List U8 → Bool)
    (h_ra_match : ∀ (p : ByteCow),
      regexIsMatch self.re p ⦃ (b : Bool) => b = reSem self.re (cowBytes p) ⦄)
    (h_sem : ∀ bs : List U8,
      reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match_candidate self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (cowBytes path.path) ⦄

recall GlobMatcher.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobMatcher) (path : P) (p : Path)
    (raw : ByteCow) (toks : List PureTok)
    (reSem : MetaRegex → List U8 → Bool)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_ra_match : ∀ (c : ByteCow),
      regexIsMatch self.re c ⦃ (b : Bool) => b = reSem self.re (cowBytes c) ⦄)
    (h_sem : ∀ bs : List U8,
      reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match inst self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (cowBytes raw) ⦄

end globset.glob
