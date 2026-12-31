import Proofs.Globset.Glob

open Aeneas Aeneas.Std Result
open globset std.path core.convert
open Specs.Defs.Globset

namespace globset.glob
open Glob.Insts

recall GlobBuilder.new_spec (pat : Str) (sep : Bool)
    (h_sep : is_separator '\\' ⦃ (b : Bool) => b = sep ⦄) :
    GlobBuilder.new pat ⦃ (result : GlobBuilder) =>
      result.pat = pat ∧ result.opts = defaultGlobOptions sep ⦄

recall GlobBuilder.case_insensitive_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.case_insensitive self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with case_insensitive := yes } ∧
      back = id ⦄

recall GlobBuilder.literal_separator_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.literal_separator self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with literal_separator := yes } ∧
      back = id ⦄

recall GlobBuilder.backslash_escape_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.backslash_escape self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with backslash_escape := yes } ∧
      back = id ⦄

recall GlobBuilder.empty_alternates_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.empty_alternates self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with empty_alternates := yes } ∧
      back = id ⦄

recall GlobBuilder.allow_unclosed_class_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.allow_unclosed_class self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with allow_unclosed_class := yes } ∧
      back = id ⦄

recall GlobBuilder.build_spec (self : GlobBuilder)
    (h_alloc : AllocOpsContract) (h_chars : CoreStrCharsContract)
    (h_u32 : U32FromCharContract) (h_rsyn : RegexSyntaxContract) :
    GlobBuilder.build self ⦃ (result : core.result.Result Glob globset.Error) =>
      match result with
      | .Ok g =>
        stringBytes g.pat = self.pat.val ∧
        g.opts = self.opts ∧
        regexAnchored g.re self.opts.case_insensitive
      | .Err e =>
        globSyntaxErrorValid self.pat e ∧
        (self.opts.allow_unclosed_class = true → e.kind ≠ .UnclosedClass) ∧
        (self.opts.backslash_escape = false → e.kind ≠ .DanglingEscape) ⦄

recall Glob.new_spec (pat : Str) (sep : Bool)
    (h_sep : is_separator '\\' ⦃ (b : Bool) => b = sep ⦄)
    (h_alloc : AllocOpsContract) (h_chars : CoreStrCharsContract)
    (h_u32 : U32FromCharContract) (h_rsyn : RegexSyntaxContract) :
    Glob.new pat ⦃ (result : core.result.Result Glob globset.Error) =>
      match result with
      | .Ok g =>
        stringBytes g.pat = pat.val ∧
        g.opts = defaultGlobOptions sep ∧
        regexAnchored g.re false
      | .Err e =>
        globSyntaxErrorValid pat e ⦄

recall Glob.from_str_spec (pat : Str) (sep : Bool)
    (h_sep : is_separator '\\' ⦃ (b : Bool) => b = sep ⦄)
    (h_alloc : AllocOpsContract) (h_chars : CoreStrCharsContract)
    (h_u32 : U32FromCharContract) (h_rsyn : RegexSyntaxContract) :
    CoreStrTraitsFromStrError.from_str pat
      ⦃ (result : core.result.Result Glob globset.Error) =>
        match result with
        | .Ok g =>
          stringBytes g.pat = pat.val ∧
          g.opts = defaultGlobOptions sep ∧
          regexAnchored g.re false
        | .Err e =>
          globSyntaxErrorValid pat e ⦄

recall Glob.glob_spec (self : Glob) (h_alloc : AllocOpsContract) :
    Glob.glob self ⦃ (result : Str) => result.val = stringBytes self.pat ⦄

recall Glob.regex_spec (self : Glob) (h_alloc : AllocOpsContract) :
    Glob.regex self ⦃ (result : Str) => result.val = stringBytes self.re ⦄

recall Glob.compile_matcher_spec (self : Glob) (re : MetaRegex)
    (h_alloc : AllocOpsContract)
    (h_regex : ∀ s : Str, s.val = stringBytes self.re →
      new_regex s ⦃ (r : core.result.Result MetaRegex globset.Error) =>
        match r with
        | .Ok compiled => compiled = re
        | .Err _ => False ⦄) :
    Glob.compile_matcher self ⦃ (result : GlobMatcher) =>
      result.pat = self ∧ result.re = re ⦄

recall Glob.compile_matcher_panic (self : Glob) (err : globset.Error)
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
    (path : Candidate) (matched : Bool)
    (h_match : regexIsMatch self.re path.path ⦃ (b : Bool) => b = matched ⦄) :
    GlobMatcher.is_match_candidate self path ⦃ (result : Bool) =>
      result = matched ⦄

recall GlobMatcher.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobMatcher) (path : P) (p : Path)
    (raw : ByteCow) (matched : Bool)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract)
    (h_match : ∀ cand : Candidate,
      cowBytes cand.path = cowBytes raw → candidateWellFormed cand →
      GlobMatcher.is_match_candidate self cand ⦃ (b : Bool) => b = matched ⦄) :
    GlobMatcher.is_match inst self path ⦃ (result : Bool) =>
      result = matched ⦄

end globset.glob
