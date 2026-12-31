import Aeneas
import Ripgrep.Extraction.Globset.Globset
import Specs.Defs.Globset

open Aeneas Aeneas.Std Result
open globset std.path core.convert
open Specs.Defs.Globset

namespace globset.glob
open Glob.Insts

/-- **Spec theorem for `globset::GlobBuilder::new`**

Creates a `GlobBuilder` initialized with `pat` and platform default options
(`case_insensitive = false`, `literal_separator = false`,
`backslash_escape = !is_separator('\\')`, `empty_alternates = false`,
`allow_unclosed_class = false`).
Claim: `conditional` on `h_sep` (`StdPathSepContract` / `ext-globset-std`). -/
@[step]
theorem GlobBuilder.new_spec (pat : Str) (sep : Bool)
    (h_sep : is_separator '\\' ⦃ (b : Bool) => b = sep ⦄) :
    GlobBuilder.new pat ⦃ (result : GlobBuilder) =>
      result.pat = pat ∧ result.opts = defaultGlobOptions sep ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::case_insensitive`**

Toggles ASCII case-insensitive matching while preserving the pattern and all
other option flags, returning the identity backward continuation.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.case_insensitive_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.case_insensitive self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with case_insensitive := yes } ∧
      back = id ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::literal_separator`**

Toggles whether wildcards require an explicit `/` to match path separators while
preserving the pattern and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.literal_separator_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.literal_separator self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with literal_separator := yes } ∧
      back = id ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::backslash_escape`**

Toggles whether backslashes escape metacharacters while preserving the pattern
and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.backslash_escape_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.backslash_escape self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with backslash_escape := yes } ∧
      back = id ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::empty_alternates`**

Toggles whether empty alternatives inside `{...}` are allowed while preserving
the pattern and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.empty_alternates_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.empty_alternates self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with empty_alternates := yes } ∧
      back = id ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::allow_unclosed_class`**

Toggles whether an unclosed `[` is treated literally instead of failing with
`ErrorKind::UnclosedClass`, preserving the pattern and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.allow_unclosed_class_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.allow_unclosed_class self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      res.pat = self.pat ∧
      res.opts = { self.opts with allow_unclosed_class := yes } ∧
      back = id ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::build`**

Parses `self.pat` according to `self.opts` and translates the parsed tokens into
an anchored byte-oriented regex string, or returns a structured syntax `Error`
recording the original glob pattern and exact `ErrorKind`.
Claim: `conditional` on `h_alloc`, `h_chars`, `h_u32`, `h_rsyn`
(`ext-globset-alloc`, `ext-globset-core`, `ext-globset-U32`, `ext-globset-regex_syntax`). -/
@[step]
theorem GlobBuilder.build_spec (self : GlobBuilder)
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
        (self.opts.backslash_escape = false → e.kind ≠ .DanglingEscape) ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::new`**

Compiles `pat` into a `Glob` using platform default `GlobOptions`, returning
either a `Glob` preserving `pat` with anchored regex `(?-u)^...$` or a syntax
`Error` naming `pat`.
Claim: `conditional` on `h_sep`, `h_alloc`, `h_chars`, `h_u32`, `h_rsyn`. -/
@[step]
theorem Glob.new_spec (pat : Str) (sep : Bool)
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
        globSyntaxErrorValid pat e ⦄ := by
  sorry

/-- **Spec theorem for `<globset::Glob as core::str::FromStr>::from_str`**

Parses `pat` via `FromStr` with the same default options and guarantees as
`Glob::new`.
Claim: `conditional` on `h_sep`, `h_alloc`, `h_chars`, `h_u32`, `h_rsyn`. -/
@[step]
theorem Glob.from_str_spec (pat : Str) (sep : Bool)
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
          globSyntaxErrorValid pat e ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::glob`**

Returns the original glob pattern string slice matching `self.pat`.
Claim: `conditional` on `h_alloc` (`AllocOpsContract` / `ext-globset-alloc`). -/
@[step]
theorem Glob.glob_spec (self : Glob) (h_alloc : AllocOpsContract) :
    Glob.glob self ⦃ (result : Str) => result.val = stringBytes self.pat ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::regex`**

Returns the compiled regex string slice matching `self.re`.
Claim: `conditional` on `h_alloc` (`AllocOpsContract` / `ext-globset-alloc`). -/
@[step]
theorem Glob.regex_spec (self : Glob) (h_alloc : AllocOpsContract) :
    Glob.regex self ⦃ (result : Str) => result.val = stringBytes self.re ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::compile_matcher`**

Compiles `self.re` via `new_regex` (10 MiB NFA size limit) into a `GlobMatcher`
whose `.pat` equals `self` and whose compiled `.re` equals `re`.
Claim: `conditional` on `h_alloc` and `h_regex` (successful compilation within
the 10 MiB NFA size limit). -/
@[step]
theorem Glob.compile_matcher_spec (self : Glob) (re : MetaRegex)
    (h_alloc : AllocOpsContract)
    (h_regex : ∀ s : Str, s.val = stringBytes self.re →
      new_regex s ⦃ (r : core.result.Result MetaRegex globset.Error) =>
        match r with
        | .Ok compiled => compiled = re
        | .Err _ => False ⦄) :
    Glob.compile_matcher self ⦃ (result : GlobMatcher) =>
      result.pat = self ∧ result.re = re ⦄ := by
  sorry

/-- **Panic path for `globset::Glob::compile_matcher`**

When `new_regex` fails (for example, exceeding the 10 MiB NFA size limit on
deeply expanded alternates), `compile_matcher` panics via `.expect(...)`.
Claim: `conditional` on `h_alloc` and `h_regex_err`. -/
theorem Glob.compile_matcher_panic (self : Glob) (err : globset.Error)
    (h_alloc : AllocOpsContract)
    (h_regex_err : ∀ s : Str, s.val = stringBytes self.re →
      new_regex s ⦃ (r : core.result.Result MetaRegex globset.Error) =>
        match r with
        | .Ok _ => False
        | .Err e => e = err ⦄) :
    Glob.compile_matcher self = fail .panic := by
  sorry

/-- **Spec theorem for `globset::GlobMatcher::glob`**

Returns the underlying `Glob` from which this matcher was compiled.
Claim: `exact`. -/
@[step]
theorem GlobMatcher.glob_spec (self : GlobMatcher) :
    GlobMatcher.glob self ⦃ (result : Glob) => result = self.pat ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobMatcher::is_match_candidate`**

Forwards directly to `regex_automata::meta::Regex::is_match` on `self.re` and
`path.path`, returning the exact boolean match decision.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`regex_automata.meta.regex.Regex.is_match`; assumed contract:
`RegexAutomataContract` / `ext-globset-regex_automata`; translated glue proved:
passes `self.re` and `path.path` unchanged). -/
@[step]
theorem GlobMatcher.is_match_candidate_spec (self : GlobMatcher)
    (path : Candidate) (matched : Bool)
    (h_match : regexIsMatch self.re path.path ⦃ (b : Bool) => b = matched ⦄) :
    GlobMatcher.is_match_candidate self path ⦃ (result : Bool) =>
      result = matched ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobMatcher::is_match`**

Converts `path` to a well-formed `Candidate` via `Candidate::new` and returns
the same match decision as `GlobMatcher::is_match_candidate` on that candidate.
Claim: `conditional` on `h_as_ref`, `h_lossy`, `h_bstr`, `h_match`. -/
@[step]
theorem GlobMatcher.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobMatcher) (path : P) (p : Path)
    (raw : ByteCow) (matched : Bool)
    (h_as_ref : asRefPathReturns inst path p)
    (h_lossy : path_to_bytes_lossy p ⦃ (c : ByteCow) => c = raw ⦄)
    (h_bstr : BstrEmptyContract)
    (h_match : ∀ cand : Candidate,
      cowBytes cand.path = cowBytes raw → candidateWellFormed cand →
      GlobMatcher.is_match_candidate self cand ⦃ (b : Bool) => b = matched ⦄) :
    GlobMatcher.is_match inst self path ⦃ (result : Bool) =>
      result = matched ⦄ := by
  sorry

end globset.glob
