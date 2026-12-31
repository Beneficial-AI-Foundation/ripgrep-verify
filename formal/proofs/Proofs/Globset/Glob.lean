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
Claim: `conditional` on `h_char` (`CharOpsContract` / `ext-globset-Char`, for
`char::from(92u8)` introduced by translation patch 0018) and `h_sep`
(`is_separator '\\'` / `ext-globset-std`). -/
@[step]
theorem GlobBuilder.new_spec (pat : Str) (sep : Bool)
    (h_char : CharOpsContract)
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
      globBuilderSetterPost self.pat
        { self.opts with case_insensitive := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::literal_separator`**

Toggles whether wildcards require an explicit `/` to match path separators while
preserving the pattern and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.literal_separator_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.literal_separator self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with literal_separator := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::backslash_escape`**

Toggles whether backslashes escape metacharacters while preserving the pattern
and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.backslash_escape_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.backslash_escape self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with backslash_escape := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::empty_alternates`**

Toggles whether empty alternatives inside `{...}` are allowed while preserving
the pattern and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.empty_alternates_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.empty_alternates self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with empty_alternates := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::allow_unclosed_class`**

Toggles whether an unclosed `[` is treated literally instead of failing with
`ErrorKind::UnclosedClass`, preserving the pattern and all other option flags.
Claim: `exact`. -/
@[step]
theorem GlobBuilder.allow_unclosed_class_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.allow_unclosed_class self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with allow_unclosed_class := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobBuilder::build`**

Deterministically parses valid UTF-8 `self.pat` according to `self.opts` and
`isSep`, matching the independent pure parser `parseGlobPure`:
- on `.ok toks`, returns `Ok g` preserving `self.pat` and `self.opts`, with
  `g.re = tokensToRegexPure self.opts toks` (anchored `(?-u)^...$`);
- on `.error k`, returns `Err e` recording `self.pat` verbatim and exact `e.kind = k`.
Claim: `conditional` on `h_utf8`, `h_cap`, `h_sep`, `h_alloc`, `h_core`,
`h_char`, `h_u32`, `h_rsyn`. -/
@[step]
theorem GlobBuilder.build_spec (self : GlobBuilder)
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
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::new`**

Compiles valid UTF-8 `pat` using platform default options
`defaultGlobOptions (isSep '\\')`, agreeing exactly with `parseGlobPure` and
`tokensToRegexPure`.
Claim: `conditional` on `h_utf8`, `h_sep`, `h_cap`, `h_alloc`, `h_core`,
`h_char`, `h_u32`, `h_rsyn`. -/
@[step]
theorem Glob.new_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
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
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<globset::Glob as core::str::FromStr>::from_str`**

Parses valid UTF-8 `pat` via `FromStr` with the exact same default options and
`parseGlobPure` / `tokensToRegexPure` semantics as `Glob::new`.
Claim: `conditional` on `h_utf8`, `h_sep`, `h_cap`, `h_alloc`, `h_core`,
`h_char`, `h_u32`, `h_rsyn`. -/
@[step]
theorem Glob.from_str_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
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
        | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::glob`**

Returns the original glob pattern slice matching `self.pat`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc.string.String.Insts.CoreOpsDerefDerefStr.deref`; assumed contract:
`AllocOpsContract` / `ext-globset-alloc` on representable `self.pat`;
translated glue proved: selects `self.pat` verbatim). -/
@[step]
theorem Glob.glob_spec (self : Glob)
    (h_fit : StringFitsUsize self.pat) (h_alloc : AllocOpsContract) :
    Glob.glob self ⦃ (result : Str) => result.val = stringBytes self.pat ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::regex`**

Returns the compiled regex slice matching `self.re`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc.string.String.Insts.CoreOpsDerefDerefStr.deref`; assumed contract:
`AllocOpsContract` / `ext-globset-alloc` on representable `self.re`;
translated glue proved: selects `self.re` verbatim). -/
@[step]
theorem Glob.regex_spec (self : Glob)
    (h_fit : StringFitsUsize self.re) (h_alloc : AllocOpsContract) :
    Glob.regex self ⦃ (result : Str) => result.val = stringBytes self.re ⦄ := by
  sorry

/-- **Spec theorem for `<globset::Glob as AsRef<Glob>>::as_ref`**

Identity reference conversion used by `GlobSetBuilder::build`.
Claim: `exact`. -/
@[step]
theorem Glob.as_ref_spec (self : Glob) :
    globAsRefSelf self ⦃ (result : Glob) => result = self ⦄ := by
  sorry

/-- **Spec theorem for `globset::Glob::compile_matcher`**

Compiles `self.re = tokensToRegexPure self.opts toks` via `new_regex` (10 MiB
NFA size limit) and clones `self` into a `GlobMatcher` whose `.pat = self` and
whose compiled `.re` recognizes the exact byte language `globMatchesBytes self.opts toks`.
Claim: `conditional` on `h_fit`, `h_re_src`, `h_alloc` (covers `String.deref`
and `String.clone`), `h_ra` (`RegexAutomataContract`), and `h_ok` (within NFA limit). -/
@[step]
theorem Glob.compile_matcher_spec (self : Glob)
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
      ∀ bs : List U8, reSem result.re bs = globMatchesBytes self.opts toks bs ⦄ := by
  sorry

/-- **Panic path for `globset::Glob::compile_matcher`**

When `new_regex` fails (for example, exceeding the 10 MiB NFA size limit on
deeply expanded alternates), `compile_matcher` panics via `.expect(...)`.
Claim: `conditional` on `h_fit`, `h_alloc`, and `h_regex_err`. -/
theorem Glob.compile_matcher_panic (self : Glob) (err : globset.Error)
    (h_fit : StringFitsUsize self.re)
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

Forwards `self.re` and `path.path` to `regex_automata::meta::Regex::is_match`,
returning the exact byte-language decision `globMatchesBytes self.pat.opts toks`
on `cowBytes path.path`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`regex_automata.meta.regex.Regex.is_match`; assumed contract:
`RegexAutomataContract` / `ext-globset-regex_automata` instantiated via
`h_ra_match` and `h_sem`; translated glue proved: passes `self.re` and
`path.path` unchanged). -/
@[step]
theorem GlobMatcher.is_match_candidate_spec (self : GlobMatcher)
    (path : Candidate) (toks : List PureTok)
    (reSem : MetaRegex → List U8 → Bool)
    (h_ra_match : ∀ (p : ByteCow),
      regexIsMatch self.re p ⦃ (b : Bool) => b = reSem self.re (cowBytes p) ⦄)
    (h_sem : ∀ bs : List U8,
      reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match_candidate self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (cowBytes path.path) ⦄ := by
  sorry

/-- **Spec theorem for `globset::GlobMatcher::is_match`**

Converts `path` to a well-formed `Candidate` via `Candidate::new` and returns
`globMatchesBytes self.pat.opts toks (cowBytes raw)`.
Note on generic destructors: Aeneas extraction omits implicit Rust `Drop` on
generic `P`, so source correspondence assumes non-panicking / effect-free `Drop`
for `P`.
Claim: `conditional` on `h_as_ref`, `h_std` (identity `Path::as_ref`),
`h_lossy`, `h_alloc` (`Cow::deref`), `h_bstr`, `h_ra_match`, `h_sem`. -/
@[step]
theorem GlobMatcher.is_match_spec {P : Type _}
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
      result = globMatchesBytes self.pat.opts toks (cowBytes raw) ⦄ := by
  sorry

end globset.glob
