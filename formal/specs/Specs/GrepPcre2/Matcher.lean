import Proofs.GrepPcre2.Matcher

/-!
# Public API Specification Restatements for `grep_pcre2::matcher` (`Specs.GrepPcre2.Matcher`)

Restates every theorem declared in `Proofs.GrepPcre2.Matcher` using full
type-bearing Lean 4.35 `recall` declarations. Guarded `#print axioms` checks
are deferred to Stage 3.

Disclosures:
- Unstitched provider boundary: `grep_pcre2` is extracted independently of
  `grep_matcher`, so `RegexMatcher` specifies the standalone 6-method consumer
  `Matcher` dictionary.
- Formatting erasure: Aeneas erases `core.fmt.Arguments` to `Unit`, so
  `format!`-assembled templates in `build_many` / `build` / `RegexMatcher::new`
  are narrowed via `FormatOutputModel fmtOut` (while `build_many_empty_spec`
  retains the exact un-erased `"[^\\S\\s]"` sentinel).
- External re-exports `is_jit_available` and `version` have no local bodies in
  `GrepPcre2.lean`.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.GrepPcre2

namespace grep_pcre2

open matcher.RegexMatcherBuilder matcher.RegexMatcher.Insts matcher.RegexCaptures.Insts
open pcre2.bytes pcre2.ffi
open core.char.methods core.hint core.option

/-! ## `RegexMatcherBuilder` pure local setters and no-op -/

recall matcher.RegexMatcherBuilder.case_smart_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.case_smart self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    LocalSetterPost { self with case_smart := yes } b' back ⦄

recall matcher.RegexMatcherBuilder.word_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.word self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    LocalSetterPost { self with word := yes } b' back ⦄

recall matcher.RegexMatcherBuilder.fixed_strings_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.fixed_strings self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    LocalSetterPost { self with fixed_strings := yes } b' back ⦄

recall matcher.RegexMatcherBuilder.whole_line_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.whole_line self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    LocalSetterPost { self with whole_line := yes } b' back ⦄

recall matcher.RegexMatcherBuilder.disable_utf_check_spec
  (self : matcher.RegexMatcherBuilder) :
  disable_utf_check self ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    LocalSetterPost self b' back ⦄

/-! ## `RegexMatcherBuilder` constructor, `Clone`, `Debug`, and delegated setters -/

recall matcher.RegexMatcherBuilder.new_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (h_new : Pcre2BuilderNewModel builderCfg RegexBuilder.new) :
  matcher.RegexMatcherBuilder.new ⦃ (b : matcher.RegexMatcherBuilder) =>
    builderCfg b.builder = {} ∧
    b.case_smart = false ∧
    b.word = false ∧
    b.fixed_strings = false ∧
    b.whole_line = false ⦄

open matcher.RegexMatcherBuilder.Insts in
recall matcher.RegexMatcherBuilder.clone_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder)
  (h_clone : Pcre2BuilderCloneModel builderCfg pcre2RBClone) :
  CoreCloneClone.clone self ⦃ (b : matcher.RegexMatcherBuilder) =>
    builderCfg b.builder = builderCfg self.builder ∧
    b.case_smart = self.case_smart ∧
    b.word = self.word ∧
    b.fixed_strings = self.fixed_strings ∧
    b.whole_line = self.whole_line ⦄

open matcher.RegexMatcherBuilder.Insts in
recall matcher.RegexMatcherBuilder.debug_fmt_spec
  (self : matcher.RegexMatcherBuilder) (f : core.fmt.Formatter) :
  CoreFmtDebug.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    f' = f ∧
    match res with
    | .Ok u => u = ()
    | .Err _ => False ⦄

recall matcher.RegexMatcherBuilder.caseless_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless) :
  caseless self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self { builderCfg self.builder with caseless := yes }
      b' back ⦄

recall matcher.RegexMatcherBuilder.dotall_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with dotall := y }) RegexBuilder.dotall) :
  dotall self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self { builderCfg self.builder with dotall := yes }
      b' back ⦄

recall matcher.RegexMatcherBuilder.extended_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with extended := y }) RegexBuilder.extended) :
  extended self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self { builderCfg self.builder with extended := yes }
      b' back ⦄

recall matcher.RegexMatcherBuilder.multi_line_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with multi_line := y }) RegexBuilder.multi_line) :
  multi_line self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self { builderCfg self.builder with multi_line := yes }
      b' back ⦄

recall matcher.RegexMatcherBuilder.crlf_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with crlf := y }) RegexBuilder.crlf) :
  crlf self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self { builderCfg self.builder with crlf := yes }
      b' back ⦄

recall matcher.RegexMatcherBuilder.ucp_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with ucp := y }) RegexBuilder.ucp) :
  ucp self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self { builderCfg self.builder with ucp := yes } b' back ∧
    (yes = true → (builderCfg b'.builder).effectiveUtf = true) ⦄

recall matcher.RegexMatcherBuilder.utf_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with utf := y }) RegexBuilder.utf) :
  utf self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self { builderCfg self.builder with utf := yes }
      b' back ⦄

recall matcher.RegexMatcherBuilder.jit_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with jit := if y then .always else .never }) RegexBuilder.jit) :
  jit self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self
      { builderCfg self.builder with jit := if yes then .always else .never } b' back ⦄

recall matcher.RegexMatcherBuilder.jit_if_available_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with jit := if y then .attempt else .never })
    RegexBuilder.jit_if_available) :
  jit_if_available self yes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self
      { builderCfg self.builder with jit := if yes then .attempt else .never } b' back ⦄

recall matcher.RegexMatcherBuilder.max_jit_stack_size_spec
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (self : matcher.RegexMatcherBuilder) (bytes : Option Usize)
  (h_set : Pcre2BuilderSetterModel builderCfg
    (fun c b => { c with max_jit_stack_size := b }) RegexBuilder.max_jit_stack_size) :
  max_jit_stack_size self bytes ⦃
    ((b', back) : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    DelegatedSetterPost builderCfg self
      { builderCfg self.builder with max_jit_stack_size := bytes } b' back ⦄

/-! ## Smart-case helper `has_uppercase_literal` -/

recall matcher.has_uppercase_literal_spec
  (isUpper : Char → Bool)
  (pattern : Str) (patStr : String)
  (h_pat : StrRepresentable pattern patStr)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_next : StrCharsNextModel strCharsNext)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase) :
  matcher.has_uppercase_literal pattern ⦃ (b : Bool) =>
    b = hasUppercaseLiteralChars isUpper patStr.toList ⦄

/-! ## Compilation (`build_many`, `build`, and `RegexMatcher::new`) -/

recall matcher.RegexMatcherBuilder.build_many_empty_spec {P : Type}
  (asRefInst : core.convert.AsRef P Str)
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (isUpper : Char → Bool)
  (self : matcher.RegexMatcherBuilder) (patterns : Slice P)
  (h_empty : patterns.val = [])
  (h_no_line : self.whole_line = false)
  (h_no_word : self.word = false)
  (h_inv : Pcre2EngineInvariants v)
  (h_rb_clone : Pcre2BuilderCloneModel v.builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
  (h_to_str : ToStrFromStrModel pcre2ToStrFromStr)
  (h_deref : StringDerefModel pcre2StrDeref)
  (h_str_tostr : ToStrFromStringModel pcre2ToStrFromString)
  (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
  (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_next : StrCharsNextModel strCharsNext)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase)
  (h_trace : TraceFinalRegexContract) :
  build_many asRefInst self patterns ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let effCfg := applySmartCaseConfig (v.builderCfg self.builder) isUpper
      self.case_smart "[^\\S\\s]"
    CompilationResultSpec v mapView effCfg "[^\\S\\s]" res ∧
    match res with
    | .Ok rm => ∀ h pos sp, ¬ v.regexMatchesAt rm.regex h pos sp
    | .Err _ => True ⦄

recall matcher.RegexMatcherBuilder.build_many_spec {P : Type}
  (asRefInst : core.convert.AsRef P Str)
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (isUpper : Char → Bool) (fmtOut : String) (pView : P → String)
  (self : matcher.RegexMatcherBuilder) (patterns : Slice P)
  (h_cap : BuildManyCapacityValid patterns.val.length)
  (h_join_cap : patterns.val ≠ [] →
    StringRepresentable (String.intercalate "|" (List.replicate patterns.val.length fmtOut)))
  (h_as_ref : ∀ p ∈ patterns.val,
    asRefInst.as_ref p ⦃ (s : Str) => StrRepresentable s (pView p) ⦄)
  (h_esc_repr : self.fixed_strings = true →
    ∀ p ∈ patterns.val, StringRepresentable (v.escapeFn (pView p)))
  (h_inv : Pcre2EngineInvariants v)
  (h_rb_clone : Pcre2BuilderCloneModel v.builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_escape : Pcre2EscapeModel v.escapeFn escape)
  (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
  (h_alloc : GrepPcre2AllocOpsModel fmtOut pcre2StrDeref pcre2StrClone pcre2SliceJoin
    pcre2ToStrFromStr pcre2ToStrFromString alloc.fmt.format)
  (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
  (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
  (h_core : GrepPcre2CoreModel isUpper Char.is_uppercase must_use
    OptionShared0T.copied strCharsNext)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_trace : TraceFinalRegexContract) :
  build_many asRefInst self patterns ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let basePat :=
      if patterns.val.isEmpty then "[^\\S\\s]"
      else String.intercalate "|" (List.replicate patterns.val.length fmtOut)
    let effCfg := applySmartCaseConfig (v.builderCfg self.builder) isUpper
      self.case_smart basePat
    let finalPat := if self.whole_line || self.word then fmtOut else basePat
    CompilationResultSpec v mapView effCfg finalPat res ⦄

recall matcher.RegexMatcherBuilder.build_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (isUpper : Char → Bool) (fmtOut : String)
  (self : matcher.RegexMatcherBuilder) (pattern : Str) (patStr : String)
  (h_pat : StrRepresentable pattern patStr)
  (h_cap : BuildManyCapacityValid 1)
  (h_esc_repr : self.fixed_strings = true → StringRepresentable (v.escapeFn patStr))
  (h_str_ref : GrepPcre2StrAsRefContract)
  (h_shared_ref : GrepPcre2SharedAsRefContract)
  (h_inv : Pcre2EngineInvariants v)
  (h_rb_clone : Pcre2BuilderCloneModel v.builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_escape : Pcre2EscapeModel v.escapeFn escape)
  (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
  (h_alloc : GrepPcre2AllocOpsModel fmtOut pcre2StrDeref pcre2StrClone pcre2SliceJoin
    pcre2ToStrFromStr pcre2ToStrFromString alloc.fmt.format)
  (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
  (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
  (h_core : GrepPcre2CoreModel isUpper Char.is_uppercase must_use
    OptionShared0T.copied strCharsNext)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_trace : TraceFinalRegexContract) :
  build self pattern ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let effCfg := applySmartCaseConfig (v.builderCfg self.builder) isUpper
      self.case_smart fmtOut
    CompilationResultSpec v mapView effCfg fmtOut res ⦄

recall matcher.RegexMatcher.new_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (isUpper : Char → Bool) (fmtOut : String)
  (pattern : Str) (patStr : String)
  (h_pat : StrRepresentable pattern patStr)
  (h_cap : BuildManyCapacityValid 1)
  (h_new : Pcre2BuilderNewModel v.builderCfg RegexBuilder.new)
  (h_str_ref : GrepPcre2StrAsRefContract)
  (h_shared_ref : GrepPcre2SharedAsRefContract)
  (h_inv : Pcre2EngineInvariants v)
  (h_rb_clone : Pcre2BuilderCloneModel v.builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_escape : Pcre2EscapeModel v.escapeFn escape)
  (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
  (h_alloc : GrepPcre2AllocOpsModel fmtOut pcre2StrDeref pcre2StrClone pcre2SliceJoin
    pcre2ToStrFromStr pcre2ToStrFromString alloc.fmt.format)
  (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
  (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
  (h_core : GrepPcre2CoreModel isUpper Char.is_uppercase must_use
    OptionShared0T.copied strCharsNext)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_trace : TraceFinalRegexContract) :
  matcher.RegexMatcher.new pattern ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    CompilationResultSpec v mapView {} fmtOut res ⦄

/-! ## `RegexMatcher` `Clone`, `Debug`, and consumer `<RegexMatcher as Matcher>` methods -/

recall matcher.RegexMatcher.clone_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (self : matcher.RegexMatcher)
  (h_rclone : Pcre2RegexCloneModel v pcre2RegexClone)
  (h_hm_clone : HashMapCloneModel mapView pcre2HashMapClone) :
  CoreCloneClone.clone self ⦃ (rm : matcher.RegexMatcher) =>
    v.regexJitActive rm.regex = v.regexJitActive self.regex ∧
    v.regexMaxJitStack rm.regex = v.regexMaxJitStack self.regex ∧
    v.regexCapturesLen rm.regex = v.regexCapturesLen self.regex ∧
    v.regexCaptureNames rm.regex = v.regexCaptureNames self.regex ∧
    (∀ h pos sp, v.regexMatchesAt rm.regex h pos sp ↔ v.regexMatchesAt self.regex h pos sp) ∧
    (∀ cl, v.locsCompat rm.regex cl ↔ v.locsCompat self.regex cl) ∧
    (∀ k, mapView rm.names k = mapView self.names k) ⦄

recall matcher.RegexMatcher.debug_fmt_spec
  (self : matcher.RegexMatcher) (f : core.fmt.Formatter) :
  CoreFmtDebug.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    f' = f ∧
    match res with
    | .Ok u => u = ()
    | .Err _ => False ⦄

recall matcher.RegexMatcher.find_at_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mkMatch : Usize → Usize → ConsumerMatch)
  (matchRange : ConsumerMatch → Usize × Usize)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (h_pos : pos.val ≤ haystack.val.length)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_find : Pcre2FindAtModel v Regex.find_at)
  (h_span : Pcre2MatchSpanModel v.matchSpan Match.start Match.end)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_match : GrepPcre2MatchModel mkMatch matchRange consumerMatchNew) :
  Grep_matcherMatcherRegexCapturesError.find_at self haystack pos ⦃
    (res : core.result.Result (Option ConsumerMatch) error.Error) =>
    match res with
    | .Ok none =>
      v.regexFindAt self.regex haystack pos = .Ok none ∧
      ∀ sp, ¬ v.regexMatchesAt self.regex haystack.val pos.val sp
    | .Ok (some gm) =>
      ∃ pm, v.regexFindAt self.regex haystack pos = .Ok (some pm) ∧
        let (s, e) := v.matchSpan pm
        matchRange gm = (s, e) ∧
        pos.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ haystack.val.length ∧
        v.regexMatchesAt self.regex haystack.val pos.val (s, e)
    | .Err err =>
      ∃ pe, v.regexFindAt self.regex haystack pos = .Err pe ∧
        err = { kind := .Regex (v.errStr pe) } ⦄

recall matcher.RegexMatcher.find_at_oob_panic_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (h_oob : pos.val > haystack.val.length)
  (h_find : Pcre2FindAtModel v Regex.find_at) :
  Grep_matcherMatcherRegexCapturesError.find_at self haystack pos = fail .panic

recall matcher.RegexMatcher.new_captures_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_locs : Pcre2CaptureLocsModel v.regexJitActive v.regexMaxJitStack v.regexNewLocs
    v.locsCompat v.locsLen v.regexCapturesLen Regex.capture_locations) :
  Grep_matcherMatcherRegexCapturesError.new_captures self ⦃
    (res : core.result.Result matcher.RegexCaptures error.Error) =>
    match res with
    | .Ok rc =>
      rc = { locs := v.regexNewLocs self.regex } ∧
      v.locsCompat self.regex rc.locs ∧
      v.locsLen rc.locs = v.regexCapturesLen self.regex ∧
      1 ≤ (v.locsLen rc.locs).val
    | .Err _ => False ⦄

recall matcher.RegexMatcher.new_captures_zero_jit_stack_panic_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher)
  (h_active : v.regexJitActive self.regex = true)
  (h_zero : v.regexMaxJitStack self.regex = some 0#usize)
  (h_locs : Pcre2CaptureLocsModel v.regexJitActive v.regexMaxJitStack v.regexNewLocs
    v.locsCompat v.locsLen v.regexCapturesLen Regex.capture_locations) :
  Grep_matcherMatcherRegexCapturesError.new_captures self = fail .panic

recall matcher.RegexMatcher.capture_count_spec
  (regexCapturesLen : Pcre2Regex → Usize)
  (self : matcher.RegexMatcher)
  (h_len : Pcre2CapturesLenModel regexCapturesLen Regex.captures_len) :
  Grep_matcherMatcherRegexCapturesError.capture_count self ⦃ (n : Usize) =>
    n = regexCapturesLen self.regex ∧ 1 ≤ n.val ⦄

recall matcher.RegexMatcher.capture_index_spec
  (mapView : CaptureNameMap → String → Option Usize)
  (self : matcher.RegexMatcher) (capName : Str) (key : String)
  (h_name : StrRepresentable capName key)
  (h_get : HashMapGetModel mapView pcre2HashMapGet)
  (h_copied : OptionCopiedModel OptionShared0T.copied) :
  Grep_matcherMatcherRegexCapturesError.capture_index self capName ⦃
    (res : Option Usize) => res = mapView self.names key ⦄

recall matcher.RegexMatcher.try_find_iter_spec {F E : Type}
  (fnInst : FnMut F ConsumerMatch (core.result.Result Bool E))
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mkMatch : Usize → Usize → ConsumerMatch)
  (matchRange : ConsumerMatch → Usize × Usize)
  (cbFn : F → ConsumerMatch → core.result.Result Bool E × F)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (matched : F)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_iter : Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext)
  (h_span : Pcre2MatchSpanModel v.matchSpan Match.start Match.end)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_match : GrepPcre2MatchModel mkMatch matchRange consumerMatchNew)
  (h_cb : Pcre2CallbackModel fnInst mkMatch cbFn
    (v.regexFindIter self.regex haystack) matched) :
  Grep_matcherMatcherRegexCapturesError.try_find_iter fnInst self haystack matched ⦃
    (res : core.result.Result (core.result.Result Unit E) error.Error) =>
    let trace := pcre2TryFindIterTrace mkMatch cbFn
      (v.regexFindIter self.regex haystack) matched
    match res with
    | .Ok (.Ok u) => u = () ∧ trace.status = .Ok (.Ok ())
    | .Ok (.Err e) => trace.status = .Ok (.Err e)
    | .Err err => trace.status = .Err err ⦄

recall matcher.RegexMatcher.captures_at_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (caps : matcher.RegexCaptures)
  (h_pos : pos.val ≤ haystack.val.length)
  (h_compat : v.locsCompat self.regex caps.locs)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_read : Pcre2CapturesReadAtModel v Regex.captures_read_at)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString) :
  Grep_matcherMatcherRegexCapturesError.captures_at self haystack pos caps ⦃
    ((res, caps') : core.result.Result Bool error.Error × matcher.RegexCaptures) =>
    let readRes := v.regexCapturesReadAt self.regex caps.locs haystack pos
    caps' = { locs := readRes.2 } ∧
    v.locsCompat self.regex caps'.locs ∧
    match res with
    | .Ok true =>
      ∃ pm, readRes.1 = .Ok (some pm) ∧
        let (s, e) := v.matchSpan pm
        pos.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ haystack.val.length ∧
        v.regexMatchesAt self.regex haystack.val pos.val (s, e) ∧
        v.locsGet caps'.locs 0#usize = some (s, e) ∧
        (∀ i gs ge, v.locsGet caps'.locs i = some (gs, ge) →
          gs.val ≤ ge.val ∧ ge.val ≤ haystack.val.length)
    | .Ok false =>
      readRes.1 = .Ok none ∧
      ∀ sp, ¬ v.regexMatchesAt self.regex haystack.val pos.val sp
    | .Err err =>
      ∃ pe, readRes.1 = .Err pe ∧ err = { kind := .Regex (v.errStr pe) } ⦄

recall matcher.RegexMatcher.captures_at_oob_panic_spec
  (v : Pcre2ApiViews Pcre2RB Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (caps : matcher.RegexCaptures)
  (h_oob : pos.val > haystack.val.length)
  (h_read : Pcre2CapturesReadAtModel v Regex.captures_read_at) :
  Grep_matcherMatcherRegexCapturesError.captures_at self haystack pos caps = fail .panic

/-! ## `RegexCaptures` `Clone`, `Debug`, and `<RegexCaptures as Captures>` methods -/

recall matcher.RegexCaptures.clone_spec
  (locsCompat : Pcre2Regex → Pcre2Locs → Prop)
  (locsLen : Pcre2Locs → Usize)
  (locsGet : Pcre2Locs → Usize → Option (Usize × Usize))
  (self : matcher.RegexCaptures)
  (h_clone : Pcre2LocsCloneModel locsCompat locsLen locsGet pcre2LocsClone) :
  CoreCloneClone.clone self ⦃ (rc : matcher.RegexCaptures) =>
    locsLen rc.locs = locsLen self.locs ∧
    (∀ i, locsGet rc.locs i = locsGet self.locs i) ∧
    (∀ r, locsCompat r rc.locs ↔ locsCompat r self.locs) ⦄

recall matcher.RegexCaptures.debug_fmt_spec
  (self : matcher.RegexCaptures) (f : core.fmt.Formatter) :
  CoreFmtDebug.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    f' = f ∧
    match res with
    | .Ok u => u = ()
    | .Err _ => False ⦄

recall matcher.RegexCaptures.len_spec
  (locsLen : Pcre2Locs → Usize)
  (self : matcher.RegexCaptures)
  (h_len : Pcre2LocsLenModel locsLen CaptureLocations.len) :
  Grep_matcherCaptures.len self ⦃ (n : Usize) => n = locsLen self.locs ⦄

recall matcher.RegexCaptures.get_spec
  (locsLen : Pcre2Locs → Usize)
  (locsGet : Pcre2Locs → Usize → Option (Usize × Usize))
  (mkMatch : Usize → Usize → ConsumerMatch)
  (matchRange : ConsumerMatch → Usize × Usize)
  (self : matcher.RegexCaptures) (i : Usize)
  (h_get : Pcre2LocsGetModel locsLen locsGet CaptureLocations.get)
  (h_match : GrepPcre2MatchModel mkMatch matchRange consumerMatchNew) :
  Grep_matcherCaptures.get self i ⦃ (res : Option ConsumerMatch) =>
    (i.val ≥ (locsLen self.locs).val → res = none) ∧
    match res with
    | none => locsGet self.locs i = none
    | some gm =>
      let (s, e) := matchRange gm
      locsGet self.locs i = some (s, e) ∧ s.val ≤ e.val ⦄

end grep_pcre2
