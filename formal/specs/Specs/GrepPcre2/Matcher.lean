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
- Formatting erasure: Aeneas erases `core.fmt.Arguments` to `Unit` and stubs
  `core.fmt.Formatter` finish helpers to `ok (.Ok (), f)`, so
  `format!`-assembled templates in `build_many` / `build` / `RegexMatcher::new`
  and `Debug` formatting are narrowed honestly (while `BuildManySourceExpansionValid`
  bounds real Rust expansion and `build_many_empty_spec` compiles the exact
  un-erased `"[^\\S\\s]"` sentinel).
- External re-exports `is_jit_available` and `version` (`pcre2 0.2.11`) have no
  local bodies in `GrepPcre2.lean`.
- Imported Aeneas primitive `core.str.iter.IteratorChars.next` is accounted for
  separately via `AeneasStrCharsNextContract`.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.Utf8 Specs.GrepPcre2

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
    AeneasFmtStubPost f res f' ⦄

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
  (h_next : AeneasStrCharsNextContract)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase) :
  matcher.has_uppercase_literal pattern ⦃ (b : Bool) =>
    b = hasUppercaseLiteralChars isUpper patStr.toList ⦄

/-! ## Compilation (`build_many`, `build`, and `RegexMatcher::new`) -/

recall matcher.RegexMatcherBuilder.build_many_empty_spec {P RBase : Type}
  (asRefInst : core.convert.AsRef P Str)
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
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
  (h_next : AeneasStrCharsNextContract)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase)
  (h_trace : TraceFinalRegexContract) :
  build_many asRefInst self patterns ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let effCfg := applySmartCaseConfig (v.builderCfg self.builder) isUpper
      self.case_smart "[^\\S\\s]"
    CompilationResultSpec v mapView effCfg "[^\\S\\s]" res ∧
    match res with
    | .Ok rm =>
      (∀ hay pos, pos ≤ hay.length → v.regexSearchAt rm.regex hay pos = .Ok none) ∧
      (∀ h : Slice U8, v.regexFindIter rm.regex h = .done)
    | .Err _ => True ⦄

recall matcher.RegexMatcherBuilder.build_many_empty_traces_before_build_spec {P : Type}
  (asRefInst : core.convert.AsRef P Str)
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (isUpper : Char → Bool)
  (self : matcher.RegexMatcherBuilder) (patterns : Slice P)
  (h_empty : patterns.val = [])
  (h_no_line : self.whole_line = false)
  (h_no_word : self.word = false)
  (h_rb_clone : Pcre2BuilderCloneModel builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_to_str : ToStrFromStrModel pcre2ToStrFromStr)
  (h_deref : StringDerefModel pcre2StrDeref)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_next : AeneasStrCharsNextContract)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase)
  (h_trace_fail : ∀ s : Str, StrRepresentable s "[^\\S\\s]" →
    matcher.trace_final_regex s = fail .panic) :
  build_many asRefInst self patterns = fail .panic

recall matcher.RegexMatcherBuilder.build_many_spec {P RBase : Type}
  (asRefInst : core.convert.AsRef P Str)
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (isUpper : Char → Bool) (fmtOut : String) (pView : P → String)
  (self : matcher.RegexMatcherBuilder) (patterns : Slice P)
  (h_src_exp : BuildManySourceExpansionValid self.fixed_strings self.whole_line self.word
    (patterns.val.map pView))
  (h_join_cap : patterns.val ≠ [] →
    StringRepresentable (String.intercalate "|" (List.replicate patterns.val.length fmtOut)))
  (h_as_ref : ∀ p ∈ patterns.val,
    asRefInst.as_ref p ⦃ (s : Str) => StrRepresentable s (pView p) ⦄)
  (h_inv : Pcre2EngineInvariants v)
  (h_rb_clone : Pcre2BuilderCloneModel v.builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_escape : Pcre2EscapeModel escape)
  (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
  (h_deref : StringDerefModel pcre2StrDeref)
  (h_join : SliceJoinStringModel pcre2SliceJoin)
  (h_to_str : ToStrFromStrModel pcre2ToStrFromStr)
  (h_str_tostr : ToStrFromStringModel pcre2ToStrFromString)
  (h_fmt : FormatOutputModel fmtOut alloc.fmt.format)
  (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
  (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase)
  (h_must_use : HintMustUseModel must_use)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_next : AeneasStrCharsNextContract)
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

recall matcher.RegexMatcherBuilder.build_many_traces_before_build_spec {P : Type}
  (asRefInst : core.convert.AsRef P Str)
  (builderCfg : Pcre2RB → Pcre2BuilderConfig)
  (isUpper : Char → Bool) (fmtOut : String) (pView : P → String)
  (self : matcher.RegexMatcherBuilder) (patterns : Slice P)
  (h_src_exp : BuildManySourceExpansionValid self.fixed_strings self.whole_line self.word
    (patterns.val.map pView))
  (h_join_cap : patterns.val ≠ [] →
    StringRepresentable (String.intercalate "|" (List.replicate patterns.val.length fmtOut)))
  (h_as_ref : ∀ p ∈ patterns.val,
    asRefInst.as_ref p ⦃ (s : Str) => StrRepresentable s (pView p) ⦄)
  (h_rb_clone : Pcre2BuilderCloneModel builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_escape : Pcre2EscapeModel escape)
  (h_deref : StringDerefModel pcre2StrDeref)
  (h_join : SliceJoinStringModel pcre2SliceJoin)
  (h_to_str : ToStrFromStrModel pcre2ToStrFromStr)
  (h_fmt : FormatOutputModel fmtOut alloc.fmt.format)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase)
  (h_must_use : HintMustUseModel must_use)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_next : AeneasStrCharsNextContract)
  (h_trace_fail :
    let basePat :=
      if patterns.val.isEmpty then "[^\\S\\s]"
      else String.intercalate "|" (List.replicate patterns.val.length fmtOut)
    let finalPat := if self.whole_line || self.word then fmtOut else basePat
    ∀ s : Str, StrRepresentable s finalPat → matcher.trace_final_regex s = fail .panic) :
  build_many asRefInst self patterns = fail .panic

recall matcher.RegexMatcherBuilder.build_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (isUpper : Char → Bool) (fmtOut : String)
  (self : matcher.RegexMatcherBuilder) (pattern : Str) (patStr : String)
  (h_pat : StrRepresentable pattern patStr)
  (h_src_exp : BuildSourceExpansionValid self.fixed_strings self.whole_line self.word patStr)
  (h_str_ref : GrepPcre2StrAsRefContract)
  (h_shared_ref : GrepPcre2SharedAsRefContract)
  (h_inv : Pcre2EngineInvariants v)
  (h_rb_clone : Pcre2BuilderCloneModel v.builderCfg pcre2RBClone)
  (h_caseless : Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with caseless := y }) RegexBuilder.caseless)
  (h_escape : Pcre2EscapeModel escape)
  (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
  (h_deref : StringDerefModel pcre2StrDeref)
  (h_join : SliceJoinStringModel pcre2SliceJoin)
  (h_str_tostr : ToStrFromStringModel pcre2ToStrFromString)
  (h_fmt : FormatOutputModel fmtOut alloc.fmt.format)
  (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
  (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
  (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase)
  (h_must_use : HintMustUseModel must_use)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_next : AeneasStrCharsNextContract)
  (h_trace : TraceFinalRegexContract) :
  build self pattern ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let effCfg := applySmartCaseConfig (v.builderCfg self.builder) isUpper
      self.case_smart fmtOut
    CompilationResultSpec v mapView effCfg fmtOut res ⦄

recall matcher.RegexMatcher.new_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (fmtOut : String)
  (pattern : Str) (patStr : String)
  (h_pat : StrRepresentable pattern patStr)
  (h_src_exp : BuildSourceExpansionValid false false false patStr)
  (h_new : Pcre2BuilderNewModel v.builderCfg RegexBuilder.new)
  (h_str_ref : GrepPcre2StrAsRefContract)
  (h_shared_ref : GrepPcre2SharedAsRefContract)
  (h_inv : Pcre2EngineInvariants v)
  (h_rb_clone : Pcre2BuilderCloneModel v.builderCfg pcre2RBClone)
  (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
  (h_deref : StringDerefModel pcre2StrDeref)
  (h_join : SliceJoinStringModel pcre2SliceJoin)
  (h_str_tostr : ToStrFromStringModel pcre2ToStrFromString)
  (h_fmt : FormatOutputModel fmtOut alloc.fmt.format)
  (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
  (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
  (h_must_use : HintMustUseModel must_use)
  (h_trace : TraceFinalRegexContract) :
  matcher.RegexMatcher.new pattern ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    CompilationResultSpec v mapView {} fmtOut res ⦄

/-! ## `RegexMatcher` `Clone`, `Debug`, and consumer `<RegexMatcher as Matcher>` methods -/

recall matcher.RegexMatcher.clone_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mapView : CaptureNameMap → String → Option Usize)
  (self : matcher.RegexMatcher)
  (h_inv : Pcre2EngineInvariants v)
  (h_rclone : Pcre2RegexCloneModel v pcre2RegexClone)
  (h_hm_clone : HashMapCloneModel mapView pcre2HashMapClone) :
  CoreCloneClone.clone self ⦃ (rm : matcher.RegexMatcher) =>
    v.regexJitActive rm.regex = v.regexJitActive self.regex ∧
    v.regexMaxJitStack rm.regex = v.regexMaxJitStack self.regex ∧
    v.regexCapturesLen rm.regex = v.regexCapturesLen self.regex ∧
    v.regexCaptureNames rm.regex = v.regexCaptureNames self.regex ∧
    (∀ hay pos, v.regexSearchAt rm.regex hay pos = v.regexSearchAt self.regex hay pos) ∧
    (∀ hay pos i, v.regexSearchGroupsAt rm.regex hay pos i =
      v.regexSearchGroupsAt self.regex hay pos i) ∧
    (∀ h : Slice U8, v.regexFindIter rm.regex h = v.regexFindIter self.regex h) ∧
    (∀ cl, v.locsCompat rm.regex cl ↔ v.locsCompat self.regex cl) ∧
    (∀ k, mapView rm.names k = mapView self.names k) ⦄

recall matcher.RegexMatcher.debug_fmt_spec
  (self : matcher.RegexMatcher) (f : core.fmt.Formatter) :
  CoreFmtDebug.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    AeneasFmtStubPost f res f' ⦄

recall matcher.RegexMatcher.find_at_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mkMatch : Usize → Usize → ConsumerMatch)
  (matchRange : ConsumerMatch → Usize × Usize)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (h_pos : pos.val ≤ haystack.val.length)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_inv : Pcre2EngineInvariants v)
  (h_find : Pcre2FindAtModel v Regex.find_at)
  (h_span : Pcre2MatchSpanModel v.matchSpan Match.start Match.end)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_match : GrepPcre2MatchModel mkMatch matchRange consumerMatchNew) :
  Grep_matcherMatcherRegexCapturesError.find_at self haystack pos ⦃
    (res : core.result.Result (Option ConsumerMatch) error.Error) =>
    match res with
    | .Ok none =>
      v.regexFindAt self.regex haystack pos = .Ok none ∧
      v.regexSearchAt self.regex haystack.val pos.val = .Ok none
    | .Ok (some gm) =>
      ∃ pm, v.regexFindAt self.regex haystack pos = .Ok (some pm) ∧
        let (s, e) := v.matchSpan pm
        gm = mkMatch s e ∧
        matchRange gm = (s, e) ∧
        pos.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ haystack.val.length ∧
        v.regexSearchAt self.regex haystack.val pos.val = .Ok (some (s, e))
    | .Err err =>
      ∃ pe, v.regexFindAt self.regex haystack pos = .Err pe ∧
        err = { kind := .Regex (v.errStr pe) } ∧
        StringRepresentable (v.errStr pe) ⦄

recall matcher.RegexMatcher.find_at_oob_panic_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (h_oob : pos.val > haystack.val.length)
  (h_find : Pcre2FindAtModel v Regex.find_at) :
  Grep_matcherMatcherRegexCapturesError.find_at self haystack pos = fail .panic

recall matcher.RegexMatcher.find_at_jit_stack_panic_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (h_bad_jit : ¬ JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_find : Pcre2FindAtModel v Regex.find_at) :
  Grep_matcherMatcherRegexCapturesError.find_at self haystack pos = fail .panic

recall matcher.RegexMatcher.new_captures_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_inv : Pcre2EngineInvariants v)
  (h_locs : Pcre2CaptureLocsModel v Regex.capture_locations) :
  Grep_matcherMatcherRegexCapturesError.new_captures self ⦃
    (res : core.result.Result matcher.RegexCaptures error.Error) =>
    match res with
    | .Ok rc =>
      rc = { locs := v.regexNewLocs self.regex } ∧
      v.locsCompat self.regex rc.locs ∧
      ¬ v.locsPopulated rc.locs ∧
      v.locsLen rc.locs = v.regexCapturesLen self.regex ∧
      1 ≤ (v.locsLen rc.locs).val
    | .Err _ => False ⦄

recall matcher.RegexMatcher.new_captures_jit_stack_panic_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher)
  (h_bad_jit : ¬ JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_locs : Pcre2CaptureLocsModel v Regex.capture_locations) :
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

recall matcher.RegexMatcher.try_find_iter_loop_body_spec {F E RBase : Type}
  (fnInst : FnMut F ConsumerMatch (core.result.Result Bool E))
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mkMatch : Usize → Usize → ConsumerMatch)
  (cbFn : F → ConsumerMatch → core.result.Result Bool E × F)
  (iter : Pcre2Matches) (matched : F)
  (h_iter : Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext)
  (h_span : Pcre2MatchSpanModel v.matchSpan Match.start Match.end)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_match : MatchNewModel mkMatch consumerMatchNew)
  (h_step : ∀ s e rest, v.iterStream iter = .matchCons (s, e) rest →
    fnInst.call_mut matched (mkMatch s e) ⦃
      ((r, st') : core.result.Result Bool E × F) => (r, st') = cbFn matched (mkMatch s e) ⦄) :
  Grep_matcherMatcherRegexCapturesError.try_find_iter_loop.body fnInst iter matched ⦃
    (cf : ControlFlow (Pcre2Matches × F)
      (core.result.Result (core.result.Result Unit E) error.Error)) =>
    match v.iterStream iter with
    | .done => cf = .done (.Ok (.Ok ()))
    | .err msg => cf = .done (.Err { kind := .Regex msg })
    | .matchCons (s, e) rest =>
      let (r, matched') := cbFn matched (mkMatch s e)
      match r with
      | .Ok true =>
        ∃ iter', cf = .cont (iter', matched') ∧ v.iterStream iter' = rest
      | .Ok false => cf = .done (.Ok (.Ok ()))
      | .Err err => cf = .done (.Ok (.Err err)) ⦄

recall matcher.RegexMatcher.try_find_iter_spec {F E RBase : Type}
  (fnInst : FnMut F ConsumerMatch (core.result.Result Bool E))
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mkMatch : Usize → Usize → ConsumerMatch)
  (cbFn : F → ConsumerMatch → core.result.Result Bool E × F)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (matched : F)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_inv : Pcre2EngineInvariants v)
  (h_iter : Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext)
  (h_span : Pcre2MatchSpanModel v.matchSpan Match.start Match.end)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_match : MatchNewModel mkMatch consumerMatchNew)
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

recall matcher.RegexMatcher.try_find_iter_trace_refinement_spec {F E RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (mkMatch : Usize → Usize → ConsumerMatch)
  (matchRange : ConsumerMatch → Usize × Usize)
  (cbFn : F → ConsumerMatch → core.result.Result Bool E × F)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (matched : F)
  (h_jit : JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_inv : Pcre2EngineInvariants v)
  (h_iter : Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext)
  (h_span : Pcre2MatchSpanModel v.matchSpan Match.start Match.end)
  (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
  (h_match : GrepPcre2MatchModel mkMatch matchRange consumerMatchNew) :
  let trace := pcre2TryFindIterTrace mkMatch cbFn
    (v.regexFindIter self.regex haystack) matched
  let obsInst := pcre2TraceObserverFnMut matchRange cbFn trace.delivered.length
  Grep_matcherMatcherRegexCapturesError.try_find_iter obsInst self haystack
    { state := matched, idx := 0, log := [] } ⦃
    (res : core.result.Result
      (core.result.Result Unit (Option E × List (Usize × Usize) × F)) error.Error) =>
    match res with
    | .Ok (.Ok u) => u = () ∧ trace.status = .Ok (.Ok ())
    | .Ok (.Err (none, log, st')) =>
      log = trace.delivered ∧ st' = trace.finalState ∧ trace.status = .Ok (.Ok ())
    | .Ok (.Err (some e, log, st')) =>
      log = trace.delivered ∧ st' = trace.finalState ∧ trace.status = .Ok (.Err e)
    | .Err err => trace.status = .Err err ⦄

recall matcher.RegexMatcher.try_find_iter_jit_stack_panic_spec {F E RBase : Type}
  (fnInst : FnMut F ConsumerMatch (core.result.Result Bool E))
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (matched : F)
  (h_bad_jit : ¬ JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
  (h_iter : Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext) :
  Grep_matcherMatcherRegexCapturesError.try_find_iter fnInst self haystack matched =
    fail .panic

recall matcher.RegexMatcher.captures_at_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (caps : matcher.RegexCaptures)
  (h_pos : pos.val ≤ haystack.val.length)
  (h_compat : v.locsCompat self.regex caps.locs)
  (h_inv : Pcre2EngineInvariants v)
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
        v.regexSearchAt self.regex haystack.val pos.val = .Ok (some (s, e)) ∧
        v.locsPopulated caps'.locs ∧
        v.locsGet caps'.locs 0#usize = some (s, e) ∧
        (∀ i, v.locsGet caps'.locs i =
          v.regexSearchGroupsAt self.regex haystack.val pos.val i) ∧
        (∀ i gs ge, v.locsGet caps'.locs i = some (gs, ge) →
          gs.val ≤ ge.val ∧ ge.val ≤ haystack.val.length)
    | .Ok false =>
      readRes.1 = .Ok none ∧
      v.regexSearchAt self.regex haystack.val pos.val = .Ok none
    | .Err err =>
      ∃ pe, readRes.1 = .Err pe ∧
        err = { kind := .Regex (v.errStr pe) } ∧
        StringRepresentable (v.errStr pe) ⦄

recall matcher.RegexMatcher.captures_at_oob_panic_spec {RBase : Type}
  (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (caps : matcher.RegexCaptures)
  (h_oob : pos.val > haystack.val.length)
  (h_read : Pcre2CapturesReadAtModel v Regex.captures_read_at) :
  Grep_matcherMatcherRegexCapturesError.captures_at self haystack pos caps = fail .panic

/-! ## `RegexCaptures` `Clone`, `Debug`, and `<RegexCaptures as Captures>` methods -/

recall matcher.RegexCaptures.clone_spec
  (locsCompat : Pcre2Regex → Pcre2Locs → Prop)
  (locsPopulated : Pcre2Locs → Prop)
  (locsLen : Pcre2Locs → Usize)
  (self : matcher.RegexCaptures)
  (h_clone : Pcre2LocsCloneModel locsCompat locsPopulated locsLen pcre2LocsClone) :
  CoreCloneClone.clone self ⦃ (rc : matcher.RegexCaptures) =>
    locsLen rc.locs = locsLen self.locs ∧
    ¬ locsPopulated rc.locs ∧
    (∀ r, locsCompat r rc.locs ↔ locsCompat r self.locs) ⦄

recall matcher.RegexCaptures.debug_fmt_spec
  (self : matcher.RegexCaptures) (f : core.fmt.Formatter) :
  CoreFmtDebug.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    AeneasFmtStubPost f res f' ⦄

recall matcher.RegexCaptures.len_spec
  (locsLen : Pcre2Locs → Usize)
  (self : matcher.RegexCaptures)
  (h_len : Pcre2LocsLenModel locsLen CaptureLocations.len) :
  Grep_matcherCaptures.len self ⦃ (n : Usize) => n = locsLen self.locs ⦄

recall matcher.RegexCaptures.get_spec
  (locsLen : Pcre2Locs → Usize)
  (locsPopulated : Pcre2Locs → Prop)
  (locsGet : Pcre2Locs → Usize → Option (Usize × Usize))
  (mkMatch : Usize → Usize → ConsumerMatch)
  (matchRange : ConsumerMatch → Usize × Usize)
  (self : matcher.RegexCaptures) (i : Usize)
  (h_valid : i.val ≥ (locsLen self.locs).val ∨ locsPopulated self.locs)
  (h_get : Pcre2LocsGetModel locsLen locsPopulated locsGet CaptureLocations.get)
  (h_match : GrepPcre2MatchModel mkMatch matchRange consumerMatchNew) :
  Grep_matcherCaptures.get self i ⦃ (res : Option ConsumerMatch) =>
    (i.val ≥ (locsLen self.locs).val → res = none) ∧
    match res with
    | none => locsGet self.locs i = none
    | some gm =>
      ∃ s e, locsGet self.locs i = some (s, e) ∧ s.val ≤ e.val ∧
        gm = mkMatch s e ∧ matchRange gm = (s, e) ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.case_smart_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.case_smart_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.word_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.word_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.fixed_strings_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.fixed_strings_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.whole_line_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.whole_line_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.disable_utf_check_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.disable_utf_check_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.new]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.new_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.clone_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.debug_fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.debug_fmt_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.caseless_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.caseless]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.caseless_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.dotall_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.dotall]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.dotall_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.extended_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.extended]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.extended_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.multi_line_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.multi_line]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.multi_line_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.crlf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.crlf]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.crlf_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.ucp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.ucp]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.ucp_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.utf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.utf]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.utf_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.jit_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.jit]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.jit_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.jit_if_available_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.jit_if_available]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.jit_if_available_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.max_jit_stack_size_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RegexBuilder,
 RegexBuilder.max_jit_stack_size]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.max_jit_stack_size_spec

/--
info: 'grep_pcre2.matcher.has_uppercase_literal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Char.Insts.CoreConvertFromU8.from,
 Char.is_uppercase]
-/
#guard_msgs in
#print axioms matcher.has_uppercase_literal_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.build_many_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 matcher.trace_final_regex,
 alloc.fmt.format,
 must_use,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 escape,
 Char.Insts.CoreConvertFromU8.from,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Slice.Insts.AllocSliceJoinShared0StrString.join,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.join,
 Regex.capture_names,
 RegexBuilder.build,
 RegexBuilder.caseless,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 Char.is_uppercase,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreHashHash.hash,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 RegexBuilder.Insts.CoreCloneClone.clone,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMapKVRandomStateGlobal.new,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.build_many_empty_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.build_many_empty_traces_before_build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 matcher.trace_final_regex,
 alloc.fmt.format,
 must_use,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 escape,
 Char.Insts.CoreConvertFromU8.from,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Slice.Insts.AllocSliceJoinShared0StrString.join,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.join,
 Regex.capture_names,
 RegexBuilder.build,
 RegexBuilder.caseless,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 Char.is_uppercase,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreHashHash.hash,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 RegexBuilder.Insts.CoreCloneClone.clone,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMapKVRandomStateGlobal.new,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.build_many_empty_traces_before_build_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.build_many_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 matcher.trace_final_regex,
 alloc.fmt.format,
 must_use,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 escape,
 Char.Insts.CoreConvertFromU8.from,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Slice.Insts.AllocSliceJoinShared0StrString.join,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.join,
 Regex.capture_names,
 RegexBuilder.build,
 RegexBuilder.caseless,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 Char.is_uppercase,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreHashHash.hash,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 RegexBuilder.Insts.CoreCloneClone.clone,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMapKVRandomStateGlobal.new,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.build_many_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.build_many_traces_before_build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 matcher.trace_final_regex,
 alloc.fmt.format,
 must_use,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 escape,
 Char.Insts.CoreConvertFromU8.from,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Slice.Insts.AllocSliceJoinShared0StrString.join,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.join,
 Regex.capture_names,
 RegexBuilder.build,
 RegexBuilder.caseless,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 Char.is_uppercase,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreHashHash.hash,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 RegexBuilder.Insts.CoreCloneClone.clone,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMapKVRandomStateGlobal.new,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.build_many_traces_before_build_spec

/--
info: 'grep_pcre2.matcher.RegexMatcherBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 matcher.trace_final_regex,
 alloc.fmt.format,
 must_use,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 escape,
 Char.Insts.CoreConvertFromU8.from,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Slice.Insts.AllocSliceJoinShared0StrString.join,
 Str.Insts.CoreConvertAsRefStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.join,
 Regex.capture_names,
 RegexBuilder.build,
 RegexBuilder.caseless,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 Char.is_uppercase,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreHashHash.hash,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 RegexBuilder.Insts.CoreCloneClone.clone,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMapKVRandomStateGlobal.new,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher]
-/
#guard_msgs in
#print axioms matcher.RegexMatcherBuilder.build_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 matcher.trace_final_regex,
 alloc.fmt.format,
 must_use,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 escape,
 Char.Insts.CoreConvertFromU8.from,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Slice.Insts.AllocSliceJoinShared0StrString.join,
 Str.Insts.CoreConvertAsRefStr.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.join,
 Regex.capture_names,
 RegexBuilder.build,
 RegexBuilder.caseless,
 RegexBuilder.new,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 Char.is_uppercase,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreHashHash.hash,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 RegexBuilder.Insts.CoreCloneClone.clone,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMapKVRandomStateGlobal.new,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.new_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreCloneClone.clone,
 Regex.Insts.CoreCloneClone.clone,
 std.hash.random.RandomState.Insts.CoreCloneClone.clone,
 std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.clone_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.debug_fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Regex,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 Regex.Insts.CoreFmtDebug.fmt,
 std.collections.hash.map.HashMap.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.debug_fmt_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.find_at_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Match.end,
 Match.start,
 Regex.find_at,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.find_at_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.find_at_oob_panic_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Match.end,
 Match.start,
 Regex.find_at,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.find_at_oob_panic_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.find_at_jit_stack_panic_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Match.end,
 Match.start,
 Regex.find_at,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.find_at_jit_stack_panic_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.new_captures_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Regex.capture_locations,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.new_captures_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.new_captures_jit_stack_panic_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Regex.capture_locations,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.new_captures_jit_stack_panic_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.capture_count_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Regex,
 Regex.captures_len,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.capture_count_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.capture_index_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Regex,
 Str.Insts.CoreCmpPartialEqStr.eq,
 Str.Insts.CoreHashHash.hash,
 OptionShared0T.copied,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq,
 alloc.string.String.Insts.CoreHashHash.hash,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.capture_index_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.try_find_iter_loop_body_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Match.end,
 Match.start,
 Regex.find_iter,
 alloc.string.ToString.Blanket.to_string,
 Matches.Insts.CoreIterTraitsIteratorIteratorResultMatchError.next,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.try_find_iter_loop_body_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.try_find_iter_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Match.end,
 Match.start,
 Regex.find_iter,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 Matches.Insts.CoreIterTraitsIteratorIteratorResultMatchError.next,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.try_find_iter_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.try_find_iter_trace_refinement_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Match.end,
 Match.start,
 Regex.find_iter,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 Matches.Insts.CoreIterTraitsIteratorIteratorResultMatchError.next,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.try_find_iter_trace_refinement_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.try_find_iter_jit_stack_panic_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Match.end,
 Match.start,
 Regex.find_iter,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 Matches.Insts.CoreIterTraitsIteratorIteratorResultMatchError.next,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.try_find_iter_jit_stack_panic_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.captures_at_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Regex.captures_read_at,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.captures_at_spec

/--
info: 'grep_pcre2.matcher.RegexMatcher.captures_at_oob_panic_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 Match,
 Matches,
 Regex,
 RegexBuilder,
 pcre2.error.Error,
 Regex.captures_read_at,
 std.hash.random.RandomState,
 alloc.string.ToString.Blanket.to_string,
 std.collections.hash.map.HashMap,
 pcre2.error.Error.Insts.CoreFmtDebug.fmt,
 pcre2.error.Error.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexMatcher.captures_at_oob_panic_spec

/--
info: 'grep_pcre2.matcher.RegexCaptures.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 Regex,
 CaptureLocations.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms matcher.RegexCaptures.clone_spec

/--
info: 'grep_pcre2.matcher.RegexCaptures.debug_fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 CaptureLocations.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms matcher.RegexCaptures.debug_fmt_spec

/--
info: 'grep_pcre2.matcher.RegexCaptures.len_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 CaptureLocations,
 CaptureLocations.len]
-/
#guard_msgs in
#print axioms matcher.RegexCaptures.len_spec

/--
info: 'grep_pcre2.matcher.RegexCaptures.get_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 grep_matcher.Match,
 grep_matcher.Match.new,
 CaptureLocations,
 CaptureLocations.get]
-/
#guard_msgs in
#print axioms matcher.RegexCaptures.get_spec

-- === End axiom guards ===

end grep_pcre2
