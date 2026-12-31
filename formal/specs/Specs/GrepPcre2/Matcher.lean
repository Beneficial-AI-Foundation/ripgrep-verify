import Proofs.GrepPcre2.Matcher

/-!
# Public API Specification Restatements for `grep_pcre2::matcher` (`Specs.GrepPcre2.Matcher`)

Restates every theorem declared in `Proofs.GrepPcre2.Matcher` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.GrepPcre2

namespace grep_pcre2

open matcher.RegexMatcherBuilder matcher.RegexMatcher.Insts matcher.RegexCaptures.Insts
open pcre2.bytes pcre2.ffi
open pcre2.bytes.RegexBuilder.Insts pcre2.bytes.Matches.Insts
open std.collections.hash.map std.collections.hash.map.HashMap.Insts std.hash.random
open alloc.string.String.Insts alloc.string alloc.slice alloc.fmt
open Slice.Insts Str.Insts

/-! ## `RegexMatcherBuilder` pure local setters and no-op -/

recall matcher.RegexMatcherBuilder.case_smart_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.case_smart self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    res.1 = { self with case_smart := yes } ∧ ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.word_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.word self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    res.1 = { self with word := yes } ∧ ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.fixed_strings_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.fixed_strings self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    res.1 = { self with fixed_strings := yes } ∧ ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.whole_line_spec (self : matcher.RegexMatcherBuilder)
  (yes : Bool) :
  impl.whole_line self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    res.1 = { self with whole_line := yes } ∧ ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.disable_utf_check_spec
  (self : matcher.RegexMatcherBuilder) :
  disable_utf_check self ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    res.1 = self ∧ ∀ b, res.2 b = b ⦄

/-! ## `RegexMatcherBuilder` constructor and `pcre2`-delegating setters -/

recall matcher.RegexMatcherBuilder.new_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  matcher.RegexMatcherBuilder.new ⦃ (b : matcher.RegexMatcherBuilder) =>
    v.builderCfg b.builder = {} ∧
    b.case_smart = false ∧
    b.word = false ∧
    b.fixed_strings = false ∧
    b.whole_line = false ⦄

recall matcher.RegexMatcherBuilder.caseless_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  caseless self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with caseless := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.dotall_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  dotall self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with dotall := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.extended_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  extended self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with extended := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.multi_line_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  multi_line self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with multi_line := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.crlf_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  crlf self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with crlf := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.ucp_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  ucp self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with ucp := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.utf_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  utf self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with utf := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.jit_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  jit self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder = { v.builderCfg self.builder with jit := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.jit_if_available_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (yes : Bool)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  jit_if_available self yes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder =
      { v.builderCfg self.builder with jit_if_available := yes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

recall matcher.RegexMatcherBuilder.max_jit_stack_size_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcherBuilder) (bytes : Option Usize)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  max_jit_stack_size self bytes ⦃
    (res : matcher.RegexMatcherBuilder ×
      (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
    v.builderCfg res.1.builder =
      { v.builderCfg self.builder with max_jit_stack_size := bytes } ∧
    res.1.case_smart = self.case_smart ∧
    res.1.word = self.word ∧
    res.1.fixed_strings = self.fixed_strings ∧
    res.1.whole_line = self.whole_line ∧
    ∀ b, res.2 b = b ⦄

/-! ## `RegexMatcherBuilder::build_many`, `build`, and `RegexMatcher::new` -/

recall matcher.RegexMatcherBuilder.build_many_spec {P : Type}
  (asRefInst : core.convert.AsRef P Str)
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (mapView : HashMap String Usize RandomState alloc.alloc.Global → String → Option Usize)
  (pView : P → String)
  (self : matcher.RegexMatcherBuilder) (patterns : Slice P)
  (h_as_ref : ∀ p, asRefInst.as_ref p ⦃ s => strView s = pView p ⦄)
  (h_trace : TraceFinalRegexContract)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_core : GrepPcre2CoreContract)
  (h_err_tostr : ∀ e : pcre2.error.Error,
    ToString.Blanket.to_string pcre2ErrDisplay e ⦃ s => s = v.errStr e ⦄)
  (h_alloc : GrepPcre2AllocOpsModel strView String.intercalate
    CoreOpsDerefDerefStr.deref CoreCloneClone.clone
    (Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr))
    (ToString.Blanket.to_string Str.Insts.CoreFmtDisplay)
    (ToString.Blanket.to_string String.Insts.CoreFmtDisplay)
    format)
  (h_hm : HashMapModel strView mapView
    (HashMapKVRandomStateGlobal.new String Usize)
    (HashMap.insert CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher)
    (HashMap.get CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher
      CoreBorrowBorrowStr CoreHashHash CoreCmpEq)
    grepPcre2HashMapClone)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  build_many asRefInst self patterns ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let patList := patterns.val.map pView
    let effCfg := buildManyConfigSpec (v.builderCfg self.builder) v.escapeFn
      Char.isUpper self.fixed_strings self.case_smart patList
    let finalPat := buildManyPatternSpec v.escapeFn self.fixed_strings
      self.whole_line self.word patList
    match res with
    | .Ok rm =>
      v.regexBuild effCfg finalPat = .Ok rm.regex ∧
      ∀ k, mapView rm.names k = buildCaptureNamesSpec (v.regexCaptureNames rm.regex) k
    | .Err err =>
      ∃ pe, v.regexBuild effCfg finalPat = .Err pe ∧
        err = { kind := .Regex (v.errStr pe) } ⦄

recall matcher.RegexMatcherBuilder.build_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (mapView : HashMap String Usize RandomState alloc.alloc.Global → String → Option Usize)
  (self : matcher.RegexMatcherBuilder) (pattern : Str)
  (h_str_ref : GrepPcre2StrAsRefContract)
  (h_shared_ref : GrepPcre2SharedAsRefContract)
  (h_trace : TraceFinalRegexContract)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_core : GrepPcre2CoreContract)
  (h_err_tostr : ∀ e : pcre2.error.Error,
    ToString.Blanket.to_string pcre2ErrDisplay e ⦃ s => s = v.errStr e ⦄)
  (h_alloc : GrepPcre2AllocOpsModel strView String.intercalate
    CoreOpsDerefDerefStr.deref CoreCloneClone.clone
    (Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr))
    (ToString.Blanket.to_string Str.Insts.CoreFmtDisplay)
    (ToString.Blanket.to_string String.Insts.CoreFmtDisplay)
    format)
  (h_hm : HashMapModel strView mapView
    (HashMapKVRandomStateGlobal.new String Usize)
    (HashMap.insert CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher)
    (HashMap.get CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher
      CoreBorrowBorrowStr CoreHashHash CoreCmpEq)
    grepPcre2HashMapClone)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  build self pattern ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let patList := [strView pattern]
    let effCfg := buildManyConfigSpec (v.builderCfg self.builder) v.escapeFn
      Char.isUpper self.fixed_strings self.case_smart patList
    let finalPat := buildManyPatternSpec v.escapeFn self.fixed_strings
      self.whole_line self.word patList
    match res with
    | .Ok rm =>
      v.regexBuild effCfg finalPat = .Ok rm.regex ∧
      ∀ k, mapView rm.names k = buildCaptureNamesSpec (v.regexCaptureNames rm.regex) k
    | .Err err =>
      ∃ pe, v.regexBuild effCfg finalPat = .Err pe ∧
        err = { kind := .Regex (v.errStr pe) } ⦄

recall matcher.RegexMatcher.new_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (mapView : HashMap String Usize RandomState alloc.alloc.Global → String → Option Usize)
  (pattern : Str)
  (h_str_ref : GrepPcre2StrAsRefContract)
  (h_shared_ref : GrepPcre2SharedAsRefContract)
  (h_trace : TraceFinalRegexContract)
  (h_char : GrepPcre2CharFromU8Contract)
  (h_core : GrepPcre2CoreContract)
  (h_err_tostr : ∀ e : pcre2.error.Error,
    ToString.Blanket.to_string pcre2ErrDisplay e ⦃ s => s = v.errStr e ⦄)
  (h_alloc : GrepPcre2AllocOpsModel strView String.intercalate
    CoreOpsDerefDerefStr.deref CoreCloneClone.clone
    (Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr))
    (ToString.Blanket.to_string Str.Insts.CoreFmtDisplay)
    (ToString.Blanket.to_string String.Insts.CoreFmtDisplay)
    format)
  (h_hm : HashMapModel strView mapView
    (HashMapKVRandomStateGlobal.new String Usize)
    (HashMap.insert CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher)
    (HashMap.get CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher
      CoreBorrowBorrowStr CoreHashHash CoreCmpEq)
    grepPcre2HashMapClone)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  matcher.RegexMatcher.new pattern ⦃
    (res : core.result.Result matcher.RegexMatcher error.Error) =>
    let finalPat := "(?:" ++ strView pattern ++ ")"
    match res with
    | .Ok rm =>
      v.regexBuild {} finalPat = .Ok rm.regex ∧
      ∀ k, mapView rm.names k = buildCaptureNamesSpec (v.regexCaptureNames rm.regex) k
    | .Err err =>
      ∃ pe, v.regexBuild {} finalPat = .Err pe ∧ err = { kind := .Regex (v.errStr pe) } ⦄

/-! ## `<RegexMatcher as grep_matcher::Matcher>` methods -/

recall matcher.RegexMatcher.find_at_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (matchRange : grep_matcher.Match → Usize × Usize)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (h_match : GrepPcre2MatchModel matchRange grep_matcher.Match.new)
  (h_err_tostr : ∀ e : pcre2.error.Error,
    ToString.Blanket.to_string pcre2ErrDisplay e ⦃ s => s = v.errStr e ⦄)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  Grep_matcherMatcherRegexCapturesError.find_at self haystack pos ⦃
    (res : core.result.Result (Option grep_matcher.Match) error.Error) =>
    match res with
    | .Ok none => v.regexFindAt self.regex haystack pos = .Ok none
    | .Ok (some gm) =>
      ∃ pm, v.regexFindAt self.regex haystack pos = .Ok (some pm) ∧
        matchRange gm = v.matchSpan pm
    | .Err err =>
      ∃ pe, v.regexFindAt self.regex haystack pos = .Err pe ∧
        err = { kind := .Regex (v.errStr pe) } ⦄

recall matcher.RegexMatcher.new_captures_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcher)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  Grep_matcherMatcherRegexCapturesError.new_captures self ⦃
    (res : core.result.Result matcher.RegexCaptures error.Error) =>
    match res with
    | .Ok rc => rc = { locs := v.regexNewLocs self.regex }
    | .Err _ => False ⦄

recall matcher.RegexMatcher.capture_count_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcher)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  Grep_matcherMatcherRegexCapturesError.capture_count self ⦃
    (n : Usize) => n = v.regexCapturesLen self.regex ⦄

recall matcher.RegexMatcher.capture_index_spec
  (strView : Str → String)
  (mapView : HashMap String Usize RandomState alloc.alloc.Global → String → Option Usize)
  (self : matcher.RegexMatcher) (capName : Str)
  (h_core : GrepPcre2CoreContract)
  (h_hm : HashMapModel strView mapView
    (HashMapKVRandomStateGlobal.new String Usize)
    (HashMap.insert CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher)
    (HashMap.get CoreCmpEq CoreHashHash
      RandomState.Insts.CoreHashBuildHasherDefaultHasher
      CoreBorrowBorrowStr CoreHashHash CoreCmpEq)
    grepPcre2HashMapClone) :
  Grep_matcherMatcherRegexCapturesError.capture_index self capName ⦃
    (res : Option Usize) => res = mapView self.names (strView capName) ⦄

recall matcher.RegexMatcher.try_find_iter_spec {F E : Type}
  (fnInst : FnMut F grep_matcher.Match (core.result.Result Bool E))
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (matchRange : grep_matcher.Match → Usize × Usize)
  (mkMatch : Usize → Usize → grep_matcher.Match)
  (cbFn : F → grep_matcher.Match → core.result.Result Bool E × F)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (matched : F)
  (h_mk : ∀ s e, s.val ≤ e.val → grep_matcher.Match.new s e ⦃ m => m = mkMatch s e ⦄)
  (h_match : GrepPcre2MatchModel matchRange grep_matcher.Match.new)
  (h_cb : ∀ f m, fnInst.call_mut f m ⦃ r => r = cbFn f m ⦄)
  (h_err_tostr : ∀ e : pcre2.error.Error,
    ToString.Blanket.to_string pcre2ErrDisplay e ⦃ s => s = v.errStr e ⦄)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  Grep_matcherMatcherRegexCapturesError.try_find_iter fnInst self haystack matched ⦃
    (res : core.result.Result (core.result.Result Unit E) error.Error) =>
    res = pcre2TryFindIterSpec mkMatch cbFn (v.regexFindIter self.regex haystack) matched ⦄

recall matcher.RegexMatcher.captures_at_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
  (caps : matcher.RegexCaptures)
  (h_err_tostr : ∀ e : pcre2.error.Error,
    ToString.Blanket.to_string pcre2ErrDisplay e ⦃ s => s = v.errStr e ⦄)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  Grep_matcherMatcherRegexCapturesError.captures_at self haystack pos caps ⦃
    (res : core.result.Result Bool error.Error × matcher.RegexCaptures) =>
    let readRes := v.regexCapturesReadAt self.regex caps.locs haystack pos
    res.2 = { locs := readRes.2 } ∧
    match res.1 with
    | .Ok b => ∃ o, readRes.1 = .Ok o ∧ b = o.isSome
    | .Err err => ∃ pe, readRes.1 = .Err pe ∧ err = { kind := .Regex (v.errStr pe) } ⦄

/-! ## `<RegexCaptures as grep_matcher::Captures>` methods -/

recall matcher.RegexCaptures.len_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (self : matcher.RegexCaptures)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  Grep_matcherCaptures.len self ⦃ (n : Usize) => n = v.locsLen self.locs ⦄

recall matcher.RegexCaptures.get_spec
  (v : Pcre2ApiViews RegexBuilder Regex Match CaptureLocations Matches pcre2.error.Error)
  (strView : Str → String)
  (matchRange : grep_matcher.Match → Usize × Usize)
  (self : matcher.RegexCaptures) (i : Usize)
  (h_match : GrepPcre2MatchModel matchRange grep_matcher.Match.new)
  (h_pcre2 : Pcre2ExternalModel v strView
    RegexBuilder.new CoreCloneClone.clone
    RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
    RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
    RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
    RegexBuilder.max_jit_stack_size RegexBuilder.build
    escape Match.start Match.end Regex.find_at Regex.find_iter
    CoreIterTraitsIteratorIteratorResultMatchError.next
    Regex.captures_read_at Regex.capture_names Regex.captures_len
    Regex.capture_locations CaptureLocations.len CaptureLocations.get) :
  Grep_matcherCaptures.get self i ⦃ (res : Option grep_matcher.Match) =>
    match res with
    | none => v.locsGet self.locs i = none
    | some gm => v.locsGet self.locs i = some (matchRange gm) ⦄

end grep_pcre2
