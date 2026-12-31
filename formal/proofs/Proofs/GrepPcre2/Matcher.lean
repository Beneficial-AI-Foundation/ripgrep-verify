import Aeneas
import Ripgrep.Extraction.GrepPcre2.GrepPcre2
import Specs.Defs.GrepPcre2
import Proofs.GrepPcre2.Error

/-!
# Specifications for `grep_pcre2::matcher` (`Proofs.GrepPcre2.Matcher`)

Covers the public API of `crates/pcre2/src/matcher.rs`:
- `RegexMatcherBuilder` (all 18 public methods: `new`, `build`, `build_many`,
  5 pure local flag setters / no-op `disable_utf_check`, and 10 `pcre2`
  builder-delegating setters)
- `RegexMatcher` (`new`, plus all 6 overridden `grep_matcher::Matcher` methods:
  `find_at`, `new_captures`, `capture_count`, `capture_index`, `try_find_iter`,
  `captures_at`)
- `RegexCaptures` (`len`, `get`)

Note: `pub use pcre2::{is_jit_available, version}` in `crates/pcre2/src/lib.rs`
are direct re-exports from the external `pcre2` crate with no local function
bodies in `GrepPcre2.lean`.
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

/-- **Spec theorem for `RegexMatcherBuilder::case_smart`**

Updates only `case_smart` to `yes`, leaving all other builder fields unchanged,
with identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.case_smart_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.case_smart self yes ⦃
      (res : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      res.1 = { self with case_smart := yes } ∧ ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::word`**

Updates only `word` to `yes`, leaving all other builder fields unchanged, with
identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.word_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.word self yes ⦃
      (res : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      res.1 = { self with word := yes } ∧ ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::fixed_strings`**

Updates only `fixed_strings` to `yes`, leaving all other builder fields
unchanged, with identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.fixed_strings_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.fixed_strings self yes ⦃
      (res : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      res.1 = { self with fixed_strings := yes } ∧ ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::whole_line`**

Updates only `whole_line` to `yes`, leaving all other builder fields unchanged,
with identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.whole_line_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.whole_line self yes ⦃
      (res : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      res.1 = { self with whole_line := yes } ∧ ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::disable_utf_check`**

Documented deprecated no-op: leaves `self` completely unchanged with identity
write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.disable_utf_check_spec
    (self : matcher.RegexMatcherBuilder) :
    disable_utf_check self ⦃
      (res : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      res.1 = self ∧ ∀ b, res.2 b = b ⦄ := by
  sorry

/-! ## `RegexMatcherBuilder` constructor and `pcre2`-delegating setters -/

/-- **Spec theorem for `RegexMatcherBuilder::new`**

Creates a builder with default PCRE2 configuration and all local flags
(`case_smart`, `word`, `fixed_strings`, `whole_line`) set to `false`.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.new_spec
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
      b.whole_line = false ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::caseless`**

Sets the `caseless` option on the inner `pcre2::bytes::RegexBuilder` while
preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.caseless_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dotall`**

Sets `dotall` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.dotall_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::extended`**

Sets `extended` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.extended_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::multi_line`**

Sets `multi_line` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.multi_line_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::crlf`**

Sets `crlf` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.crlf_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::ucp`**

Sets `ucp` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.ucp_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::utf`**

Sets `utf` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.utf_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::jit`**

Sets `jit` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.jit_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::jit_if_available`**

Sets `jit_if_available` on the inner PCRE2 builder while preserving all local
flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.jit_if_available_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::max_jit_stack_size`**

Sets `max_jit_stack_size` on the inner PCRE2 builder while preserving all local
flags.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.max_jit_stack_size_spec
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
      ∀ b, res.2 b = b ⦄ := by
  sorry

/-! ## `RegexMatcherBuilder::build_many`, `build`, and `RegexMatcher::new` -/

/-- **Spec theorem for `RegexMatcherBuilder::build_many`**

Rewrites `patterns` according to `buildManyPatternSpec` (empty slice becomes
`"[^\\S\\s]"`, `fixed_strings` escapes each pattern, `whole_line` takes
precedence over `word`), applies smart-case (`buildManyConfigSpec`), invokes
`trace_final_regex`, compiles with `pcre2::bytes::RegexBuilder::build`, and
either maps PCRE2 compilation errors into `ErrorKind.Regex` or populates the
capture-name map per `buildCaptureNamesSpec`.
Claim: `conditional` on `Pcre2ExternalModel`, `HashMapModel`,
`GrepPcre2AllocOpsModel`, `GrepPcre2CoreContract`,
`GrepPcre2CharFromU8Contract`, `TraceFinalRegexContract`, and `h_as_ref`. -/
@[step]
theorem matcher.RegexMatcherBuilder.build_many_spec {P : Type}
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
          err = { kind := .Regex (v.errStr pe) } ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build`**

Compiles a single pattern `[pattern]` using `build_many`.
Claim: `conditional` on the same external contracts as `build_many_spec` plus
`GrepPcre2StrAsRefContract` and `GrepPcre2SharedAsRefContract`. -/
@[step]
theorem matcher.RegexMatcherBuilder.build_spec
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
          err = { kind := .Regex (v.errStr pe) } ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new`**

Compiles `pattern` with the default `RegexMatcherBuilder` configuration
(wrapped in `(?:pattern)` with all flags disabled).
Claim: `conditional` on the external contracts of `new_spec` and `build_spec`. -/
@[step]
theorem matcher.RegexMatcher.new_spec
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
        ∃ pe, v.regexBuild {} finalPat = .Err pe ∧ err = { kind := .Regex (v.errStr pe) } ⦄ := by
  sorry

/-! ## `<RegexMatcher as grep_matcher::Matcher>` methods -/

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_at`**

Delegates to `pcre2::bytes::Regex::find_at`, wrapping PCRE2 errors into
`ErrorKind.Regex` and converting any matched span via `grep_matcher::Match::new`.
Claim: `conditional` on `Pcre2ExternalModel`, `GrepPcre2MatchModel`, and
`h_err_tostr`. -/
@[step]
theorem matcher.RegexMatcher.find_at_spec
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
          err = { kind := .Regex (v.errStr pe) } ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::new_captures`**

Allocates fresh capture locations for `self.regex` and always returns `Ok`.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcher.new_captures_spec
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
      | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_count`**

Returns `self.regex.captures_len()`.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcher.capture_count_spec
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
      (n : Usize) => n = v.regexCapturesLen self.regex ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_index`**

Looks up `capName` in `self.names` and returns its mapped capture index.
Claim: `conditional` on `HashMapModel` (`ext-grep_pcre2-std`) and
`GrepPcre2CoreContract` (`ext-grep_pcre2-core`). -/
@[step]
theorem matcher.RegexMatcher.capture_index_spec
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
      (res : Option Usize) => res = mapView self.names (strView capName) ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::try_find_iter`**

Iterates `self.regex.find_iter(haystack)`, forwarding each match to `matched`,
stopping early with `Ok (Ok ())` on `Ok false`, returning `Ok (Err err)` on
callback error, and returning `Err (Error { kind := .Regex msg })` on PCRE2
runtime match error, matching `pcre2TryFindIterSpec`.
Claim: `conditional` on `Pcre2ExternalModel`, `GrepPcre2MatchModel`,
`h_err_tostr`, and callback model `h_cb`. -/
@[step]
theorem matcher.RegexMatcher.try_find_iter_spec {F E : Type}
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
      res = pcre2TryFindIterSpec mkMatch cbFn (v.regexFindIter self.regex haystack) matched ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::captures_at`**

Calls `self.regex.captures_read_at(&mut caps.locs, haystack, pos)`, returning
`Ok true` iff a match occurred, `Ok false` otherwise, or `Err` wrapping any
PCRE2 error, together with the updated `RegexCaptures`.
Claim: `conditional` on `Pcre2ExternalModel` and `h_err_tostr`. -/
@[step]
theorem matcher.RegexMatcher.captures_at_spec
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
      | .Err err => ∃ pe, readRes.1 = .Err pe ∧ err = { kind := .Regex (v.errStr pe) } ⦄ := by
  sorry

/-! ## `<RegexCaptures as grep_matcher::Captures>` methods -/

/-- **Spec theorem for `<RegexCaptures as Captures>::len`**

Returns the number of capture groups stored in `self.locs`.
Claim: `conditional` on `Pcre2ExternalModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexCaptures.len_spec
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
    Grep_matcherCaptures.len self ⦃ (n : Usize) => n = v.locsLen self.locs ⦄ := by
  sorry

/-- **Spec theorem for `<RegexCaptures as Captures>::get`**

Returns the `i`-th capture group as a `grep_matcher::Match` if present, or
`none` if the group did not participate in the match or `i` is out of range.
Claim: `conditional` on `Pcre2ExternalModel` and `GrepPcre2MatchModel`. -/
@[step]
theorem matcher.RegexCaptures.get_spec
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
      | some gm => v.locsGet self.locs i = some (matchRange gm) ⦄ := by
  sorry

end grep_pcre2
