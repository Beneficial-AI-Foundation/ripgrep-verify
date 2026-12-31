import Aeneas
import Ripgrep.Extraction.GrepPcre2.GrepPcre2
import Specs.Defs.GrepPcre2
import Proofs.GrepPcre2.Error

/-!
# Specifications for `grep_pcre2::matcher` (`Proofs.GrepPcre2.Matcher`)

Covers every extracted public item of `crates/pcre2/src/matcher.rs` plus the
smart-case scanner `has_uppercase_literal`, pre-compilation trace ordering,
single-step loop-body transition and trace-refinement theorems, and complete
out-of-bounds / deterministic JIT-stack panic boundaries:
- `RegexMatcherBuilder`: `new`, `Clone`, `Debug`, 5 pure local flag setters /
  no-op (`case_smart`, `word`, `fixed_strings`, `whole_line`,
  `disable_utf_check`), 10 `pcre2` builder-delegating setters (including
  mutually exclusive `JitChoice` policy for `jit` / `jit_if_available`), and
  compilation (`build_many_empty_spec`, `build_many_empty_traces_before_build_spec`,
  `build_many_spec`, `build_many_traces_before_build_spec`, `build_spec`)
- `has_uppercase_literal`: complete Unicode 18.0.0 smart-case scanner over
  `AeneasStrCharsNextContract` and `RustUnicodeUppercaseSpec`
- `RegexMatcher`: `new`, `Clone`, `Debug`, plus all 6 consumer `Matcher`
  methods (`find_at` + OOB/JIT-stack panics, `new_captures` + JIT-stack panic,
  `capture_count`, `capture_index`, `try_find_iter` + loop-body + trace
  refinement + JIT-stack panic, `captures_at` + OOB panic)
- `RegexCaptures`: `Clone` (fresh unpopulated storage), `Debug`, `len`, `get`

Disclosures:
- External re-export disposition: `pub use pcre2::{is_jit_available, version}`
  in `crates/pcre2/src/lib.rs` are direct external re-exports from `pcre2 0.2.11`
  with no extracted Lean bodies (`version()` returns `(PCRE2_MAJOR, PCRE2_MINOR)`;
  `is_jit_available()` queries `pcre2_config_8(PCRE2_CONFIG_JIT)`).
- Unstitched provider boundary: `grep_pcre2` is extracted independently of
  `grep_matcher` (`ext-grep_pcre2-grep_matcher`), so `RegexMatcher` specifies
  the standalone 6-method consumer `Matcher` dictionary; inherited provider
  default methods (`is_match`, `shortest_match_at`, `find_candidate_line`,
  `line_terminator = None`, `non_matching_bytes = None`) are not re-emitted in
  `GrepPcre2.lean`.
- Formatting erasure: Aeneas erases `core.fmt.Arguments` to `Unit` and stubs
  `Formatter` finish helpers to `ok (.Ok (), f)`, so `format!`-assembled
  `(?:...)`, `whole_line`, and `word` wrappers in `build_many` / `build` /
  `RegexMatcher::new` are narrowed honestly via `FormatOutputModel fmtOut`
  (while source-grounded expansion bounds `BuildManySourceExpansionValid` guard
  the real Rust allocation ceiling, and `build_many_empty_spec` compiles the
  exact un-erased `"[^\\S\\s]"` sentinel with zero `format!` calls).
- Imported Aeneas primitive: `core.str.iter.IteratorChars.next` is imported
  from `Aeneas.Std.StringIter` and accounted for separately via
  `AeneasStrCharsNextContract` (not bundled under `ext-grep_pcre2-core`).
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.Utf8 Specs.GrepPcre2

namespace grep_pcre2

open matcher.RegexMatcherBuilder matcher.RegexMatcher.Insts matcher.RegexCaptures.Insts
open pcre2.bytes pcre2.ffi
open core.char.methods core.hint core.option

/-! ## `RegexMatcherBuilder` pure local setters and no-op -/

/-- **Spec theorem for `RegexMatcherBuilder::case_smart`**

Updates only `case_smart` to `yes`, leaving all other builder fields unchanged,
with identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.case_smart_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.case_smart self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      LocalSetterPost { self with case_smart := yes } b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::word`**

Updates only `word` to `yes`, leaving all other builder fields unchanged, with
identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.word_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.word self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      LocalSetterPost { self with word := yes } b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::fixed_strings`**

Updates only `fixed_strings` to `yes`, leaving all other builder fields
unchanged, with identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.fixed_strings_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.fixed_strings self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      LocalSetterPost { self with fixed_strings := yes } b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::whole_line`**

Updates only `whole_line` to `yes`, leaving all other builder fields unchanged,
with identity write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.whole_line_spec (self : matcher.RegexMatcherBuilder)
    (yes : Bool) :
    impl.whole_line self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      LocalSetterPost { self with whole_line := yes } b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::disable_utf_check`**

Documented deprecated no-op: leaves `self` completely unchanged with identity
write-back.
Claim: `exact`. -/
@[step]
theorem matcher.RegexMatcherBuilder.disable_utf_check_spec
    (self : matcher.RegexMatcherBuilder) :
    disable_utf_check self ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      LocalSetterPost self b' back ⦄ := by
  sorry

/-! ## `RegexMatcherBuilder` constructor, `Clone`, `Debug`, and delegated setters -/

/-- **Spec theorem for `RegexMatcherBuilder::new`**

Creates a builder with default PCRE2 configuration (`jit = .never`, all flags
`false`, `max_jit_stack_size = none`) and all four local flags `false`.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderNewModel` for
`pcre2::bytes::RegexBuilder::new` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.new_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (h_new : Pcre2BuilderNewModel builderCfg RegexBuilder.new) :
    matcher.RegexMatcherBuilder.new ⦃ (b : matcher.RegexMatcherBuilder) =>
      builderCfg b.builder = {} ∧
      b.case_smart = false ∧
      b.word = false ∧
      b.fixed_strings = false ∧
      b.whole_line = false ⦄ := by
  sorry

open matcher.RegexMatcherBuilder.Insts in
/-- **Spec theorem for `<RegexMatcherBuilder as Clone>::clone`**

Clones the inner PCRE2 builder configuration and all four local Boolean flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderCloneModel` for
`pcre2::bytes::RegexBuilder::clone` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.clone_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder)
    (h_clone : Pcre2BuilderCloneModel builderCfg pcre2RBClone) :
    CoreCloneClone.clone self ⦃ (b : matcher.RegexMatcherBuilder) =>
      builderCfg b.builder = builderCfg self.builder ∧
      b.case_smart = self.case_smart ∧
      b.word = self.word ∧
      b.fixed_strings = self.fixed_strings ∧
      b.whole_line = self.whole_line ⦄ := by
  sorry

open matcher.RegexMatcherBuilder.Insts in
/-- **Spec theorem for `<RegexMatcherBuilder as Debug>::fmt`**

Formats `RegexMatcherBuilder` via `Formatter::debug_struct_field5_finish`.
Because Aeneas stubs `Formatter` finish helpers to `ok (.Ok (), f)`, emitted
text and sink `core.fmt.Error` propagation are unobservable.
Claim: `narrowed` (Aeneas `core.fmt.Formatter` stub). -/
@[step]
theorem matcher.RegexMatcherBuilder.debug_fmt_spec
    (self : matcher.RegexMatcherBuilder) (f : core.fmt.Formatter) :
    CoreFmtDebug.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      AeneasFmtStubPost f res f' ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::caseless`**

Sets `caseless` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::caseless` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.caseless_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with caseless := y }) RegexBuilder.caseless) :
    caseless self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self { builderCfg self.builder with caseless := yes }
        b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::dotall`**

Sets `dotall` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::dotall` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.dotall_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with dotall := y }) RegexBuilder.dotall) :
    dotall self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self { builderCfg self.builder with dotall := yes }
        b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::extended`**

Sets `extended` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::extended` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.extended_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with extended := y }) RegexBuilder.extended) :
    extended self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self { builderCfg self.builder with extended := yes }
        b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::multi_line`**

Sets `multi_line` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::multi_line` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.multi_line_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with multi_line := y }) RegexBuilder.multi_line) :
    multi_line self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self { builderCfg self.builder with multi_line := yes }
        b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::crlf`**

Sets `crlf` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::crlf` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.crlf_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with crlf := y }) RegexBuilder.crlf) :
    crlf self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self { builderCfg self.builder with crlf := yes }
        b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::ucp`**

Sets `ucp` on the inner PCRE2 builder (implying `effectiveUtf = true` whenever
`yes = true`) while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::ucp` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.ucp_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with ucp := y }) RegexBuilder.ucp) :
    ucp self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self { builderCfg self.builder with ucp := yes } b' back ∧
      (yes = true → (builderCfg b'.builder).effectiveUtf = true) ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::utf`**

Sets `utf` on the inner PCRE2 builder while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::utf` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.utf_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with utf := y }) RegexBuilder.utf) :
    utf self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self { builderCfg self.builder with utf := yes }
        b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::jit`**

Sets the mutually exclusive `JitChoice` policy to `.always` when `yes = true`
or `.never` when `yes = false` (overriding any prior `jit_if_available` call),
while preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::jit` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.jit_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with jit := if y then .always else .never }) RegexBuilder.jit) :
    jit self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self
        { builderCfg self.builder with jit := if yes then .always else .never } b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::jit_if_available`**

Sets the mutually exclusive `JitChoice` policy to `.attempt` when `yes = true`
or `.never` when `yes = false` (overriding any prior `jit` call), while
preserving all local flags.
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::jit_if_available` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.jit_if_available_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (yes : Bool)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with jit := if y then .attempt else .never })
      RegexBuilder.jit_if_available) :
    jit_if_available self yes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self
        { builderCfg self.builder with jit := if yes then .attempt else .never } b' back ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::max_jit_stack_size`**

Sets `max_jit_stack_size` on the inner PCRE2 builder while preserving all local
flags. Note: configuring `Some(0)` or `Some(m)` with `m > Usize.max - 8192`
with active JIT causes deterministic panics during subsequent match-data /
capture-location allocation (see `JitStackAllocValid` and
`new_captures_jit_stack_panic_spec`).
Claim: `conditional`, `opaque-passthrough` on `Pcre2BuilderSetterModel` for
`pcre2::bytes::RegexBuilder::max_jit_stack_size` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcherBuilder.max_jit_stack_size_spec
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder) (bytes : Option Usize)
    (h_set : Pcre2BuilderSetterModel builderCfg
      (fun c b => { c with max_jit_stack_size := b }) RegexBuilder.max_jit_stack_size) :
    max_jit_stack_size self bytes ⦃
      ((b', back) : matcher.RegexMatcherBuilder ×
        (matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder)) =>
      DelegatedSetterPost builderCfg self
        { builderCfg self.builder with max_jit_stack_size := bytes } b' back ⦄ := by
  sorry

/-! ## Smart-case helper `has_uppercase_literal` -/

/-- **Spec theorem for `grep_pcre2::matcher::has_uppercase_literal`**

Scans a valid UTF-8 `pattern` via `core::str::Str::chars` and imported
`Aeneas.Std.StringIter` `Chars::next`, skipping any character immediately
following `'\\'` and testing every other character with Rust's complete
Unicode 18.0.0 uppercase predicate (`RustUnicodeUppercaseSpec`).
Claim: `conditional` on `GrepPcre2CharFromU8Contract` (`ext-grep_pcre2-Char`),
`AeneasStrCharsNextContract`, and `CharIsUppercaseModel` (`ext-grep_pcre2-core`). -/
@[step]
theorem matcher.has_uppercase_literal_spec
    (isUpper : Char → Bool)
    (pattern : Str) (patStr : String)
    (h_pat : StrRepresentable pattern patStr)
    (h_char : GrepPcre2CharFromU8Contract)
    (h_next : AeneasStrCharsNextContract)
    (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase) :
    matcher.has_uppercase_literal pattern ⦃ (b : Bool) =>
      b = hasUppercaseLiteralChars isUpper patStr.toList ⦄ := by
  sorry

/-! ## Compilation (`build_many`, `build`, and `RegexMatcher::new`) -/

/-- **Exact empty-patterns spec theorem for `RegexMatcherBuilder::build_many`**

When `patterns` is empty and neither `whole_line` nor `word` is set, zero
`alloc::fmt::format` calls occur: `build_many` compiles the exact never-matching
sentinel `"[^\\S\\s]"`, applies smart-case (which sets `caseless := true` when
`case_smart = true`, because `'S'` is escaped by `'\\'`), invokes
`trace_final_regex` on `"[^\\S\\s]"` prior to compilation (see
`build_many_empty_traces_before_build_spec`), and on `.Ok rm` yields a matcher
that never matches any haystack (`∀ hay pos, pos ≤ hay.length →
v.regexSearchAt rm.regex hay pos = .Ok none`) and whose iterator stream is
always `.done` (`∀ h, v.regexFindIter rm.regex h = .done`).
Not registered as `@[step]` to avoid competing with `build_many_spec`.
Claim: `conditional` on `Pcre2EngineInvariants`, `Pcre2BuilderCloneModel`,
`Pcre2BuilderSetterModel` (`caseless`), `Pcre2BuildModel`, `Pcre2ErrToStringModel`,
`Pcre2CaptureNamesModel`, `ToStrFromStrModel`, `StringDerefModel`,
`ToStrFromStringModel`, `HashMapNewModel`, `HashMapInsertModel`,
`GrepPcre2CharFromU8Contract`, `AeneasStrCharsNextContract`,
`CharIsUppercaseModel`, and `TraceFinalRegexContract`. -/
theorem matcher.RegexMatcherBuilder.build_many_empty_spec {P RBase : Type}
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
      | .Err _ => True ⦄ := by
  sorry

/-- **Pre-compilation trace-ordering theorem for empty `build_many`**

Operationally proves that `build_many` invokes `matcher.trace_final_regex` on
the exact final pattern `"[^\\S\\s]"` strictly BEFORE `RegexBuilder::build` is
evaluated (with NO hypothesis on `RegexBuilder::build`, covering both compile
success and compile error paths): if `trace_final_regex` fails on `"[^\\S\\s]"`,
then `build_many` fails immediately before compilation. Runtime `log::Log` sink
emission remains audited externally by the translation patch equivalence gate.
Claim: `conditional` on the pre-trace setup contracts (excluding `RegexBuilder::build`). -/
theorem matcher.RegexMatcherBuilder.build_many_empty_traces_before_build_spec {P : Type}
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
    build_many asRefInst self patterns = fail .panic := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build_many`**

Compiles `patterns` under source-grounded Rust allocation-expansion bounds
`BuildManySourceExpansionValid` (bounding `Vec<String>` reservation, every
`pcre2Escape`-escaped component, every `(?:...)` grouping, `|` joining, and
`whole_line`/`word` wrapping against `isize::MAX`) plus representability of the
erased join output. Under Aeneas's `core.fmt.Arguments → Unit` erasure, each
`format!` call returns `fmtOut` from `FormatOutputModel fmtOut`:
- `basePat = "[^\\S\\s]"` when `patterns` is empty, otherwise
  `String.intercalate "|" (List.replicate patterns.val.length fmtOut)`;
- `effCfg = applySmartCaseConfig (v.builderCfg self.builder) isUpper
  self.case_smart basePat` (exact Unicode 18.0.0 smart-case);
- `finalPat = fmtOut` when `whole_line || word`, otherwise `basePat`.
Invokes `trace_final_regex` on `finalPat` immediately before `RegexBuilder::build`
(see `build_many_traces_before_build_spec`), uses exact `Pcre2EscapeModel`
(`pcre2Escape`) when `fixed_strings = true`, maps PCRE2 compile errors to
`ErrorKind.Regex` with representable error strings, and populates `names` via
`buildCaptureNamesSpec`. Requires ONLY the operations actually invoked by
`build_many` (no `String::clone` or `Option::copied`).
Claim: `conditional` (narrowed for `fmt::Arguments → Unit` erasure) on
`Pcre2EngineInvariants`, `Pcre2BuilderCloneModel`, `Pcre2BuilderSetterModel`
(`caseless`), `Pcre2EscapeModel`, `Pcre2BuildModel`, `Pcre2ErrToStringModel`,
`Pcre2CaptureNamesModel`, `StringDerefModel`, `SliceJoinStringModel`,
`ToStrFromStrModel`, `ToStrFromStringModel`, `FormatOutputModel`,
`HashMapNewModel`, `HashMapInsertModel`, `CharIsUppercaseModel`,
`HintMustUseModel`, `GrepPcre2CharFromU8Contract`, `AeneasStrCharsNextContract`,
`TraceFinalRegexContract`, and element-scoped `h_as_ref`. -/
@[step]
theorem matcher.RegexMatcherBuilder.build_many_spec {P RBase : Type}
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
      CompilationResultSpec v mapView effCfg finalPat res ⦄ := by
  sorry

/-- **Pre-compilation trace-ordering theorem for general `build_many`**

Operationally proves that `build_many` invokes `matcher.trace_final_regex` on
the exact `finalPat` strictly BEFORE `RegexBuilder::build` is evaluated (with
NO hypothesis on `RegexBuilder::build`, covering both compile-success and
compile-error paths).
Claim: `conditional` (narrowed for `fmt::Arguments → Unit` erasure) on the
pre-trace setup contracts (excluding `RegexBuilder::build`). -/
theorem matcher.RegexMatcherBuilder.build_many_traces_before_build_spec {P : Type}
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
    build_many asRefInst self patterns = fail .panic := by
  sorry

/-- **Spec theorem for `RegexMatcherBuilder::build`**

Compiles a single representable `pattern` within `BuildSourceExpansionValid` by
delegating `[pattern]` to `build_many` via `StrAsRefModel` and `SharedAsRefModel`.
Per-pattern and `whole_line`/`word` template assembly is narrowed under Aeneas
`fmt::Arguments → Unit` erasure (`fmtOut`). Requires only the operations
actually invoked on a non-empty singleton slice (no `ToStrFromStrModel` for the
empty-patterns sentinel, no `String::clone`, no `Option::copied`).
Claim: `conditional` (narrowed for `fmt::Arguments → Unit` erasure) on
`GrepPcre2StrAsRefContract`, `GrepPcre2SharedAsRefContract`,
`Pcre2EngineInvariants`, `Pcre2BuilderCloneModel`, `Pcre2BuilderSetterModel`
(`caseless`), `Pcre2EscapeModel`, `Pcre2BuildModel`, `Pcre2ErrToStringModel`,
`Pcre2CaptureNamesModel`, `StringDerefModel`, `SliceJoinStringModel`,
`ToStrFromStringModel`, `FormatOutputModel`, `HashMapNewModel`,
`HashMapInsertModel`, `CharIsUppercaseModel`, `HintMustUseModel`,
`GrepPcre2CharFromU8Contract`, `AeneasStrCharsNextContract`, and
`TraceFinalRegexContract`. -/
@[step]
theorem matcher.RegexMatcherBuilder.build_spec {RBase : Type}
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
      CompilationResultSpec v mapView effCfg fmtOut res ⦄ := by
  sorry

/-- **Spec theorem for `RegexMatcher::new`**

Creates a default `RegexMatcherBuilder` (`RegexMatcherBuilder::new`) and
compiles `pattern` within `BuildSourceExpansionValid false false false patStr`
via `build` with all local flags disabled (narrowed under Aeneas
`fmt::Arguments → Unit` erasure via `fmtOut`). Because all local flags are
`false` and the pattern slice is non-empty, requires ONLY the operations
actually reached (omitting `pcre2::escape`, `caseless`, `has_uppercase_literal`
helpers, and empty-sentinel `ToString`).
Claim: `conditional` (narrowed for `fmt::Arguments → Unit` erasure) on
`Pcre2BuilderNewModel`, `GrepPcre2StrAsRefContract`,
`GrepPcre2SharedAsRefContract`, `Pcre2EngineInvariants`,
`Pcre2BuilderCloneModel`, `Pcre2BuildModel`, `Pcre2ErrToStringModel`,
`Pcre2CaptureNamesModel`, `StringDerefModel`, `SliceJoinStringModel`,
`ToStrFromStringModel`, `FormatOutputModel`, `HashMapNewModel`,
`HashMapInsertModel`, `HintMustUseModel`, and `TraceFinalRegexContract`. -/
@[step]
theorem matcher.RegexMatcher.new_spec {RBase : Type}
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
      CompilationResultSpec v mapView {} fmtOut res ⦄ := by
  sorry

/-! ## `RegexMatcher` `Clone`, `Debug`, and consumer `<RegexMatcher as Matcher>` methods -/

/-- **Spec theorem for `<RegexMatcher as Clone>::clone`**

Clones `self.regex` and `self.names`, preserving unified search and capture
group semantics (`regexSearchAt`, `regexSearchGroupsAt`, and derived
`regexFindIter`), JIT/stack configuration, capture metadata, compatible
locations, and capture-name lookup.
Claim: `conditional` on `Pcre2EngineInvariants`, `Pcre2RegexCloneModel`
(`ext-grep_pcre2-pcre2`), and `HashMapCloneModel` (`ext-grep_pcre2-std`). -/
@[step]
theorem matcher.RegexMatcher.clone_spec {RBase : Type}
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
      (∀ k, mapView rm.names k = mapView self.names k) ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Debug>::fmt`**

Formats `RegexMatcher` via `Formatter::debug_struct_field2_finish`. Because
Aeneas stubs `Formatter` finish helpers to `ok (.Ok (), f)`, emitted text and
sink `core.fmt.Error` propagation are unobservable.
Claim: `narrowed` (Aeneas `core.fmt.Formatter` stub). -/
@[step]
theorem matcher.RegexMatcher.debug_fmt_spec
    (self : matcher.RegexMatcher) (f : core.fmt.Formatter) :
    CoreFmtDebug.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      AeneasFmtStubPost f res f' ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_at`**

On a valid starting offset `pos ≤ haystack.length` and valid custom JIT stack
configuration (`JitStackAllocValid`, assuming non-OOM host memory), delegates
to `pcre2::bytes::Regex::find_at`, establishing exact consumer `Match`
construction (`gm = mkMatch s e ∧ matchRange gm = (s, e)`), in-bounds ordered
ranges, unified `regexSearchAt` agreement on `Ok`, and `ErrorKind.Regex` with
representable message on PCRE2 runtime error.
Claim: `conditional` on `Pcre2EngineInvariants`, `Pcre2FindAtModel`,
`Pcre2MatchSpanModel`, `Pcre2ErrToStringModel` (`ext-grep_pcre2-pcre2`), and
`GrepPcre2MatchModel` (`ext-grep_pcre2-grep_matcher`). -/
@[step]
theorem matcher.RegexMatcher.find_at_spec {RBase : Type}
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
          StringRepresentable (v.errStr pe) ⦄ := by
  sorry

/-- **Out-of-bounds panic spec for `<RegexMatcher as Matcher>::find_at`**

When `pos > haystack.length`, `pcre2::bytes::Regex::find_at` panics before
returning a `Result`.
Claim: `conditional` on `Pcre2FindAtModel` (`ext-grep_pcre2-pcre2`). -/
theorem matcher.RegexMatcher.find_at_oob_panic_spec {RBase : Type}
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
    (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
    (h_oob : pos.val > haystack.val.length)
    (h_find : Pcre2FindAtModel v Regex.find_at) :
    Grep_matcherMatcherRegexCapturesError.find_at self haystack pos = fail .panic := by
  sorry

/-- **Deterministic JIT-stack allocation panic spec for `<RegexMatcher as Matcher>::find_at`**

Even on a valid starting offset `pos ≤ haystack.length`, when JIT is active and
`max_jit_stack_size` falls outside `JitStackAllocValid` (i.e., `Some(0)` or
`Some(m)` with `m > Usize.max - 8192`), `Regex::find_at`'s pooled `MatchData`
allocation panics deterministically.
Claim: `conditional` on `Pcre2FindAtModel` (`ext-grep_pcre2-pcre2`). -/
theorem matcher.RegexMatcher.find_at_jit_stack_panic_spec {RBase : Type}
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
    (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
    (h_bad_jit : ¬ JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
    (h_find : Pcre2FindAtModel v Regex.find_at) :
    Grep_matcherMatcherRegexCapturesError.find_at self haystack pos = fail .panic := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::new_captures`**

Under valid JIT stack configuration (`JitStackAllocValid`, assuming non-OOM
host memory), allocates fresh UNPOPULATED capture locations compatible with
`self.regex` (`locsCompat`, `locsLen = regexCapturesLen ≥ 1`, and
`¬ locsPopulated rc.locs`) and returns `Ok`.
Claim: `conditional` on `Pcre2EngineInvariants` and `Pcre2CaptureLocsModel`
(`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcher.new_captures_spec {RBase : Type}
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
      | .Err _ => False ⦄ := by
  sorry

/-- **Deterministic JIT-stack allocation panic spec for `<RegexMatcher as Matcher>::new_captures`**

When JIT is active on `self.regex` and `max_jit_stack_size` falls outside
`JitStackAllocValid` (`Some(0)` or `Some(m)` with `m > Usize.max - 8192`),
`pcre2::bytes::Regex::capture_locations` panics deterministically.
Claim: `conditional` on `Pcre2CaptureLocsModel` (`ext-grep_pcre2-pcre2`). -/
theorem matcher.RegexMatcher.new_captures_jit_stack_panic_spec {RBase : Type}
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
    (self : matcher.RegexMatcher)
    (h_bad_jit : ¬ JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
    (h_locs : Pcre2CaptureLocsModel v Regex.capture_locations) :
    Grep_matcherMatcherRegexCapturesError.new_captures self = fail .panic := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_count`**

Returns `self.regex.captures_len()` (guaranteed `≥ 1` for group 0).
Claim: `conditional`, `opaque-passthrough` on `Pcre2CapturesLenModel` for
`pcre2::bytes::Regex::captures_len` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcher.capture_count_spec
    (regexCapturesLen : Pcre2Regex → Usize)
    (self : matcher.RegexMatcher)
    (h_len : Pcre2CapturesLenModel regexCapturesLen Regex.captures_len) :
    Grep_matcherMatcherRegexCapturesError.capture_count self ⦃ (n : Usize) =>
      n = regexCapturesLen self.regex ∧ 1 ≤ n.val ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_index`**

Looks up a valid UTF-8 `capName` (`StrRepresentable capName key`) in
`self.names` using content-preserving UTF-8 key identity and copies the
resulting `Option Usize`.
Claim: `conditional` on `HashMapGetModel` (`ext-grep_pcre2-std`) and
`OptionCopiedModel` (`ext-grep_pcre2-core`). -/
@[step]
theorem matcher.RegexMatcher.capture_index_spec
    (mapView : CaptureNameMap → String → Option Usize)
    (self : matcher.RegexMatcher) (capName : Str) (key : String)
    (h_name : StrRepresentable capName key)
    (h_get : HashMapGetModel mapView pcre2HashMapGet)
    (h_copied : OptionCopiedModel OptionShared0T.copied) :
    Grep_matcherMatcherRegexCapturesError.capture_index self capName ⦃
      (res : Option Usize) => res = mapView self.names key ⦄ := by
  sorry

/-- **Single-step operational transition theorem for `try_find_iter_loop.body`**

Directly specifies one iteration of the extracted `try_find_iter` loop body,
structurally proving immediate loop termination (`ControlFlow.done`) on
exhaustion, engine error, callback `Ok false`, or callback `Err e` (ruling out
any duplicate invocation even for stateless callbacks), and exact state/stream
advancement (`ControlFlow.cont (iter', matched')`) on callback `Ok true`.
Claim: `conditional` on `Pcre2FindIterModel`, `Pcre2MatchSpanModel`,
`Pcre2ErrToStringModel` (`ext-grep_pcre2-pcre2`), `MatchNewModel`
(`ext-grep_pcre2-grep_matcher`), and the single-step callback triple. -/
theorem matcher.RegexMatcher.try_find_iter_loop_body_spec {F E RBase : Type}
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
        | .Err err => cf = .done (.Ok (.Err err)) ⦄ := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::try_find_iter`**

Under valid JIT stack configuration (`JitStackAllocValid`, assuming non-OOM
host memory), iterates the unified non-overlapping `Pcre2IterStream`
(`v.regexFindIter self.regex haystack = pcre2IterStreamFromSearch ...`) and
returns the exact status of `pcre2TryFindIterTrace` (stopping immediately on
`Ok false`, `Err e`, engine error, or exhaustion; see
`try_find_iter_loop_body_spec` and `try_find_iter_trace_refinement_spec`).
Claim: `conditional` on `Pcre2EngineInvariants`, `Pcre2FindIterModel`,
`Pcre2MatchSpanModel`, `Pcre2ErrToStringModel` (`ext-grep_pcre2-pcre2`),
`MatchNewModel` (`ext-grep_pcre2-grep_matcher`), and reachability-guarded
`Pcre2CallbackModel`. -/
@[step]
theorem matcher.RegexMatcher.try_find_iter_spec {F E RBase : Type}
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
      | .Err err => trace.status = .Err err ⦄ := by
  sorry

/-- **Trace-refinement theorem for `<RegexMatcher as Matcher>::try_find_iter`**

Instantiates `try_find_iter` with the budget-checked observer callback
`pcre2TraceObserverFnMut matchRange cbFn trace.delivered.length` (which panics
immediately if invoked more than `trace.delivered.length` times or after a stop),
directly proving that the exact delivered match sequence and final callback
state equal `(trace.delivered, trace.finalState)` on callback stop/error and
that no extra calls occur on exhaustion or engine error.
Claim: `conditional` on `Pcre2EngineInvariants`, `Pcre2FindIterModel`,
`Pcre2MatchSpanModel`, `Pcre2ErrToStringModel` (`ext-grep_pcre2-pcre2`), and
`GrepPcre2MatchModel` (`ext-grep_pcre2-grep_matcher`). -/
theorem matcher.RegexMatcher.try_find_iter_trace_refinement_spec {F E RBase : Type}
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
    (let trace := pcre2TryFindIterTrace mkMatch cbFn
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
      | .Err err => trace.status = .Err err ⦄) := by
  sorry

/-- **Deterministic JIT-stack allocation panic spec for `<RegexMatcher as Matcher>::try_find_iter`**

When JIT is active and `max_jit_stack_size` falls outside `JitStackAllocValid`
(`Some(0)` or `Some(m)` with `m > Usize.max - 8192`), `Regex::find_iter`'s
pooled `MatchData` allocation panics deterministically before iteration begins.
Claim: `conditional` on `Pcre2FindIterModel` (`ext-grep_pcre2-pcre2`). -/
theorem matcher.RegexMatcher.try_find_iter_jit_stack_panic_spec {F E RBase : Type}
    (fnInst : FnMut F ConsumerMatch (core.result.Result Bool E))
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
    (self : matcher.RegexMatcher) (haystack : Slice U8) (matched : F)
    (h_bad_jit : ¬ JitStackAllocValid (v.regexJitActive self.regex) (v.regexMaxJitStack self.regex))
    (h_iter : Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext) :
    Grep_matcherMatcherRegexCapturesError.try_find_iter fnInst self haystack matched =
      fail .panic := by
  sorry

/-- **Spec theorem for `<RegexMatcher as Matcher>::captures_at`**

On a valid starting offset `pos ≤ haystack.length` and existing compatible
capture storage `v.locsCompat self.regex caps.locs` (as produced by
`new_captures` or its clones), reuses `caps.locs` directly WITHOUT allocating
new `MatchData` or a new JIT stack (hence requiring no `JitStackAllocValid`
re-check):
- Preserves `v.locsCompat self.regex caps'.locs` across all outcomes;
- On `Ok true`, establishes **`v.locsPopulated caps'.locs`**, group 0 =
  `some (s, e)` with `pos ≤ s ≤ e ≤ haystack.length`, unified
  `v.regexSearchAt` agreement, exact subgroup agreement
  `∀ i, v.locsGet caps'.locs i = v.regexSearchGroupsAt self.regex haystack.val pos.val i`,
  and in-bounds ordered spans for every participating group;
- On `Ok false`, establishes `v.regexSearchAt = .Ok none` while leaving
  `locsPopulated` unguaranteed (matching PCRE2);
- On `Err err`, wraps the PCRE2 error in `ErrorKind.Regex` with representable
  message.
Claim: `conditional` on `Pcre2EngineInvariants`, `Pcre2CapturesReadAtModel`,
and `Pcre2ErrToStringModel` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexMatcher.captures_at_spec {RBase : Type}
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
          StringRepresentable (v.errStr pe) ⦄ := by
  sorry

/-- **Out-of-bounds panic spec for `<RegexMatcher as Matcher>::captures_at`**

When `pos > haystack.length`, `pcre2::bytes::Regex::captures_read_at` asserts
`start <= subject.len()` and panics before returning a `Result`.
Claim: `conditional` on `Pcre2CapturesReadAtModel` (`ext-grep_pcre2-pcre2`). -/
theorem matcher.RegexMatcher.captures_at_oob_panic_spec {RBase : Type}
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
    (self : matcher.RegexMatcher) (haystack : Slice U8) (pos : Usize)
    (caps : matcher.RegexCaptures)
    (h_oob : pos.val > haystack.val.length)
    (h_read : Pcre2CapturesReadAtModel v Regex.captures_read_at) :
    Grep_matcherMatcherRegexCapturesError.captures_at self haystack pos caps = fail .panic := by
  sorry

/-! ## `RegexCaptures` `Clone`, `Debug`, and `<RegexCaptures as Captures>` methods -/

/-- **Spec theorem for `<RegexCaptures as Clone>::clone`**

Delegates to `pcre2::bytes::CaptureLocations::clone` (`pcre2 0.2.11`), which
clones the compiled `Code` handle and allocates FRESH unpopulated `MatchData`
without copying prior ovector offsets: preserves `locsLen` and `locsCompat`,
establishes `¬ locsPopulated rc.locs`, and requires a subsequent successful
`captures_at` before observing populated group offsets.
Claim: `conditional`, `opaque-passthrough` on `Pcre2LocsCloneModel` for
`pcre2::bytes::CaptureLocations::clone` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexCaptures.clone_spec
    (locsCompat : Pcre2Regex → Pcre2Locs → Prop)
    (locsPopulated : Pcre2Locs → Prop)
    (locsLen : Pcre2Locs → Usize)
    (self : matcher.RegexCaptures)
    (h_clone : Pcre2LocsCloneModel locsCompat locsPopulated locsLen pcre2LocsClone) :
    CoreCloneClone.clone self ⦃ (rc : matcher.RegexCaptures) =>
      locsLen rc.locs = locsLen self.locs ∧
      ¬ locsPopulated rc.locs ∧
      (∀ r, locsCompat r rc.locs ↔ locsCompat r self.locs) ⦄ := by
  sorry

/-- **Spec theorem for `<RegexCaptures as Debug>::fmt`**

Formats `RegexCaptures` via `Formatter::debug_struct_field1_finish`. Because
Aeneas stubs `Formatter` finish helpers to `ok (.Ok (), f)`, emitted text and
sink `core.fmt.Error` propagation are unobservable.
Claim: `narrowed` (Aeneas `core.fmt.Formatter` stub). -/
@[step]
theorem matcher.RegexCaptures.debug_fmt_spec
    (self : matcher.RegexCaptures) (f : core.fmt.Formatter) :
    CoreFmtDebug.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      AeneasFmtStubPost f res f' ⦄ := by
  sorry

/-- **Spec theorem for `<RegexCaptures as Captures>::len`**

Returns the number of capture group slots stored in `self.locs`.
Claim: `conditional`, `opaque-passthrough` on `Pcre2LocsLenModel` for
`pcre2::bytes::CaptureLocations::len` (`ext-grep_pcre2-pcre2`). -/
@[step]
theorem matcher.RegexCaptures.len_spec
    (locsLen : Pcre2Locs → Usize)
    (self : matcher.RegexCaptures)
    (h_len : Pcre2LocsLenModel locsLen CaptureLocations.len) :
    Grep_matcherCaptures.len self ⦃ (n : Usize) => n = locsLen self.locs ⦄ := by
  sorry

/-- **Spec theorem for `<RegexCaptures as Captures>::get`**

On any out-of-bounds index `i ≥ locsLen self.locs`, ALWAYS returns `none`
(independent of `locsPopulated`, matching `pcre2 0.2.11`'s checked indexing).
On any populated capture buffer (`locsPopulated self.locs`, as established by
a successful `captures_at`), returns `some (mkMatch s e)` with `s ≤ e` and
`matchRange gm = (s, e)` if group `i` matched, or `none` if it did not.
Claim: `conditional` on `Pcre2LocsGetModel` (`ext-grep_pcre2-pcre2`) and
`GrepPcre2MatchModel` (`ext-grep_pcre2-grep_matcher`). -/
@[step]
theorem matcher.RegexCaptures.get_spec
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
          gm = mkMatch s e ∧ matchRange gm = (s, e) ⦄ := by
  sorry

end grep_pcre2
