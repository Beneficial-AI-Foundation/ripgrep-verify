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

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h
private theorem try_branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := E) x) ⦃
      (cf : _) => cf = .Continue x ⦄ :=
  (WP.spec_ok _).mpr rfl
private theorem try_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err (T := T) e) ⦃
      (cf : _) => cf = .Break (.Err e) ⦄ :=
  (WP.spec_ok _).mpr rfl
private theorem fmt_args_new_ok {N M : Usize} (pcs : Array U8 N)
    (args : Array core.fmt.rt.Argument M) :
    core.fmt.Arguments.new pcs args ⦃ (_ : core.fmt.Arguments) => True ⦄ :=
  (WP.spec_ok _).mpr trivial
private theorem pcre2_error_regex_spec (errStr : Pcre2Err → String)
    (h_err_tostr : Pcre2ErrToStringModel errStr pcre2ErrToString)
    (pe : Pcre2Err) :
    error.Error.regex pcre2.error.Error.Insts.CoreErrorError pe ⦃ (e : error.Error) =>
      e = { kind := .Regex (errStr pe) } ⦄ := by
  unfold error.Error.regex
  apply WP.spec_bind (h_err_tostr.2 pe)
  intro s hs
  apply (WP.spec_ok _).mpr
  rw [hs]
private theorem has_uppercase_loop_spec (isUpper : Char → Bool)
    (h_char : GrepPcre2CharFromU8Contract)
    (h_next : AeneasStrCharsNextContract)
    (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase)
    (n : Nat) :
    ∀ (cs : List Char) (it : StrChars),
      cs.length ≤ n →
      decodeUtf8Chars (charsRemainingBytes it) = some cs →
      matcher.has_uppercase_literal_loop it ⦃ (b : Bool) =>
        b = hasUppercaseLiteralChars isUpper cs ⦄ := by
  induction n with
  | zero =>
    intro cs it hle hdec
    have hnil : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hnil
    unfold matcher.has_uppercase_literal_loop
    rw [loop]
    have hbody : matcher.has_uppercase_literal_loop.body it ⦃
        (cf : ControlFlow StrChars Bool) => cf = .done false ⦄ := by
      unfold matcher.has_uppercase_literal_loop.body
      apply WP.spec_bind (h_next it [] hdec)
      rintro ⟨o, it1⟩ ⟨ho, _⟩
      rw [ho]
      exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbody
    intro cf hcf; rw [hcf]
    exact (WP.spec_ok _).mpr rfl
  | succ n ih =>
    intro cs it hle hdec
    unfold matcher.has_uppercase_literal_loop
    rw [loop]
    cases cs with
    | nil =>
      have hbody : matcher.has_uppercase_literal_loop.body it ⦃
          (cf : ControlFlow StrChars Bool) => cf = .done false ⦄ := by
        unfold matcher.has_uppercase_literal_loop.body
        apply WP.spec_bind (h_next it [] hdec)
        rintro ⟨o, it1⟩ ⟨ho, _⟩
        rw [ho]
        exact (WP.spec_ok _).mpr rfl
      apply WP.spec_bind hbody
      intro cf hcf; rw [hcf]
      exact (WP.spec_ok _).mpr rfl
    | cons c rest =>
      have hbody : matcher.has_uppercase_literal_loop.body it ⦃
          (cf : ControlFlow StrChars Bool) =>
          if c = '\\' then
            match rest with
            | [] => ∃ it2, cf = .cont it2 ∧ decodeUtf8Chars (charsRemainingBytes it2) = some []
            | _ :: rest2 => ∃ it2, cf = .cont it2 ∧ decodeUtf8Chars (charsRemainingBytes it2) = some rest2
          else if isUpper c then
            cf = .done true
          else
            ∃ it1, cf = .cont it1 ∧ decodeUtf8Chars (charsRemainingBytes it1) = some rest ⦄ := by
        unfold matcher.has_uppercase_literal_loop.body
        apply WP.spec_bind (h_next it (c :: rest) hdec)
        rintro ⟨o, it1⟩ ⟨ho, hdec1, _⟩
        rw [ho]
        apply WP.spec_bind (h_char 92#u8)
        intro c1 hc1
        have hc1_bs : c1 = '\\' := by rw [hc1]; decide
        rw [hc1_bs]
        by_cases hbs : c = '\\'
        · simp only [hbs, ↓reduceIte]
          cases rest with
          | nil =>
            apply WP.spec_bind (h_next it1 [] hdec1)
            rintro ⟨_, it2⟩ ⟨_, hrem2⟩
            apply (WP.spec_ok _).mpr
            refine ⟨it2, rfl, ?_⟩
            rw [hrem2]; rfl
          | cons c2 rest2 =>
            apply WP.spec_bind (h_next it1 (c2 :: rest2) hdec1)
            rintro ⟨_, it2⟩ ⟨_, hdec2, _⟩
            apply (WP.spec_ok _).mpr
            exact ⟨it2, rfl, hdec2⟩
        · simp only [hbs, ↓reduceIte]
          apply WP.spec_bind (h_upper.2 c)
          intro b hb
          rw [hb]
          cases hu : isUpper c with
          | true =>
            simp only [↓reduceIte]
            exact (WP.spec_ok _).mpr rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply (WP.spec_ok _).mpr
            exact ⟨it1, rfl, hdec1⟩
      apply WP.spec_bind hbody
      intro cf hcf
      by_cases hbs : c = '\\'
      · simp only [hbs, ↓reduceIte] at hcf
        cases rest with
        | nil =>
          rcases hcf with ⟨it2, rfl, hdec2⟩
          have hrec := ih [] it2 (Nat.zero_le _) hdec2
          unfold matcher.has_uppercase_literal_loop at hrec
          apply WP.spec_mono hrec
          intro b hb; rw [hb, hbs]; rfl
        | cons c2 rest2 =>
          rcases hcf with ⟨it2, rfl, hdec2⟩
          have hle2 : rest2.length ≤ n := by
            simp only [List.length_cons] at hle; scalar_tac
          have hrec := ih rest2 it2 hle2 hdec2
          unfold matcher.has_uppercase_literal_loop at hrec
          apply WP.spec_mono hrec
          intro b hb; rw [hb, hbs]; rfl
      · simp only [hbs, ↓reduceIte] at hcf
        cases hu : isUpper c with
        | true =>
          simp only [hu, ↓reduceIte] at hcf
          rw [hcf]
          apply (WP.spec_ok _).mpr
          unfold hasUppercaseLiteralChars
          simp [hbs, hu]
        | false =>
          simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcf
          rcases hcf with ⟨it1, rfl, hdec1⟩
          have hle1 : rest.length ≤ n := by
            simp only [List.length_cons] at hle; scalar_tac
          have hrec := ih rest it1 hle1 hdec1
          unfold matcher.has_uppercase_literal_loop at hrec
          apply WP.spec_mono hrec
          intro b hb
          unfold hasUppercaseLiteralChars
          simp [hbs, hu, hb]

-- ============================================================================
-- `RegexMatcherBuilder` pure local setters and no-op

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
  unfold impl.case_smart LocalSetterPost; simp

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
  unfold impl.word LocalSetterPost; simp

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
  unfold impl.fixed_strings LocalSetterPost; simp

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
  unfold impl.whole_line LocalSetterPost; simp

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
  unfold disable_utf_check LocalSetterPost; simp

-- ============================================================================
-- `RegexMatcherBuilder` constructor, `Clone`, `Debug`, and delegated setters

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
  unfold matcher.RegexMatcherBuilder.new
  apply WP.spec_bind h_new
  intro rb hrb
  apply (WP.spec_ok _).mpr
  exact ⟨hrb, rfl, rfl, rfl, rfl⟩

open matcher.RegexMatcherBuilder.Insts in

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
  unfold matcher.RegexMatcherBuilder.Insts.CoreCloneClone.clone
  apply WP.spec_bind (h_clone self.builder)
  intro rb hrb
  simp only [core.clone.impls.CloneBool.clone, lift, bind_ok]
  apply (WP.spec_ok _).mpr
  exact ⟨hrb, rfl, rfl, rfl, rfl⟩

open matcher.RegexMatcherBuilder.Insts in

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
  unfold matcher.RegexMatcherBuilder.Insts.CoreFmtDebug.fmt
    core.fmt.Formatter.debug_struct_field5_finish AeneasFmtStubPost
  simp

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
  unfold caseless
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold dotall
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold extended
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold multi_line
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold crlf
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold ucp
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  refine ⟨⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ?_⟩
  intro hyes
  dsimp only
  rw [hcb]
  unfold Pcre2BuilderConfig.effectiveUtf Pcre2BuilderConfig.matchOpts Pcre2MatchOpts.effectiveUtf
  simp [hyes]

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
  unfold utf
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold jit
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold jit_if_available
  apply WP.spec_bind (h_set self.builder yes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold max_jit_stack_size
  apply WP.spec_bind (h_set self.builder bytes)
  rintro ⟨rb, cb⟩ hcb
  apply (WP.spec_ok _).mpr
  exact ⟨hcb, rfl, rfl, rfl, rfl, fun _ => rfl⟩

-- ============================================================================
-- Smart-case helper `has_uppercase_literal`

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
  unfold matcher.has_uppercase_literal core.str.Str.chars
  simp only [bind_ok]
  apply has_uppercase_loop_spec isUpper h_char h_next h_upper patStr.toList.length patStr.toList _ (Nat.le_refl _)
  unfold charsRemainingBytes
  dsimp only
  rw [h_pat.1]
  exact decodeUtf8Chars_stringUtf8Bytes patStr

-- ============================================================================
-- Compilation helpers (`build_many_loop`, `capture_names_loop`, etc.)

/-! ## Compilation (`build_many`, `build`, and `RegexMatcher::new`) -/

private theorem build_many_loop_empty_spec {P : Type}
    (asRefInst : core.convert.AsRef P Str)
    (fixed : Bool) (patterns : Slice P) (pats : alloc.vec.Vec String)
    (h_empty : patterns.val = []) :
    (do
      let iter ← core.slice.Slice.iter patterns
      build_many_loop asRefInst iter fixed pats) ⦃ (res : alloc.vec.Vec String) =>
        res = pats ⦄ := by
  unfold core.slice.Slice.iter build_many_loop
  simp only [bind_ok]
  rw [loop]
  have hbody : build_many_loop.body asRefInst fixed
      { slice := patterns, i := 0 } pats ⦃
      (cf : ControlFlow (core.slice.iter.Iter P × alloc.vec.Vec String)
        (alloc.vec.Vec String)) => cf = .done pats ⦄ := by
    unfold build_many_loop.body core.slice.iter.IteratorSliceIter.next
    simp [h_empty]
  apply WP.spec_bind hbody
  intro cf hcf; rw [hcf]
  exact (WP.spec_ok _).mpr rfl
private theorem build_many_loop_general_spec {P : Type}
    (asRefInst : core.convert.AsRef P Str)
    (fmtOut : String) (pView : P → String)
    (fixed : Bool) (patterns : Slice P)
    (h_as_ref : ∀ p ∈ patterns.val,
      asRefInst.as_ref p ⦃ (s : Str) => StrRepresentable s (pView p) ⦄)
    (h_esc_rep : fixed = true → ∀ p ∈ patterns.val, StringRepresentable (pcre2Escape (pView p)))
    (h_escape : fixed = true → Pcre2EscapeModel escape)
    (h_fmt : FormatOutputModel fmtOut alloc.fmt.format)
    (h_must_use : HintMustUseModel must_use)
    (k : Nat) :
    ∀ (idx : Nat) (pats : alloc.vec.Vec String),
      idx ≤ patterns.length →
      patterns.length - idx = k →
      pats.length + k ≤ Usize.max →
      build_many_loop asRefInst { slice := patterns, i := idx } fixed pats ⦃
        (res : alloc.vec.Vec String) =>
        res.val = pats.val ++ List.replicate k fmtOut ⦄ := by
  induction k with
  | zero =>
    intro idx pats hle hk _
    have hge : patterns.val.length ≤ idx := by scalar_tac
    unfold build_many_loop
    rw [loop]
    have hbody : build_many_loop.body asRefInst fixed { slice := patterns, i := idx } pats ⦃
        (cf : ControlFlow (core.slice.iter.Iter P × alloc.vec.Vec String)
          (alloc.vec.Vec String)) => cf = .done pats ⦄ := by
      unfold build_many_loop.body core.slice.iter.IteratorSliceIter.next
      have hlt_not : ¬ idx < patterns.val.length := by scalar_tac
      simp [Slice.len, hlt_not]
    apply WP.spec_bind hbody
    intro cf hcf; rw [hcf]
    apply (WP.spec_ok _).mpr
    simp
  | succ k ih =>
    intro idx pats hle hk hcap
    have hlt : idx < patterns.val.length := by scalar_tac
    have hp_mem : patterns.val[idx]'hlt ∈ patterns.val := List.getElem_mem hlt
    unfold build_many_loop
    rw [loop]
    have hbody : build_many_loop.body asRefInst fixed { slice := patterns, i := idx } pats ⦃
        (cf : ControlFlow (core.slice.iter.Iter P × alloc.vec.Vec String)
          (alloc.vec.Vec String)) =>
        ∃ pats1 : alloc.vec.Vec String,
          cf = .cont ({ slice := patterns, i := idx + 1 }, pats1) ∧
          pats1.val = pats.val ++ [fmtOut] ⦄ := by
      unfold build_many_loop.body
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := patterns, i := idx } ⦃
          (p : Option P × core.slice.iter.Iter P) =>
          p = (some patterns.val[idx], { slice := patterns, i := idx + 1 }) ⦄ := by
        unfold core.slice.iter.IteratorSliceIter.next
        simp [hlt]; rfl
      apply WP.spec_bind hnext
      rintro ⟨o, iter1⟩ hnext_eq
      injection hnext_eq with ho hiter1
      rw [ho, hiter1]
      cases hfix : fixed with
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (h_as_ref _ hp_mem)
        intro s hs
        apply WP.spec_bind (h_escape hfix s (pView _) hs (h_esc_rep hfix _ hp_mem))
        intro args _
        have ha : core.fmt.rt.Argument.new_display alloc.string.String.Insts.CoreFmtDisplay args ⦃
            (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
        apply WP.spec_bind ha
        intro a _
        apply WP.spec_bind (fmt_args_new_ok _ _)
        intro a1 _
        apply WP.spec_bind (h_fmt.2 a1)
        intro s1 hs1
        apply WP.spec_bind (h_must_use s1)
        intro s2 hs2
        have hpush_le : pats.length < Usize.max := by scalar_tac
        have hpush : alloc.vec.Vec.push pats s2 ⦃ (pats1 : alloc.vec.Vec String) =>
            pats1.val = pats.val ++ [s2] ⦄ := by step*
        apply WP.spec_bind hpush
        intro pats1 hpats1
        apply (WP.spec_ok _).mpr
        refine ⟨pats1, rfl, ?_⟩
        rw [hpats1, hs2, hs1]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (h_as_ref _ hp_mem)
        intro args _
        have ha : core.fmt.rt.Argument.new_display
            (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) args ⦃
            (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
        apply WP.spec_bind ha
        intro a _
        apply WP.spec_bind (fmt_args_new_ok _ _)
        intro a1 _
        apply WP.spec_bind (h_fmt.2 a1)
        intro s hs
        apply WP.spec_bind (h_must_use s)
        intro s1 hs1
        have hpush_le : pats.length < Usize.max := by scalar_tac
        have hpush : alloc.vec.Vec.push pats s1 ⦃ (pats1 : alloc.vec.Vec String) =>
            pats1.val = pats.val ++ [s1] ⦄ := by step*
        apply WP.spec_bind hpush
        intro pats1 hpats1
        apply (WP.spec_ok _).mpr
        refine ⟨pats1, rfl, ?_⟩
        rw [hpats1, hs1, hs]
    apply WP.spec_bind hbody
    intro cf hcf
    rcases hcf with ⟨pats1, rfl, hpats1⟩
    have hp1_len : pats1.length = pats.length + 1 := by
      simp [alloc.vec.Vec.length, hpats1]
    have hrec := ih (idx + 1) pats1 (by scalar_tac) (by scalar_tac) (by scalar_tac)
    unfold build_many_loop at hrec
    apply WP.spec_mono hrec
    intro res hres
    rw [hres, hpats1, List.append_assoc, List.replicate_succ]
    rfl
private theorem capture_names_loop_spec
    (mapView : CaptureNameMap → String → Option Usize)
    (h_str_tostr : ToStrFromStringModel pcre2ToStrFromString)
    (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
    (sl : Slice (Option String))
    (h_rep : ∀ nm, some nm ∈ sl.val → StringRepresentable nm)
    (k : Nat) :
    ∀ (idx : Nat) (cnt : Usize) (hm : CaptureNameMap) (acc : String → Option Usize),
      idx ≤ sl.length →
      sl.length - idx = k →
      cnt.val = idx →
      (∀ key, mapView hm key = acc key) →
      build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop
        { iter := { slice := sl, i := idx }, count := cnt } hm ⦃
        (hm' : CaptureNameMap) =>
        ∀ key, mapView hm' key = buildCaptureNamesSpec.go idx (sl.val.drop idx) acc key ⦄ := by
  induction k with
  | zero =>
    intro idx cnt hm acc hle hk hcnt hmap
    have hlt_not : ¬ idx < sl.val.length := by scalar_tac
    unfold build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop
    rw [loop]
    have hbody : build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop.body
        { iter := { slice := sl, i := idx }, count := cnt } hm ⦃
        (cf : ControlFlow _ CaptureNameMap) => cf = .done hm ⦄ := by
      unfold build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop.body
        core.iter.adapters.enumerate.IteratorEnumerate.next
        core.iter.traits.iterator.IteratorSliceIter
        core.slice.iter.IteratorSliceIter.next
      simp [Slice.len, hlt_not]
    apply WP.spec_bind hbody
    intro cf hcf; rw [hcf]
    apply (WP.spec_ok _).mpr
    intro key
    have hdrop : sl.val.drop idx = [] := List.drop_eq_nil_of_le (by scalar_tac)
    rw [hdrop, buildCaptureNamesSpec.go, hmap]
  | succ k ih =>
    intro idx cnt hm acc hle hk hcnt hmap
    have hlt : idx < sl.val.length := by scalar_tac
    have hdrop : sl.val.drop idx = sl.val[idx] :: sl.val.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    have hcnt_add : cnt.val + 1 ≤ Usize.max := by
      have := sl.property; scalar_tac
    unfold build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop
    rw [loop]
    have hbody : build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop.body
        { iter := { slice := sl, i := idx }, count := cnt } hm ⦃
        (cf : ControlFlow _ CaptureNameMap) =>
        match sl.val[idx] with
        | none =>
          ∃ cnt1 : Usize, cnt1.val = idx + 1 ∧
            cf = .cont ({ iter := { slice := sl, i := idx + 1 }, count := cnt1 }, hm)
        | some nm =>
          ∃ (cnt1 : Usize) (hm1 : CaptureNameMap), cnt1.val = idx + 1 ∧
            cf = .cont ({ iter := { slice := sl, i := idx + 1 }, count := cnt1 }, hm1) ∧
            ∀ key, mapView hm1 key = if key = nm then some cnt else acc key ⦄ := by
      unfold build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop.body
      have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter (Option String))
          { iter := { slice := sl, i := idx }, count := cnt } ⦃
          (p : Option (Usize × Option String) × core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option String))) =>
          ∃ cnt1 : Usize, cnt1.val = idx + 1 ∧
            p = (some (cnt, sl.val[idx]), { iter := { slice := sl, i := idx + 1 }, count := cnt1 }) ⦄ := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
          core.iter.traits.iterator.IteratorSliceIter
        have hsn : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } ⦃
            (p : Option (Option String) × core.slice.iter.Iter (Option String)) =>
            p = (some sl.val[idx], { slice := sl, i := idx + 1 }) ⦄ := by
          unfold core.slice.iter.IteratorSliceIter.next
          simp [hlt]; rfl
        apply WP.spec_bind hsn
        rintro ⟨o, iter1⟩ hsn_eq
        injection hsn_eq with ho hiter1
        rw [ho, hiter1]
        dsimp only
        have hadd : (cnt + 1#usize) ⦃ (cnt1 : Usize) => cnt1.val = idx + 1 ⦄ := by
          have h : (cnt + 1#usize) ⦃ (cnt1 : Usize) => cnt1.val = cnt.val + 1 ⦄ := by step*
          apply WP.spec_mono h; intro c hc; scalar_tac
        apply WP.spec_bind hadd
        intro cnt1 hcnt1
        apply (WP.spec_ok _).mpr
        exact ⟨cnt1, hcnt1, rfl⟩
      apply WP.spec_bind hnext
      rintro ⟨o, iter1⟩ ⟨cnt1, hcnt1, hnext_eq⟩
      injection hnext_eq with ho hiter1
      rw [ho, hiter1]
      cases hnm : sl.val[idx] with
      | none =>
        apply (WP.spec_ok _).mpr
        exact ⟨cnt1, hcnt1, rfl⟩
      | some nm =>
        have hmem : some nm ∈ sl.val := by
          rw [← hnm]; exact List.getElem_mem hlt
        have hnm_rep : StringRepresentable nm := h_rep nm hmem
        apply WP.spec_bind (h_str_tostr nm hnm_rep)
        intro s hs
        rw [hs]
        apply WP.spec_bind (h_hm_ins hm nm cnt hnm_rep)
        rintro ⟨_, hm1⟩ ⟨_, hhm1⟩
        apply (WP.spec_ok _).mpr
        refine ⟨cnt1, hm1, hcnt1, rfl, ?_⟩
        intro key
        rw [hhm1, hmap]
    apply WP.spec_bind hbody
    intro cf hcf
    cases hnm : sl.val[idx] with
    | none =>
      rw [hnm] at hcf
      rcases hcf with ⟨cnt1, hcnt1, rfl⟩
      have hrec := ih (idx + 1) cnt1 hm acc (by scalar_tac) (by scalar_tac) hcnt1 hmap
      unfold build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop at hrec
      apply WP.spec_mono hrec
      intro hm' hhm' key
      rw [hdrop, hnm, buildCaptureNamesSpec.go]
      exact hhm' key
    | some nm =>
      rw [hnm] at hcf
      rcases hcf with ⟨cnt1, hm1, hcnt1, rfl, hhm1⟩
      have htrymk : UScalar.tryMkOpt .Usize idx = some cnt := by
        unfold UScalar.tryMkOpt
        have hlt_bits : idx < 2 ^ UScalarTy.Usize.numBits := by
          rw [← hcnt]; exact cnt.hBounds
        simp only [UScalar.check_bounds, hlt_bits, decide_true, ↓reduceDIte]
        exact congrArg some (UScalar.eq_of_val_eq (show (UScalar.ofNatCore idx hlt_bits).val = cnt.val from hcnt.symm))
      let acc' : String → Option Usize := fun key =>
        if key = nm then UScalar.tryMkOpt .Usize idx else acc key
      have hmap1 : ∀ key, mapView hm1 key = acc' key := by
        intro key
        rw [hhm1 key]
        simp only [acc', htrymk]
      have hrec := ih (idx + 1) cnt1 hm1 acc' (by scalar_tac) (by scalar_tac) hcnt1 hmap1
      unfold build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop at hrec
      apply WP.spec_mono hrec
      intro hm' hhm' key
      rw [hdrop, hnm, buildCaptureNamesSpec.go]
      exact hhm' key
private theorem build_finish_spec {P RBase : Type}
    (asRefInst : core.convert.AsRef P Str)
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
    (mapView : CaptureNameMap → String → Option Usize)
    (builder1 : Pcre2RB) (s : Str) (finalPat : String)
    (effCfg : Pcre2BuilderConfig)
    (h_bcfg : v.builderCfg builder1 = effCfg)
    (h_s : StrRepresentable s finalPat)
    (h_inv : Pcre2EngineInvariants v)
    (h_build : Pcre2BuildModel v.builderCfg v.regexBuild RegexBuilder.build)
    (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
    (h_cap_names : Pcre2CaptureNamesModel v.regexCaptureNames Regex.capture_names)
    (h_str_tostr : ToStrFromStringModel pcre2ToStrFromString)
    (h_hm_new : HashMapNewModel mapView pcre2HashMapNew)
    (h_hm_ins : HashMapInsertModel mapView pcre2HashMapInsert)
    (h_trace : TraceFinalRegexContract) :
    (do
      matcher.trace_final_regex s
      let r ← builder1.build s
      let r1 ←
        core.result.Result.map_err
          (build_many.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError asRefInst) r ()
      core.result.Result.map
        (build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher asRefInst) r1 ()) ⦃
      (res : core.result.Result matcher.RegexMatcher error.Error) =>
      CompilationResultSpec v mapView effCfg finalPat res ⦄ := by
  apply WP.spec_bind (h_trace s finalPat h_s)
  intro _ _
  apply WP.spec_bind (h_build builder1 s finalPat h_s)
  intro r hr
  rw [h_bcfg] at hr
  cases r with
  | Err pe =>
    simp only [core.result.Result.map_err,
      build_many.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    have hme : (do
        let e ← error.Error.regex pcre2.error.Error.Insts.CoreErrorError pe
        ok (core.result.Result.Err e : core.result.Result Pcre2Regex error.Error)) ⦃
        (r1 : core.result.Result Pcre2Regex error.Error) =>
        r1 = .Err { kind := .Regex (v.errStr pe) } ⦄ := by
      apply WP.spec_bind (pcre2_error_regex_spec v.errStr h_err_tostr pe)
      intro e he; rw [he]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hme
    intro r1 hr1; rw [hr1]
    simp only [core.result.Result.map]
    apply (WP.spec_ok _).mpr
    exact ⟨pe, hr.symm, rfl, h_inv.2.2.2.1 pe⟩
  | Ok reg =>
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.map,
      build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once]
    have hcl : (do
        let names ← std.collections.hash.map.HashMapKVRandomStateGlobal.new String Usize
        let sl ← reg.capture_names
        let i ← core.slice.Slice.iter sl
        let iter ← core.iter.traits.iterator.Iterator.enumerate.trait_default
          (core.iter.traits.iterator.IteratorSliceIter (Option String)) i
        let names1 ← build_many.closure_1.Insts.CoreOpsFunctionFnOnceTupleRegexRegexMatcher.call_once_loop
          iter names
        ok ({ regex := reg, names := names1 } : matcher.RegexMatcher)) ⦃
        (rm : matcher.RegexMatcher) =>
        rm.regex = reg ∧
        ∀ k, mapView rm.names k = buildCaptureNamesSpec (v.regexCaptureNames reg) k ⦄ := by
      apply WP.spec_bind h_hm_new
      intro names hnames
      apply WP.spec_bind (h_cap_names reg)
      intro sl hsl
      have hiter_s : core.slice.Slice.iter sl ⦃ (i : core.slice.iter.Iter (Option String)) =>
          i = { slice := sl, i := 0 } ⦄ := (WP.spec_ok _).mpr rfl
      apply WP.spec_bind hiter_s
      intro i hi; rw [hi]
      have henum_s : core.iter.traits.iterator.Iterator.enumerate.trait_default
          (core.iter.traits.iterator.IteratorSliceIter (Option String))
          { slice := sl, i := 0 } ⦃
          (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option String))) =>
          it = { iter := { slice := sl, i := 0 }, count := 0#usize } ⦄ := (WP.spec_ok _).mpr rfl
      apply WP.spec_bind henum_s
      intro iter hiter; rw [hiter]
      have hrep_sl : ∀ nm, some nm ∈ sl.val → StringRepresentable nm := by
        intro nm hmem
        rw [hsl] at hmem
        exact (h_inv.2.2.2.2.2.2.1 reg).2.2.2.1 nm hmem
      have hloop := capture_names_loop_spec mapView h_str_tostr h_hm_ins sl hrep_sl
        sl.length 0 0#usize names (fun _ => none) (by scalar_tac) (by scalar_tac) rfl hnames
      apply WP.spec_bind hloop
      intro names1 hnames1
      apply (WP.spec_ok _).mpr
      refine ⟨rfl, ?_⟩
      intro k
      have hk := hnames1 k
      simpa [hsl, buildCaptureNamesSpec] using hk
    apply WP.spec_bind hcl
    rintro rm ⟨hrm_reg, hrm_names⟩
    apply (WP.spec_ok _).mpr
    unfold CompilationResultSpec
    have hparts := h_inv.1 effCfg finalPat
    rw [← hr] at hparts
    have hfin := h_inv.2.1
    refine ⟨by rw [hrm_reg, ← hr], ?_, ?_, ?_, by rw [hrm_reg]; exact hrm_names⟩
    · intro hnev
      unfold pcre2BuildFromParts at hparts
      cases hcb : v.compileBase effCfg.matchOpts finalPat with
      | Err _ => rw [hcb] at hparts; cases hparts
      | Ok base =>
        rw [hcb, hnev] at hparts
        injection hparts with hreg_eq
        rw [hrm_reg, hreg_eq]
        exact (hfin base false effCfg.max_jit_stack_size).1
    · intro halw
      unfold pcre2BuildFromParts at hparts
      cases hcb : v.compileBase effCfg.matchOpts finalPat with
      | Err _ => rw [hcb] at hparts; cases hparts
      | Ok base =>
        rw [hcb, halw] at hparts
        dsimp only at hparts
        cases hjc : v.jitCompile base with
        | Err _ => rw [hjc] at hparts; cases hparts
        | Ok u =>
          cases u; rw [hjc] at hparts
          injection hparts with hreg_eq
          rw [hrm_reg, hreg_eq]
          exact (hfin base true effCfg.max_jit_stack_size).1
    · unfold pcre2BuildFromParts at hparts
      cases hcb : v.compileBase effCfg.matchOpts finalPat with
      | Err _ => rw [hcb] at hparts; cases hparts
      | Ok base =>
        rw [hcb] at hparts
        dsimp only at hparts
        cases hj : effCfg.jit with
        | never =>
          rw [hj] at hparts; injection hparts with hreg_eq
          rw [hrm_reg, hreg_eq]; exact (hfin base false effCfg.max_jit_stack_size).2.1
        | always =>
          rw [hj] at hparts; dsimp only at hparts
          cases hjc : v.jitCompile base with
          | Err _ => rw [hjc] at hparts; cases hparts
          | Ok u =>
            cases u; rw [hjc] at hparts; injection hparts with hreg_eq
            rw [hrm_reg, hreg_eq]; exact (hfin base true effCfg.max_jit_stack_size).2.1
        | attempt =>
          rw [hj] at hparts; dsimp only at hparts
          cases hjc : v.jitCompile base with
          | Err _ =>
            rw [hjc] at hparts; injection hparts with hreg_eq
            rw [hrm_reg, hreg_eq]; exact (hfin base false effCfg.max_jit_stack_size).2.1
          | Ok u =>
            cases u; rw [hjc] at hparts; injection hparts with hreg_eq
            rw [hrm_reg, hreg_eq]; exact (hfin base true effCfg.max_jit_stack_size).2.1
private theorem apply_smart_case_step
    (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (isUpper : Char → Bool) (caseSmart : Bool)
    (builder : Pcre2RB) (singlepat : String)
    (h_sp_rep : StringRepresentable singlepat)
    (h_deref : StringDerefModel pcre2StrDeref)
    (h_caseless : Pcre2BuilderSetterModel builderCfg
      (fun c y => { c with caseless := y }) RegexBuilder.caseless)
    (h_char : GrepPcre2CharFromU8Contract)
    (h_next : AeneasStrCharsNextContract)
    (h_upper : CharIsUppercaseModel isUpper Char.is_uppercase) :
    (if caseSmart = true then do
        let s ← pcre2StrDeref singlepat
        let b1 ← matcher.has_uppercase_literal s
        if b1 = true then ok builder
        else do
          let (rb, caseless_back) ← builder.caseless true
          ok (caseless_back rb)
      else ok builder) ⦃ (builder1 : Pcre2RB) =>
      builderCfg builder1 = applySmartCaseConfig (builderCfg builder) isUpper caseSmart singlepat ⦄ := by
  cases caseSmart with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    unfold applySmartCaseConfig; simp
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (h_deref singlepat h_sp_rep)
    intro s hs
    have hs_rep : StrRepresentable s singlepat := ⟨hs, h_sp_rep⟩
    apply WP.spec_bind (matcher.has_uppercase_literal_spec isUpper s singlepat hs_rep h_char h_next h_upper)
    intro b1 hb1
    rw [hb1]
    cases hu : hasUppercaseLiteralChars isUpper singlepat.toList with
    | true =>
      simp only [↓reduceIte]
      apply (WP.spec_ok _).mpr
      unfold applySmartCaseConfig; simp [hu]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (h_caseless builder true)
      rintro ⟨rb, cb⟩ hcb
      apply (WP.spec_ok _).mpr
      unfold applySmartCaseConfig; simp [hu, hcb]
private theorem format_wrap_step (fmtOut : String) (wholeLine word : Bool)
    (singlepat : String)
    (h_fmt : FormatOutputModel fmtOut alloc.fmt.format)
    (h_must_use : HintMustUseModel must_use) :
    (if wholeLine = true then do
        let a ← core.fmt.rt.Argument.new_display alloc.string.String.Insts.CoreFmtDisplay singlepat
        let a1 ← core.fmt.Arguments.new
          (Array.make 20#usize
            [9#u8, 40#u8, 63#u8, 109#u8, 58#u8, 94#u8, 41#u8, 40#u8, 63#u8, 58#u8, 192#u8, 7#u8,
              41#u8, 40#u8, 63#u8, 109#u8, 58#u8, 36#u8, 41#u8, 0#u8] rfl)
          (Array.make 1#usize [a] rfl)
        let s ← alloc.fmt.format a1
        must_use s
      else if word = true then do
        let a ← core.fmt.rt.Argument.new_display alloc.string.String.Insts.CoreFmtDisplay singlepat
        let a1 ← core.fmt.Arguments.new
          (Array.make 21#usize
            [10#u8, 40#u8, 63#u8, 60#u8, 33#u8, 92#u8, 119#u8, 41#u8, 40#u8, 63#u8, 58#u8, 192#u8,
              7#u8, 41#u8, 40#u8, 63#u8, 33#u8, 92#u8, 119#u8, 41#u8, 0#u8] rfl)
          (Array.make 1#usize [a] rfl)
        let s ← alloc.fmt.format a1
        must_use s
      else ok singlepat) ⦃ (res : String) =>
      res = if wholeLine || word then fmtOut else singlepat ⦄ := by
  cases wholeLine with
  | true =>
    simp only [↓reduceIte, Bool.true_or]
    have ha : core.fmt.rt.Argument.new_display alloc.string.String.Insts.CoreFmtDisplay singlepat ⦃
        (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
    apply WP.spec_bind ha; intro a _
    apply WP.spec_bind (fmt_args_new_ok _ _); intro a1 _
    apply WP.spec_bind (h_fmt.2 a1); intro s hs
    apply WP.spec_mono (h_must_use s); intro s1 hs1; rw [hs1, hs]
  | false =>
    cases word with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      have ha : core.fmt.rt.Argument.new_display alloc.string.String.Insts.CoreFmtDisplay singlepat ⦃
          (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
      apply WP.spec_bind ha; intro a _
      apply WP.spec_bind (fmt_args_new_ok _ _); intro a1 _
      apply WP.spec_bind (h_fmt.2 a1); intro s hs
      apply WP.spec_mono (h_must_use s); intro s1 hs1; rw [hs1, hs]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self]
      exact (WP.spec_ok _).mpr rfl
private theorem sentinel_len_le : "[^\\S\\s]".toByteArray.size ≤ U32.max := by
  have h : "[^\\S\\s]".toByteArray.size = 7 := by decide
  scalar_tac
private theorem pipe_len_le : "|".toByteArray.size ≤ U32.max := by
  have h : "|".toByteArray.size = 1 := by decide
  scalar_tac
private theorem sentinel_representable : StringRepresentable "[^\\S\\s]" := by
  unfold StringRepresentable
  have h : (stringUtf8Bytes "[^\\S\\s]").length = 7 := by decide
  scalar_tac
private theorem pipe_representable : StringRepresentable "|" := by
  unfold StringRepresentable
  have h : (stringUtf8Bytes "|").length = 1 := by decide
  scalar_tac
private theorem iterStreamFromSearch_of_none
    (search : List U8 → Nat → core.result.Result (Option (Usize × Usize)) String)
    (hay : List U8)
    (h_none : ∀ pos, pos ≤ hay.length → search hay pos = .Ok none) :
    pcre2IterStreamFromSearch search hay = .done := by
  unfold pcre2IterStreamFromSearch pcre2IterStreamFromSearch.go
  have hle : ¬ 0 > hay.length := by scalar_tac
  simp [hle, h_none 0 (Nat.zero_le _)]

-- ============================================================================
-- Compilation (`build_many`, `build`, and `RegexMatcher::new`)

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
  unfold build_many
  apply WP.spec_bind (h_rb_clone self.builder)
  intro builder hbuilder
  dsimp only
  have hloop : (do
      let iter ← core.slice.Slice.iter patterns
      build_many_loop asRefInst iter self.fixed_strings
        (alloc.vec.Vec.with_capacity String patterns.len)) ⦃
      (pats1 : alloc.vec.Vec String) => pats1 = alloc.vec.Vec.with_capacity String patterns.len ⦄ :=
    build_many_loop_empty_spec asRefInst self.fixed_strings patterns _ h_empty
  unfold core.slice.Slice.iter at hloop
  simp only [core.slice.Slice.iter, bind_ok] at hloop ⊢
  apply WP.spec_bind hloop
  intro pats1 _
  have his_emp : core.slice.Slice.is_empty patterns ⦃ (b : Bool) => b = true ⦄ := by
    unfold core.slice.Slice.is_empty
    simp [h_empty]
  apply WP.spec_bind his_emp
  intro b hb; rw [hb]
  simp only [↓reduceIte]
  have hsent_str : StrRepresentable (toStr "[^\\S\\s]" _) "[^\\S\\s]" :=
    ⟨toStr_empty_sentinel_eq, sentinel_representable⟩
  apply WP.spec_bind (h_to_str _ "[^\\S\\s]" hsent_str)
  intro singlepat hsp; rw [hsp]
  apply WP.spec_bind (apply_smart_case_step v.builderCfg isUpper self.case_smart builder
    "[^\\S\\s]" sentinel_representable h_deref h_caseless h_char h_next h_upper)
  intro builder1 hbuilder1
  rw [hbuilder] at hbuilder1
  simp only [h_no_line, h_no_word, Bool.false_eq_true, ↓reduceIte, bind_ok]
  apply WP.spec_bind (h_deref "[^\\S\\s]" sentinel_representable)
  intro s hs
  have hs_rep : StrRepresentable s "[^\\S\\s]" := ⟨hs, sentinel_representable⟩
  have hfin := build_finish_spec asRefInst v mapView builder1 s "[^\\S\\s]"
    (applySmartCaseConfig (v.builderCfg self.builder) isUpper self.case_smart "[^\\S\\s]")
    hbuilder1 hs_rep h_inv h_build h_err_tostr h_cap_names h_str_tostr h_hm_new h_hm_ins h_trace
  apply WP.spec_mono hfin
  intro res hres
  refine ⟨hres, ?_⟩
  cases res with
  | Err _ => trivial
  | Ok rm =>
    have hbuilt := hres.1
    have hparts := h_inv.1
      (applySmartCaseConfig (v.builderCfg self.builder) isUpper self.case_smart "[^\\S\\s]")
      "[^\\S\\s]"
    rw [hbuilt] at hparts
    have hsent_sem := h_inv.2.2.1.1 (applySmartCaseConfig (v.builderCfg self.builder) isUpper self.case_smart "[^\\S\\s]").matchOpts
    rcases hsent_sem with ⟨base, hbase_eq, _, hbase_none⟩
    have hsearch_none : ∀ hay pos, pos ≤ hay.length → v.regexSearchAt rm.regex hay pos = .Ok none := by
      unfold pcre2BuildFromParts at hparts
      rw [hbase_eq] at hparts
      dsimp only at hparts
      cases hj : (applySmartCaseConfig (v.builderCfg self.builder) isUpper self.case_smart "[^\\S\\s]").jit with
      | never =>
        rw [hj] at hparts; injection hparts with hreg
        intro hay pos hle
        rw [hreg, (h_inv.2.1 base false _).2.2.2.2.1 hay pos]
        exact hbase_none hay pos hle
      | always =>
        rw [hj] at hparts; dsimp only at hparts
        cases hjc : v.jitCompile base with
        | Err _ => rw [hjc] at hparts; cases hparts
        | Ok u =>
          cases u; rw [hjc] at hparts; injection hparts with hreg
          intro hay pos hle
          rw [hreg, (h_inv.2.1 base true _).2.2.2.2.1 hay pos]
          exact hbase_none hay pos hle
      | attempt =>
        rw [hj] at hparts; dsimp only at hparts
        cases hjc : v.jitCompile base with
        | Err _ =>
          rw [hjc] at hparts; injection hparts with hreg
          intro hay pos hle
          rw [hreg, (h_inv.2.1 base false _).2.2.2.2.1 hay pos]
          exact hbase_none hay pos hle
        | Ok u =>
          cases u; rw [hjc] at hparts; injection hparts with hreg
          intro hay pos hle
          rw [hreg, (h_inv.2.1 base true _).2.2.2.2.1 hay pos]
          exact hbase_none hay pos hle
    refine ⟨hsearch_none, ?_⟩
    intro h
    rw [h_inv.2.2.2.2.2.2.2.2.2.2.2.1 rm.regex h]
    exact iterStreamFromSearch_of_none (v.regexSearchAt rm.regex) h.val (hsearch_none h.val)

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
  unfold build_many
  obtain ⟨builder, hbeq, _⟩ := exists_ok_of_spec (h_rb_clone self.builder)
  unfold pcre2RBClone at hbeq
  rw [hbeq, bind_ok]
  dsimp only
  have hloop := build_many_loop_empty_spec asRefInst self.fixed_strings patterns
    (alloc.vec.Vec.with_capacity String patterns.len) h_empty
  unfold core.slice.Slice.iter at hloop
  simp only [core.slice.Slice.iter, bind_ok] at hloop ⊢
  obtain ⟨pats1, hp1eq, _⟩ := exists_ok_of_spec hloop
  rw [hp1eq, bind_ok]
  have his_emp : core.slice.Slice.is_empty patterns = ok true := by
    unfold core.slice.Slice.is_empty; simp [Slice.length, h_empty]
  rw [his_emp, bind_ok]
  simp only [↓reduceIte]
  have hsent_str : StrRepresentable (toStr "[^\\S\\s]" sentinel_len_le) "[^\\S\\s]" :=
    ⟨toStr_empty_sentinel_eq, sentinel_representable⟩
  obtain ⟨singlepat, hspeq, hsp⟩ := exists_ok_of_spec (h_to_str _ "[^\\S\\s]" hsent_str)
  unfold pcre2ToStrFromStr at hspeq
  rw [hspeq, bind_ok, hsp]
  obtain ⟨builder1, hb1eq, _⟩ := exists_ok_of_spec (apply_smart_case_step builderCfg isUpper
    self.case_smart builder "[^\\S\\s]" sentinel_representable h_deref h_caseless h_char h_next h_upper)
  unfold pcre2StrDeref at hb1eq
  rw [hb1eq, bind_ok]
  simp only [h_no_line, h_no_word, Bool.false_eq_true, ↓reduceIte, bind_ok]
  obtain ⟨s, hseq, hs⟩ := exists_ok_of_spec (h_deref "[^\\S\\s]" sentinel_representable)
  unfold pcre2StrDeref at hseq
  rw [hseq, bind_ok]
  rw [h_trace_fail s ⟨hs, sentinel_representable⟩, bind_fail]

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
  unfold build_many
  apply WP.spec_bind (h_rb_clone self.builder)
  intro builder hbuilder
  dsimp only
  simp only [core.slice.Slice.iter, bind_ok]
  have hesc_rep : self.fixed_strings = true → ∀ p ∈ patterns.val, StringRepresentable (pcre2Escape (pView p)) := by
    intro hfix p hp
    exact h_src_exp.2.1 hfix (pView p) (List.mem_map_of_mem hp)
  have hloop := build_many_loop_general_spec asRefInst fmtOut pView self.fixed_strings patterns
    h_as_ref hesc_rep (fun _ => h_escape) h_fmt h_must_use patterns.length 0
    (alloc.vec.Vec.with_capacity String patterns.len) (Nat.zero_le _) (by scalar_tac)
    (by
      have hw : (alloc.vec.Vec.with_capacity String patterns.len).length = 0 := rfl
      have hp := patterns.property
      scalar_tac)
  apply WP.spec_bind hloop
  intro pats1 hpats1
  have hpats1_val : pats1.val = List.replicate patterns.val.length fmtOut := by
    simpa [alloc.vec.Vec.with_capacity] using hpats1
  have his_emp : core.slice.Slice.is_empty patterns ⦃ (b : Bool) => b = patterns.val.isEmpty ⦄ := by
    unfold core.slice.Slice.is_empty
    cases hval : patterns.val with
    | nil => simp [Slice.length, hval]
    | cons _ _ =>
      simp [Slice.length, hval]
  apply WP.spec_bind his_emp
  intro b hb; rw [hb]
  let basePat :=
    if patterns.val.isEmpty then "[^\\S\\s]"
    else String.intercalate "|" (List.replicate patterns.val.length fmtOut)
  have hbase_rep : StringRepresentable basePat := by
    cases hemp : patterns.val.isEmpty with
    | true => simp only [basePat, hemp, ↓reduceIte]; exact sentinel_representable
    | false =>
      simp only [basePat, hemp, Bool.false_eq_true, ↓reduceIte]
      apply h_join_cap
      intro hnil; rw [hnil] at hemp; cases hemp
  have hsp_step :
      (if patterns.val.isEmpty = true then
        alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay (toStr "[^\\S\\s]" sentinel_len_le)
      else
        have s := pats1.deref
        alloc.slice.Slice.join
          (Slice.Insts.AllocSliceJoinShared0StrString alloc.string.String.Insts.CoreBorrowBorrowStr)
          s (toStr "|" pipe_len_le)) ⦃ (sp : String) => sp = basePat ⦄ := by
    cases hemp : patterns.val.isEmpty with
    | true =>
      simp only [↓reduceIte, basePat, hemp]
      exact h_to_str _ "[^\\S\\s]" ⟨toStr_empty_sentinel_eq, sentinel_representable⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, basePat, hemp]
      have hs_deref : (pats1.deref).val = List.replicate patterns.val.length fmtOut := by
        simpa [alloc.vec.Vec.deref] using hpats1_val
      have hrep_j : StringRepresentable (String.intercalate "|" (pats1.deref).val) := by
        rw [hs_deref]
        apply h_join_cap
        intro hnil; rw [hnil] at hemp; cases hemp
      have hj := h_join pats1.deref (toStr "|" pipe_len_le) "|" ⟨toStr_pipe_eq, pipe_representable⟩ hrep_j
      apply WP.spec_mono hj
      intro r hr; rw [hr, hs_deref]
  apply WP.spec_bind hsp_step
  intro singlepat hsp; rw [hsp]
  apply WP.spec_bind (apply_smart_case_step v.builderCfg isUpper self.case_smart builder
    basePat hbase_rep h_deref h_caseless h_char h_next h_upper)
  intro builder1 hbuilder1
  rw [hbuilder] at hbuilder1
  apply WP.spec_bind (format_wrap_step fmtOut self.whole_line self.word basePat h_fmt h_must_use)
  intro singlepat1 hsp1; rw [hsp1]
  have hfin_rep : StringRepresentable (if self.whole_line || self.word then fmtOut else basePat) := by
    cases self.whole_line || self.word with
    | true => exact h_fmt.1
    | false => exact hbase_rep
  apply WP.spec_bind (h_deref _ hfin_rep)
  intro s hs
  exact build_finish_spec asRefInst v mapView builder1 s _
    (applySmartCaseConfig (v.builderCfg self.builder) isUpper self.case_smart basePat)
    hbuilder1 ⟨hs, hfin_rep⟩ h_inv h_build h_err_tostr h_cap_names h_str_tostr h_hm_new h_hm_ins h_trace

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
  unfold build_many
  obtain ⟨builder, hbeq, _⟩ := exists_ok_of_spec (h_rb_clone self.builder)
  unfold pcre2RBClone at hbeq
  rw [hbeq, bind_ok]
  dsimp only
  simp only [core.slice.Slice.iter, bind_ok]
  have hesc_rep : self.fixed_strings = true → ∀ p ∈ patterns.val, StringRepresentable (pcre2Escape (pView p)) := by
    intro hfix p hp
    exact h_src_exp.2.1 hfix (pView p) (List.mem_map_of_mem hp)
  have hloop := build_many_loop_general_spec asRefInst fmtOut pView self.fixed_strings patterns
    h_as_ref hesc_rep (fun _ => h_escape) h_fmt h_must_use patterns.length 0
    (alloc.vec.Vec.with_capacity String patterns.len) (Nat.zero_le _) (by scalar_tac)
    (by
      have hw : (alloc.vec.Vec.with_capacity String patterns.len).length = 0 := rfl
      have hp := patterns.property
      scalar_tac)
  obtain ⟨pats1, hp1eq, hpats1⟩ := exists_ok_of_spec hloop
  rw [hp1eq, bind_ok]
  have hpats1_val : pats1.val = List.replicate patterns.val.length fmtOut := by
    simpa [alloc.vec.Vec.with_capacity] using hpats1
  have his_emp : core.slice.Slice.is_empty patterns = ok patterns.val.isEmpty := by
    unfold core.slice.Slice.is_empty
    cases hval : patterns.val with
    | nil => simp [Slice.length, hval]
    | cons _ _ =>
      simp [Slice.length, hval]
  rw [his_emp, bind_ok]
  let basePat :=
    if patterns.val.isEmpty then "[^\\S\\s]"
    else String.intercalate "|" (List.replicate patterns.val.length fmtOut)
  have hbase_rep : StringRepresentable basePat := by
    cases hemp : patterns.val.isEmpty with
    | true => simp only [basePat, hemp, ↓reduceIte]; exact sentinel_representable
    | false =>
      simp only [basePat, hemp, Bool.false_eq_true, ↓reduceIte]
      apply h_join_cap
      intro hnil; rw [hnil] at hemp; cases hemp
  have hsp_step :
      (if patterns.val.isEmpty = true then
        alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay (toStr "[^\\S\\s]" sentinel_len_le)
      else
        have s := pats1.deref
        alloc.slice.Slice.join
          (Slice.Insts.AllocSliceJoinShared0StrString alloc.string.String.Insts.CoreBorrowBorrowStr)
          s (toStr "|" pipe_len_le)) ⦃ (sp : String) => sp = basePat ⦄ := by
    cases hemp : patterns.val.isEmpty with
    | true =>
      simp only [↓reduceIte, basePat, hemp]
      exact h_to_str _ "[^\\S\\s]" ⟨toStr_empty_sentinel_eq, sentinel_representable⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, basePat, hemp]
      have hs_deref : (pats1.deref).val = List.replicate patterns.val.length fmtOut := by
        simpa [alloc.vec.Vec.deref] using hpats1_val
      have hrep_j : StringRepresentable (String.intercalate "|" (pats1.deref).val) := by
        rw [hs_deref]
        apply h_join_cap
        intro hnil; rw [hnil] at hemp; cases hemp
      have hj := h_join pats1.deref (toStr "|" pipe_len_le) "|" ⟨toStr_pipe_eq, pipe_representable⟩ hrep_j
      apply WP.spec_mono hj
      intro r hr; rw [hr, hs_deref]
  obtain ⟨singlepat, hspeq, hsp⟩ := exists_ok_of_spec hsp_step
  rw [hspeq, bind_ok, hsp]
  obtain ⟨builder1, hb1eq, _⟩ := exists_ok_of_spec (apply_smart_case_step builderCfg isUpper
    self.case_smart builder basePat hbase_rep h_deref h_caseless h_char h_next h_upper)
  unfold pcre2StrDeref at hb1eq
  rw [hb1eq, bind_ok]
  obtain ⟨singlepat1, hsp1eq, hsp1⟩ := exists_ok_of_spec
    (format_wrap_step fmtOut self.whole_line self.word basePat h_fmt h_must_use)
  rw [hsp1eq, bind_ok, hsp1]
  have hfin_rep : StringRepresentable (if self.whole_line || self.word then fmtOut else basePat) := by
    cases self.whole_line || self.word with
    | true => exact h_fmt.1
    | false => exact hbase_rep
  obtain ⟨s, hseq, hs⟩ := exists_ok_of_spec (h_deref _ hfin_rep)
  unfold pcre2StrDeref at hseq
  rw [hseq, bind_ok]
  rw [h_trace_fail s ⟨hs, hfin_rep⟩, bind_fail]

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
  unfold build
  have hts : lift (Array.make 1#usize [pattern] rfl).to_slice ⦃
      (sl : Slice Str) => sl.val = [pattern] ⦄ := by
    unfold lift; apply (WP.spec_ok _).mpr; rfl
  apply WP.spec_bind hts
  intro sl hsl
  unfold build_many
  apply WP.spec_bind (h_rb_clone self.builder)
  intro builder hbuilder
  dsimp only
  simp only [core.slice.Slice.iter, bind_ok]
  have h_as_ref : ∀ p ∈ sl.val,
      (Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefStr).as_ref p ⦃
        (s : Str) => StrRepresentable s patStr ⦄ := by
    intro p hp
    rw [hsl, List.mem_singleton] at hp
    rw [hp]
    apply h_shared_ref Str.Insts.CoreConvertAsRefStr pattern (fun s => StrRepresentable s patStr)
    apply WP.spec_mono (h_str_ref pattern)
    intro r hr; rw [hr]; exact h_pat
  have hesc_rep : self.fixed_strings = true → ∀ p ∈ sl.val, StringRepresentable (pcre2Escape patStr) := by
    intro hfix _ _
    exact h_src_exp.2.1 hfix patStr (List.mem_singleton_self _)
  have hloop := build_many_loop_general_spec
    (Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefStr)
    fmtOut (fun _ => patStr) self.fixed_strings sl h_as_ref hesc_rep (fun _ => h_escape) h_fmt h_must_use
    sl.length 0 (alloc.vec.Vec.with_capacity String sl.len) (Nat.zero_le _) (by scalar_tac)
    (by
      have hw : (alloc.vec.Vec.with_capacity String sl.len).length = 0 := rfl
      have hp := sl.property
      scalar_tac)
  apply WP.spec_bind hloop
  intro pats1 hpats1
  have hsl_len : sl.length = 1 := by simp [Slice.length, hsl]
  have hpats1_val : pats1.val = [fmtOut] := by
    have h1 : pats1.val = List.replicate sl.length fmtOut := by
      simpa [alloc.vec.Vec.with_capacity] using hpats1
    rw [hsl_len] at h1; exact h1
  have his_emp : core.slice.Slice.is_empty sl ⦃ (b : Bool) => b = false ⦄ := by
    unfold core.slice.Slice.is_empty
    have hne : sl.length ≠ 0 := by scalar_tac
    simp [hne]
  apply WP.spec_bind his_emp
  intro b hb; rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hs_deref : (pats1.deref).val = [fmtOut] := by
    simpa [alloc.vec.Vec.deref] using hpats1_val
  have hrep_j : StringRepresentable (String.intercalate "|" (pats1.deref).val) := by
    rw [hs_deref, String.intercalate_singleton]; exact h_fmt.1
  have hj := h_join pats1.deref (toStr "|" _) "|" ⟨toStr_pipe_eq, pipe_representable⟩ hrep_j
  apply WP.spec_bind hj
  intro singlepat hsp
  have hsp_eq : singlepat = fmtOut := by
    rw [hsp, hs_deref, String.intercalate_singleton]
  rw [hsp_eq]
  apply WP.spec_bind (apply_smart_case_step v.builderCfg isUpper self.case_smart builder
    fmtOut h_fmt.1 h_deref h_caseless h_char h_next h_upper)
  intro builder1 hbuilder1
  rw [hbuilder] at hbuilder1
  apply WP.spec_bind (format_wrap_step fmtOut self.whole_line self.word fmtOut h_fmt h_must_use)
  intro singlepat1 hsp1
  have hsp1_eq : singlepat1 = fmtOut := by
    rw [hsp1]; cases self.whole_line || self.word <;> rfl
  rw [hsp1_eq]
  apply WP.spec_bind (h_deref fmtOut h_fmt.1)
  intro s hs
  exact build_finish_spec _ v mapView builder1 s fmtOut
    (applySmartCaseConfig (v.builderCfg self.builder) isUpper self.case_smart fmtOut)
    hbuilder1 ⟨hs, h_fmt.1⟩ h_inv h_build h_err_tostr h_cap_names h_str_tostr h_hm_new h_hm_ins h_trace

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
  unfold matcher.RegexMatcher.new
  have _ := h_src_exp
  apply WP.spec_bind (matcher.RegexMatcherBuilder.new_spec v.builderCfg h_new)
  rintro rmb ⟨hcfg, hcs, hword, hfix, hwl⟩
  unfold build
  have hts : lift (Array.make 1#usize [pattern] rfl).to_slice ⦃
      (sl : Slice Str) => sl.val = [pattern] ⦄ := by
    unfold lift; apply (WP.spec_ok _).mpr; rfl
  apply WP.spec_bind hts
  intro sl hsl
  unfold build_many
  apply WP.spec_bind (h_rb_clone rmb.builder)
  intro builder hbuilder
  dsimp only
  simp only [core.slice.Slice.iter, bind_ok]
  have h_as_ref : ∀ p ∈ sl.val,
      (Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefStr).as_ref p ⦃
        (s : Str) => StrRepresentable s patStr ⦄ := by
    intro p hp
    rw [hsl, List.mem_singleton] at hp
    rw [hp]
    apply h_shared_ref Str.Insts.CoreConvertAsRefStr pattern (fun s => StrRepresentable s patStr)
    apply WP.spec_mono (h_str_ref pattern)
    intro r hr; rw [hr]; exact h_pat
  have hloop := build_many_loop_general_spec
    (Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefStr)
    fmtOut (fun _ => patStr) false sl h_as_ref
    (fun h => by cases h) (fun h => by cases h)
    h_fmt h_must_use sl.length 0
    (alloc.vec.Vec.with_capacity String sl.len) (Nat.zero_le _) (by scalar_tac)
    (by
      have hw : (alloc.vec.Vec.with_capacity String sl.len).length = 0 := rfl
      have hp := sl.property
      scalar_tac)
  rw [hfix]
  apply WP.spec_bind hloop
  intro pats1 hpats1
  have hsl_len : sl.length = 1 := by simp [Slice.length, hsl]
  have hpats1_val : pats1.val = [fmtOut] := by
    have h1 : pats1.val = List.replicate sl.length fmtOut := by
      simpa [alloc.vec.Vec.with_capacity] using hpats1
    rw [hsl_len] at h1; exact h1
  have his_emp : core.slice.Slice.is_empty sl ⦃ (b : Bool) => b = false ⦄ := by
    unfold core.slice.Slice.is_empty
    have hne : sl.length ≠ 0 := by scalar_tac
    simp [hne]
  apply WP.spec_bind his_emp
  intro b hb; rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hs_deref : (pats1.deref).val = [fmtOut] := by
    simpa [alloc.vec.Vec.deref] using hpats1_val
  have hrep_j : StringRepresentable (String.intercalate "|" (pats1.deref).val) := by
    rw [hs_deref, String.intercalate_singleton]; exact h_fmt.1
  have hj := h_join pats1.deref (toStr "|" _) "|" ⟨toStr_pipe_eq, pipe_representable⟩ hrep_j
  apply WP.spec_bind hj
  intro singlepat hsp
  have hsp_eq : singlepat = fmtOut := by
    rw [hsp, hs_deref, String.intercalate_singleton]
  rw [hsp_eq, hcs, hwl, hword]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  apply WP.spec_bind (h_deref fmtOut h_fmt.1)
  intro s hs
  have hbcfg_eq : v.builderCfg builder = {} := by rw [hbuilder, hcfg]
  exact build_finish_spec _ v mapView builder s fmtOut {}
    hbcfg_eq ⟨hs, h_fmt.1⟩ h_inv h_build h_err_tostr h_cap_names h_str_tostr h_hm_new h_hm_ins h_trace

-- ============================================================================
-- `RegexMatcher` `Clone`, `Debug`, and consumer `<RegexMatcher as Matcher>`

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
  unfold matcher.RegexMatcher.Insts.CoreCloneClone.clone
  apply WP.spec_bind (h_rclone self.regex)
  intro reg ⟨h1, h2, h3, h4, h5, h6, h7⟩
  apply WP.spec_bind (h_hm_clone self.names)
  intro hm hhm
  apply (WP.spec_ok _).mpr
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h7, hhm⟩
  intro h
  rw [h_inv.2.2.2.2.2.2.2.2.2.2.2.1 reg h, h_inv.2.2.2.2.2.2.2.2.2.2.2.1 self.regex h]
  have hfn : v.regexSearchAt reg = v.regexSearchAt self.regex := funext fun hay => funext fun pos => h5 hay pos
  rw [hfn]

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
  unfold matcher.RegexMatcher.Insts.CoreFmtDebug.fmt
    core.fmt.Formatter.debug_struct_field2_finish AeneasFmtStubPost
  simp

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
  unfold Grep_matcherMatcherRegexCapturesError.find_at
  apply WP.spec_bind (h_find.1 self.regex haystack pos h_pos h_jit)
  intro r hr
  have hpost := h_inv.2.2.2.2.2.2.2.2.2.2.1 self.regex haystack pos h_pos
  rw [← hr] at hpost
  cases r with
  | Err pe =>
    simp only [core.result.Result.map_err,
      MatcherRegexMatcherRegexCapturesError.find_at.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    have hme : (do
        let e ← error.Error.regex pcre2.error.Error.Insts.CoreErrorError pe
        ok (core.result.Result.Err e : core.result.Result (Option Pcre2Match) error.Error)) ⦃
        (r1 : core.result.Result (Option Pcre2Match) error.Error) =>
        r1 = .Err { kind := .Regex (v.errStr pe) } ⦄ := by
      apply WP.spec_bind (pcre2_error_regex_spec v.errStr h_err_tostr pe)
      intro e he; rw [he]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hme
    intro r1 hr1; rw [hr1]
    apply WP.spec_bind (try_branch_err ({ kind := .Regex (v.errStr pe) } : error.Error))
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = { kind := .Regex (v.errStr pe) })
      ({ kind := .Regex (v.errStr pe) } : error.Error)).mpr rfl)
    intro mapped hm; rw [hm]
    apply (WP.spec_ok _).mpr
    exact ⟨pe, hr.symm, rfl, h_inv.2.2.2.1 pe⟩
  | Ok o =>
    simp only [core.result.Result.map_err]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = core.result.Result.Ok o)
      (core.result.Result.Ok o : core.result.Result (Option Pcre2Match) error.Error)).mpr rfl)
    intro r1 hr1; rw [hr1]
    apply WP.spec_bind (try_branch_ok o)
    intro cf hcf; rw [hcf]
    cases o with
    | none =>
      simp only [core.option.Option.map, bind_ok]
      apply (WP.spec_ok _).mpr
      exact ⟨hr.symm, hpost⟩
    | some pm =>
      simp only [core.option.Option.map,
        MatcherRegexMatcherRegexCapturesError.find_at.closure_1.Insts.CoreOpsFunctionFnOnceTupleMatchMatch.call_once]
      have hmap : (do
          let m ← (do
            let i ← pm.start
            let i1 ← pm.end
            grep_matcher.Match.new i i1)
          ok (some m)) ⦃ (o1 : Option ConsumerMatch) =>
          o1 = some (mkMatch (v.matchSpan pm).1 (v.matchSpan pm).2) ⦄ := by
        have hinner : (do
            let i ← pm.start
            let i1 ← pm.end
            grep_matcher.Match.new i i1) ⦃ (m : ConsumerMatch) =>
            m = mkMatch (v.matchSpan pm).1 (v.matchSpan pm).2 ⦄ := by
          apply WP.spec_bind (h_span.2.1 pm)
          intro i hi
          apply WP.spec_bind (h_span.2.2 pm)
          intro i1 hi1
          rw [hi, hi1]
          exact h_match.2 _ _ (h_span.1 pm)
        apply WP.spec_bind hinner
        intro m hm; rw [hm]; exact (WP.spec_ok _).mpr rfl
      apply WP.spec_bind hmap
      intro o1 ho1; rw [ho1]
      apply (WP.spec_ok _).mpr
      rcases hpost with ⟨hsearch, hle1, hle2, hle3⟩
      refine ⟨pm, hr.symm, rfl, h_match.1 _ _ hle2, hle1, hle2, hle3, hsearch⟩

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
  unfold Grep_matcherMatcherRegexCapturesError.find_at
  rw [h_find.2.1 self.regex haystack pos h_oob, bind_fail]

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
  unfold Grep_matcherMatcherRegexCapturesError.find_at
  rw [h_find.2.2 self.regex haystack pos h_bad_jit, bind_fail]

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
  unfold Grep_matcherMatcherRegexCapturesError.new_captures matcher.RegexCaptures.new
  apply WP.spec_bind (h_locs.1 self.regex h_jit)
  intro cl hcl
  simp only [bind_ok]
  apply (WP.spec_ok _).mpr
  have hmeta := h_inv.2.2.2.2.2.2.1 self.regex
  have hcompat := hmeta.2.2.2.2.1
  have hlen_eq := h_inv.2.2.2.2.2.2.2.1 self.regex _ hcompat
  rw [hcl]
  exact ⟨rfl, hcompat, hmeta.2.2.2.2.2, hlen_eq, by rw [hlen_eq]; exact hmeta.1⟩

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
  unfold Grep_matcherMatcherRegexCapturesError.new_captures
  rw [h_locs.2 self.regex h_bad_jit, bind_fail]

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
  unfold Grep_matcherMatcherRegexCapturesError.capture_count
  apply WP.spec_mono (h_len.2 self.regex)
  intro n hn
  exact ⟨hn, by rw [hn]; exact h_len.1 self.regex⟩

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
  unfold Grep_matcherMatcherRegexCapturesError.capture_index
  apply WP.spec_bind (h_get self.names capName key h_name)
  intro o ho; rw [ho]
  exact h_copied core.marker.CopyUsize (mapView self.names key)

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
  unfold Grep_matcherMatcherRegexCapturesError.try_find_iter_loop.body
  apply WP.spec_bind (h_iter.2.2 iter)
  rintro ⟨o, iter1⟩ ho
  cases hst : v.iterStream iter with
  | done =>
    rw [hst] at ho
    rw [ho.1]
    exact (WP.spec_ok _).mpr rfl
  | err msg =>
    rw [hst] at ho
    rcases ho with ⟨pe, rfl, hmsg⟩
    simp only [core.result.Result.map_err,
      MatcherRegexMatcherRegexCapturesError.try_find_iter.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    have hme : (do
        let e ← error.Error.regex pcre2.error.Error.Insts.CoreErrorError pe
        ok (core.result.Result.Err e : core.result.Result Pcre2Match error.Error)) ⦃
        (r : core.result.Result Pcre2Match error.Error) =>
        r = .Err { kind := .Regex msg } ⦄ := by
      apply WP.spec_bind (pcre2_error_regex_spec v.errStr h_err_tostr pe)
      intro e he; rw [he, hmsg]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hme
    intro r hr; rw [hr]
    apply WP.spec_bind (try_branch_err ({ kind := .Regex msg } : error.Error))
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    have hfr : (do
        let mapped ← ok ({ kind := .Regex msg } : error.Error)
        ok (core.result.Result.Err mapped :
          core.result.Result (core.result.Result Unit E) error.Error)) ⦃
        (r1 : core.result.Result (core.result.Result Unit E) error.Error) =>
        r1 = .Err { kind := .Regex msg } ⦄ := by
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = { kind := .Regex msg })
        ({ kind := .Regex msg } : error.Error)).mpr rfl)
      intro mapped hm; rw [hm]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hfr
    intro r1 hr1; rw [hr1]
    exact (WP.spec_ok _).mpr rfl
  | matchCons sp rest =>
    rcases sp with ⟨s, e⟩
    rw [hst] at ho
    rcases ho with ⟨pm, rfl, hspan_pm, hiter1⟩
    simp only [core.result.Result.map_err]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = core.result.Result.Ok pm)
      (core.result.Result.Ok pm : core.result.Result Pcre2Match error.Error)).mpr rfl)
    intro r hr; rw [hr]
    apply WP.spec_bind (try_branch_ok pm)
    intro cf hcf; rw [hcf]
    apply WP.spec_bind (h_span.2.1 pm)
    intro i hi
    apply WP.spec_bind (h_span.2.2 pm)
    intro i1 hi1
    have hi_eq : i = s := by rw [hi, hspan_pm]
    have hi1_eq : i1 = e := by rw [hi1, hspan_pm]
    rw [hi_eq, hi1_eq]
    have hle : s.val ≤ e.val := by
      have hpm := h_span.1 pm
      rw [hspan_pm] at hpm
      exact hpm
    apply WP.spec_bind (h_match s e hle)
    intro m hm; rw [hm]
    apply WP.spec_bind (h_step s e rest hst)
    rintro ⟨r1, matched1⟩ hcb_eq
    dsimp only at hcb_eq ⊢
    cases hcb : cbFn matched (mkMatch s e) with
    | mk rExp stExp =>
      rw [hcb] at hcb_eq
      injection hcb_eq with hr1 hst1
      rw [hr1, hst1]
      cases rExp with
      | Ok b =>
        cases b with
        | true =>
          apply (WP.spec_ok _).mpr
          exact ⟨iter1, rfl, hiter1⟩
        | false =>
          exact (WP.spec_ok _).mpr rfl
      | Err err =>
        exact (WP.spec_ok _).mpr rfl

private theorem try_find_iter_loop_spec {F E RBase : Type}
    (fnInst : FnMut F ConsumerMatch (core.result.Result Bool E))
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
    (mkMatch : Usize → Usize → ConsumerMatch)
    (cbFn : F → ConsumerMatch → core.result.Result Bool E × F)
    (h_iter : Pcre2FindIterModel v Regex.find_iter pcre2MatchesNext)
    (h_span : Pcre2MatchSpanModel v.matchSpan Match.start Match.end)
    (h_err_tostr : Pcre2ErrToStringModel v.errStr pcre2ErrToString)
    (h_match : MatchNewModel mkMatch consumerMatchNew)
    (stream : Pcre2IterStream) :
    ∀ (iter : Pcre2Matches) (matched : F),
      v.iterStream iter = stream →
      Pcre2CallbackModel fnInst mkMatch cbFn stream matched →
      Grep_matcherMatcherRegexCapturesError.try_find_iter_loop fnInst iter matched ⦃
        (res : core.result.Result (core.result.Result Unit E) error.Error) =>
        let trace := pcre2TryFindIterTrace mkMatch cbFn stream matched
        match res with
        | .Ok (.Ok u) => u = () ∧ trace.status = .Ok (.Ok ())
        | .Ok (.Err e) => trace.status = .Ok (.Err e)
        | .Err err => trace.status = .Err err ⦄ := by
  induction stream with
  | done =>
    intro iter matched hst _
    unfold Grep_matcherMatcherRegexCapturesError.try_find_iter_loop
    rw [loop]
    have hbody := matcher.RegexMatcher.try_find_iter_loop_body_spec fnInst v mkMatch cbFn iter matched
      h_iter h_span h_err_tostr h_match (fun s e rest h => by rw [hst] at h; cases h)
    apply WP.spec_bind hbody
    intro cf hcf
    rw [hst] at hcf; rw [hcf]
    apply (WP.spec_ok _).mpr
    exact ⟨rfl, rfl⟩
  | err msg =>
    intro iter matched hst _
    unfold Grep_matcherMatcherRegexCapturesError.try_find_iter_loop
    rw [loop]
    have hbody := matcher.RegexMatcher.try_find_iter_loop_body_spec fnInst v mkMatch cbFn iter matched
      h_iter h_span h_err_tostr h_match (fun s e rest h => by rw [hst] at h; cases h)
    apply WP.spec_bind hbody
    intro cf hcf
    rw [hst] at hcf; rw [hcf]
    exact (WP.spec_ok _).mpr rfl
  | matchCons sp rest ih =>
    rcases sp with ⟨s, e⟩
    intro iter matched hst hcb
    unfold Grep_matcherMatcherRegexCapturesError.try_find_iter_loop
    rw [loop]
    have hmem_head : (matched, mkMatch s e) ∈ pcre2ReachableCalls mkMatch cbFn (.matchCons (s, e) rest) matched := by
      unfold pcre2ReachableCalls pcre2TryFindIterTrace
      cases cbFn matched (mkMatch s e) with
      | mk r f' =>
        cases r with
        | Ok b => cases b <;> simp
        | Err _ => simp
    have hbody := matcher.RegexMatcher.try_find_iter_loop_body_spec fnInst v mkMatch cbFn iter matched
      h_iter h_span h_err_tostr h_match (fun s' e' rest' h => by
        rw [hst] at h; injection h with hsp _; injection hsp with hs he; rw [← hs, ← he]
        exact hcb matched (mkMatch s e) hmem_head)
    apply WP.spec_bind hbody
    intro cf hcf
    rw [hst] at hcf
    dsimp only at hcf
    cases hcb_val : cbFn matched (mkMatch s e) with
    | mk rExp stExp =>
      rw [hcb_val] at hcf
      cases rExp with
      | Ok b =>
        cases b with
        | true =>
          rcases hcf with ⟨iter', rfl, hiter'⟩
          have hcb_rest : Pcre2CallbackModel fnInst mkMatch cbFn rest stExp := by
            intro st m hmem
            apply hcb st m
            unfold pcre2ReachableCalls at hmem ⊢
            unfold pcre2TryFindIterTrace
            rw [hcb_val]
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr hmem
          have hrec := ih iter' stExp hiter' hcb_rest
          unfold Grep_matcherMatcherRegexCapturesError.try_find_iter_loop at hrec
          apply WP.spec_mono hrec
          intro res hres
          unfold pcre2TryFindIterTrace
          rw [hcb_val]
          exact hres
        | false =>
          rw [hcf]
          apply (WP.spec_ok _).mpr
          unfold pcre2TryFindIterTrace; rw [hcb_val]
          exact ⟨rfl, rfl⟩
      | Err err =>
        rw [hcf]
        apply (WP.spec_ok _).mpr
        unfold pcre2TryFindIterTrace; rw [hcb_val]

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
  have _ := h_inv
  unfold Grep_matcherMatcherRegexCapturesError.try_find_iter
  apply WP.spec_bind (h_iter.1 self.regex haystack h_jit)
  intro iter hst
  exact try_find_iter_loop_spec fnInst v mkMatch cbFn h_iter h_span h_err_tostr h_match
    (v.regexFindIter self.regex haystack) iter matched hst h_cb

private def streamSpansOrdered : Pcre2IterStream → Prop
  | .done => True
  | .err _ => True
  | .matchCons (s, e) rest => s.val ≤ e.val ∧ streamSpansOrdered rest
private theorem iterStreamFromSearch_ordered
    (search : List U8 → Nat → core.result.Result (Option (Usize × Usize)) String)
    (hay : List U8)
    (h_ord : ∀ pos s e, pos ≤ hay.length → search hay pos = .Ok (some (s, e)) → s.val ≤ e.val) :
    ∀ fuel lastEnd lastMatch,
      streamSpansOrdered (pcre2IterStreamFromSearch.go search hay fuel lastEnd lastMatch) := by
  intro fuel
  induction fuel with
  | zero => intro _ _; trivial
  | succ fuel ih =>
    intro lastEnd lastMatch
    unfold pcre2IterStreamFromSearch.go
    by_cases hgt : lastEnd > hay.length
    · simp [hgt, streamSpansOrdered]
    · have hle : lastEnd ≤ hay.length := by scalar_tac
      simp only [hgt, ↓reduceIte]
      cases hsr : search hay lastEnd with
      | Err _ => trivial
      | Ok o =>
        cases o with
        | none => trivial
        | some p =>
          rcases p with ⟨s, e⟩
          have hse : s.val ≤ e.val := h_ord lastEnd s e hle hsr
          by_cases heq : s.val = e.val
          · simp only [heq, ↓reduceIte]
            by_cases hlm : lastMatch = some e.val
            · simp only [hlm, ↓reduceIte]
              exact ih (e.val + 1) (some e.val)
            · simp only [hlm, ↓reduceIte]
              exact ⟨hse, ih (e.val + 1) (some e.val)⟩
          · simp only [heq, ↓reduceIte]
            exact ⟨hse, ih e.val (some e.val)⟩
private theorem obs_cb_step_helper {F E : Type}
    (mkMatch : Usize → Usize → ConsumerMatch)
    (matchRange : ConsumerMatch → Usize × Usize)
    (cbFn : F → ConsumerMatch → core.result.Result Bool E × F)
    (h_range : ∀ s e : Usize, s.val ≤ e.val → matchRange (mkMatch s e) = (s, e))
    (budget : Nat) (stream : Pcre2IterStream) :
    streamSpansOrdered stream →
    ∀ (st : F) (idx : Nat) (log : List (Usize × Usize)),
      idx + (pcre2TryFindIterTrace mkMatch cbFn stream st).steps.length = budget →
      let obsFn : Pcre2TraceObserver F → ConsumerMatch →
          core.result.Result Bool (Option E × List (Usize × Usize) × F) × Pcre2TraceObserver F :=
        fun obs m =>
          let (r, st') := cbFn obs.state m
          let log' := obs.log ++ [matchRange m]
          let obs' : Pcre2TraceObserver F := { state := st', idx := obs.idx + 1, log := log' }
          match r with
          | .Ok true => (.Ok true, obs')
          | .Ok false => (.Err (none, log', st'), obs')
          | .Err e => (.Err (some e, log', st'), obs')
      let obsTrace := pcre2TryFindIterTrace mkMatch obsFn stream { state := st, idx := idx, log := log }
      let refTrace := pcre2TryFindIterTrace mkMatch cbFn stream st
      Pcre2CallbackModel (pcre2TraceObserverFnMut matchRange cbFn budget) mkMatch obsFn stream
        { state := st, idx := idx, log := log } ∧
      match obsTrace.status with
      | .Ok (.Ok ()) => refTrace.status = .Ok (.Ok ())
      | .Ok (.Err (none, l, st')) =>
        l = log ++ refTrace.delivered ∧ st' = refTrace.finalState ∧ refTrace.status = .Ok (.Ok ())
      | .Ok (.Err (some e, l, st')) =>
        l = log ++ refTrace.delivered ∧ st' = refTrace.finalState ∧ refTrace.status = .Ok (.Err e)
      | .Err err => refTrace.status = .Err err := by
  induction stream with
  | done =>
    intro _ st idx log _
    refine ⟨?_, rfl⟩
    intro _ _ hmem
    unfold pcre2ReachableCalls pcre2TryFindIterTrace at hmem; cases hmem
  | err msg =>
    intro _ st idx log _
    refine ⟨?_, rfl⟩
    intro _ _ hmem
    unfold pcre2ReachableCalls pcre2TryFindIterTrace at hmem; cases hmem
  | matchCons sp rest ih =>
    rcases sp with ⟨s, e⟩
    intro ⟨hse, hrest_ord⟩ st idx log hbud
    have hlt_bud : ¬ idx ≥ budget := by
      unfold pcre2TryFindIterTrace at hbud
      cases hcb0 : cbFn st (mkMatch s e) with
      | mk r _ =>
        rw [hcb0] at hbud
        cases r with
        | Ok b =>
          cases b with
          | true => simp only [List.length_cons] at hbud; scalar_tac
          | false => simp only [List.length_cons, List.length_nil] at hbud; scalar_tac
        | Err _ => simp only [List.length_cons, List.length_nil] at hbud; scalar_tac
    cases hcb : cbFn st (mkMatch s e) with
    | mk r st' =>
      cases r with
      | Ok b =>
        cases b with
        | true =>
          have hbud_rest : (idx + 1) + (pcre2TryFindIterTrace mkMatch cbFn rest st').steps.length = budget := by
            unfold pcre2TryFindIterTrace at hbud
            rw [hcb] at hbud
            simp only [List.length_cons] at hbud
            scalar_tac
          have hrec := ih hrest_ord st' (idx + 1) (log ++ [(s, e)]) hbud_rest
          rcases hrec with ⟨hcb_rest, hst_rest⟩
          refine ⟨?_, ?_⟩
          · intro st0 m0 hmem
            unfold pcre2ReachableCalls pcre2TryFindIterTrace at hmem
            dsimp only at hmem
            rw [hcb] at hmem
            simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with heq | htail
            · injection heq with hst0 hm0
              rw [hst0, hm0]
              unfold pcre2TraceObserverFnMut
              simp only [hlt_bud, ↓reduceIte, hcb, WP.spec_ok]
            · rw [h_range s e hse] at htail
              exact hcb_rest st0 m0 htail
          · dsimp only at hst_rest ⊢
            unfold pcre2TryFindIterTrace
            dsimp only
            rw [hcb, h_range s e hse]
            cases hst_obs : (pcre2TryFindIterTrace mkMatch _ rest _).status with
            | Ok r0 =>
              rw [hst_obs] at hst_rest
              cases r0 with
              | Ok u => cases u; exact hst_rest
              | Err p =>
                rcases p with ⟨e?, l, sf⟩
                cases e? with
                | none =>
                  rcases hst_rest with ⟨hl, hsf, hstat⟩
                  refine ⟨?_, hsf, hstat⟩
                  unfold Pcre2IterTrace.delivered at hl ⊢
                  simp only [List.map_cons, List.append_assoc, List.singleton_append] at hl ⊢
                  exact hl
                | some e0 =>
                  rcases hst_rest with ⟨hl, hsf, hstat⟩
                  refine ⟨?_, hsf, hstat⟩
                  unfold Pcre2IterTrace.delivered at hl ⊢
                  simp only [List.map_cons, List.append_assoc, List.singleton_append] at hl ⊢
                  exact hl
            | Err err =>
              rw [hst_obs] at hst_rest; exact hst_rest
        | false =>
          refine ⟨?_, ?_⟩
          · intro st0 m0 hmem
            unfold pcre2ReachableCalls pcre2TryFindIterTrace at hmem
            dsimp only at hmem
            rw [hcb] at hmem
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hmem
            injection hmem with hst0 hm0
            rw [hst0, hm0]
            unfold pcre2TraceObserverFnMut
            simp only [hlt_bud, ↓reduceIte, hcb, WP.spec_ok]
          · unfold pcre2TryFindIterTrace Pcre2IterTrace.delivered
            dsimp only
            rw [hcb, h_range s e hse]
            exact ⟨rfl, rfl, rfl⟩
      | Err err =>
        refine ⟨?_, ?_⟩
        · intro st0 m0 hmem
          unfold pcre2ReachableCalls pcre2TryFindIterTrace at hmem
          dsimp only at hmem
          rw [hcb] at hmem
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hmem
          injection hmem with hst0 hm0
          rw [hst0, hm0]
          unfold pcre2TraceObserverFnMut
          simp only [hlt_bud, ↓reduceIte, hcb, WP.spec_ok]
        · unfold pcre2TryFindIterTrace Pcre2IterTrace.delivered
          dsimp only
          rw [hcb, h_range s e hse]
          exact ⟨rfl, rfl, rfl⟩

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
  dsimp only
  have hord : streamSpansOrdered (v.regexFindIter self.regex haystack) := by
    rw [h_inv.2.2.2.2.2.2.2.2.2.2.2.1 self.regex haystack]
    unfold pcre2IterStreamFromSearch
    apply iterStreamFromSearch_ordered (v.regexSearchAt self.regex) haystack.val
    intro pos s e hle hsr
    exact (h_inv.2.2.2.2.2.1 self.regex haystack.val pos s e hle hsr).2.1
  have hlen_deliv : (pcre2TryFindIterTrace mkMatch cbFn (v.regexFindIter self.regex haystack) matched).delivered.length =
      (pcre2TryFindIterTrace mkMatch cbFn (v.regexFindIter self.regex haystack) matched).steps.length := by
    unfold Pcre2IterTrace.delivered; simp
  have hhelper := obs_cb_step_helper mkMatch matchRange cbFn h_match.1
    (pcre2TryFindIterTrace mkMatch cbFn (v.regexFindIter self.regex haystack) matched).delivered.length
    (v.regexFindIter self.regex haystack) hord matched 0 [] (by scalar_tac)
  rcases hhelper with ⟨hcb_obs, hst_obs⟩
  have hspec := matcher.RegexMatcher.try_find_iter_spec
    (pcre2TraceObserverFnMut matchRange cbFn
      (pcre2TryFindIterTrace mkMatch cbFn (v.regexFindIter self.regex haystack) matched).delivered.length)
    v mkMatch
    (fun obs m =>
      let (r, st') := cbFn obs.state m
      let log' := obs.log ++ [matchRange m]
      let obs' : Pcre2TraceObserver F := { state := st', idx := obs.idx + 1, log := log' }
      match r with
      | .Ok true => (.Ok true, obs')
      | .Ok false => (.Err (none, log', st'), obs')
      | .Err e => (.Err (some e, log', st'), obs'))
    self haystack { state := matched, idx := 0, log := [] }
    h_jit h_inv h_iter h_span h_err_tostr h_match.2 hcb_obs
  apply WP.spec_mono hspec
  intro res hres
  cases res with
  | Err err =>
    rw [hres] at hst_obs; exact hst_obs
  | Ok inner =>
    cases inner with
    | Ok u =>
      rcases hres with ⟨hu, hstat⟩
      rw [hstat] at hst_obs
      exact ⟨hu, hst_obs⟩
    | Err p =>
      rcases p with ⟨e?, log, st'⟩
      rw [hres] at hst_obs
      cases e? with
      | none => simpa using hst_obs
      | some e0 => simpa using hst_obs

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
  unfold Grep_matcherMatcherRegexCapturesError.try_find_iter
  rw [h_iter.2.1 self.regex haystack h_bad_jit, bind_fail]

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
  unfold Grep_matcherMatcherRegexCapturesError.captures_at
  apply WP.spec_bind (h_read.1 self.regex caps.locs haystack pos h_pos h_compat)
  rintro ⟨r, cl⟩ hpair
  dsimp only
  have hpost := h_inv.2.2.2.2.2.2.2.2.2.2.2.2 self.regex caps.locs haystack pos h_pos h_compat
  rw [← hpair] at hpost
  rcases hpost with ⟨hcompat', hmatch_post⟩
  have hcl_eq : cl = (v.regexCapturesReadAt self.regex caps.locs haystack pos).2 := by
    rw [← hpair]
  have hr_eq : r = (v.regexCapturesReadAt self.regex caps.locs haystack pos).1 := by
    rw [← hpair]
  cases r with
  | Err pe =>
    simp only [core.result.Result.map_err,
      MatcherRegexMatcherRegexCapturesError.captures_at.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    have hme : (do
        let e ← error.Error.regex pcre2.error.Error.Insts.CoreErrorError pe
        ok (core.result.Result.Err e : core.result.Result (Option Pcre2Match) error.Error)) ⦃
        (r1 : core.result.Result (Option Pcre2Match) error.Error) =>
        r1 = .Err { kind := .Regex (v.errStr pe) } ⦄ := by
      apply WP.spec_bind (pcre2_error_regex_spec v.errStr h_err_tostr pe)
      intro e he; rw [he]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hme
    intro r1 hr1; rw [hr1]
    apply WP.spec_bind (try_branch_err ({ kind := .Regex (v.errStr pe) } : error.Error))
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    have hfr : (do
        let mapped ← ok ({ kind := .Regex (v.errStr pe) } : error.Error)
        ok (core.result.Result.Err mapped : core.result.Result Bool error.Error)) ⦃
        (r2 : core.result.Result Bool error.Error) =>
        r2 = .Err { kind := .Regex (v.errStr pe) } ⦄ := by
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = { kind := .Regex (v.errStr pe) })
        ({ kind := .Regex (v.errStr pe) } : error.Error)).mpr rfl)
      intro mapped hm; rw [hm]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hfr
    intro r2 hr2; rw [hr2]
    apply (WP.spec_ok _).mpr
    exact ⟨by rw [hcl_eq], hcompat', pe, hr_eq.symm, rfl, h_inv.2.2.2.1 pe⟩
  | Ok o =>
    simp only [core.result.Result.map_err]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = core.result.Result.Ok o)
      (core.result.Result.Ok o : core.result.Result (Option Pcre2Match) error.Error)).mpr rfl)
    intro r1 hr1; rw [hr1]
    apply WP.spec_bind (try_branch_ok o)
    intro cf hcf; rw [hcf]
    cases o with
    | none =>
      apply (WP.spec_ok _).mpr
      exact ⟨by rw [hcl_eq], hcompat', hr_eq.symm, hmatch_post⟩
    | some pm =>
      apply (WP.spec_ok _).mpr
      rcases hmatch_post with ⟨hs, h1, h2, h3, hpop, hg0, hgi, hgb⟩
      exact ⟨by rw [hcl_eq], hcompat', pm, hr_eq.symm, h1, h2, h3, hs, hpop, hg0, hgi, hgb⟩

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
  unfold Grep_matcherMatcherRegexCapturesError.captures_at
  rw [h_read.2 self.regex caps.locs haystack pos h_oob, bind_fail]

-- ============================================================================
-- `RegexCaptures` `Clone`, `Debug`, and `<RegexCaptures as Captures>`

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
  unfold matcher.RegexCaptures.Insts.CoreCloneClone.clone
  apply WP.spec_bind (h_clone self.locs)
  intro cl hcl
  apply (WP.spec_ok _).mpr
  exact hcl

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
  unfold matcher.RegexCaptures.Insts.CoreFmtDebug.fmt
    core.fmt.Formatter.debug_struct_field1_finish AeneasFmtStubPost
  simp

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
  unfold Grep_matcherCaptures.len
  exact h_len self.locs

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
  unfold Grep_matcherCaptures.get
  apply WP.spec_bind (h_get.2.2 self.locs i h_valid)
  intro o ho
  rcases ho with ⟨ho_eq, ho_oob, ho_le⟩
  cases o with
  | none =>
    simp only [core.option.Option.map]
    apply (WP.spec_ok _).mpr
    exact ⟨fun _ => rfl, ho_eq.symm⟩
  | some p =>
    rcases p with ⟨s, e⟩
    simp only [core.option.Option.map,
      CapturesRegexCaptures.get.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeMatch.call_once]
    apply WP.spec_bind (h_match.2 s e ho_le)
    intro gm hgm; rw [hgm]
    apply (WP.spec_ok _).mpr
    refine ⟨fun hge => ?_, ?_⟩
    · have := ho_oob hge; cases this
    · exact ⟨s, e, ho_eq.symm, ho_le, rfl, h_match.1 s e ho_le⟩

end grep_pcre2
