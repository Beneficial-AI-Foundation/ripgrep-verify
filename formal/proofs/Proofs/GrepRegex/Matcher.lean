import Aeneas
import Ripgrep.Extraction.GrepRegex.GrepRegex
import Specs.Defs.GrepRegex
import Proofs.GrepRegex.Error

/-!
# Matcher Specifications for `grep_regex` (`Proofs.GrepRegex.Matcher`)

Covers `RegexMatcherBuilder` construction and all 17 configuration setters,
compilation (`build_many`, `build`, `build_literals`, `new`,
`new_line_matcher`, plus the reachable non-ASCII `ban_byte` panic path),
`RegexCaptures`, and all 10 overridden `grep_matcher::Matcher` methods.
-/

open Aeneas Aeneas.Std Result
open grep_regex grep_regex.config grep_regex.error grep_regex.grep_matcher
open core.convert core.ops.function
open Specs.Defs.AeneasCommon
open Specs.Defs.GrepRegex

namespace grep_regex.matcher
open RegexMatcherBuilder.Insts
open RegexCaptures.Insts
open RegexMatcher.Insts

-- ============================================================================
-- RegexMatcherBuilder constructors and 17 configuration setters
-- ============================================================================

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h

private theorem ok_inj {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by
  have hspec : ok a ⦃ (x : α) => x = a ⦄ := by simp
  rw [h] at hspec
  exact (by simpa using hspec : b = a).symm

private theorem ofResult_ok {α : Type _} (x : α) : Option.ofResult (ok x) = some x := rfl

private theorem eq_ok_of_ofResult_eq_some {α : Type _} {m : Result α} {x : α}
    (h : Option.ofResult m = some x) : m = ok x := by
  cases hm : m with
  | ret y =>
    rw [hm] at h
    have hy : y = x := Option.some.inj h
    subst hy; rfl
  | vis e k => simp [hm, Option.ofResult] at h
  | div => simp [hm, Option.ofResult] at h

private theorem bind_eq_ok_iff {α β : Type _} {m : Result α} {k : α → Result β} {y : β}
    (h : (do let x ← m; k x) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, bind_ok] using h⟩
  | vis e k' =>
    have hspec : (do let x ← m; k x) ⦃ (z : β) => z = y ⦄ := by rw [h]; simp
    rw [hm] at hspec
    simp at hspec
  | div =>
    have hspec : (do let x ← m; k x) ⦃ (z : β) => z = y ⦄ := by rw [h]; simp
    rw [hm] at hspec
    simp at hspec

open alloc in
private abbrev emptyStringVec : alloc.vec.Vec String := vec.Vec.new String

open core in
private abbrev resMapErr := @result.Result.map_err

private abbrev coreOk {T E : Type _} (x : T) : CoreResult T E := .Ok x

open core in
open core.ops.function (FnOnce) in
private theorem optMap_none {T U F : Type _} (inst : FnOnce F T U) (f : F) :
    option.Option.map inst none f = ok none := rfl

open core in
open core.ops.function (FnOnce) in
private theorem optMap_some {T U F : Type _} (inst : FnOnce F T U) (x : T) (f : F) :
    option.Option.map inst (some x) f = (do let y ← inst.call_once f x; ok (some y)) := rfl

open Config in
private theorem config_default_spec :
    Insts.CoreDefaultDefault.default ⦃ (c : Config) => c = defaultRegexConfig ⦄ := by
  unfold Insts.CoreDefaultDefault.default
  have hnumbits : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨i, hi⟩
  have hi_eq : i = 1048576#usize := by
    apply UScalar.eq_of_val_eq
    have hlt : 1048576 < Usize.size := by scalar_tac
    have hiv : i.val = 1048576 % Usize.size := by simpa using hi
    rw [hiv, Nat.mod_eq_of_lt hlt]
    rfl
  rw [hi_eq]
  step as ⟨i1, hi1⟩
  have hi1_eq : i1 = 104857600#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  step as ⟨i2, hi2⟩
  have hi2_eq : i2 = 1048576000#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  rw [hi1_eq, hi2_eq]
  rfl

/-- **Spec theorem for `grep_regex::RegexMatcherBuilder::new`**

Creates a builder initialized with `defaultRegexConfig` (`unicode = true`,
`size_limit = 100 MiB`, `dfa_size_limit = 1000 MiB`, `nest_limit = 250`).
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.new_spec :
    RegexMatcherBuilder.new ⦃ (result : RegexMatcherBuilder) =>
      result.config = defaultRegexConfig ⦄ := by
  unfold RegexMatcherBuilder.new
  step with config_default_spec as ⟨c, hc⟩
  exact hc

/-- **Spec theorem for `<RegexMatcherBuilder as Default>::default`**

Returns the same default builder configuration as `RegexMatcherBuilder::new`.
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.default_spec :
    CoreDefaultDefault.default ⦃ (result : RegexMatcherBuilder) =>
      result.config = defaultRegexConfig ⦄ := by
  unfold CoreDefaultDefault.default
  exact RegexMatcherBuilder.new_spec

/-- **Spec theorem for `RegexMatcherBuilder::case_insensitive`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.case_insensitive_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_insensitive self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with case_insensitive := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.case_insensitive
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::case_smart`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.case_smart_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.case_smart self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with case_smart := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.case_smart
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::multi_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.multi_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.multi_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with multi_line := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.multi_line
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::dot_matches_new_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dot_matches_new_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.dot_matches_new_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with dot_matches_new_line := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.dot_matches_new_line
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::swap_greed`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.swap_greed_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.swap_greed self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with swap_greed := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.swap_greed
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::ignore_whitespace`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.ignore_whitespace_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.ignore_whitespace self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with ignore_whitespace := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.ignore_whitespace
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::unicode`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.unicode_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.unicode self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with unicode := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.unicode
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::octal`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.octal_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.octal self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with octal := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.octal
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with size_limit := bytes } res back ⦄ := by
  unfold RegexMatcherBuilder.size_limit
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::dfa_size_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.dfa_size_limit_spec
    (self : RegexMatcherBuilder) (bytes : Usize) :
    RegexMatcherBuilder.dfa_size_limit self bytes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with dfa_size_limit := bytes } res back ⦄ := by
  unfold RegexMatcherBuilder.dfa_size_limit
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::nest_limit`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.nest_limit_spec
    (self : RegexMatcherBuilder) (limit : U32) :
    RegexMatcherBuilder.nest_limit self limit
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with nest_limit := limit } res back ⦄ := by
  unfold RegexMatcherBuilder.nest_limit
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::line_terminator`**

Clears `line_terminator` to `none` with no external assumption when
`line_term = none`; sets `line_terminator:= some lt` via
`LineTerminator::byte b` (with `is_crlf = false` and `as_byte = b`) when
`line_term = some b`.
Claim: `conditional` on `h_lt` (vacuous when `line_term = none`; needs only
`LineTerminatorByteClause` when `line_term = some b`). -/
@[step]
theorem RegexMatcherBuilder.line_terminator_spec
    (self : RegexMatcherBuilder) (line_term : Option U8)
    (h_lt : ∀ b : U8, line_term = some b → LineTerminatorByteClause) :
    RegexMatcherBuilder.line_terminator self line_term
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        (match line_term with
          | none => res.config = { self.config with line_terminator := none }
          | some b =>
            ∃ lt : LineTerminator,
              LineTerminator.byte b = ok lt ∧
              lineTermIsCrlf lt = some false ∧
              lineTermByte lt = some b ∧
              res.config = { self.config with line_terminator := some lt }) ∧
        back = id ⦄ := by
  unfold RegexMatcherBuilder.line_terminator
  cases line_term with
  | none =>
    rw [optMap_none]
    simp
    rfl
  | some b =>
    have hbyte := h_lt b rfl b
    obtain ⟨lt, hlt_eq, h_crlf, h_asb⟩ := exists_ok_of_spec hbyte
    obtain ⟨c, hc_eq, hc_val⟩ := exists_ok_of_spec h_crlf
    obtain ⟨b', hb_eq, hb_val⟩ := exists_ok_of_spec h_asb
    subst hc_val; subst hb_val
    rw [optMap_some]
    change (do
      let o ← (do let y ← LineTerminator.byte b'; ok (some y))
      ok (({ config := { self.config with line_terminator := o } } : RegexMatcherBuilder),
        id)) ⦃ _ ⦄
    rw [hlt_eq]
    simp only [bind_ok, WP.spec_ok]
    refine ⟨⟨lt, hlt_eq, ?_, ?_, rfl⟩, rfl⟩
    · simp [lineTermIsCrlf, hc_eq, ofResult_ok]
    · simp [lineTermByte, hb_eq, ofResult_ok]

/-- **Spec theorem for `RegexMatcherBuilder::ban_byte`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.ban_byte_spec
    (self : RegexMatcherBuilder) (byte : Option U8) :
    RegexMatcherBuilder.ban_byte self byte
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with ban := byte } res back ⦄ := by
  unfold RegexMatcherBuilder.ban_byte
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::crlf`**

Clears `crlf = false` and `line_terminator = none` with no external assumption
when `yes = false`; sets `crlf = true` and `line_terminator = some lt` via
`LineTerminator::crlf` (with `is_crlf = true` and `as_byte = 10`) when
`yes = true`.
Claim: `conditional` on `h_lt` (vacuous when `yes = false`; needs only
`LineTerminatorCrlfClause` when `yes = true`). -/
@[step]
theorem RegexMatcherBuilder.crlf_spec
    (self : RegexMatcherBuilder) (yes : Bool)
    (h_lt : yes = true → LineTerminatorCrlfClause) :
    RegexMatcherBuilder.crlf self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        (if yes then
          ∃ lt : LineTerminator,
            LineTerminator.crlf = ok lt ∧
            lineTermIsCrlf lt = some true ∧
            lineTermByte lt = some 10#u8 ∧
            res.config =
              { self.config with line_terminator := some lt, crlf := true }
        else
          res.config =
            { self.config with line_terminator := none, crlf := false }) ∧
        back = id ⦄ := by
  unfold RegexMatcherBuilder.crlf
  cases yes with
  | false =>
    simp
    rfl
  | true =>
    simp only [↓reduceIte]
    obtain ⟨lt, hlt_eq, h_crlf, h_asb⟩ := exists_ok_of_spec (h_lt rfl)
    obtain ⟨c, hc_eq, hc_val⟩ := exists_ok_of_spec h_crlf
    obtain ⟨b', hb_eq, hb_val⟩ := exists_ok_of_spec h_asb
    subst hc_val; subst hb_val
    rw [hlt_eq, bind_ok]
    simp only [WP.spec_ok]
    refine ⟨⟨lt, rfl, ?_, ?_, rfl⟩, rfl⟩
    · simp [lineTermIsCrlf, hc_eq, ofResult_ok]
    · simp [lineTermByte, hb_eq, ofResult_ok]

/-- **Spec theorem for `RegexMatcherBuilder::word`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.word_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.word self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with word := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.word
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::fixed_strings`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.fixed_strings_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.fixed_strings self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with fixed_strings := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.fixed_strings
  simp [regexSetterPost, builderSetterPost]
  rfl

/-- **Spec theorem for `RegexMatcherBuilder::whole_line`**
Claim: `exact`. -/
@[step]
theorem RegexMatcherBuilder.whole_line_spec
    (self : RegexMatcherBuilder) (yes : Bool) :
    RegexMatcherBuilder.whole_line self yes
      ⦃ (res : RegexMatcherBuilder)
        (back : RegexMatcherBuilder → RegexMatcherBuilder) =>
        regexSetterPost { self.config with whole_line := yes } res back ⦄ := by
  unfold RegexMatcherBuilder.whole_line
  simp [regexSetterPost, builderSetterPost]
  rfl

-- ============================================================================
-- RegexMatcherBuilder compilation & RegexMatcher constructors
-- ============================================================================

/-- **Spec theorem for `RegexMatcherBuilder::build_many`**

Compiles an alternation of stable UTF-8 patterns (`asRefStrStable` +
`patternsFitIsize`) under `self.config`. Requires ASCII `ban_byte` only when
the original-configuration parser+translator prefix actually reaches
`ban::check` (`reachesBanCheck`); direct literal paths and earlier parse or
translation errors return cleanly even with a non-ASCII `ban_byte`. On `Ok m`,
establishes `compiledMatcherSpec env` (binding `m.regex`, `m.fast_line_regex`,
`m.non_matching_bytes`, `m.config.line_terminator`, all non-terminator config
fields, and `regexMatcherInvariant env m`); on `Err e`, establishes
stage-ordered `compiledBuildErrorSpec`.

Formatting-erasure narrowing:
- Direct fixed-string literal compilation (`isFixedStringsPath = some true`)
  preserves exact literal byte sequences un-erased into `Hir::literal` /
  `Hir::alternation`.
- Parser-path compilation (`isFixedStringsPath = some false`) is narrowed to
  pinned Aeneas's erased `core.fmt.Arguments = Unit` model; preserving the
  pattern string across `format!("(?:{})",...)` and formatting the size-limit
  value in `Error::regex` remain source-level obligations outside Lean.

Documented upstream Rust behaviors & observer boundary:
- Case folding (`case_insensitive` / `case_smart`) forces the parser path and
  turns an empty pattern slice into `""` rather than an empty alternation.
- The direct literal fast path bypasses `ban_byte` and `line_terminator`
  validation when the terminator byte is absent from the literals, and does not
  check `ignore_whitespace` on ordinary patterns without regex metacharacters.
- API is delimited to stable, side-effect-free `AsRef<str>` conversions
  (`asRefStrStable`).
- Diagnostic log records emitted by `opaque-089`..`opaque-093` are unproved
  observer obligations outside the pure `Result Unit` Lean model.
Claim: `conditional`, `narrowed` (on `h_as_ref`, `h_cap`, `h_ban`, `h_deps`,
and parser-path formatting erasure). -/
@[step]
theorem RegexMatcherBuilder.build_many_spec (env : GrEnv) {P : Type _}
    (inst : AsRef P Str) (self : RegexMatcherBuilder) (patterns : Slice P)
    (viewOf : P → String)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_ban : reachesBanCheck inst self.config patterns →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcherBuilder.build_many inst self patterns
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m => compiledMatcherSpec env inst self.config patterns m
        | .Err e => compiledBuildErrorSpec inst self.config patterns e ⦄ := by
  -- Unprovable under frozen GrepRegexBuildDeps: regexMatcherInvariant clauses (2)-(4)
  -- require env.hirMatches semantics on Translator.translate, Hir constructors, classes,
  -- and literal.Seq that are unconstrained in frozen RegexSyntaxOpsContract.
  sorry

open Config in
private theorem config_clone_spec (cfg : Config)
    (h_ltq : LineTerminatorQueryClause) (h_core : GrepRegexCoreContract) :
    Insts.CoreCloneClone.clone cfg ⦃ (c : Config) => c = cfg ⦄ := by
  unfold Insts.CoreCloneClone.clone
  rcases h_core with ⟨_, hOptClone, _⟩
  have hLtOpt : grOptClone LineTerminator.Insts.CoreCloneClone cfg.line_terminator
      ⦃ (o : Option LineTerminator) => o = cfg.line_terminator ⦄ :=
    hOptClone LineTerminator.Insts.CoreCloneClone cfg.line_terminator (fun x _ => h_ltq.1 x)
  have hU8Opt : grOptClone core.clone.CloneU8 cfg.ban
      ⦃ (o : Option U8) => o = cfg.ban ⦄ :=
    hOptClone core.clone.CloneU8 cfg.ban (fun x _ => by simp)
  simp only [lift, bind_ok]
  step with hLtOpt as ⟨o, ho⟩
  step with hU8Opt as ⟨o1, ho1⟩
  subst ho; subst ho1
  rfl

private theorem new_loop1_body_done_or_cont {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (iter : GrSliceIter P) (alts : alloc.vec.Vec String)
    (cf : ControlFlow (GrSliceIter P × alloc.vec.Vec String) (Config × alloc.vec.Vec String))
    (h : ConfiguredHIR.new_loop1.body inst cfg iter alts = ok cf) :
    (∃ alts', cf = ControlFlow.done (cfg, alts')) ∨
    (∃ iter1 alts1, cf = ControlFlow.cont (iter1, alts1) ∧
      iter1.slice = iter.slice ∧ iter1.i = iter.i + 1 ∧ iter.i < iter.slice.length) := by
  unfold ConfiguredHIR.new_loop1.body at h
  rcases bind_eq_ok_iff h with ⟨⟨o, iter1⟩, hnext, hrest⟩
  open core.slice.iter in
  simp only [IteratorSliceIter.next] at hnext
  by_cases hlt : iter.i < iter.slice.len
  · simp only [hlt, ↓reduceDIte] at hnext
    have hp := ok_inj hnext
    have ho : o = some iter.slice[iter.i] := (congrArg Prod.fst hp).symm
    have hi1 : iter1 = { iter with i := iter.i + 1 } := (congrArg Prod.snd hp).symm
    subst ho; subst hi1
    by_cases hfs : cfg.fixed_strings = true
    · simp only [hfs, ↓reduceIte] at hrest
      rcases bind_eq_ok_iff hrest with ⟨s, _, hr1⟩
      rcases bind_eq_ok_iff hr1 with ⟨args, _, hr2⟩
      rcases bind_eq_ok_iff hr2 with ⟨a, _, hr3⟩
      rcases bind_eq_ok_iff hr3 with ⟨a1, _, hr4⟩
      rcases bind_eq_ok_iff hr4 with ⟨s1, _, hr5⟩
      rcases bind_eq_ok_iff hr5 with ⟨s2, _, hr6⟩
      rcases bind_eq_ok_iff hr6 with ⟨alts1, _, hr7⟩
      have hcf := ok_inj hr7
      exact Or.inr ⟨{ iter with i := iter.i + 1 }, alts1, hcf.symm, rfl, rfl,
        by simpa [Slice.len] using hlt⟩
    · simp only [hfs] at hrest
      rcases bind_eq_ok_iff hrest with ⟨args, _, hr1⟩
      rcases bind_eq_ok_iff hr1 with ⟨a, _, hr2⟩
      rcases bind_eq_ok_iff hr2 with ⟨a1, _, hr3⟩
      rcases bind_eq_ok_iff hr3 with ⟨s, _, hr4⟩
      rcases bind_eq_ok_iff hr4 with ⟨s1, _, hr5⟩
      rcases bind_eq_ok_iff hr5 with ⟨alts1, _, hr6⟩
      have hcf := ok_inj hr6
      exact Or.inr ⟨{ iter with i := iter.i + 1 }, alts1, hcf.symm, rfl, rfl,
        by simpa [Slice.len] using hlt⟩
  · simp only [hlt, ↓reduceDIte] at hnext
    have hp := ok_inj hnext
    have ho : o = none := (congrArg Prod.fst hp).symm
    subst ho
    exact Or.inl ⟨alts, (ok_inj hrest).symm⟩

private theorem new_loop1_fst_eq {P : Type _} (inst : AsRef P Str) (cfg : Config) :
    ∀ (n : Nat) (iter : GrSliceIter P) (alts : alloc.vec.Vec String)
      (res : Config × alloc.vec.Vec String),
      iter.slice.length - iter.i ≤ n →
      ConfiguredHIR.new_loop1 inst iter cfg alts = ok res →
      res.1 = cfg
  | 0, iter, alts, res, hn, h => by
    unfold ConfiguredHIR.new_loop1 at h
    rw [loop.eq_def] at h
    dsimp only at h
    rcases bind_eq_ok_iff h with ⟨cf, hbody, hmatch⟩
    rcases new_loop1_body_done_or_cont inst cfg iter alts cf hbody with
      ⟨alts', rfl⟩ | ⟨iter1, alts1, rfl, _, _, hlt⟩
    · have hres := ok_inj hmatch
      rw [← hres]
    · scalar_tac
  | k + 1, iter, alts, res, hn, h => by
    unfold ConfiguredHIR.new_loop1 at h
    rw [loop.eq_def] at h
    dsimp only at h
    rcases bind_eq_ok_iff h with ⟨cf, hbody, hmatch⟩
    rcases new_loop1_body_done_or_cont inst cfg iter alts cf hbody with
      ⟨alts', rfl⟩ | ⟨iter1, alts1, rfl, hsl, hi1, hlt⟩
    · have hres := ok_inj hmatch
      rw [← hres]
    · have hle : iter1.slice.length - iter1.i ≤ k := by rw [hsl, hi1]; scalar_tac
      exact new_loop1_fst_eq inst cfg k iter1 alts1 res hle hmatch

open core.ops.control_flow in
open core.result.Result.Insts in
private theorem try_branch_ok {T E : Type _} (x : T) :
    CoreOpsTry.branch (.Ok x : CoreResult T E) = ok (ControlFlow.Continue x) := rfl

open core.result.Result.Insts in
private theorem from_residual_ne_ok {T E : Type _} (res : CoreResult Never E) (x : T)
    (h : CoreOpsTry_traitFromResidualResult.from_residual T (FromSame E) res = ok (.Ok x)) :
    False := by
  cases res with
  | Ok n => cases n
  | Err e =>
    unfold CoreOpsTry_traitFromResidualResult.from_residual at h
    simp only [bind_tc_ok] at h
    cases ok_inj h

/-- **Panic path for `RegexMatcherBuilder::build_many` (non-ASCII `ban_byte`)**

When `ban_byte(Some(b))` has `isAsciiByte b = false` AND the original
configuration reaches `ban::check` (`reachesBanCheck`, keeping
`self.config.line_terminator` intact so earlier parse/translate failures do not
satisfy `h_reach`), `ban::check` panics via `assert!(byte.is_ascii)`.
Requires only the minimal prefix dependency bundle `GrepRegexPrefixDeps env`.
Claim: `conditional`, `narrowed` (on `h_ban`, `h_non_ascii`, `h_reach`,
`h_as_ref`, `h_cap`, `h_prefix`, and parser-path formatting erasure). -/
theorem RegexMatcherBuilder.build_many_non_ascii_ban_panic (env : GrEnv)
    {P : Type _} (inst : AsRef P Str) (self : RegexMatcherBuilder)
    (patterns : Slice P) (viewOf : P → String) (b : U8)
    (h_ban : self.config.ban = some b)
    (h_non_ascii : isAsciiByte b = false)
    (h_reach : reachesBanCheck inst self.config patterns)
    (h_as_ref : asRefStrStable inst patterns viewOf)
    (h_cap : patternsFitIsize (patterns.val.map viewOf))
    (h_prefix : GrepRegexPrefixDeps env) :
    RegexMatcherBuilder.build_many inst self patterns = fail .assertionFailure := by
  have _ := h_as_ref; have _ := h_cap
  rcases h_reach with ⟨hfixed, hir, hpref⟩
  have hfixed_eq : Config.is_fixed_strings inst self.config patterns = ok false :=
    eq_ok_of_ofResult_eq_some hfixed
  have hclone_spec := config_clone_spec self.config h_prefix.1 h_prefix.2.2.1
  obtain ⟨cfgC, hclone_eq, hcfgC⟩ := exists_ok_of_spec hclone_spec
  subst hcfgC
  unfold hirParseTranslatePrefix at hpref
  rcases bind_eq_ok_iff hpref with ⟨iter, hiter, hp1⟩
  rcases bind_eq_ok_iff hp1 with ⟨⟨cfg1, alts⟩, hloop1, hp2⟩
  have hcfg1 : cfg1 = self.config :=
    new_loop1_fst_eq inst self.config (iter.slice.length - iter.i) iter
      emptyStringVec (cfg1, alts) (Nat.le_refl _) hloop1
  rcases bind_eq_ok_iff hp2 with ⟨pattern, hjoin, hp3⟩
  rcases bind_eq_ok_iff hp3 with ⟨pb, hpb, hp4⟩
  rcases bind_eq_ok_iff hp4 with ⟨⟨pb1, nest_b⟩, hnest, hp5⟩
  rcases bind_eq_ok_iff hp5 with ⟨⟨pb3, oct_b⟩, hoct, hp6⟩
  rcases bind_eq_ok_iff hp6 with ⟨⟨pb5, ws_b⟩, hws, hp7⟩
  rcases bind_eq_ok_iff hp7 with ⟨p, hpbuild, hp8⟩
  rcases bind_eq_ok_iff hp8 with ⟨s1, hs1, hp9⟩
  rcases bind_eq_ok_iff hp9 with ⟨⟨r, p'⟩, hparse, hp10⟩
  rcases bind_eq_ok_iff hp10 with ⟨r1, hmap1, hp11⟩
  cases r1 with
  | Err e =>
    have hcontra := ok_inj hp11
    cases hcontra
  | Ok val =>
    rcases bind_eq_ok_iff hp11 with ⟨analysis, hana, hp12⟩
    rcases bind_eq_ok_iff hp12 with ⟨tb, htb, hp13⟩
    rcases bind_eq_ok_iff hp13 with ⟨⟨tb1, u8_b⟩, hu8, hp14⟩
    rcases bind_eq_ok_iff hp14 with ⟨ci, hci, hp15⟩
    rcases bind_eq_ok_iff hp15 with ⟨⟨tb3, ci_b⟩, hci_set, hp16⟩
    rcases bind_eq_ok_iff hp16 with ⟨⟨tb5, ml_b⟩, hml, hp17⟩
    rcases bind_eq_ok_iff hp17 with ⟨⟨tb7, dot_b⟩, hdot, hp18⟩
    rcases bind_eq_ok_iff hp18 with ⟨⟨tb9, crlf_b⟩, hcrlf, hp19⟩
    rcases bind_eq_ok_iff hp19 with ⟨⟨tb11, sg_b⟩, hsg, hp20⟩
    rcases bind_eq_ok_iff hp20 with ⟨⟨tb13, uni_b⟩, huni, hp21⟩
    rcases bind_eq_ok_iff hp21 with ⟨t, htbuild, hp22⟩
    rcases bind_eq_ok_iff hp22 with ⟨⟨r2, t'⟩, htrans, hmap2⟩
    have hAscii := h_prefix.2.2.1.1 b
    obtain ⟨ab, hab_eq, hab_val⟩ := exists_ok_of_spec hAscii
    have hab_false : ab = false := by rw [hab_val, h_non_ascii]
    subst hab_false
    have hChirPanic : ConfiguredHIR.new inst self.config patterns = fail .assertionFailure := by
      unfold ConfiguredHIR.new
      rw [hfixed_eq, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hiter, bind_ok, hloop1, bind_ok]
      unfold grSliceJoin at hjoin
      unfold grParserNew at hpb
      unfold grStrDeref at hs1
      unfold grAstErrMap at hmap1
      unfold grTransNew at htb
      change resMapErr (grHirErrMap inst) r2 () = ok (coreOk hir) at hmap2
      unfold resMapErr grHirErrMap at hmap2
      change ((do let pattern ← _; _) : Result _) = _
      rw [hjoin, bind_ok, hpb, bind_ok, hnest, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [hoct, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [hws, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [hpbuild, bind_ok, hs1, bind_ok, hparse, bind_ok]
      change ((do let r1 ← _; _) : Result _) = _
      rw [hmap1, bind_ok, try_branch_ok, bind_ok]
      dsimp only
      rw [hana, bind_ok, htb, bind_ok, hu8, bind_ok]
      change ((do let b1 ← _; _) : Result _) = _
      rw [hci, bind_ok, hci_set, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [hml, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [hdot, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [hcrlf, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [hsg, bind_ok]
      change ((do let p ← _; _) : Result _) = _
      rw [huni, bind_ok]
      change ((do let t ← _; _) : Result _) = _
      rw [htbuild, bind_ok, htrans, bind_ok]
      change ((do let r3 ← _; _) : Result _) = _
      rw [hmap2, bind_ok, try_branch_ok, bind_ok]
      dsimp only
      rw [hcfg1, h_ban]
      dsimp only
      unfold ban.check
      unfold grU8IsAscii at hab_eq
      rw [hab_eq, bind_ok]
      simp [massert, bind_fail]
    unfold RegexMatcherBuilder.build_many Config.build_many
    rw [hclone_eq, bind_ok, hChirPanic, bind_fail]

open Str.Insts in
private theorem singleton_asRef_stable (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_shared : GrepRegexShared0TContract) (h_str : GrepRegexStrContract) :
    asRefStrStable singletonStrAsRef (singletonStrSlice pattern) (fun _ => patStr) := by
  intro x hx
  have hval : (singletonStrSlice pattern).val = [pattern] := by
    simp [singletonStrSlice, Array.to_slice, Array.make]
  rw [hval, List.mem_singleton] at hx
  rw [hx]
  have h1 : CoreConvertAsRefStr.as_ref pattern ⦃ (r : Str) => ValidUtf8 r patStr ⦄ :=
    WP.spec_mono (h_str pattern) (fun r hr => by rw [hr]; exact h_utf8)
  exact h_shared CoreConvertAsRefStr pattern (fun r => ValidUtf8 r patStr) h1

/-- **Spec theorem for `RegexMatcherBuilder::build`**

Compiles a single valid UTF-8 `pattern` by wrapping it into
`singletonStrSlice pattern` and calling `build_many` with `singletonStrAsRef`,
establishing the same unified `compiledMatcherSpec env` /
`compiledBuildErrorSpec` postcondition as `build_many_spec`.
Formatting-erasure narrowing applies on the parser path.
Claim: `conditional`, `narrowed` (on `h_utf8`, `h_cap`, `h_ban`, `h_deps`, and
parser-path formatting erasure). -/
@[step]
theorem RegexMatcherBuilder.build_spec (env : GrEnv)
    (self : RegexMatcherBuilder) (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_ban : reachesBanCheck singletonStrAsRef self.config (singletonStrSlice pattern) →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcherBuilder.build self pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m =>
          compiledMatcherSpec env singletonStrAsRef self.config (singletonStrSlice pattern) m
        | .Err e =>
          compiledBuildErrorSpec singletonStrAsRef self.config (singletonStrSlice pattern) e ⦄ := by
  unfold RegexMatcherBuilder.build
  simp only [lift, bind_ok]
  have h_shared : GrepRegexShared0TContract := h_deps.2.2.2.2.2.2.1
  have h_str : GrepRegexStrContract := h_deps.2.2.2.2.2.2.2.1
  have h_as_ref := singleton_asRef_stable pattern patStr h_utf8 h_shared h_str
  have h_map : (singletonStrSlice pattern).val.map (fun _ => patStr) = [patStr] := by
    simp [singletonStrSlice, Array.to_slice, Array.make]
  have h_cap' : patternsFitIsize ((singletonStrSlice pattern).val.map (fun _ => patStr)) := by
    rw [h_map]; exact h_cap
  exact RegexMatcherBuilder.build_many_spec env singletonStrAsRef self (singletonStrSlice pattern)
    (fun _ => patStr) h_as_ref h_cap' h_ban h_deps

/-- **Spec theorem for `RegexMatcherBuilder::build_literals`**

Delegates directly to `RegexMatcherBuilder::build_many` under `self.config`
(preserving incoming `self.config.fixed_strings` verbatim without setting it to
`true`). Formatting-erasure narrowing applies on the parser
path.
Claim: `conditional`, `narrowed` (on `h_as_ref`, `h_cap`, `h_ban`, `h_deps`,
and parser-path formatting erasure). -/
@[step]
theorem RegexMatcherBuilder.build_literals_spec (env : GrEnv) {B : Type _}
    (inst : AsRef B Str) (self : RegexMatcherBuilder) (literals : Slice B)
    (viewOf : B → String)
    (h_as_ref : asRefStrStable inst literals viewOf)
    (h_cap : patternsFitIsize (literals.val.map viewOf))
    (h_ban : reachesBanCheck inst self.config literals →
      ∀ b : U8, self.config.ban = some b → isAsciiByte b = true)
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcherBuilder.build_literals inst self literals
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m => compiledMatcherSpec env inst self.config literals m
        | .Err e => compiledBuildErrorSpec inst self.config literals e ⦄ := by
  unfold RegexMatcherBuilder.build_literals
  exact RegexMatcherBuilder.build_many_spec env inst self literals viewOf
    h_as_ref h_cap h_ban h_deps

private theorem configuredHIR_new_cfg_eq {P : Type _} (inst : AsRef P Str)
    (cfg : Config) (patterns : Slice P) (chir0 : ConfiguredHIR)
    (h : ConfiguredHIR.new inst cfg patterns = ok (.Ok chir0)) :
    chir0.config = cfg := by
  unfold ConfiguredHIR.new at h
  rcases bind_eq_ok_iff h with ⟨b, _, h1⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at h1
    rcases bind_eq_ok_iff h1 with ⟨_, _, h2⟩
    rcases bind_eq_ok_iff h2 with ⟨_, _, h3⟩
    rcases bind_eq_ok_iff h3 with ⟨_, _, h4⟩
    rcases bind_eq_ok_iff h4 with ⟨_, _, h5⟩
    have hok := ok_inj h5
    cases hok
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rcases bind_eq_ok_iff h1 with ⟨iter, _, h2⟩
    rcases bind_eq_ok_iff h2 with ⟨⟨cfg1, alts⟩, hloop1, h3⟩
    have hcfg1 : cfg1 = cfg :=
      new_loop1_fst_eq inst cfg (iter.slice.length - iter.i) iter
        emptyStringVec (cfg1, alts) (Nat.le_refl _) hloop1
    rcases bind_eq_ok_iff h3 with ⟨_, _, h4⟩
    rcases bind_eq_ok_iff h4 with ⟨_, _, h5⟩
    rcases bind_eq_ok_iff h5 with ⟨⟨_, _⟩, _, h6⟩
    rcases bind_eq_ok_iff h6 with ⟨⟨_, _⟩, _, h7⟩
    rcases bind_eq_ok_iff h7 with ⟨⟨_, _⟩, _, h8⟩
    rcases bind_eq_ok_iff h8 with ⟨_, _, h9⟩
    rcases bind_eq_ok_iff h9 with ⟨_, _, h10⟩
    rcases bind_eq_ok_iff h10 with ⟨⟨_, _⟩, _, h11⟩
    rcases bind_eq_ok_iff h11 with ⟨r1, _, h12⟩
    rcases bind_eq_ok_iff h12 with ⟨cf, hbr, h13⟩
    cases cf with
    | Break res => exact False.elim (from_residual_ne_ok res chir0 h13)
    | Continue val =>
      rcases bind_eq_ok_iff h13 with ⟨_, _, h14⟩
      rcases bind_eq_ok_iff h14 with ⟨_, _, h15⟩
      rcases bind_eq_ok_iff h15 with ⟨⟨_, _⟩, _, h16⟩
      rcases bind_eq_ok_iff h16 with ⟨_, _, h17⟩
      rcases bind_eq_ok_iff h17 with ⟨⟨_, _⟩, _, h18⟩
      rcases bind_eq_ok_iff h18 with ⟨⟨_, _⟩, _, h19⟩
      rcases bind_eq_ok_iff h19 with ⟨⟨_, _⟩, _, h20⟩
      rcases bind_eq_ok_iff h20 with ⟨⟨_, _⟩, _, h21⟩
      rcases bind_eq_ok_iff h21 with ⟨⟨_, _⟩, _, h22⟩
      rcases bind_eq_ok_iff h22 with ⟨⟨_, _⟩, _, h23⟩
      rcases bind_eq_ok_iff h23 with ⟨_, _, h24⟩
      rcases bind_eq_ok_iff h24 with ⟨⟨_, _⟩, _, h25⟩
      rcases bind_eq_ok_iff h25 with ⟨_, _, h26⟩
      rcases bind_eq_ok_iff h26 with ⟨cf1, _, h27⟩
      cases cf1 with
      | Break res => exact False.elim (from_residual_ne_ok res chir0 h27)
      | Continue val1 =>
        cases hban : cfg1.ban with
        | none =>
          rw [hban] at h27
          cases hlt : cfg1.line_terminator with
          | none =>
            rw [hlt] at h27
            cases ok_inj h27
            exact hcfg1
          | some lt =>
            rw [hlt] at h27
            rcases bind_eq_ok_iff h27 with ⟨_, _, h28⟩
            rcases bind_eq_ok_iff h28 with ⟨cf2, _, h29⟩
            cases cf2 with
            | Break res => exact False.elim (from_residual_ne_ok res chir0 h29)
            | Continue val2 =>
              cases ok_inj h29
              exact hcfg1
        | some byte =>
          rw [hban] at h27
          rcases bind_eq_ok_iff h27 with ⟨_, _, h28⟩
          rcases bind_eq_ok_iff h28 with ⟨cf2, _, h29⟩
          cases cf2 with
          | Break res => exact False.elim (from_residual_ne_ok res chir0 h29)
          | Continue _ =>
            cases hlt : cfg1.line_terminator with
            | none =>
              rw [hlt] at h29
              cases ok_inj h29
              exact hcfg1
            | some lt =>
              rw [hlt] at h29
              rcases bind_eq_ok_iff h29 with ⟨_, _, h30⟩
              rcases bind_eq_ok_iff h30 with ⟨cf3, _, h31⟩
              cases cf3 with
              | Break res => exact False.elim (from_residual_ne_ok res chir0 h31)
              | Continue val2 =>
                cases ok_inj h31
                exact hcfg1

/-- **Spec theorem for `RegexMatcher::new`**

Compiles `pattern` with `defaultRegexConfig` (`ban = none`,
`line_terminator = none`): establishes the unified `compiledMatcherSpec env`
(plus `m.config.line_terminator = none`) on `Ok m`, and
`compiledBuildErrorSpec` with `ErrorKind.Regex _` only on `Err e`.
Formatting-erasure narrowing applies on the parser path.
Claim: `conditional`, `narrowed` (on `h_utf8`, `h_cap`, `h_deps`, and
parser-path formatting erasure). -/
@[step]
theorem RegexMatcher.new_spec (env : GrEnv) (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcher.new pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        match result with
        | .Ok m =>
          compiledMatcherSpec env singletonStrAsRef defaultRegexConfig
            (singletonStrSlice pattern) m ∧
          m.config.line_terminator = none
        | .Err e =>
          compiledBuildErrorSpec singletonStrAsRef defaultRegexConfig
            (singletonStrSlice pattern) e ∧
          match e.kind with
          | .Regex _ => True
          | _ => False ⦄ := by
  unfold RegexMatcher.new
  step with RegexMatcherBuilder.new_spec as ⟨rmb, hrmb⟩
  have h_ban : reachesBanCheck singletonStrAsRef rmb.config (singletonStrSlice pattern) →
      ∀ b : U8, rmb.config.ban = some b → isAsciiByte b = true := by
    intro _ b hb
    rw [hrmb] at hb
    simp [defaultRegexConfig] at hb
  step with RegexMatcherBuilder.build_spec env rmb pattern patStr h_utf8 h_cap h_ban h_deps
    as ⟨res, hres⟩
  rw [hrmb] at hres
  cases res with
  | Ok m =>
    refine ⟨hres, ?_⟩
    rcases hres with ⟨_, _, chir0, hchir0, chir, hchir, _, _, _, hlt⟩
    have hcfg0 : chir0.config = defaultRegexConfig :=
      configuredHIR_new_cfg_eq singletonStrAsRef defaultRegexConfig
        (singletonStrSlice pattern) chir0 hchir0
    have hwl : chir0.config.whole_line = false := by rw [hcfg0]; rfl
    have hwd : chir0.config.word = false := by rw [hcfg0]; rfl
    simp only [hwl, hwd, Bool.false_eq_true, ↓reduceIte] at hchir
    have hchireq : chir = chir0 := (ok_inj hchir).symm
    subst hchireq
    unfold ConfiguredHIR.line_terminator at hlt
    rcases bind_eq_ok_iff hlt with ⟨_, _, h1⟩
    rcases bind_eq_ok_iff h1 with ⟨_, _, h2⟩
    rcases bind_eq_ok_iff h2 with ⟨b, _, h3⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at h3
      exact (ok_inj h3).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h3
      have hterm := (ok_inj h3).symm
      rw [hterm, hcfg0]
      rfl
  | Err e =>
    refine ⟨hres, ?_⟩
    rcases hres with ⟨⟨fp, _, hval⟩, _⟩
    unfold regexBuildErrorValid at hval
    cases hkind : e.kind with
    | Regex _ => trivial
    | NotAllowed s =>
      rw [hkind] at hval
      rcases hval with ⟨_, lt, _, _, hlt, _⟩
      simp [defaultRegexConfig] at hlt
    | InvalidLineTerminator b =>
      rw [hkind] at hval
      rcases hval with ⟨_, _, lt, hlt, _⟩
      simp [defaultRegexConfig] at hlt
    | Banned b =>
      rw [hkind] at hval
      rcases hval with ⟨_, _, hb⟩
      simp [defaultRegexConfig] at hb

/-- **Spec theorem for `RegexMatcher::new_line_matcher`**

Compiles `pattern` with `lfLineTermConfig lt` where
`LineTerminator::byte 10#u8 = ok lt` (`is_crlf = false`, `as_byte = 10#u8`,
`ban = none`): establishes the unified `compiledMatcherSpec env` on `Ok m`, and
`compiledBuildErrorSpec` restricting `Err e` to `ErrorKind.Regex _` or
single-character `ErrorKind.NotAllowed "\n"`. Formatting-erasure narrowing
 applies on the parser path.
Claim: `conditional`, `narrowed` (on `h_utf8`, `h_cap`, `h_deps`, and
parser-path formatting erasure). -/
@[step]
theorem RegexMatcher.new_line_matcher_spec (env : GrEnv)
    (pattern : Str) (patStr : String)
    (h_utf8 : ValidUtf8 pattern patStr)
    (h_cap : patternsFitIsize [patStr])
    (h_deps : GrepRegexBuildDeps env) :
    RegexMatcher.new_line_matcher pattern
      ⦃ (result : CoreResult RegexMatcher error.Error) =>
        ∃ lt : LineTerminator,
          LineTerminator.byte 10#u8 = ok lt ∧
          lineTermIsCrlf lt = some false ∧
          lineTermByte lt = some 10#u8 ∧
          match result with
          | .Ok m =>
            compiledMatcherSpec env singletonStrAsRef (lfLineTermConfig lt)
              (singletonStrSlice pattern) m
          | .Err e =>
            compiledBuildErrorSpec singletonStrAsRef (lfLineTermConfig lt)
              (singletonStrSlice pattern) e ∧
            match e.kind with
            | .Regex _ => True
            | .NotAllowed s => s = String.singleton (Char.ofNat 10)
            | _ => False ⦄ := by
  unfold RegexMatcher.new_line_matcher
  step with RegexMatcherBuilder.new_spec as ⟨rmb, hrmb⟩
  step with RegexMatcherBuilder.line_terminator_spec rmb (some 10#u8) (fun _ _ => h_deps.1.1)
    as ⟨rmb1, _, hlt_info, _⟩
  rcases hlt_info with ⟨lt, hlt_eq, hcrlf, hbyte, hcfg1⟩
  have hcfg1' : rmb1.config = lfLineTermConfig lt := by
    rw [hcfg1, hrmb]; rfl
  have h_ban : reachesBanCheck singletonStrAsRef rmb1.config (singletonStrSlice pattern) →
      ∀ b : U8, rmb1.config.ban = some b → isAsciiByte b = true := by
    intro _ b hb
    rw [hcfg1'] at hb
    simp [lfLineTermConfig, defaultRegexConfig] at hb
  step with RegexMatcherBuilder.build_spec env rmb1 pattern patStr h_utf8 h_cap h_ban h_deps
    as ⟨res, hres⟩
  rw [hcfg1'] at hres
  refine ⟨lt, hlt_eq, hcrlf, hbyte, ?_⟩
  cases res with
  | Ok m => exact hres
  | Err e =>
    refine ⟨hres, ?_⟩
    rcases hres with ⟨⟨fp, _, hval⟩, _⟩
    unfold regexBuildErrorValid at hval
    cases hkind : e.kind with
    | Regex _ => trivial
    | NotAllowed s =>
      rw [hkind] at hval
      rcases hval with ⟨_, lt', crlfF, tb, hlt', hcrlf', htb', hpay⟩
      have hlt_same : lt' = lt := by
        simp [lfLineTermConfig] at hlt'; exact hlt'.symm
      subst hlt_same
      rw [hcrlf] at hcrlf'; have hcF : crlfF = false := Option.some.inj hcrlf'.symm
      rw [hbyte] at htb'; have htb10 : tb = 10#u8 := Option.some.inj htb'.symm
      subst hcF; subst htb10
      unfold validNotAllowedPayload at hpay
      exact hpay.2
    | InvalidLineTerminator b =>
      rw [hkind] at hval
      rcases hval with ⟨_, hna, lt', hlt', _, htb'⟩
      have hlt_same : lt' = lt := by
        simp [lfLineTermConfig] at hlt'; exact hlt'.symm
      subst hlt_same
      rw [hbyte] at htb'
      have hb10 : b = 10#u8 := Option.some.inj htb'.symm
      subst hb10
      simp [isAsciiByte] at hna
    | Banned b =>
      rw [hkind] at hval
      rcases hval with ⟨_, _, hb⟩
      simp [lfLineTermConfig, defaultRegexConfig] at hb

-- ============================================================================
-- RegexCaptures (`grep_matcher::Captures` impl)
-- ============================================================================

/-- **Spec theorem for `<RegexCaptures as Captures>::len`**

Returns the capture storage slot count `(env.schemaOf re).allGroupLen` (`≥ 1`,
which may exceed `Regex::captures_len` when HIR simplification leaves sparse
capture indices such as `(a){0}(?P<x>b)`), forwarding to
`Captures::group_info` and `GroupInfo::all_group_len`. Scoped strictly to full
capture buffers created for reachable wrapper regexes (`capsCompatible`).
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::group_info`, `GroupInfo::all_group_len`; assumed clause:
`AutoCapturesMetaClause env`). -/
@[step]
theorem RegexCaptures.len_spec (env : GrEnv) (re : MetaRegex)
    (self : RegexCaptures)
    (h_compat : capsCompatible env re self)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherCaptures.len self ⦃ (result : Usize) =>
      result.val = (env.schemaOf re).allGroupLen ∧
      capsGroupCount self.caps = some result ∧
      result.val ≥ 1 ⦄ := by
  unfold Grep_matcherCaptures.len
  have hInfo := h_meta.2.2 re self.caps h_compat.1 h_compat.2
  obtain ⟨gi, hgi_eq, hgi_len⟩ := exists_ok_of_spec hInfo
  obtain ⟨n, hn_eq, hn_val⟩ := exists_ok_of_spec hgi_len
  unfold capsGroupInfo at hgi_eq
  unfold groupInfoLen at hn_eq
  rw [hgi_eq, bind_ok, hn_eq]
  simp only [WP.spec_ok]
  refine ⟨hn_val, ?_, ?_⟩
  · simp [capsGroupCount, capsGroupInfo, groupInfoLen, hgi_eq, hn_eq, ofResult_ok]
  · have h1 := (env.schemaOf re).capturesLen_pos
    have h2 := (env.schemaOf re).capturesLen_le_all
    scalar_tac

/-- **Spec theorem for `<RegexCaptures as Captures>::get`**

Looks up capture slot `i` via `Captures::get_group` on a full capture buffer
compatible with reachable `re` and constructs `Match::new sp.start sp.end`
preserving observable endpoints via `env.matchView`; returns `none` for absent
or out-of-range indices (including sparse placeholder indices).
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`Captures::get_group`, `Match::new`; assumed clauses: `AutoCapturesGetClause env`,
`GrepMatchNewClause env`). -/
@[step]
theorem RegexCaptures.get_spec (env : GrEnv) (re : MetaRegex)
    (self : RegexCaptures) (i : Usize)
    (h_compat : capsCompatible env re self)
    (h_get : AutoCapturesGetClause env) (h_m : GrepMatchNewClause env) :
    Grep_matcherCaptures.get self i ⦃ (result : Option Match) =>
      match capsGroupSpan self.caps i, result with
      | none, none => True
      | some (lo, hi), some m =>
        matchEndpoints env m lo hi ∧ i.val < (env.schemaOf re).allGroupLen
      | _, _ => False ⦄ := by
  unfold Grep_matcherCaptures.get
  obtain ⟨o, ho_eq, ho_post⟩ := exists_ok_of_spec (h_get re self.caps i h_compat.1 h_compat.2)
  unfold capsGetGroup at ho_eq
  rw [ho_eq, bind_ok]
  cases o with
  | none =>
    rw [optMap_none]
    simp [capsGroupSpan, capsGetGroup, ho_eq, ofResult_ok]
  | some sp =>
    rcases ho_post with ⟨hle, hilt⟩
    rw [optMap_some]
    change (do let y ← Match.new sp.start sp.«end»; ok (some y)) ⦃ _ ⦄
    step with h_m sp.start sp.«end» hle as ⟨m, hm⟩
    simp only [capsGroupSpan, capsGetGroup, ho_eq, ofResult_ok]
    exact ⟨hm, hilt⟩

-- ============================================================================
-- RegexMatcher (`grep_matcher::Matcher` impl — all 10 overridden methods)
-- ============================================================================

private theorem makeSpanInput_decomp (haystack : Slice U8) (atPos : Usize)
    (h_at : ValidSearchStart haystack atPos) (h_span : AutoSpanClause) :
    ∃ i inp : AutoInput,
      makeInput haystack = ok i ∧
      spanInput i atPos (Slice.len haystack) = ok inp ∧
      makeSpanInput haystack atPos = ok inp := by
  obtain ⟨i, hi_eq, hi_ok, _⟩ := exists_ok_of_spec (h_span haystack h_at.1)
  obtain ⟨inp, hinp_eq, _⟩ := exists_ok_of_spec (hi_ok atPos h_at.2)
  refine ⟨i, inp, hi_eq, hinp_eq, ?_⟩
  unfold makeSpanInput
  rw [hi_eq, bind_ok, hinp_eq]

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_at`**

Searches `haystack[atPos..haystack.length]` on a valid search start
(`ValidSearchStart haystack atPos`: representable arbitrary byte slice with
`atPos ≤ len + 1`) via `makeSpanInput` and `Regex::find`, binding the result to
`env.firstMatch` and observable `matchEndpoints env m lo hi`. Completed searches
(`atPos = haystack.length + 1`) return `Ok none`; starts `> haystack.length + 1`
panic inside `Input::span`.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::find`, `Match::{start, end}`, `grep_matcher::Match::new`; assumed
clauses: `AutoFindClause env`, `GrepMatchNewClause env`). -/
@[step]
theorem RegexMatcher.find_at_spec (env : GrEnv) (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : ValidSearchStart haystack atPos)
    (h_find : AutoFindClause env) (h_m : GrepMatchNewClause env) :
    Grep_matcherMatcherRegexCapturesNoError.find_at self haystack atPos
      ⦃ (result : CoreResult (Option Match) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          (atPos.val = haystack.length + 1 → o = none) ∧
          match env.firstMatch self.regex haystack.val atPos.val, o with
          | none, none => regexFindSpan self.regex haystack atPos = none
          | some (loN, hiN), some m =>
            ∃ lo hi : Usize,
              lo.val = loN ∧ hi.val = hiN ∧
              regexFindSpan self.regex haystack atPos = some (lo, hi) ∧
              matchEndpoints env m lo hi ∧
              atPos.val ≤ lo.val ∧ hi.val ≤ haystack.length
          | _, _ => False ⦄ := by
  rcases h_find with ⟨h_span, h_coh, h_rf⟩
  rcases makeSpanInput_decomp haystack atPos h_at h_span with ⟨i0, inp, hi0_eq, hsp_eq, hinp_eq⟩
  have hinp_spec : makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ := by
    rw [hinp_eq]; simp
  obtain ⟨o, ho_eq, ho_post⟩ :=
    exists_ok_of_spec (h_rf self.regex haystack atPos h_at inp hinp_spec)
  have hcoh := h_coh self.regex haystack.val atPos.val
  unfold Grep_matcherMatcherRegexCapturesNoError.find_at
  unfold makeInput at hi0_eq
  unfold spanInput at hsp_eq
  unfold regexFind at ho_eq
  rw [hi0_eq, bind_ok]
  dsimp only
  rw [hsp_eq, bind_ok, ho_eq, bind_ok]
  cases hfm : env.firstMatch self.regex haystack.val atPos.val with
  | none =>
    rw [hfm] at ho_post
    cases o with
    | some _ => exact False.elim ho_post
    | none =>
      rw [optMap_none]
      simp only [bind_ok, WP.spec_ok]
      refine ⟨fun _ => trivial, ?_⟩
      simp [regexFindSpan, regexFind, hinp_eq, ho_eq, ofResult_ok]
  | some p =>
    rcases p with ⟨loN, hiN⟩
    rw [hfm] at ho_post
    cases o with
    | none => exact False.elim ho_post
    | some am =>
      rcases ho_post with ⟨lo, hi, hlo, hhi, hst, hen⟩
      obtain ⟨s, hs_eq, hs_val⟩ := exists_ok_of_spec hst
      obtain ⟨e, he_eq, he_val⟩ := exists_ok_of_spec hen
      rw [hs_val] at hs_eq
      rw [he_val] at he_eq
      have hbounds := hcoh.2.2.1 loN hiN hfm
      have hle : lo.val ≤ hi.val := by scalar_tac
      obtain ⟨m, hm_eq, hm⟩ := exists_ok_of_spec (h_m lo hi hle)
      rw [optMap_some]
      change (do
        let o ← (do
          let y ← (do let i ← am.start; let i1 ← am.«end»; Match.new i i1)
          ok (some y))
        ok (coreOk o : CoreResult (Option Match) NoError)) ⦃ _ ⦄
      unfold autoMatchStart at hs_eq
      unfold autoMatchEnd at he_eq
      rw [hs_eq, bind_ok, he_eq, bind_ok, hm_eq]
      simp only [bind_ok, WP.spec_ok]
      refine ⟨?_, ?_⟩
      · intro hcomp
        have hgt : atPos.val > haystack.val.length := by
          have : atPos.val = haystack.val.length + 1 := by simpa [Slice.length] using hcomp
          scalar_tac
        have hnone := (hcoh.1 hgt).1
        rw [hfm] at hnone
        cases hnone
      · refine ⟨lo, hi, hlo, hhi, ?_, hm, by scalar_tac,
          by simpa [Slice.length, hhi] using hbounds.2.2⟩
        simp [regexFindSpan, regexFind, autoMatchEndpoints, autoMatchStart, autoMatchEnd,
          hinp_eq, ho_eq, hs_eq, he_eq, ofResult_ok]

/-- **Spec theorem for `<RegexMatcher as Matcher>::new_captures`**

Allocates a fresh, empty full `RegexCaptures` buffer for reachable wrapper
`self.regex`, establishing `capsCompatible env self.regex rc`, `is_match = false`,
and all capture slots `none`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Regex::create_captures`; assumed clause: `AutoCapturesNewClause env`). -/
@[step]
theorem RegexMatcher.new_captures_spec (env : GrEnv) (self : RegexMatcher)
    (h_reach : env.reachableRegex self.regex)
    (h_new : AutoCapturesNewClause env) :
    Grep_matcherMatcherRegexCapturesNoError.new_captures self
      ⦃ (result : CoreResult RegexCaptures NoError) =>
        match result with
        | .Err _ => False
        | .Ok rc =>
          capsCompatible env self.regex rc ∧
          capsIsMatchView rc.caps = false ∧
          ∀ i : Usize, capsGroupSpan rc.caps i = none ⦄ := by
  unfold Grep_matcherMatcherRegexCapturesNoError.new_captures RegexCaptures.new
  step with h_new self.regex h_reach as ⟨c, hfull, hism, hget⟩
  refine ⟨⟨h_reach, hfull⟩, ?_, ?_⟩
  · obtain ⟨b, hb_eq, hb_val⟩ := exists_ok_of_spec hism
    subst hb_val
    simp [capsIsMatchView, hb_eq, ofResult_ok]
  · intro i
    obtain ⟨o, ho_eq, ho_val⟩ := exists_ok_of_spec (hget i)
    subst ho_val
    simp [capsGroupSpan, ho_eq, ofResult_ok]

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_count`**

Returns the reported capture count `(env.schemaOf self.regex).capturesLen`
(`≥ 1`), forwarding to `Regex::captures_len` (note: storage slot extent
`RegexCaptures::len` is `allGroupLen ≥ capturesLen` and may exceed
`capture_count` when HIR simplification leaves sparse indices).
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`Regex::captures_len`; assumed clause: `AutoCapturesMetaClause env`). -/
@[step]
theorem RegexMatcher.capture_count_spec (env : GrEnv) (self : RegexMatcher)
    (h_reach : env.reachableRegex self.regex)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherMatcherRegexCapturesNoError.capture_count self
      ⦃ (result : Usize) =>
        result.val = (env.schemaOf self.regex).capturesLen ∧
        regexGroupCount self.regex = some result ∧
        result.val ≥ 1 ⦄ := by
  unfold Grep_matcherMatcherRegexCapturesNoError.capture_count
  obtain ⟨n, hn_eq, hn_val⟩ := exists_ok_of_spec (h_meta.2.1 self.regex h_reach).1
  rw [hn_eq]
  simp only [WP.spec_ok]
  refine ⟨hn_val, ?_, ?_⟩
  · simp [regexGroupCount, regexCapturesLen, hn_eq, ofResult_ok]
  · have hpos := (env.schemaOf self.regex).capturesLen_pos
    scalar_tac

/-- **Spec theorem for `<RegexMatcher as Matcher>::capture_index`**

Looks up named capture group `groupName` in pattern `PatternID::ZERO`,
returning `regexGroupIndex self.regex groupName`, matching
`(env.schemaOf self.regex).namedIndex groupName.val`, and bounded strictly below
the storage extent `(env.schemaOf self.regex).allGroupLen` (accounting for
sparse group indices such as `(a){0}(?P<x>b)` where `"x"` has index `2` and
`capturesLen = 2 < allGroupLen = 3`).
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Regex::group_info`,
`PatternID::ZERO`, `GroupInfo::to_index`; assumed clause:
`AutoCapturesMetaClause env`). -/
@[step]
theorem RegexMatcher.capture_index_spec (env : GrEnv) (self : RegexMatcher)
    (groupName : Str)
    (h_reach : env.reachableRegex self.regex)
    (h_meta : AutoCapturesMetaClause env) :
    Grep_matcherMatcherRegexCapturesNoError.capture_index self groupName
      ⦃ (result : Option Usize) =>
        result = regexGroupIndex self.regex groupName ∧
        (match (env.schemaOf self.regex).namedIndex groupName.val, result with
         | none, none => True
         | some idxN, some idx =>
           idx.val = idxN ∧ idx.val < (env.schemaOf self.regex).allGroupLen
         | _, _ => False) ⦄ := by
  unfold Grep_matcherMatcherRegexCapturesNoError.capture_index
  obtain ⟨gi, hgi_eq, _, hgi_idx⟩ := exists_ok_of_spec (h_meta.2.1 self.regex h_reach).2
  obtain ⟨pid0, hpid_eq, _⟩ := exists_ok_of_spec h_meta.1
  have hpid_spec : patIdZero ⦃ (p0 : AutoPatID) => p0 = pid0 ⦄ := by rw [hpid_eq]; simp
  obtain ⟨o, ho_eq, ho_post⟩ := exists_ok_of_spec (hgi_idx pid0 groupName hpid_spec)
  unfold regexGroupInfo at hgi_eq
  unfold patIdZero at hpid_eq
  unfold groupInfoIndex at ho_eq
  rw [hgi_eq, bind_ok, hpid_eq, bind_ok, ho_eq]
  simp only [WP.spec_ok]
  refine ⟨?_, ?_⟩
  · simp [regexGroupIndex, regexGroupInfo, patIdZero, groupInfoIndex,
      hgi_eq, hpid_eq, ho_eq, ofResult_ok]
  · cases hnm : (env.schemaOf self.regex).namedIndex groupName.val with
    | none =>
      rw [hnm] at ho_post
      cases o with
      | none => trivial
      | some _ => exact False.elim ho_post
    | some idxN =>
      rw [hnm] at ho_post
      cases o with
      | none => exact False.elim ho_post
      | some idx =>
        refine ⟨ho_post, ?_⟩
        rw [ho_post]
        exact (env.schemaOf self.regex).namedIndex_lt groupName.val idxN hnm

private theorem mk_matches_of_valid (env : GrEnv) (h_m : GrepMatchNewClause env) (len : Nat) :
    ∀ (ps : List (Usize × Usize)) (minStart : Nat),
      validIterMatchesFrom len minStart ps →
      ∃ ms : List Match,
        List.Forall₂
          (fun (p : Usize × Usize) (m : Match) => matchEndpoints env m p.1 p.2)
          ps ms
  | [], _, _ => ⟨[], List.Forall₂.nil⟩
  | (lo, hi) :: ps, _, ⟨_, hle, _, hrest⟩ => by
    obtain ⟨m0, _, hm0⟩ := exists_ok_of_spec (h_m lo hi hle)
    rcases mk_matches_of_valid env h_m len ps _ hrest with ⟨ms, hms⟩
    exact ⟨m0 :: ms, List.Forall₂.cons hm0 hms⟩

private theorem try_find_iter_loop_spec (env : GrEnv) {F E : Type _}
    (fnInst : FnMut F Match (CoreResult Bool E))
    (remOf : MetaFindMatches → List AutoMatch)
    (stepFn : F → Match → CoreResult Bool E × F)
    (h_model : FindIterModel MetaFindMatches AutoMatch remOf findMatchesNext)
    (h_m : GrepMatchNewClause env)
    (h_cb : ∀ (f : F) (m : Match),
      fnInst.call_mut f m ⦃ (r : CoreResult Bool E) (f' : F) =>
        (r, f') = stepFn f m ⦄)
    (len : Nat) :
    ∀ (ps : List (Usize × Usize)) (ams : List AutoMatch) (minStart : Nat)
      (it : MetaFindMatches) (matched : F),
      remOf it = ams →
      validIterMatchesFrom len minStart ps →
      List.Forall₂
        (fun (p : Usize × Usize) (m : AutoMatch) =>
          autoMatchStart m ⦃ (s : Usize) => s = p.1 ⦄ ∧
          autoMatchEnd m ⦃ (e : Usize) => e = p.2 ⦄)
        ps ams →
      Grep_matcherMatcherRegexCapturesNoError.try_find_iter_loop fnInst it matched
        ⦃ (inner : CoreResult Unit E) =>
          ∃ ms : List Match,
            List.Forall₂
              (fun (p : Usize × Usize) (m : Match) => matchEndpoints env m p.1 p.2)
              ps ms ∧
            inner = (foldFindMatches stepFn ms matched).1 ⦄
  | [], [], _, it, matched, hrem, _, _ => by
    unfold Grep_matcherMatcherRegexCapturesNoError.try_find_iter_loop
    rw [loop.eq_def]
    dsimp only
    obtain ⟨⟨o, it1⟩, hnext_eq, hpost⟩ := exists_ok_of_spec (h_model it)
    rw [hrem] at hpost
    rcases hpost with ⟨ho, _⟩
    subst ho
    have hbody :
        Grep_matcherMatcherRegexCapturesNoError.try_find_iter_loop.body fnInst it matched =
          ok (ControlFlow.done (.Ok ())) := by
      unfold Grep_matcherMatcherRegexCapturesNoError.try_find_iter_loop.body
      unfold findMatchesNext at hnext_eq
      rw [hnext_eq, bind_ok]
      rfl
    rw [hbody, bind_ok]
    simp only [WP.spec_ok]
    exact ⟨[], List.Forall₂.nil, rfl⟩
  | [], _ :: _, _, _, _, _, _, hrel => by cases hrel
  | _ :: _, [], _, _, _, _, _, hrel => by cases hrel
  | (lo, hi) :: ps, am :: ams, minStart, it, matched, hrem, hvalid, hrel => by
    rcases hvalid with ⟨_, hle, _, hvalid_rest⟩
    cases hrel with
    | cons hhd htl =>
      rcases hhd with ⟨hst, hen⟩
      obtain ⟨s, hs_eq, hs_val⟩ := exists_ok_of_spec hst
      obtain ⟨e, he_eq, he_val⟩ := exists_ok_of_spec hen
      rw [hs_val] at hs_eq
      rw [he_val] at he_eq
      obtain ⟨m1, hm1_eq, hm1_ep⟩ := exists_ok_of_spec (h_m lo hi hle)
      have hms_rest := mk_matches_of_valid env h_m len ps _ hvalid_rest
      unfold Grep_matcherMatcherRegexCapturesNoError.try_find_iter_loop
      rw [loop.eq_def]
      dsimp only
      obtain ⟨⟨o, it1⟩, hnext_eq, hpost⟩ := exists_ok_of_spec (h_model it)
      rw [hrem] at hpost
      rcases hpost with ⟨ho, hrem1⟩
      subst ho
      obtain ⟨⟨r, matched1⟩, hcb_eq, hstep⟩ := exists_ok_of_spec (h_cb matched m1)
      have hbody :
          Grep_matcherMatcherRegexCapturesNoError.try_find_iter_loop.body fnInst it matched =
            match r with
            | .Ok b =>
              if b then ok (ControlFlow.cont (it1, matched1))
              else ok (ControlFlow.done (.Ok ()))
            | .Err err => ok (ControlFlow.done (.Err err)) := by
        unfold Grep_matcherMatcherRegexCapturesNoError.try_find_iter_loop.body
        unfold findMatchesNext at hnext_eq
        unfold autoMatchStart at hs_eq
        unfold autoMatchEnd at he_eq
        rw [hnext_eq, bind_ok]
        change ((do let i ← _; _) : Result _) = _
        conv_lhs => rw [hs_eq, bind_ok, he_eq, bind_ok, hm1_eq, bind_ok, hcb_eq, bind_ok]
        cases r with
        | Err _ => rfl
        | Ok b => cases b <;> rfl
      rw [hbody]
      cases r with
      | Err err =>
        simp only [bind_ok, WP.spec_ok]
        rcases hms_rest with ⟨ms, hms⟩
        refine ⟨m1 :: ms, List.Forall₂.cons hm1_ep hms, ?_⟩
        unfold foldFindMatches
        rw [← hstep]
      | Ok b =>
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
          rcases hms_rest with ⟨ms, hms⟩
          refine ⟨m1 :: ms, List.Forall₂.cons hm1_ep hms, ?_⟩
          unfold foldFindMatches
          rw [← hstep]
        | true =>
          simp only [↓reduceIte, bind_ok]
          have hrec := try_find_iter_loop_spec env fnInst remOf stepFn h_model h_m h_cb len
            ps ams (if lo.val = hi.val then hi.val + 1 else hi.val) it1 matched1
            hrem1 hvalid_rest htl
          refine WP.spec_mono hrec ?_
          rintro inner ⟨ms, hms, hinner⟩
          refine ⟨m1 :: ms, List.Forall₂.cons hm1_ep hms, ?_⟩
          unfold foldFindMatches
          rw [← hstep]
          exact hinner

/-- **Spec theorem for `<RegexMatcher as Matcher>::try_find_iter`**

Iterates the exact shared non-overlapping ordered match sequence
`env.iterMatches self.regex haystack.val` (satisfying
`ValidNonOverlappingMatches`, including empty-match progress), converting every
engine match in exact order via `Match::new` (observable `matchEndpoints env`)
and folding the deterministic callback transition `step` via `foldFindMatches`:
returns `Ok (Ok)` on exhaustion or first `Ok false`, and propagates the
exact `Ok (Err err)` on first callback error.
Claim: `conditional` on `h_hay`, `h_iter`, `h_m`, and `h_cb`. -/
@[step]
theorem RegexMatcher.try_find_iter_spec (env : GrEnv) {F E : Type _}
    (fnInst : FnMut F Match (CoreResult Bool E))
    (self : RegexMatcher) (haystack : Slice U8) (matched : F)
    (step : F → Match → CoreResult Bool E × F)
    (h_hay : RepresentableHaystack haystack)
    (h_iter : AutoFindIterClause env) (h_m : GrepMatchNewClause env)
    (h_cb : ∀ (f : F) (m : Match),
      fnInst.call_mut f m ⦃ (r : CoreResult Bool E) (f' : F) =>
        (r, f') = step f m ⦄) :
    Grep_matcherMatcherRegexCapturesNoError.try_find_iter fnInst self haystack matched
      ⦃ (result : CoreResult (CoreResult Unit E) NoError) =>
        match result with
        | .Err _ => False
        | .Ok inner =>
          ValidNonOverlappingMatches haystack.length (env.iterMatches self.regex haystack.val) ∧
          ∃ ms : List Match,
            List.Forall₂
              (fun (p : Usize × Usize) (m : Match) => matchEndpoints env m p.1 p.2)
              (env.iterMatches self.regex haystack.val) ms ∧
            inner = (foldFindMatches step ms matched).1 ⦄ := by
  rcases h_iter with ⟨remOf, h_model, h_fit⟩
  rcases h_fit self.regex haystack h_hay with ⟨h_valid, h_fi⟩
  unfold Grep_matcherMatcherRegexCapturesNoError.try_find_iter
  step with h_fi as ⟨it, hrel⟩
  step with try_find_iter_loop_spec env fnInst remOf step h_model h_m h_cb haystack.length
    (env.iterMatches self.regex haystack.val) (remOf it) 0 it matched rfl h_valid hrel
    as ⟨inner, ms, hms, hinner⟩
  exact ⟨h_valid, ms, hms, hinner⟩

/-- **Spec theorem for `<RegexMatcher as Matcher>::captures_at`**

Searches `haystack[atPos..haystack.length]` (`ValidSearchStart`) with a full
capture buffer compatible with reachable `self.regex`, returning `(Ok b, caps')`
preserving `capsCompatible`: on match (`b = true`), group `0` equals
`env.firstMatch` and every participating subgroup `i` equals `env.capsSlots`
within `[lo, hi]` and `< allGroupLen`; on non-match (`b = false`, including
completed search `atPos = haystack.length + 1`), group `0` is `none` and
non-zero slots remain unspecified per the `grep_matcher::Matcher` trait.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::search_captures`, `Captures::is_match`; assumed clause:
`AutoCapturesSearchClause env`). -/
@[step]
theorem RegexMatcher.captures_at_spec (env : GrEnv) (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize) (caps : RegexCaptures)
    (h_at : ValidSearchStart haystack atPos)
    (h_compat : capsCompatible env self.regex caps)
    (h_search : AutoCapturesSearchClause env) :
    Grep_matcherMatcherRegexCapturesNoError.captures_at self haystack atPos caps
      ⦃ (res : CoreResult Bool NoError) (caps' : RegexCaptures) =>
        match res with
        | .Err _ => False
        | .Ok b =>
          regexSearchCapsView self.regex haystack atPos caps.caps = some caps'.caps ∧
          capsCompatible env self.regex caps' ∧
          b = capsIsMatchView caps'.caps ∧
          (atPos.val = haystack.length + 1 → b = false) ∧
          match env.firstMatch self.regex haystack.val atPos.val with
          | none =>
            b = false ∧ capsGroupSpan caps'.caps 0#usize = none
          | some (lo, hi) =>
            b = true ∧
            (∃ loU hiU : Usize, loU.val = lo ∧ hiU.val = hi ∧
              capsGroupSpan caps'.caps 0#usize = some (loU, hiU)) ∧
            ∀ i : Usize,
              match env.capsSlots self.regex haystack.val atPos.val i.val,
                    capsGroupSpan caps'.caps i with
              | none, none => True
              | some (sN, eN), some (s, e) =>
                s.val = sN ∧ e.val = eN ∧
                i.val < (env.schemaOf self.regex).allGroupLen ∧
                lo ≤ sN ∧ sN ≤ eN ∧ eN ≤ hi
              | _, _ => False ⦄ := by
  rcases h_search with ⟨h_span, h_coh, h_ism, h_slots, h_sc⟩
  rcases makeSpanInput_decomp haystack atPos h_at h_span with ⟨i0, inp, hi0_eq, hsp_eq, hinp_eq⟩
  have hinp_spec : makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ := by
    rw [hinp_eq]; simp
  obtain ⟨c', hc'_eq, hfull', hpost'⟩ :=
    exists_ok_of_spec (h_sc self.regex haystack atPos caps.caps h_at h_compat.1 h_compat.2
      inp hinp_spec)
  obtain ⟨b, hb_eq, hb_val⟩ := exists_ok_of_spec (h_ism self.regex c' h_compat.1 hfull')
  unfold Grep_matcherMatcherRegexCapturesNoError.captures_at RegexCaptures.captures_mut
  unfold makeInput at hi0_eq
  unfold spanInput at hsp_eq
  unfold capsIsMatchCall at hb_eq
  rw [hi0_eq, bind_ok]
  dsimp only
  rw [hsp_eq, bind_ok, bind_ok]
  change (do let caps2 ← _; _) ⦃ _ ⦄
  rw [hc'_eq, bind_ok, hb_eq, bind_ok]
  simp only [WP.spec_ok]
  have hb_view : b = capsIsMatchView c' := by
    simp [capsIsMatchView, capsIsMatchCall, hb_eq, ofResult_ok]
  have hview : regexSearchCapsView self.regex haystack atPos caps.caps = some c' := by
    simp [regexSearchCapsView, regexSearchCaptures, hinp_eq, hc'_eq, ofResult_ok]
  refine ⟨hview, ⟨h_compat.1, hfull'⟩, hb_view, ?_, ?_⟩
  · intro hcomp
    have hgt : atPos.val > haystack.val.length := by
      have : atPos.val = haystack.val.length + 1 := by simpa [Slice.length] using hcomp
      scalar_tac
    have hnone := ((h_coh self.regex haystack.val atPos.val).1 hgt).1
    rw [hnone] at hpost'
    rw [hb_view, hpost'.1]
  · cases hfm : env.firstMatch self.regex haystack.val atPos.val with
    | none =>
      rw [hfm] at hpost'
      exact ⟨by rw [hb_view, hpost'.1], hpost'.2⟩
    | some p =>
      rcases p with ⟨lo, hi⟩
      rw [hfm] at hpost'
      rcases hpost' with ⟨hism_true, hslot_match, hgrp0⟩
      have hslot_bnds := (h_slots self.regex haystack.val atPos.val h_compat.1 lo hi hfm).2
      refine ⟨by rw [hb_view, hism_true], hgrp0, ?_⟩
      intro i
      have hi_match := hslot_match i
      cases hcs : env.capsSlots self.regex haystack.val atPos.val i.val with
      | none =>
        rw [hcs] at hi_match
        cases hgs : capsGroupSpan c' i with
        | none => trivial
        | some _ => rw [hgs] at hi_match; exact False.elim hi_match
      | some q =>
        rcases q with ⟨sN, eN⟩
        rw [hcs] at hi_match
        cases hgs : capsGroupSpan c' i with
        | none => rw [hgs] at hi_match; exact False.elim hi_match
        | some sp =>
          rcases sp with ⟨s, e⟩
          rw [hgs] at hi_match
          rcases hslot_bnds i.val sN eN hcs with ⟨hilt, hlo, hse, hhi⟩
          exact ⟨hi_match.1, hi_match.2, hilt, hlo, hse, hhi⟩

/-- **Spec theorem for `<RegexMatcher as Matcher>::shortest_match_at`**

Returns the leftmost half-match end offset in `haystack[atPos..haystack.length]`
(`ValidSearchStart`) via `Regex::search_half` and `HalfMatch::offset`, bound to
`env.halfMatch` (existence-equivalent to `env.firstMatch`, preserving the
trait's allowed choice of end offset rather than asserting global minimality).
Completed searches (`atPos = haystack.length + 1`) return `Ok none`.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `Input::{new, span}`,
`Regex::search_half`, `HalfMatch::offset`; assumed clause:
`AutoHalfMatchClause env`). -/
@[step]
theorem RegexMatcher.shortest_match_at_spec (env : GrEnv) (self : RegexMatcher)
    (haystack : Slice U8) (atPos : Usize)
    (h_at : ValidSearchStart haystack atPos)
    (h_half : AutoHalfMatchClause env) :
    Grep_matcherMatcherRegexCapturesNoError.shortest_match_at self haystack atPos
      ⦃ (result : CoreResult (Option Usize) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          (atPos.val = haystack.length + 1 → o = none) ∧
          o = regexHalfMatchOffset self.regex haystack atPos ∧
          (o.isSome ↔ (env.firstMatch self.regex haystack.val atPos.val).isSome) ∧
          match env.halfMatch self.regex haystack.val atPos.val, o with
          | none, none => True
          | some offN, some off =>
            off.val = offN ∧ atPos.val ≤ off.val ∧ off.val ≤ haystack.length
          | _, _ => False ⦄ := by
  rcases h_half with ⟨h_span, h_coh, h_sh, _⟩
  rcases makeSpanInput_decomp haystack atPos h_at h_span with ⟨i0, inp, hi0_eq, hsp_eq, hinp_eq⟩
  have hinp_spec : makeSpanInput haystack atPos ⦃ (i : AutoInput) => i = inp ⦄ := by
    rw [hinp_eq]; simp
  obtain ⟨o, ho_eq, ho_post⟩ :=
    exists_ok_of_spec (h_sh self.regex haystack atPos h_at inp hinp_spec)
  have hcoh := h_coh self.regex haystack.val atPos.val
  unfold Grep_matcherMatcherRegexCapturesNoError.shortest_match_at
  unfold makeInput at hi0_eq
  unfold spanInput at hsp_eq
  rw [hi0_eq, bind_ok]
  dsimp only
  rw [hsp_eq, bind_ok, ho_eq, bind_ok]
  cases hhm : env.halfMatch self.regex haystack.val atPos.val with
  | none =>
    rw [hhm] at ho_post
    cases o with
    | some _ => exact False.elim ho_post
    | none =>
      rw [optMap_none]
      simp only [bind_ok, WP.spec_ok]
      refine ⟨fun _ => trivial, ?_, ?_, trivial⟩
      · simp [regexHalfMatchOffset, regexSearchHalf, hinp_eq, ho_eq, ofResult_ok]
      · have hiff := hcoh.2.1
        rw [hhm] at hiff
        simpa using hiff
  | some offN =>
    rw [hhm] at ho_post
    cases o with
    | none => exact False.elim ho_post
    | some hm =>
      rcases ho_post with ⟨off, hoff_val, hoff_spec⟩
      obtain ⟨x, hx_eq, hx_val⟩ := exists_ok_of_spec hoff_spec
      rw [hx_val] at hx_eq
      have hbnd := hcoh.2.2.2.1 offN hhm
      rw [optMap_some]
      change (do
        let o ← (do let y ← hm.offset; ok (some y))
        ok (coreOk o : CoreResult (Option Usize) NoError)) ⦃ _ ⦄
      unfold halfMatchOffset at hx_eq
      rw [hx_eq]
      simp only [bind_ok, WP.spec_ok]
      refine ⟨?_, ?_, ?_, hoff_val, by scalar_tac, by simpa [Slice.length, hoff_val] using hbnd.2⟩
      · intro hcomp
        have hgt : atPos.val > haystack.val.length := by
          have : atPos.val = haystack.val.length + 1 := by simpa [Slice.length] using hcomp
          scalar_tac
        have hnone := (hcoh.1 hgt).2
        rw [hhm] at hnone
        cases hnone
      · simp [regexHalfMatchOffset, regexSearchHalf, halfMatchOffset,
          hinp_eq, ho_eq, hx_eq, ofResult_ok]
      · have hiff := hcoh.2.1
        rw [hhm] at hiff
        simpa using hiff

/-- **Spec theorem for `<RegexMatcher as Matcher>::non_matching_bytes`**

Always returns `some self.non_matching_bytes`.
Claim: `exact`. -/
@[step]
theorem RegexMatcher.non_matching_bytes_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.non_matching_bytes self
      ⦃ (result : Option ByteSet) =>
        result = some self.non_matching_bytes ⦄ := by
  unfold Grep_matcherMatcherRegexCapturesNoError.non_matching_bytes
  simp

/-- **Spec theorem for `<RegexMatcher as Matcher>::line_terminator`**

Returns `self.config.line_terminator`.
Claim: `exact`. -/
@[step]
theorem RegexMatcher.line_terminator_spec (self : RegexMatcher) :
    Grep_matcherMatcherRegexCapturesNoError.line_terminator self
      ⦃ (result : Option LineTerminator) =>
        result = self.config.line_terminator ⦄ := by
  unfold Grep_matcherMatcherRegexCapturesNoError.line_terminator
  simp

/-- **Spec theorem for `<RegexMatcher as Matcher>::find_candidate_line`**

On a representable byte haystack (`h_hay`), when `self.fast_line_regex = some fre`,
runs `fre.search_half` directly on raw `Input::new(haystack)` (matching
`regexRawHalfMatchOffset fre haystack`, which also equals
`regexHalfMatchOffset fre haystack 0` by `AutoSearchCoherence`) and maps any
half-match offset `off ≤ haystack.length` to `LineMatchKind::Candidate off`
(with no false negatives relative to `env.firstMatch self.regex haystack.val 0`
by `h_inv`); when `self.fast_line_regex = none`, delegates to
`shortest_match_at self haystack 0` (explicitly spanned `0..len` half-search)
and maps any offset to `LineMatchKind::Confirmed off`.
Claim: `conditional`, `opaque-passthrough` (delegates to raw `Input::new` +
`Regex::search_half` on the fast branch and `shortest_match_at` on the fallback
branch; conditional on `h_hay`, `h_inv`, and `h_half`). -/
@[step]
theorem RegexMatcher.find_candidate_line_spec (env : GrEnv)
    (self : RegexMatcher) (haystack : Slice U8)
    (h_hay : RepresentableHaystack haystack)
    (h_inv : regexMatcherInvariant env self)
    (h_half : AutoHalfMatchClause env) :
    Grep_matcherMatcherRegexCapturesNoError.find_candidate_line self haystack
      ⦃ (result : CoreResult (Option LineMatchKind) NoError) =>
        match result with
        | .Err _ => False
        | .Ok o =>
          match self.fast_line_regex with
          | some fre =>
            o = (regexRawHalfMatchOffset fre haystack).map .Candidate ∧
            o = (regexHalfMatchOffset fre haystack 0#usize).map .Candidate ∧
            (o = none → env.firstMatch self.regex haystack.val 0 = none) ∧
            (∀ off, o = some (.Candidate off) → off.val ≤ haystack.length)
          | none =>
            o = (regexHalfMatchOffset self.regex haystack 0#usize).map .Confirmed ∧
            (∀ off, o = some (.Confirmed off) → off.val ≤ haystack.length) ⦄ := by
  have h_at0 : ValidSearchStart haystack 0#usize := ⟨h_hay, Nat.zero_le _⟩
  unfold Grep_matcherMatcherRegexCapturesNoError.find_candidate_line
  cases hfre : self.fast_line_regex with
  | none =>
    step with RegexMatcher.shortest_match_at_spec env self haystack 0#usize h_at0 h_half
      as ⟨r, hr⟩
    cases r with
    | Err _ => exact False.elim hr
    | Ok o =>
      rcases hr with ⟨_, ho_eq, _, ho_match⟩
      rw [try_branch_ok, bind_ok]
      dsimp only
      cases o with
      | none =>
        rw [optMap_none]
        simp only [bind_ok, WP.spec_ok]
        refine ⟨by simp [← ho_eq], fun _ h => by cases h⟩
      | some off =>
        rw [optMap_some]
        change (do
          let o ← (do let y ← ok (LineMatchKind.Confirmed off); ok (some y))
          ok (coreOk o : CoreResult (Option LineMatchKind) NoError)) ⦃ _ ⦄
        simp only [bind_ok, WP.spec_ok]
        refine ⟨by simp [← ho_eq], ?_⟩
        intro off' h
        cases h
        cases hhm : env.halfMatch self.regex haystack.val 0 with
        | none => rw [hhm] at ho_match; exact False.elim ho_match
        | some offN => rw [hhm] at ho_match; exact ho_match.2.2
  | some fre =>
    rcases h_half with ⟨h_span, h_coh, h_sh, h_raw⟩
    obtain ⟨inp, hinp_eq, _⟩ := exists_ok_of_spec (h_span haystack h_hay)
    have hinp_spec : makeInput haystack ⦃ (i : AutoInput) => i = inp ⦄ := by
      rw [hinp_eq]; simp
    obtain ⟨o, ho_eq, ho_post⟩ := exists_ok_of_spec (h_raw fre haystack h_hay inp hinp_spec)
    rcases makeSpanInput_decomp haystack 0#usize h_at0 h_span with ⟨_, inp0, _, _, hinp0_eq⟩
    have hinp0_spec : makeSpanInput haystack 0#usize ⦃ (i : AutoInput) => i = inp0 ⦄ := by
      rw [hinp0_eq]; simp
    obtain ⟨o0, ho0_eq, ho0_post⟩ :=
      exists_ok_of_spec (h_sh fre haystack 0#usize h_at0 inp0 hinp0_spec)
    have h0v : (0#usize).val = 0 := rfl
    rw [h0v] at ho0_post
    have hcoh0 := h_coh fre haystack.val 0
    have hraw_eq_0 : env.rawHalfMatch fre haystack.val = env.halfMatch fre haystack.val 0 :=
      hcoh0.2.2.2.2
    have hinv_fre := h_inv.2.2.1 haystack
    rw [hfre] at hinv_fre
    unfold makeInput at hinp_eq
    dsimp only
    rw [hinp_eq, bind_ok, ho_eq, bind_ok]
    cases hrhm : env.rawHalfMatch fre haystack.val with
    | none =>
      rw [hrhm] at ho_post
      have hhm0 : env.halfMatch fre haystack.val 0 = none := by rw [← hraw_eq_0, hrhm]
      rw [hhm0] at ho0_post
      cases o with
      | some _ => exact False.elim ho_post
      | none =>
        cases o0 with
        | some _ => exact False.elim ho0_post
        | none =>
          rw [optMap_none]
          simp only [bind_ok, WP.spec_ok]
          refine ⟨?_, ?_, ?_, fun _ h => by cases h⟩
          · simp [regexRawHalfMatchOffset, makeInput, regexSearchHalf,
              hinp_eq, ho_eq, ofResult_ok]
          · simp [regexHalfMatchOffset, regexSearchHalf, hinp0_eq, ho0_eq, ofResult_ok]
          · intro _
            cases hfm : env.firstMatch self.regex haystack.val 0 with
            | none => rfl
            | some p =>
              have hsome : (env.firstMatch self.regex haystack.val 0).isSome = true := by
                simp [hfm]
              have hraw_some := hinv_fre hsome
              rw [hrhm] at hraw_some
              cases hraw_some
    | some offN =>
      rw [hrhm] at ho_post
      have hhm0 : env.halfMatch fre haystack.val 0 = some offN := by rw [← hraw_eq_0, hrhm]
      rw [hhm0] at ho0_post
      cases o with
      | none => exact False.elim ho_post
      | some hm =>
        cases o0 with
        | none => exact False.elim ho0_post
        | some hm0 =>
          rcases ho_post with ⟨off, hoff_val, hoff_spec⟩
          rcases ho0_post with ⟨off0, hoff0_val, hoff0_spec⟩
          obtain ⟨x, hx_eq, hx_val⟩ := exists_ok_of_spec hoff_spec
          obtain ⟨x0, hx0_eq, hx0_val⟩ := exists_ok_of_spec hoff0_spec
          rw [hx_val] at hx_eq
          rw [hx0_val] at hx0_eq
          have hoff_eq_0 : off = off0 := by
            apply UScalar.eq_of_val_eq; rw [hoff_val, hoff0_val]
          have hbnd := hcoh0.2.2.2.1 offN hhm0
          rw [optMap_some]
          change (do
            let o ← (do
              let y ← (do let i ← hm.offset; ok (LineMatchKind.Candidate i))
              ok (some y))
            ok (coreOk o : CoreResult (Option LineMatchKind) NoError)) ⦃ _ ⦄
          unfold halfMatchOffset at hx_eq
          rw [hx_eq]
          simp only [bind_ok, WP.spec_ok]
          refine ⟨?_, ?_, (fun h => by cases h), ?_⟩
          · simp [regexRawHalfMatchOffset, makeInput, regexSearchHalf, halfMatchOffset,
              hinp_eq, ho_eq, hx_eq, ofResult_ok]
          · simp [regexHalfMatchOffset, regexSearchHalf, halfMatchOffset,
              hinp0_eq, ho0_eq, hx0_eq, hoff_eq_0, ofResult_ok]
          · intro off' h
            cases h
            simpa [Slice.length, hoff_val] using hbnd.2

end grep_regex.matcher
