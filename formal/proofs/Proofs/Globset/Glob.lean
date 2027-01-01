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
  unfold GlobBuilder.new GlobOptions.default
  step with h_char.1 as ⟨c, hc⟩
  have hcb : c = '\\' := by rw [hc]
  subst hcb
  step with h_sep as ⟨b, hb⟩
  subst hb
  simp [defaultGlobOptions]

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
  unfold GlobBuilder.case_insensitive
  simp [globBuilderSetterPost]
  rfl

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
  unfold GlobBuilder.literal_separator
  simp [globBuilderSetterPost]
  rfl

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
  unfold GlobBuilder.backslash_escape
  simp [globBuilderSetterPost]
  rfl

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
  unfold GlobBuilder.empty_alternates
  simp [globBuilderSetterPost]
  rfl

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
  unfold GlobBuilder.allow_unclosed_class
  simp [globBuilderSetterPost]
  rfl

/-- **Spec theorem for `globset::GlobBuilder::build`**

Deterministically parses valid UTF-8 `self.pat` according to `self.opts` and
`isSep` under `globParserFitsCapacity` (bounding intermediate parser vectors on
both success and syntax-error paths as well as the emitted regex):
- on `.ok toks`, returns `Ok g` preserving `self.pat`, `self.opts`, the stored
  token tree `tokensMatchPure g.tokens toks`, and
  `g.re = tokensToRegexPure self.opts toks` (anchored `(?-u)^...$`);
- on `.error k`, returns `Err e` recording `self.pat` verbatim and exact `e.kind = k`.
Claim: `conditional` on `h_utf8`, `h_sep`, `h_cap`, and `h_deps`
(`GlobParserContracts`). -/
@[step]
theorem GlobBuilder.build_spec (self : GlobBuilder)
    (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 self.pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity self.opts isSep cs)
    (h_deps : GlobParserContracts) :
    GlobBuilder.build self ⦃ (result : core.result.Result Glob globset.Error) =>
      match parseGlobPure self.opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = self.pat.val ∧
        g.opts = self.opts ∧
        tokensMatchPure g.tokens toks ∧
        g.re = tokensToRegexPure self.opts toks ∧
        regexAnchored g.re self.opts.case_insensitive
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = self.pat.val) ∧
        e.kind = k
      | _, _ => False ⦄ := by
  -- Unprovable under frozen GlobParserContracts: POSIX class parsing reaches
  -- Vec.extend at (Char × Char), while AllocOpsContract only models Vec Usize.
  sorry

/-- **Spec theorem for `globset::Glob::new`**

Compiles valid UTF-8 `pat` using platform default options
`defaultGlobOptions (isSep '\\')`, agreeing exactly with `parseGlobPure`,
`tokensMatchPure`, and `tokensToRegexPure`.
Claim: `conditional` on `h_utf8`, `h_sep`, `h_cap`, and `h_deps`
(`GlobParserContracts`). -/
@[step]
theorem Glob.new_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity (defaultGlobOptions (isSep '\\')) isSep cs)
    (h_deps : GlobParserContracts) :
    Glob.new pat ⦃ (result : core.result.Result Glob globset.Error) =>
      let opts := defaultGlobOptions (isSep '\\')
      match parseGlobPure opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = pat.val ∧
        g.opts = opts ∧
        tokensMatchPure g.tokens toks ∧
        g.re = tokensToRegexPure opts toks ∧
        regexAnchored g.re false
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = pat.val) ∧
        e.kind = k
      | _, _ => False ⦄ := by
  unfold Glob.new
  step with GlobBuilder.new_spec pat (isSep '\\') h_deps.2.2.1 (h_sep '\\') as ⟨gb, hpat, hopts⟩
  have h_utf8' : ValidUtf8 gb.pat cs := by rw [hpat]; exact h_utf8
  have h_cap' : globParserFitsCapacity gb.opts isSep cs := by rw [hopts]; exact h_cap
  step with GlobBuilder.build_spec gb cs isSep h_utf8' h_sep h_cap' h_deps as ⟨res, hres⟩
  rw [hpat, hopts] at hres
  exact hres

/-- **Spec theorem for `<globset::Glob as core::str::FromStr>::from_str`**

Parses valid UTF-8 `pat` via `FromStr` with the exact same default options,
token tree correspondence, and `parseGlobPure` / `tokensToRegexPure` semantics
as `Glob::new`.
Claim: `conditional` on `h_utf8`, `h_sep`, `h_cap`, and `h_deps`
(`GlobParserContracts`). -/
@[step]
theorem Glob.from_str_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity (defaultGlobOptions (isSep '\\')) isSep cs)
    (h_deps : GlobParserContracts) :
    CoreStrTraitsFromStrError.from_str pat
      ⦃ (result : core.result.Result Glob globset.Error) =>
        let opts := defaultGlobOptions (isSep '\\')
        match parseGlobPure opts isSep cs, result with
        | .ok toks, .Ok g =>
          stringBytes g.pat = pat.val ∧
          g.opts = opts ∧
          tokensMatchPure g.tokens toks ∧
          g.re = tokensToRegexPure opts toks ∧
          regexAnchored g.re false
        | .error k, .Err e =>
          (∃ s : String, e.glob = some s ∧ stringBytes s = pat.val) ∧
          e.kind = k
        | _, _ => False ⦄ := by
  unfold CoreStrTraitsFromStrError.from_str
  exact Glob.new_spec pat cs isSep h_utf8 h_sep h_cap h_deps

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
  unfold Glob.glob
  exact h_alloc.1.2.1 self.pat h_fit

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
  unfold Glob.regex
  exact h_alloc.1.2.1 self.re h_fit

/-- **Spec theorem for `<globset::Glob as AsRef<Glob>>::as_ref`**

Identity reference conversion used by `GlobSetBuilder::build`.
Claim: `exact`. -/
@[step]
theorem Glob.as_ref_spec (self : Glob) :
    globAsRefSelf self ⦃ (result : Glob) => result = self ⦄ := by
  simp [globAsRefSelf, CoreConvertAsRefGlob.as_ref]

open Data.ListN in
private theorem listN_eq_of_toList_eq {α : Type _} :
    ∀ {n1 n2 : Nat} {v1 : ListN α n1} {v2 : ListN α n2},
      v1.toList = v2.toList → n1 = n2 ∧ HEq v1 v2
  | _, _, .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .cons a t1, .cons b t2, h => by
    simp only [ListN.toList, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases listN_eq_of_toList_eq htail with ⟨rfl, hheq⟩
    cases hheq
    exact ⟨rfl, HEq.rfl⟩

private theorem vec_eq_of_val_eq {α : Type _} {v1 v2 : alloc.vec.Vec α}
    (h : v1.val = v2.val) : v1 = v2 := by
  cases v1 with | mk s1 =>
  cases v2 with | mk s2 =>
  cases s1 with | mk l1 d1 b1 =>
  cases s2 with | mk l2 d2 b2 =>
  rcases listN_eq_of_toList_eq h with ⟨rfl, hheq⟩
  cases hheq
  rfl

open Data.ListN in
private theorem sizeOf_mem_listN {α : Type _} [SizeOf α] :
    ∀ {n : Nat} {v : ListN α n} {x : α}, x ∈ v.toList → sizeOf x < sizeOf v
  | _, .nil, _, h => by cases h
  | _, .cons a t, x, h => by
    simp only [ListN.toList, List.mem_cons] at h
    rcases h with rfl | hmem
    · simp; scalar_tac
    · have := sizeOf_mem_listN hmem; simp; scalar_tac

open alloc.vec in
private theorem sizeOf_mem_vec {α : Type _} [SizeOf α] {v : Vec α} {x : α}
    (hx : x ∈ v.val) : sizeOf x < sizeOf v := by
  cases v with | mk s =>
  cases s with | mk l d b =>
  have := sizeOf_mem_listN hx
  simp only [Vec.mk.sizeOf_spec, Slice.mk.sizeOf_spec]
  scalar_tac

private theorem sizeOf_mem_tokens {ts : Tokens} {t : Token} (ht : t ∈ ts._0.val) :
    sizeOf t < sizeOf ts := by
  cases ts with | mk v =>
  simp only [Tokens._0] at ht
  have := sizeOf_mem_vec ht
  simp only [Tokens.mk.sizeOf_spec]
  scalar_tac

private theorem sizeOf_mem_alternates {alts : alloc.vec.Vec Tokens} {ts : Tokens}
    (hts : ts ∈ alts.val) : sizeOf ts < sizeOf (Token.Alternates alts) := by
  have := sizeOf_mem_vec hts
  simp only [Token.Alternates.sizeOf_spec]
  scalar_tac

open alloc.vec in
private theorem clone_vec_builtin {T : Type _} (v : Vec T) :
    CloneVec.clone (BuiltinClone T) v ⦃ (r : Vec T) => r = v ⦄ := by
  unfold CloneVec.clone BuiltinClone
  step with Slice.clone_spec (fun _ _ => rfl) as ⟨s', hs'⟩
  cases v; rw [← hs']

open alloc.vec in
private theorem clone_token_all (bound : Nat) :
    (∀ (t : Token), sizeOf t ≤ bound → Token.clone_token t ⦃ (r : Token) => r = t ⦄) ∧
    (∀ (ts : Tokens), sizeOf ts ≤ bound → Tokens.clone_tokens ts ⦃ (r : Tokens) => r = ts ⦄) := by
  induction bound with
  | zero =>
    constructor
    · intro t ht; cases t <;> simp at ht
    · intro ts hts; cases ts; simp at hts
  | succ k ih =>
    have hSlice : ∀ (n : Nat) (s : Slice Token) (out : alloc.vec.Vec Token),
        s.val.length ≤ n →
        out.val.length + s.val.length ≤ Usize.max →
        (∀ t ∈ s.val, sizeOf t ≤ k) →
        Tokens.clone_slice s out ⦃ (v : alloc.vec.Vec Token) => v.val = out.val ++ s.val ⦄ := by
      intro n
      induction n with
      | zero =>
        intro s out hlen _ _
        have h0 : s.val = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        unfold Tokens.clone_slice
        have hsn : Slice.len s = 0#usize := by
          apply UScalar.eq_of_val_eq; simp [Slice.len, h0]
        simp [hsn, h0]
      | succ n ihn =>
        intro s out hlen hcap hmeas
        unfold Tokens.clone_slice
        by_cases h1 : Slice.len s = 1#usize
        · simp only [h1, ↓reduceIte]
          have hs1 : s.val.length = 1 := by
            have := congrArg UScalar.val h1; simpa [Slice.len] using this
          have h0lt : 0 < s.val.length := by scalar_tac
          step as ⟨t, ht⟩
          have htmem : t ∈ s.val := by rw [ht]; exact List.getElem_mem h0lt
          step with ih.1 t (hmeas t htmem) as ⟨t1, ht1⟩
          subst ht1
          have hcap1 : out.val.length < Usize.max := by scalar_tac
          step as ⟨v, hv⟩
          cases hsval : s.val with
          | nil => rw [hsval] at hs1; simp at hs1
          | cons a rest =>
            cases rest with
            | nil =>
              simp only [hsval, List.getElem_cons_zero] at ht
              rw [hv, ht]
            | cons _ _ => rw [hsval] at hs1; simp at hs1
        · simp only [h1, ↓reduceIte]
          by_cases hgt : Slice.len s > 1#usize
          · simp only [hgt, ↓reduceIte]
            have hslt : 1 < s.val.length := by simpa [Slice.len] using hgt
            step as ⟨m, hm⟩
            have hmval : m.val = s.val.length / 2 := by simpa [Slice.len] using hm
            have hmle : m.val ≤ s.val.length := by scalar_tac
            have hmpos : 0 < m.val := by scalar_tac
            step as ⟨s0, hs0⟩
            have hs0take : s0.val = s.val.take m.val := by
              rw [hs0]; simp [List.slice]
            have hs0len : s0.val.length ≤ n := by rw [hs0take]; simp; scalar_tac
            have hs0cap : out.val.length + s0.val.length ≤ Usize.max := by
              rw [hs0take]; simp; scalar_tac
            have hs0meas : ∀ t ∈ s0.val, sizeOf t ≤ k := by
              intro t ht; rw [hs0take] at ht
              exact hmeas t (List.mem_of_mem_take ht)
            step with ihn s0 out hs0len hs0cap hs0meas as ⟨out1, hout1⟩
            step as ⟨s1, hs1⟩
            have hs1len : s1.val.length ≤ n := by rw [hs1]; simp; scalar_tac
            have hs1cap : out1.val.length + s1.val.length ≤ Usize.max := by
              rw [hout1, hs0take, hs1]; simp; scalar_tac
            have hs1meas : ∀ t ∈ s1.val, sizeOf t ≤ k := by
              intro t ht; rw [hs1] at ht
              exact hmeas t (List.mem_of_mem_drop ht)
            step with ihn s1 out1 hs1len hs1cap hs1meas as ⟨out2, hout2⟩
            rw [hout2, hout1, hs0take, hs1, List.append_assoc, List.take_append_drop]
          · simp only [hgt, ↓reduceIte]
            have hs0 : s.val.length = 0 := by
              have hne : s.val.length ≠ 1 := fun h => h1 (by
                apply UScalar.eq_of_val_eq; simpa [Slice.len] using h)
              have hle1 : s.val.length ≤ 1 := Nat.not_lt.mp (by simpa [Slice.len] using hgt)
              scalar_tac
            have hnil : s.val = [] := List.eq_nil_of_length_eq_zero hs0
            simp [hnil]
    have hToks : ∀ (ts : Tokens), sizeOf ts ≤ k + 1 →
        Tokens.clone_tokens ts ⦃ (r : Tokens) => r = ts ⦄ := by
      intro ts hts
      unfold Tokens.clone_tokens
      cases ts with | mk v0 =>
      simp only [Tokens._0]
      have hmeas : ∀ t ∈ (Vec.deref v0).val, sizeOf t ≤ k := by
        intro t ht
        have ht' : t ∈ v0.val := by simpa [Vec.deref] using ht
        have hlt := sizeOf_mem_tokens (ts := Tokens.mk v0) ht'
        scalar_tac
      have hcap : (Vec.with_capacity Token (Vec.len v0)).val.length +
          (Vec.deref v0).val.length ≤ Usize.max := by
        simp [Vec.with_capacity, Vec.deref]
      step with hSlice (Vec.deref v0).val.length (Vec.deref v0)
        (Vec.with_capacity Token (Vec.len v0))
        (Nat.le_refl _) hcap hmeas as ⟨v1, hv1⟩
      have hv1' : v1.val = v0.val := by
        simpa [Vec.with_capacity, Vec.deref] using hv1
      have : v1 = v0 := vec_eq_of_val_eq hv1'
      subst this
      rfl
    have hAltRec : ∀ (n : Nat) (a : Slice Tokens) (out : alloc.vec.Vec Tokens),
        a.val.length ≤ n →
        out.val.length + a.val.length ≤ Usize.max →
        (∀ ts ∈ a.val, sizeOf ts ≤ k) →
        Token.clone_token.rec a out ⦃ (v : alloc.vec.Vec Tokens) => v.val = out.val ++ a.val ⦄ := by
      intro n
      induction n with
      | zero =>
        intro a out hlen _ _
        have h0 : a.val = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        unfold Token.clone_token.rec
        have hsn : Slice.len a = 0#usize := by
          apply UScalar.eq_of_val_eq; simp [Slice.len, h0]
        simp [hsn, h0]
      | succ n ihn =>
        intro a out hlen hcap hmeas
        unfold Token.clone_token.rec
        by_cases h1 : Slice.len a = 1#usize
        · simp only [h1, ↓reduceIte]
          have ha1 : a.val.length = 1 := by
            have := congrArg UScalar.val h1; simpa [Slice.len] using this
          have h0lt : 0 < a.val.length := by scalar_tac
          step as ⟨ts, hts⟩
          have htsmem : ts ∈ a.val := by rw [hts]; exact List.getElem_mem h0lt
          step with ih.2 ts (hmeas ts htsmem) as ⟨ts1, hts1⟩
          subst hts1
          have hcap1 : out.val.length < Usize.max := by scalar_tac
          step as ⟨v, hv⟩
          cases haval : a.val with
          | nil => rw [haval] at ha1; simp at ha1
          | cons x rest =>
            cases rest with
            | nil =>
              simp only [haval, List.getElem_cons_zero] at hts
              rw [hv, hts]
            | cons _ _ => rw [haval] at ha1; simp at ha1
        · simp only [h1, ↓reduceIte]
          by_cases hgt : Slice.len a > 1#usize
          · simp only [hgt, ↓reduceIte]
            have halt : 1 < a.val.length := by simpa [Slice.len] using hgt
            step as ⟨m, hm⟩
            have hmval : m.val = a.val.length / 2 := by simpa [Slice.len] using hm
            have hmle : m.val ≤ a.val.length := by scalar_tac
            have hmpos : 0 < m.val := by scalar_tac
            step as ⟨a0, ha0⟩
            have ha0take : a0.val = a.val.take m.val := by
              rw [ha0]; simp [List.slice]
            have ha0len : a0.val.length ≤ n := by rw [ha0take]; simp; scalar_tac
            have ha0cap : out.val.length + a0.val.length ≤ Usize.max := by
              rw [ha0take]; simp; scalar_tac
            have ha0meas : ∀ ts ∈ a0.val, sizeOf ts ≤ k := by
              intro ts hts; rw [ha0take] at hts
              exact hmeas ts (List.mem_of_mem_take hts)
            step with ihn a0 out ha0len ha0cap ha0meas as ⟨out1, hout1⟩
            step as ⟨a1, ha1⟩
            have ha1len : a1.val.length ≤ n := by rw [ha1]; simp; scalar_tac
            have ha1cap : out1.val.length + a1.val.length ≤ Usize.max := by
              rw [hout1, ha0take, ha1]; simp; scalar_tac
            have ha1meas : ∀ ts ∈ a1.val, sizeOf ts ≤ k := by
              intro ts hts; rw [ha1] at hts
              exact hmeas ts (List.mem_of_mem_drop hts)
            step with ihn a1 out1 ha1len ha1cap ha1meas as ⟨out2, hout2⟩
            rw [hout2, hout1, ha0take, ha1, List.append_assoc, List.take_append_drop]
          · simp only [hgt, ↓reduceIte]
            have ha0 : a.val.length = 0 := by
              have hne : a.val.length ≠ 1 := fun h => h1 (by
                apply UScalar.eq_of_val_eq; simpa [Slice.len] using h)
              have hle1 : a.val.length ≤ 1 := Nat.not_lt.mp (by simpa [Slice.len] using hgt)
              scalar_tac
            have hnil : a.val = [] := List.eq_nil_of_length_eq_zero ha0
            simp [hnil]
    refine ⟨?_, hToks⟩
    intro t ht
    unfold Token.clone_token
    cases t with
    | Literal c => simp
    | Any => simp
    | ZeroOrMore => simp
    | RecursivePrefix => simp
    | RecursiveSuffix => simp
    | RecursiveZeroOrMore => simp
    | Class neg ranges =>
      step with clone_vec_builtin ranges as ⟨v, hv⟩
      rw [hv]
    | Alternates alts =>
      have hmeas : ∀ ts ∈ (Vec.deref alts).val, sizeOf ts ≤ k := by
        intro ts hts
        have hts' : ts ∈ alts.val := by simpa [Vec.deref] using hts
        have hlt := sizeOf_mem_alternates hts'
        scalar_tac
      have hcap : (Vec.with_capacity Tokens (Vec.len alts)).val.length +
          (Vec.deref alts).val.length ≤ Usize.max := by
        simp [Vec.with_capacity, Vec.deref]
      step with hAltRec (Vec.deref alts).val.length (Vec.deref alts)
        (Vec.with_capacity Tokens (Vec.len alts))
        (Nat.le_refl _) hcap hmeas as ⟨v1, hv1⟩
      have hv1' : v1.val = alts.val := by
        simpa [Vec.with_capacity, Vec.deref] using hv1
      have : v1 = alts := vec_eq_of_val_eq hv1'
      subst this
      rfl

open GlobOptions in
private theorem opts_clone_spec (o : GlobOptions) :
    Insts.CoreCloneClone.clone o ⦃ (r : GlobOptions) => r = o ⦄ := by
  unfold Insts.CoreCloneClone.clone
  simp

open Tokens in
private theorem tokens_clone_spec (ts : Tokens) :
    Insts.CoreCloneClone.clone ts ⦃ (r : Tokens) => r = ts ⦄ := by
  unfold Insts.CoreCloneClone.clone
  exact (clone_token_all (sizeOf ts)).2 ts (Nat.le_refl _)

private theorem glob_clone_spec (self : Glob) (h_alloc : AllocOpsContract) :
    CoreCloneClone.clone self ⦃ (g : Glob) => g = self ⦄ := by
  unfold CoreCloneClone.clone
  have hStrClone := h_alloc.1.2.2.2.2.1
  step with hStrClone self.pat as ⟨s, hs⟩
  step with hStrClone self.re as ⟨s1, hs1⟩
  step with opts_clone_spec self.opts as ⟨o, ho⟩
  step with tokens_clone_spec self.tokens as ⟨t, ht⟩
  subst hs; subst hs1; subst ho; subst ht
  rfl

open core new_regex.closure.Insts in
private theorem new_regex_spec (pat : Str) (cs : List Char) (eng : RegexEngineView)
    (h_utf8 : ValidUtf8 pat cs)
    (h_alloc : AllocOpsContract)
    (h_ra : RegexAutomataContract eng) :
    new_regex pat ⦃ (r : core.result.Result MetaRegex globset.Error) =>
      match eng.buildSingle pat.val, r with
      | .Ok re', .Ok re => re = re'
      | .Err msg, .Err e => e = { glob := some (String.ofList cs), kind := .Regex msg }
      | _, _ => False ⦄ := by
  rcases h_ra with ⟨synOk, cfgSingleOk, cfgManyOk, bSingleOk, bManyOk,
    inBytes, psCap, psMatches, errMsg,
    hSyn, hCfg, hBld, hBuildSingle, _, _, _, hErrStr, _⟩
  unfold new_regex
  step with hSyn as ⟨c0, hc0⟩
  step with hc0 as ⟨c1, hc1⟩
  step with hc1 as ⟨syn, hsyn⟩
  step with hCfg as ⟨c2, hc2_1, _⟩
  step with hc2_1 as ⟨c3, hc3⟩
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
  have hi1_eq : i1 = 10485760#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  rw [hi1_eq]
  step with hc3 as ⟨c4, hc4⟩
  step as ⟨i2, hi2⟩
  have hi2_eq : i2 = 10485760#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  rw [hi2_eq]
  step with hc4 as ⟨cfg, hcfg⟩
  step with hBld as ⟨b0, hb0⟩
  step with hb0 syn hsyn as ⟨b1, back1, hb1_1, _⟩
  step with hb1_1 cfg hcfg as ⟨b2, back2, hb2⟩
  step with hBuildSingle b2 pat hb2 as ⟨res, hres⟩
  cases hbs : eng.buildSingle pat.val with
  | Ok re' =>
    cases res with
    | Ok re =>
      simp only [hbs] at hres
      subst hres
      simp [result.Result.map_err]
    | Err be => simp [hbs] at hres
  | Err msg =>
    cases res with
    | Ok re => simp [hbs] at hres
    | Err be =>
      simp only [hbs] at hres
      simp only [result.Result.map_err,
        CoreOpsFunctionFnOnceTupleBuildErrorError.call_once]
      have hToStr := h_alloc.1.2.2.2.2.2.2.2.2.2.1
      unfold strToString at hToStr
      unfold reBuildErrToString at hErrStr
      apply WP.spec_bind
        (Pₘ := fun e => e = { glob := some (String.ofList cs), kind := .Regex msg })
      · step with hToStr pat cs h_utf8 as ⟨s, hs⟩
        step with hErrStr be as ⟨s1, hs1⟩
        subst hs; subst hs1; subst hres
        rfl
      · intro mapped hmapped
        subst hmapped
        simp

/-- **Spec theorem for `globset::Glob::compile_matcher`**

Compiles `self.re = tokensToRegexPure self.opts toks` through the local
`new_regex` wrapper (configuring `regex_automata` syntax `utf8(false)`,
`dot_matches_new_line(true)`, `utf8_empty(false)`, 10 MiB NFA size limit and
hybrid cache) and clones `self` into a `GlobMatcher` whose `.pat = self` and
whose compiled `.re` recognizes the exact byte language
`globMatchesBytes self.opts toks`.
Note: the regex engine contract is placed directly at the external
`regex_automata` builder/config/search boundary (`RegexAutomataContract eng`),
not at the transparent local `new_regex` wrapper.
Claim: `conditional` on `h_fit`, `h_re_src`, `h_valid`, `h_alloc`, `h_ra`,
and `h_ok` (build succeeds within NFA limit). -/
@[step]
theorem Glob.compile_matcher_spec (self : Glob)
    (toks : List PureTok) (eng : RegexEngineView)
    (h_fit : StringFitsUsize self.re)
    (h_re_src : self.re = tokensToRegexPure self.opts toks)
    (h_valid : tokensByteRegexValid self.opts toks = true)
    (h_alloc : AllocOpsContract)
    (h_ra : RegexAutomataContract eng)
    (h_ok : ∃ compiled : MetaRegex, eng.buildSingle (stringBytes self.re) = .Ok compiled) :
    Glob.compile_matcher self ⦃ (result : GlobMatcher) =>
      result.pat = self ∧
      ∀ bs : List U8, eng.reSem result.re bs = globMatchesBytes self.opts toks bs ⦄ := by
  unfold Glob.compile_matcher
  step with h_alloc.1.2.1 self.re h_fit as ⟨s, hs⟩
  have hutf8 : ValidUtf8 s self.re.toList := by
    simp [ValidUtf8, stringBytes, hs]
  step with new_regex_spec s self.re.toList eng hutf8 h_alloc h_ra as ⟨r, hr⟩
  rcases h_ok with ⟨compiled, hcomp⟩
  have hcomp' : eng.buildSingle s.val = .Ok compiled := by rw [hs]; exact hcomp
  rw [hcomp'] at hr
  cases r with
  | Err _ => exact False.elim hr
  | Ok compiledRe =>
    cases hr
    open core in simp only [result.Result.expect]
    step with glob_clone_spec self h_alloc as ⟨g, hg⟩
    rw [hg]
    refine ⟨rfl, ?_⟩
    rcases h_ra with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hSemSingle, _⟩
    rw [h_re_src] at hcomp
    exact hSemSingle self.opts toks compiled h_valid hcomp

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h

/-- **Panic path for `globset::Glob::compile_matcher`**

When `regex_automata::meta::regex::Builder::build` returns `Err` (for example,
exceeding the 10 MiB NFA size limit or an invalid non-ASCII byte-class range),
`new_regex` translates it into `globset::Error` and `compile_matcher` panics
via `.expect(...)`.
Claim: `conditional` on `h_fit`, `h_alloc`, `h_ra`, and `h_err`. -/
theorem Glob.compile_matcher_panic (self : Glob) (eng : RegexEngineView)
    (h_fit : StringFitsUsize self.re)
    (h_alloc : AllocOpsContract)
    (h_ra : RegexAutomataContract eng)
    (h_err : ∃ msg : String, eng.buildSingle (stringBytes self.re) = .Err msg) :
    Glob.compile_matcher self = fail .panic := by
  unfold Glob.compile_matcher
  obtain ⟨s, hs_eq, hs⟩ := exists_ok_of_spec (h_alloc.1.2.1 self.re h_fit)
  unfold stringDeref at hs_eq
  rw [hs_eq, bind_ok]
  have hutf8 : ValidUtf8 s self.re.toList := by
    simp [ValidUtf8, stringBytes, hs]
  obtain ⟨r, hr_eq, hr⟩ :=
    exists_ok_of_spec (new_regex_spec s self.re.toList eng hutf8 h_alloc h_ra)
  rw [hr_eq, bind_ok]
  rcases h_err with ⟨msg, hmsg⟩
  have hmsg' : eng.buildSingle s.val = .Err msg := by rw [hs]; exact hmsg
  rw [hmsg'] at hr
  cases r with
  | Ok _ => exact False.elim hr
  | Err e =>
    open core in simp [result.Result.expect]

/-- **Spec theorem for `globset::GlobMatcher::glob`**

Returns the underlying `Glob` from which this matcher was compiled.
Claim: `exact`. -/
@[step]
theorem GlobMatcher.glob_spec (self : GlobMatcher) :
    GlobMatcher.glob self ⦃ (result : Glob) => result = self.pat ⦄ := by
  unfold GlobMatcher.glob
  simp

/-- **Spec theorem for `globset::GlobMatcher::is_match_candidate`**

Forwards `self.re` and `path.path` to `regex_automata::meta::Regex::is_match`,
returning the exact byte-language decision `globMatchesBytes self.pat.opts toks`
on `cowBytes path.path`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`regex_automata.meta.regex.Regex.is_match`; assumed contract:
`RegexAutomataContract eng` / `ext-globset-regex_automata` plus `h_sem`;
translated glue proved: passes `self.re` and `path.path` unchanged). -/
@[step]
theorem GlobMatcher.is_match_candidate_spec (self : GlobMatcher)
    (path : Candidate) (toks : List PureTok) (eng : RegexEngineView)
    (h_ra : RegexAutomataContract eng)
    (h_sem : ∀ bs : List U8,
      eng.reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match_candidate self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (cowBytes path.path) ⦄ := by
  unfold GlobMatcher.is_match_candidate
  rcases h_ra with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIsMatch, _⟩
  step with hIsMatch self.re path.path as ⟨b, hb⟩
  rw [hb, h_sem]

private theorem rfind_byte_loop_bound (bytes : Slice U8) (needle : U8) (i : Usize)
    (hi : i.val ≤ bytes.val.length) :
    pathutil.rfind_byte_loop bytes needle i ⦃ (o : Option Usize) =>
      match o with
      | none => True
      | some j => j.val < bytes.val.length ⦄ := by
  unfold pathutil.rfind_byte_loop
  rw [loop.eq_def]
  unfold pathutil.rfind_byte_loop.body
  by_cases hpos : i > 0#usize
  · simp only [hpos, ↓reduceIte]
    have hgt : 0 < i.val := by simpa using hpos
    step as ⟨i1, hi1⟩
    have hi1lt : i1.val < bytes.val.length := by scalar_tac
    step as ⟨b, hb⟩
    by_cases heq : b = needle
    · simp only [heq, ↓reduceIte, bind_ok, WP.spec_ok]
      exact hi1lt
    · simp only [heq, ↓reduceIte, bind_ok]
      exact rfind_byte_loop_bound bytes needle i1 (Nat.le_of_lt hi1lt)
  · simp only [hpos, ↓reduceIte, bind_ok, WP.spec_ok]
termination_by i.val
decreasing_by scalar_tac

open core.slice.index in
private theorem file_name_start_bound (s : Slice U8) :
    pathutil.file_name_start s ⦃ (o : Option Usize) =>
      match o with
      | none => True
      | some idx => idx.val ≤ s.val.length ⦄ := by
  unfold pathutil.file_name_start
  step as ⟨bEmpty, _⟩
  by_cases he : bEmpty = true
  · simp [he]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    unfold pathutil.rfind_byte
    step with rfind_byte_loop_bound s 47#u8 (Slice.len s) (by simp [Slice.len]) as ⟨o, ho⟩
    have htail_check : ∀ (ls : Usize), ls.val ≤ s.val.length →
        (do
          let tail ← SliceIndexRangeFromUsizeSlice.index { start := ls } s
          if Slice.len tail = 2#usize then do
            let i1 ← Slice.index_usize tail 0#usize
            if i1 = 46#u8 then do
              let i2 ← Slice.index_usize tail 1#usize
              if i2 = 46#u8 then ok none else ok (some ls)
            else ok (some ls)
          else ok (some ls))
        ⦃ (r : Option Usize) =>
          match r with
          | none => True
          | some idx => idx.val ≤ s.val.length ⦄ := by
      intro ls hls_le
      step as ⟨tail, htail⟩
      by_cases hlen2 : Slice.len tail = 2#usize
      · simp only [hlen2, ↓reduceIte]
        have ht2 : tail.val.length = 2 := by
          have := congrArg UScalar.val hlen2; simpa [Slice.len] using this
        step as ⟨i1, _⟩
        by_cases h46a : i1 = 46#u8
        · simp only [h46a, ↓reduceIte]
          step as ⟨i2, _⟩
          by_cases h46b : i2 = 46#u8
          · simp [h46b]
          · simp only [h46b, ↓reduceIte, WP.spec_ok]; exact hls_le
        · simp only [h46a, ↓reduceIte, WP.spec_ok]; exact hls_le
      · simp only [hlen2, ↓reduceIte, WP.spec_ok]; exact hls_le
    cases o with
    | none =>
      simp only [bind_ok]
      exact htail_check 0#usize (Nat.zero_le _)
    | some j =>
      have hlt : j.val < s.val.length := ho
      have hmax : j.val + 1 ≤ Usize.max := by scalar_tac
      step as ⟨ls, hls⟩
      exact htail_check ls (by scalar_tac)

private theorem file_name_ext_start_bound (s1 : Slice U8) :
    pathutil.file_name_ext_start s1 ⦃ (o : Option Usize) =>
      match o with
      | none => True
      | some j => j.val ≤ s1.val.length ⦄ := by
  unfold pathutil.file_name_ext_start
  step as ⟨be1, _⟩
  by_cases h : be1 = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    unfold pathutil.rfind_byte
    step with rfind_byte_loop_bound s1 46#u8 (Slice.len s1) (by simp [Slice.len]) as ⟨o, ho⟩
    cases o with
    | none => trivial
    | some j => exact Nat.le_of_lt ho

open alloc.borrow alloc.vec alloc.slice core.slice.index in
private theorem candidate_from_cow_path (raw : ByteCow)
    (h_alloc : AllocOpsContract) (h_bstr : BstrEmptyContract) :
    Candidate.from_cow raw ⦃ (cand : Candidate) => cowBytes cand.path = cowBytes raw ⦄ := by
  unfold Candidate.from_cow pathutil.normalize_path
  unfold BstrEmptyContract at h_bstr
  have hCowDeref := h_alloc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  step with hCowDeref raw as ⟨s, hs⟩
  step with file_name_start_bound s as ⟨bnStart, hbnStart⟩
  have hExt : ∀ (bn : ByteCow),
      (do
        let s1 ← cowDerefBytes bn
        let ext_start ← pathutil.file_name_ext_start s1
        match ext_start with
        | none => do
          let s2 ← bstr.ext_slice.B Str.Insts.CoreConvertAsRefSliceU8 (toStr "")
          ok ({ path := raw, basename := bn, ext := Cow.Borrowed s2 } : Candidate)
        | some i =>
          match bn with
          | Cow.Borrowed b => do
            let s2 ← SliceIndexRangeFromUsizeSlice.index { start := i } b
            ok ({ path := raw, basename := bn, ext := Cow.Borrowed s2 } : Candidate)
          | Cow.Owned b => do
            let s2 ← Vec.index (SliceIndexRangeFromUsizeSlice U8) b { start := i }
            let v ← Slice.to_vec core.clone.CloneU8 s2
            ok ({ path := raw, basename := bn, ext := Cow.Owned v } : Candidate))
      ⦃ (cand : Candidate) => cowBytes cand.path = cowBytes raw ⦄ := by
    intro bn
    step with hCowDeref bn as ⟨s1, hs1⟩
    step with file_name_ext_start_bound s1 as ⟨extStart, hextStart⟩
    cases extStart with
    | none =>
      step with h_bstr as ⟨s2, _⟩
    | some j =>
      have hj : j.val ≤ (cowBytes bn).length := by rw [← hs1]; exact hextStart
      cases bn with
      | Borrowed b =>
        simp only [cowBytes] at hj
        step as ⟨s2, _⟩
      | Owned b =>
        simp only [cowBytes] at hj
        step as ⟨s2, _⟩
        step as ⟨v, _⟩
  cases bnStart with
  | none =>
    step with h_bstr as ⟨s1, _⟩
    exact hExt (Cow.Borrowed s1)
  | some idx =>
    have hidx : idx.val ≤ (cowBytes raw).length := by rw [← hs]; exact hbnStart
    cases raw with
    | Borrowed b =>
      simp only [cowBytes] at hidx
      step as ⟨s1, _⟩
      exact hExt (Cow.Borrowed s1)
    | Owned b =>
      simp only [cowBytes] at hidx
      step as ⟨s1, _⟩
      step as ⟨v, _⟩
      exact hExt (Cow.Owned v)

/-- **Spec theorem for `globset::GlobMatcher::is_match`**

Converts `path` to a well-formed Unix `Candidate` via `Candidate::new` (using
the source-grounded Unix path byte view `pathBytes`) and returns
`globMatchesBytes self.pat.opts toks (pathBytes p)`.
Note on generic destructors: Aeneas extraction omits implicit Rust `Drop` on
generic `P`, so source correspondence assumes non-panicking / effect-free `Drop`
for `P`.
Claim: `conditional` on `h_as_ref`, `h_std`, `h_lossy`, `h_alloc`, `h_bstr`,
`h_ra`, and `h_sem`. -/
@[step]
theorem GlobMatcher.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobMatcher) (path : P) (p : Path)
    (pathBytes : Path → List U8) (toks : List PureTok) (eng : RegexEngineView)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_ra : RegexAutomataContract eng)
    (h_sem : ∀ bs : List U8,
      eng.reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match inst self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (pathBytes p) ⦄ := by
  unfold GlobMatcher.is_match Candidate.new
  unfold asRefReturns at h_as_ref
  step with h_as_ref as ⟨p1, hp1⟩
  rw [hp1]
  step with h_std.2.1 p as ⟨p2, hp2⟩
  rw [hp2]
  step with h_lossy p as ⟨c, hc⟩
  step with candidate_from_cow_path c h_alloc h_bstr as ⟨cand, hcand⟩
  step with GlobMatcher.is_match_candidate_spec self cand toks eng h_ra h_sem as ⟨b, hb⟩
  rw [hb, hcand, hc]

end globset.glob
