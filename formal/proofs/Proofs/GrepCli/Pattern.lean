import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Escape

/-!
# Specifications for `grep_cli::pattern` (`Proofs.GrepCli.Pattern`)

Covers all public items of `crates/cli/src/pattern.rs`:
- `InvalidPatternError::valid_up_to`
- `<io::Error as From<InvalidPatternError>>::from`
- `pattern_from_bytes`
- `pattern_from_os` (+ panic path when `to_str = none` and lossy text lacks U+FFFD)
- `patterns_from_reader` (`opaque-passthrough`, scoped to terminating readers)
- `patterns_from_path`
- `patterns_from_stdin`
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.Utf8 Specs.GrepCli

namespace grep_cli

open pattern.InvalidPatternError core.io.error.Error.Insts
open core.str std.ffi.os_str std.path std.fs std.io.stdio

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h
private theorem findUtf8FffdIdx_go_eq (bs : List U8) (i : Nat) :
    findUtf8FffdIdx.go i (bs.drop i) =
    if i + 2 < bs.length then
      if bs[i]! == 239#u8 && bs[i + 1]! == 191#u8 && bs[i + 2]! == 189#u8 then
        some i
      else
        findUtf8FffdIdx.go (i + 1) (bs.drop (i + 1))
    else none := by
  by_cases hlt : i + 2 < bs.length
  · have h0 : i < bs.length := by scalar_tac
    have h1 : i + 1 < bs.length := by scalar_tac
    have h2 : i + 2 < bs.length := hlt
    have hd0 : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons h0
    have hd1 : bs.drop (i + 1) = bs[i + 1] :: bs.drop (i + 2) := List.drop_eq_getElem_cons h1
    have hd2 : bs.drop (i + 2) = bs[i + 2] :: bs.drop (i + 3) := List.drop_eq_getElem_cons h2
    rw [hd0, hd1, hd2]
    simp only [hlt, ↓reduceIte, findUtf8FffdIdx.go, getElem!_pos bs i h0,
      getElem!_pos bs (i + 1) h1, getElem!_pos bs (i + 2) h2]
    have hbeq : ∀ x y : U8, decide (x = y) = (x == y) := fun x y => by
      by_cases h : x = y
      · subst h; simp
      · have hne : (x == y) = false := beq_false_of_ne h
        simp [h, hne]
    simp only [hbeq]
  · simp only [hlt, ↓reduceIte]
    cases hdrop : bs.drop i with
    | nil => rfl
    | cons a r1 =>
      cases r1 with
      | nil => rfl
      | cons b r2 =>
        cases r2 with
        | nil => rfl
        | cons c r3 =>
          have hlen := congrArg List.length hdrop
          rw [List.length_drop] at hlen
          simp only [List.length_cons] at hlen
          have : i + 2 < bs.length := by scalar_tac
          exact False.elim (hlt this)
private theorem pattern_from_os_loop_spec (b : Slice U8) (k : Nat) :
    ∀ (i : Usize), i.val + 2 ≤ max 2 b.length → max 2 b.length - (i.val + 2) = k →
      pattern.pattern_from_os_loop b i ⦃ (res : Option Usize) =>
        match findUtf8FffdIdx.go i.val (b.val.drop i.val), res with
        | none, none => True
        | some n, some u => u.val = n
        | _, _ => False ⦄ := by
  induction k with
  | zero =>
    intro i hle hk
    have hlt_not : ¬ i.val + 2 < b.length := by scalar_tac
    have hadd_le : i.val + (2#usize).val ≤ Usize.max := by
      have := b.property; scalar_tac
    unfold pattern.pattern_from_os_loop
    rw [loop]
    have hbody : pattern.pattern_from_os_loop.body b i ⦃
        (cf : Aeneas.Std.ControlFlow Usize (Option Usize)) => cf = .done none ⦄ := by
      unfold pattern.pattern_from_os_loop.body
      have hadd : (i + 2#usize) ⦃ (i1 : Usize) => i1.val = i.val + 2 ⦄ := by step*
      apply WP.spec_bind hadd
      intro i1 hi1
      dsimp only
      have hnotlt : ¬ i1 < Slice.len b := by
        intro hlt
        have : i1.val < (Slice.len b).val := hlt
        simp only [Slice.len] at this
        scalar_tac
      simp [hnotlt]
    apply WP.spec_bind hbody
    intro cf hcf
    rw [hcf]
    apply (WP.spec_ok _).mpr
    rw [findUtf8FffdIdx_go_eq b.val i.val]
    simp [hlt_not]
  | succ k ih =>
    intro i hle hk
    have hlt : i.val + 2 < b.length := by scalar_tac
    have h0 : i.val < b.length := by scalar_tac
    have h1 : i.val + 1 < b.length := by scalar_tac
    have h2 : i.val + 2 < b.length := hlt
    have hbmax := b.property
    unfold pattern.pattern_from_os_loop
    rw [loop]
    have hbody : pattern.pattern_from_os_loop.body b i ⦃
        (cf : Aeneas.Std.ControlFlow Usize (Option Usize)) =>
        if b.val[i.val] = 239#u8 ∧ b.val[i.val + 1] = 191#u8 ∧ b.val[i.val + 2] = 189#u8 then
          cf = .done (some i)
        else
          ∃ i4 : Usize, cf = .cont i4 ∧ i4.val = i.val + 1 ⦄ := by
      unfold pattern.pattern_from_os_loop.body
      have hadd2 : (i + 2#usize) ⦃ (i1 : Usize) => i1.val = i.val + 2 ⦄ := by step*
      apply WP.spec_bind hadd2
      intro i1 hi1
      dsimp only
      have hlt_u : i1 < Slice.len b := by
        change i1.val < (Slice.len b).val
        simp only [Slice.len]
        scalar_tac
      simp only [hlt_u, ↓reduceIte]
      have hidx0 : Slice.index_usize b i ⦃ (x : U8) => x = b.val[i.val] ⦄ := by step*
      apply WP.spec_bind hidx0
      intro i3 hi3
      rw [hi3]
      by_cases hb0 : b.val[i.val] = 239#u8
      · simp only [hb0, ↓reduceIte]
        have hadd1 : (i + 1#usize) ⦃ (i4 : Usize) => i4.val = i.val + 1 ⦄ := by step*
        apply WP.spec_bind hadd1
        intro i4 hi4
        have hidx1 : Slice.index_usize b i4 ⦃ (x : U8) => x = b.val[i.val + 1] ⦄ := by
          have hspec : Slice.index_usize b i4 ⦃ (x : U8) => x = b.val[i4.val]'(by scalar_tac) ⦄ := by step*
          apply WP.spec_mono hspec
          intro x hx; subst hx; simp [hi4]
        apply WP.spec_bind hidx1
        intro i5 hi5
        rw [hi5]
        by_cases hb1 : b.val[i.val + 1] = 191#u8
        · simp only [hb1, ↓reduceIte]
          have hidx2 : Slice.index_usize b i1 ⦃ (x : U8) => x = b.val[i.val + 2] ⦄ := by
            have hspec : Slice.index_usize b i1 ⦃ (x : U8) => x = b.val[i1.val]'(by scalar_tac) ⦄ := by step*
            apply WP.spec_mono hspec
            intro x hx; subst hx; simp [hi1]
          apply WP.spec_bind hidx2
          intro i6 hi6
          rw [hi6]
          by_cases hb2 : b.val[i.val + 2] = 189#u8
          · simp only [hb2, ↓reduceIte, WP.spec_ok, and_self]
          · simp only [hb2, ↓reduceIte, WP.spec_ok, and_false]
            exact ⟨i4, rfl, hi4⟩
        · simp only [hb1, ↓reduceIte, WP.spec_ok, false_and, and_false]
          exact ⟨i4, rfl, hi4⟩
      · simp only [hb0, ↓reduceIte]
        have hadd1 : (i + 1#usize) ⦃ (i4 : Usize) => i4.val = i.val + 1 ⦄ := by step*
        apply WP.spec_bind hadd1
        intro i4 hi4
        simp only [WP.spec_ok, false_and, ↓reduceIte]
        exact ⟨i4, rfl, hi4⟩
    apply WP.spec_bind hbody
    intro cf hcf
    rw [findUtf8FffdIdx_go_eq b.val i.val]
    simp only [hlt, ↓reduceIte, getElem!_pos b.val i.val h0,
      getElem!_pos b.val (i.val + 1) h1, getElem!_pos b.val (i.val + 2) h2]
    by_cases hmatch : b.val[i.val] = 239#u8 ∧ b.val[i.val + 1] = 191#u8 ∧ b.val[i.val + 2] = 189#u8
    · simp only [hmatch] at hcf
      rw [hcf]
      rcases hmatch with ⟨hm0, hm1, hm2⟩
      simp [hm0, hm1, hm2]
    · simp only [hmatch, ↓reduceIte] at hcf
      rcases hcf with ⟨i4, rfl, hi4⟩
      have hbfalse : ((b.val[i.val] == 239#u8) && (b.val[i.val + 1] == 191#u8) &&
          (b.val[i.val + 2] == 189#u8)) = false := by
        by_contra hne
        have htrue : ((b.val[i.val] == 239#u8) && (b.val[i.val + 1] == 191#u8) &&
            (b.val[i.val + 2] == 189#u8)) = true := by
          cases hval : ((b.val[i.val] == 239#u8) && (b.val[i.val + 1] == 191#u8) &&
              (b.val[i.val + 2] == 189#u8)) with
          | true => rfl
          | false => exact False.elim (hne hval)
        simp only [Bool.and_eq_true, beq_iff_eq] at htrue
        exact hmatch ⟨htrue.1.1, htrue.1.2, htrue.2⟩
      simp only [hbfalse, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih i4 (by scalar_tac) (by scalar_tac)
      unfold pattern.pattern_from_os_loop at hrec
      rw [hi4] at hrec
      exact hrec

/-- **Spec theorem for `grep_cli::InvalidPatternError::valid_up_to`**

Returns the byte offset up to which valid UTF-8 was verified.
Claim: `exact`. -/
@[step]
theorem pattern.InvalidPatternError.valid_up_to_spec (self : pattern.InvalidPatternError) :
    impl.valid_up_to self ⦃ (n : Usize) => n = self.valid_up_to ⦄ := by
  unfold impl.valid_up_to; simp

/-- **Spec theorem for `<io::Error as From<InvalidPatternError>>::from`**

`opaque-passthrough`: forwards directly to `io_err_other`
(`opaque-016-grep_cli-io_err_other`), assuming `IoErrOtherModel`; preserves
`ErrorKind::Other` and the original `InvalidPatternError` payload.
Claim: `conditional` on `IoErrOtherModel`. -/
@[step]
theorem pattern.InvalidPatternError.from_io_error_spec (iv : IoErrView)
    (paterr : pattern.InvalidPatternError)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    CoreConvertFromInvalidPatternError.from paterr ⦃ (e : IoErr) =>
      iv.kind e = .other ∧ iv.fromInvalidPat e = some paterr ⦄ := by
  unfold CoreConvertFromInvalidPatternError.from
  exact h_io.2.2.1 paterr

/-- **Spec theorem for `grep_cli::pattern_from_bytes`**

Validates `pat` against canonical RFC 3629 `utf8FirstError`, returning `Ok pat`
on valid UTF-8 or `Err err` with exact `valid_up_to = k` and
`stringUtf8Bytes err.original = escapeBytesSpec pat.val` (matching pinned
`bstr 1.14.0`) on invalid UTF-8.
Claim: `conditional` on `PatternCoreModel` (from `GrepCliCoreContract`) and
`EscapeContract`. -/
@[step]
theorem pattern.pattern_from_bytes_spec (pat : Slice U8)
    (h_utf8 : PatternCoreModel Str.as_bytes converts.from_utf8 error.Utf8Error.valid_up_to)
    (h_esc : EscapeContract) :
    pattern.pattern_from_bytes pat ⦃
      (res : core.result.Result Str pattern.InvalidPatternError) =>
      match res with
      | .Ok s => utf8FirstError pat.val = none ∧ s = pat
      | .Err err =>
        utf8FirstError pat.val = some err.valid_up_to.val ∧
        stringUtf8Bytes err.original = escapeBytesSpec pat.val ⦄ := by
  unfold pattern.pattern_from_bytes
  apply WP.spec_bind (h_utf8.2 pat)
  intro r hr
  cases r with
  | Ok s =>
    simp only [core.result.Result.map_err, WP.spec_ok]
    exact hr
  | Err uerr =>
    rcases hr with ⟨k, hk, hvut⟩
    simp only [core.result.Result.map_err,
      pattern.pattern_from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleUtf8ErrorInvalidPatternError.call_once]
    have hcl : (do
        let s ← escape.escape pat
        let i ← uerr.valid_up_to
        ok ({ original := s, valid_up_to := i } : pattern.InvalidPatternError)) ⦃
        (err : pattern.InvalidPatternError) =>
        utf8FirstError pat.val = some err.valid_up_to.val ∧
        stringUtf8Bytes err.original = escapeBytesSpec pat.val ⦄ := by
      apply WP.spec_bind (h_esc pat)
      intro s hs
      apply WP.spec_bind hvut
      intro i hi
      apply (WP.spec_ok _).mpr
      exact ⟨by rw [hi]; exact hk, hs⟩
    apply WP.spec_bind hcl
    intro err herr
    apply (WP.spec_ok _).mpr
    exact herr

/-- **Spec theorem for `grep_cli::pattern_from_os`**

Converts `pat : OsStr` to `Ok s` when `OsStr::to_str` succeeds (valid UTF-8);
otherwise decodes lossily (supporting BOTH `.Borrowed` and `.Owned`, including
tested invalid Unix `abc \xFF xyz`), locates the first U+FFFD byte sequence via
`findUtf8FffdIdx`, and returns `Err err` with `valid_up_to = k` and
`stringUtf8Bytes err.original = escapeBytesSpec (stdv.osBytes pat)` using the
unified `GrepCliStdViews.osBytes` observation shared with `GrepCliStdModel` and
`escape_os`.
Note: if a valid literal U+FFFD precedes an invalid byte sequence in `pat`,
upstream `pattern_from_os` reports the index of that earlier U+FFFD (exact
upstream behavior).
Claim: `conditional` on `h_to_str`, `h_lossy`, `h_fffd`, `GrepCliAllocContract`,
`h_as_bytes`, and `EscapeModel`. -/
@[step]
theorem pattern.pattern_from_os_spec (stdv : GrepCliStdViews) (pat : OsStr)
    (h_to_str : OsStr.to_str pat ⦃ (r : Option Str) =>
      match r with
      | some s => utf8FirstError (stdv.osBytes pat) = none ∧ s.val = stdv.osBytes pat
      | none => utf8FirstError (stdv.osBytes pat) ≠ none ⦄)
    (h_lossy : utf8FirstError (stdv.osBytes pat) ≠ none →
      OsStr.to_string_lossy pat ⦃ (c : alloc.borrow.Cow Str String) =>
        match c with
        | .Borrowed s => s.val = lossyUtf8Bytes (stdv.osBytes pat)
        | .Owned st =>
          StringFitsUsize st ∧ stringUtf8Bytes st = lossyUtf8Bytes (stdv.osBytes pat) ⦄)
    (h_fffd : utf8FirstError (stdv.osBytes pat) ≠ none →
      ∃ k, findUtf8FffdIdx (lossyUtf8Bytes (stdv.osBytes pat)) = some k)
    (h_alloc : GrepCliAllocContract)
    (h_as_bytes : ∀ s : Str, Str.as_bytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄)
    (h_esc : EscapeModel stdv.osBytes escape.escape_os) :
    pattern.pattern_from_os pat ⦃
      (res : core.result.Result Str pattern.InvalidPatternError) =>
      match res with
      | .Ok s => utf8FirstError (stdv.osBytes pat) = none ∧ s.val = stdv.osBytes pat
      | .Err err =>
        utf8FirstError (stdv.osBytes pat) ≠ none ∧
        findUtf8FffdIdx (lossyUtf8Bytes (stdv.osBytes pat)) = some err.valid_up_to.val ∧
        stringUtf8Bytes err.original = escapeBytesSpec (stdv.osBytes pat) ⦄ := by
  unfold pattern.pattern_from_os
  apply WP.spec_bind h_to_str
  intro o ho
  cases o with
  | some s =>
    simp only [WP.spec_ok]
    exact ho
  | none =>
    apply WP.spec_bind (h_lossy ho)
    intro lossy hlossy
    have hderef : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
        Str.Insts.AllocBorrowToOwnedString lossy ⦃ (s : Str) =>
        s.val = lossyUtf8Bytes (stdv.osBytes pat) ⦄ := by
      cases lossy with
      | Borrowed b =>
        apply WP.spec_mono (h_alloc.2.2.2.1 (.Borrowed b) trivial)
        intro s hs; rw [hs]; exact hlossy
      | Owned st =>
        apply WP.spec_mono (h_alloc.2.2.2.1 (.Owned st) hlossy.1)
        intro s hs; rw [hs]; exact hlossy.2
    apply WP.spec_bind hderef
    intro s hs_eq
    apply WP.spec_bind (h_as_bytes s)
    intro b hb
    have hb_eq : b.val = lossyUtf8Bytes (stdv.osBytes pat) := by rw [hb, hs_eq]
    have hloop := pattern_from_os_loop_spec b (max 2 b.length - 2) 0#usize (by scalar_tac) (by scalar_tac)
    apply WP.spec_bind hloop
    intro found hfound
    rcases h_fffd ho with ⟨k, hk⟩
    have hgo : findUtf8FffdIdx.go (0#usize).val (b.val.drop (0#usize).val) = some k := by
      simpa [hb_eq, findUtf8FffdIdx] using hk
    rw [hgo] at hfound
    cases found with
    | none => exact False.elim hfound
    | some vut =>
      simp only [core.option.Option.expect, ofOption, bind_ok]
      apply WP.spec_bind (h_esc pat)
      intro s1 hs1
      apply (WP.spec_ok _).mpr
      refine ⟨ho, ?_, hs1⟩
      rw [hfound]; exact hk

/-- `pattern_from_os` panics (via `Option::expect`) if `to_str` returns `none`
and the dereferenced lossy decoding (whether `.Borrowed` or `.Owned`) contains
no UTF-8 U+FFFD sequence (abstract panic condition; unreachable for standard
UTF-8 lossy replacement on non-UTF-8 OS strings).
Claim: `conditional` on `h_none`, `h_lossy`, `h_no_fffd`, `GrepCliAllocContract`,
and `h_as_bytes`. -/
theorem pattern.pattern_from_os_missing_fffd_panic (pat : OsStr) (lossyBytes : List U8)
    (h_none : OsStr.to_str pat = ok none)
    (h_lossy : OsStr.to_string_lossy pat ⦃ (c : alloc.borrow.Cow Str String) =>
      match c with
      | .Borrowed s => s.val = lossyBytes
      | .Owned st => StringFitsUsize st ∧ stringUtf8Bytes st = lossyBytes ⦄)
    (h_no_fffd : findUtf8FffdIdx lossyBytes = none)
    (h_alloc : GrepCliAllocContract)
    (h_as_bytes : ∀ s : Str, Str.as_bytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄) :
    pattern.pattern_from_os pat = fail .panic := by
  unfold pattern.pattern_from_os
  rw [h_none, bind_ok]
  obtain ⟨lossy, hl_eq, hl_prop⟩ := exists_ok_of_spec h_lossy
  rw [hl_eq, bind_ok]
  have hderef : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      Str.Insts.AllocBorrowToOwnedString lossy ⦃ (s : Str) => s.val = lossyBytes ⦄ := by
    cases lossy with
    | Borrowed b =>
      apply WP.spec_mono (h_alloc.2.2.2.1 (.Borrowed b) trivial)
      intro s hs; rw [hs]; exact hl_prop
    | Owned st =>
      apply WP.spec_mono (h_alloc.2.2.2.1 (.Owned st) hl_prop.1)
      intro s hs; rw [hs]; exact hl_prop.2
  obtain ⟨s, hs_eq, hs_val⟩ := exists_ok_of_spec hderef
  rw [hs_eq, bind_ok]
  obtain ⟨b, hb_eq, hb_prop⟩ := exists_ok_of_spec (h_as_bytes s)
  rw [hb_eq, bind_ok]
  have hb_val : b.val = lossyBytes := by rw [hb_prop, hs_val]
  obtain ⟨found, hfound_eq, hfound_prop⟩ := exists_ok_of_spec
    (pattern_from_os_loop_spec b (max 2 b.length - 2) 0#usize (by scalar_tac) (by scalar_tac))
  rw [hfound_eq, bind_ok]
  have hgo : findUtf8FffdIdx.go (0#usize).val (b.val.drop (0#usize).val) = none := by
    simpa [hb_val, findUtf8FffdIdx] using h_no_fffd
  rw [hgo] at hfound_prop
  cases found with
  | some _ => exact False.elim hfound_prop
  | none =>
    simp only [core.option.Option.expect, ofOption, bind_fail]

/-- **Spec theorem for `grep_cli::patterns_from_reader`**

`opaque-passthrough`: forwards directly to `pattern.patterns_from_reader`
(`opaque-033-grep_cli-pattern-patterns_from_reader`), scoped to admissible
terminating readers (`sv.terminates rdr`) under `PatternsFromReaderModel sv iv`;
splits lines stripping `\r\n`/`\n`, validates UTF-8 in order, and stops on the
first I/O error or invalid UTF-8 line (preserving exact 1-indexed line number,
valid-up-to offset, and escaped line text via `iv.fromPatternLineErr`).
Claim: `conditional` on `h_term` and `PatternsFromReaderModel`. -/
@[step]
theorem pattern.patterns_from_reader_spec {R : Type} (inst : ReadT R)
    (sv : ByteStreamView R) (iv : IoErrView) (rdr : R)
    (h_term : sv.terminates rdr)
    (h_read : PatternsFromReaderModel sv iv (pattern.patterns_from_reader inst)) :
    pattern.patterns_from_reader inst rdr ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match sv.pendingErr rdr with
      | some ioe => res = .Err ioe
      | none =>
        match parsePatternsBytes (sv.remaining rdr) with
        | .okLines lines =>
          match res with
          | .Ok v => v.val.map stringUtf8Bytes = lines
          | .Err _ => False
        | .invalidLine lineNo validUpTo escaped =>
          match res with
          | .Ok _ => False
          | .Err e =>
            iv.kind e = .other ∧
            iv.fromPatternLineErr e = some (lineNo, validUpTo, escaped) ⦄ := by
  exact h_read rdr h_term

private theorem fmt_err_path_helper (iv : IoErrView) (pVal : Path) (err : IoErr)
    (h_disp : Path.display pVal ⦃ (_ : Display) => True ⦄)
    (h_alloc : GrepCliAllocContract)
    (h_io_msg : IoErrMsgModel iv io_err_msg)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    {n m : Usize} (pcs : Array U8 n) (args_fn : core.fmt.rt.Argument → core.fmt.rt.Argument → Array core.fmt.rt.Argument m) :
    (do
      let d ← Path.display pVal
      let a ← core.fmt.rt.Argument.new_display Display.Insts.CoreFmtDisplay d
      let a1 ← core.fmt.rt.Argument.new_display core.io.error.Error.Insts.CoreFmtDisplay err
      let a2 ← core.fmt.Arguments.new pcs (args_fn a a1)
      let s ← alloc.fmt.format a2
      let s1 ← core.hint.must_use s
      io_err_msg s1) ⦃ (e : IoErr) => iv.kind e = .other ∧ (iv.payload e).isSome ⦄ := by
  apply WP.spec_bind h_disp
  intro d _
  have ha : core.fmt.rt.Argument.new_display Display.Insts.CoreFmtDisplay d ⦃
      (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
  apply WP.spec_bind ha
  intro a _
  have ha1 : core.fmt.rt.Argument.new_display core.io.error.Error.Insts.CoreFmtDisplay err ⦃
      (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
  apply WP.spec_bind ha1
  intro a1 _
  have ha2 : core.fmt.Arguments.new pcs (args_fn a a1) ⦃
      (_ : core.fmt.Arguments) => True ⦄ := (WP.spec_ok _).mpr trivial
  apply WP.spec_bind ha2
  intro a2 _
  apply WP.spec_bind (h_alloc.2.2.2.2.1 a2)
  intro s _
  apply WP.spec_bind (h_hint.1 s)
  intro s1 _
  apply WP.spec_mono (h_io_msg s1)
  intro e ⟨hk, hp⟩
  exact ⟨hk, by rw [hp]; rfl⟩

/-- **Spec theorem for `grep_cli::patterns_from_path`**

Opens `path` and reads newline-delimited UTF-8 patterns from an admissible
terminating file (`openRes = .Ok f → sv.terminates f`) via
`patterns_from_reader`, returning exact ordered lines on success or an
`ErrorKind::Other` error wrapped via `io_err_msg` on open/read/UTF-8 failure.
Note: Aeneas erases `core::fmt::Arguments` to `Unit` across `alloc::fmt::format`,
so the formatted `<path>: <err>` text content is not inspectable after wrapping,
whereas the underlying `patterns_from_reader` call preserves exact first-failure
location `(lineNo, validUpTo, escaped)` before formatting.
Claim: `conditional` on `h_as_ref`, `h_open`, `h_term`, `h_disp`,
`PatternsFromReaderModel`, `GrepCliAllocContract`, `IoErrMsgModel`, and
`HintDropCoreModel`. -/
@[step]
theorem pattern.patterns_from_path_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (sv : ByteStreamView File) (iv : IoErrView)
    (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_term : ∀ f, openRes = .Ok f → sv.terminates f)
    (h_disp : Path.display pVal ⦃ (_ : Display) => True ⦄)
    (h_read : PatternsFromReaderModel sv iv
      (pattern.patterns_from_reader fileReadInst))
    (h_alloc : GrepCliAllocContract)
    (h_io_msg : IoErrMsgModel iv io_err_msg)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop) :
    pattern.patterns_from_path asRefInst path ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match openRes with
      | .Err _ =>
        match res with
        | .Ok _ => False
        | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome
      | .Ok f =>
        match sv.pendingErr f with
        | some _ =>
          match res with
          | .Ok _ => False
          | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome
        | none =>
          match parsePatternsBytes (sv.remaining f) with
          | .okLines lines =>
            match res with
            | .Ok v => v.val.map stringUtf8Bytes = lines
            | .Err _ => False
          | .invalidLine _ _ _ =>
            match res with
            | .Ok _ => False
            | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome ⦄ := by
  unfold pattern.patterns_from_path
  apply WP.spec_bind h_as_ref
  intro p1 hp1
  rw [hp1]
  cases openRes with
  | Err ioe =>
    apply WP.spec_bind h_open
    intro r hr
    rw [hr]
    simp only [core.result.Result.map_err,
      pattern.patterns_from_path.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    have hcl : (do
        let e ← (do
          let d ← Path.display pVal
          let a ← core.fmt.rt.Argument.new_display Display.Insts.CoreFmtDisplay d
          let a1 ← core.fmt.rt.Argument.new_display core.io.error.Error.Insts.CoreFmtDisplay ioe
          let a2 ← core.fmt.Arguments.new
            (Array.make 6#usize [192#u8, 2#u8, 58#u8, 32#u8, 192#u8, 0#u8] rfl)
            (Array.make 2#usize [a, a1] rfl)
          let s ← alloc.fmt.format a2
          let s1 ← core.hint.must_use s
          io_err_msg s1)
        ok (core.result.Result.Err e : core.result.Result File IoErr)) ⦃
        (r1 : core.result.Result File IoErr) =>
        ∃ e, r1 = .Err e ∧ iv.kind e = .other ∧ (iv.payload e).isSome ⦄ := by
      apply WP.spec_bind (fmt_err_path_helper iv pVal ioe h_disp h_alloc h_io_msg h_hint _ _)
      intro e he
      apply (WP.spec_ok _).mpr
      exact ⟨e, rfl, he⟩
    apply WP.spec_bind hcl
    rintro r1 ⟨e, rfl, he⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = e) e).mpr rfl)
    intro mapped hmapped
    rw [hmapped]
    exact (WP.spec_ok _).mpr he
  | Ok f =>
    apply WP.spec_bind h_open
    intro r hr
    rw [hr]
    simp only [core.result.Result.map_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (h_read f (h_term f rfl))
    intro r2 hr2
    cases r2 with
    | Ok v =>
      simp only [WP.spec_ok]
      cases hpe : sv.pendingErr f with
      | some ioe => rw [hpe] at hr2; cases hr2
      | none =>
        rw [hpe] at hr2
        cases hpp : parsePatternsBytes (sv.remaining f) with
        | okLines lines => rw [hpp] at hr2; exact hr2
        | invalidLine _ _ _ => rw [hpp] at hr2; exact False.elim hr2
    | Err ioe =>
      simp only [pattern.patterns_from_path.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
      apply WP.spec_bind (fmt_err_path_helper iv pVal ioe h_disp h_alloc h_io_msg h_hint _ _)
      intro e he
      apply (WP.spec_ok _).mpr
      cases hpe : sv.pendingErr f with
      | some _ => exact he
      | none =>
        rw [hpe] at hr2
        cases hpp : parsePatternsBytes (sv.remaining f) with
        | okLines _ => rw [hpp] at hr2; exact False.elim hr2
        | invalidLine _ _ _ => exact he

/-- **Spec theorem for `grep_cli::patterns_from_stdin`**

Locks standard input and reads newline-delimited UTF-8 patterns from an
admissible terminating stdin stream (`sv.terminates lockedVal`) via
`patterns_from_reader`, returning exact ordered lines on success or an
`ErrorKind::Other` error wrapped via `io_err_msg` on read/UTF-8 failure.
Note: Aeneas erases `core::fmt::Arguments` to `Unit` across `alloc::fmt::format`,
so the formatted `<stdin>: <err>` text content is not inspectable after
wrapping, whereas `patterns_from_reader` preserves exact first-failure location
before formatting.
Claim: `conditional` on `h_stdin`, `h_term`, `PatternsFromReaderModel`,
`GrepCliAllocContract`, `IoErrMsgModel`, and `HintDropCoreModel`. -/
@[step]
theorem pattern.patterns_from_stdin_spec
    (sv : ByteStreamView StdinLock) (iv : IoErrView) (lockedVal : StdinLock)
    (h_stdin : stdin ⦃ (s : Stdin) => Stdin.lock s ⦃ (l : StdinLock) => l = lockedVal ⦄ ⦄)
    (h_term : sv.terminates lockedVal)
    (h_read : PatternsFromReaderModel sv iv
      (pattern.patterns_from_reader stdinLockReadInst))
    (h_alloc : GrepCliAllocContract)
    (h_io_msg : IoErrMsgModel iv io_err_msg)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop) :
    pattern.patterns_from_stdin ⦃
      (res : core.result.Result (Vec String) IoErr) =>
      match sv.pendingErr lockedVal with
      | some _ =>
        match res with
        | .Ok _ => False
        | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome
      | none =>
        match parsePatternsBytes (sv.remaining lockedVal) with
        | .okLines lines =>
          match res with
          | .Ok v => v.val.map stringUtf8Bytes = lines
          | .Err _ => False
        | .invalidLine _ _ _ =>
          match res with
          | .Ok _ => False
          | .Err e => iv.kind e = .other ∧ (iv.payload e).isSome ⦄ := by
  unfold pattern.patterns_from_stdin
  apply WP.spec_bind h_stdin
  intro st hst
  apply WP.spec_bind hst
  intro locked hlocked
  rw [hlocked]
  apply WP.spec_bind (h_read lockedVal h_term)
  intro r hr
  cases r with
  | Ok v =>
    simp only [core.result.Result.map_err, WP.spec_ok]
    cases hpe : sv.pendingErr lockedVal with
    | some _ => rw [hpe] at hr; cases hr
    | none =>
      rw [hpe] at hr
      cases hpp : parsePatternsBytes (sv.remaining lockedVal) with
      | okLines _ => rw [hpp] at hr; exact hr
      | invalidLine _ _ _ => rw [hpp] at hr; exact False.elim hr
  | Err ioe =>
    simp only [core.result.Result.map_err,
      pattern.patterns_from_stdin.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    have hcl : (do
        let a ← core.fmt.rt.Argument.new_display core.io.error.Error.Insts.CoreFmtDisplay ioe
        let a1 ← core.fmt.Arguments.new
          (Array.make 11#usize
            [8#u8, 60#u8, 115#u8, 116#u8, 100#u8, 105#u8, 110#u8, 62#u8, 58#u8, 192#u8, 0#u8] rfl)
          (Array.make 1#usize [a] rfl)
        let s ← alloc.fmt.format a1
        let s1 ← core.hint.must_use s
        io_err_msg s1) ⦃ (e : IoErr) => iv.kind e = .other ∧ (iv.payload e).isSome ⦄ := by
      have ha : core.fmt.rt.Argument.new_display core.io.error.Error.Insts.CoreFmtDisplay ioe ⦃
          (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
      apply WP.spec_bind ha
      intro a _
      have ha1 : core.fmt.Arguments.new
          (Array.make 11#usize
            [8#u8, 60#u8, 115#u8, 116#u8, 100#u8, 105#u8, 110#u8, 62#u8, 58#u8, 192#u8, 0#u8] rfl)
          (Array.make 1#usize [a] rfl) ⦃ (_ : core.fmt.Arguments) => True ⦄ :=
        (WP.spec_ok _).mpr trivial
      apply WP.spec_bind ha1
      intro a1 _
      apply WP.spec_bind (h_alloc.2.2.2.2.1 a1)
      intro s _
      apply WP.spec_bind (h_hint.1 s)
      intro s1 _
      apply WP.spec_mono (h_io_msg s1)
      intro e ⟨hk, hp⟩
      exact ⟨hk, by rw [hp]; rfl⟩
    apply WP.spec_bind hcl
    intro e he
    apply (WP.spec_ok _).mpr
    cases hpe : sv.pendingErr lockedVal with
    | some _ => exact he
    | none =>
      rw [hpe] at hr
      cases hpp : parsePatternsBytes (sv.remaining lockedVal) with
      | okLines _ => rw [hpp] at hr; exact False.elim hr
      | invalidLine _ _ _ => exact he

end grep_cli
