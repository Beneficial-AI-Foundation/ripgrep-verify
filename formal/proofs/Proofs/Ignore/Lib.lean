import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.Ignore

open Aeneas Aeneas.Std Result
open ignore
open Specs.Defs.Ignore

namespace ignore

-- ============================================================================
-- Error (is_partial, is_io, io_error, into_io_error, depth, From<io::Error>)
-- ============================================================================

private def errSize : IgnoreError → Nat
  | .Partial ⟨_, .cons e .nil, _⟩ => 1 + errSize e
  | .Partial _ => 0
  | .WithLineNumber _ err => 1 + errSize err
  | .WithPath _ err => 1 + errSize err
  | .WithDepth _ err => 1 + errSize err
  | _ => 0
private theorem listN_nil_toList {α : Type _} :
    (Data.ListN.ListN.nil : Data.ListN.ListN α 0).toList = [] := rfl
private theorem listN_cons_toList {α : Type _} {n : Nat} (a : α) (tl : Data.ListN.ListN α n) :
    (Data.ListN.ListN.cons a tl).toList = a :: tl.toList := rfl
private theorem errSize_partial_single (e : IgnoreError) (hbound : 1 ≤ Usize.max) :
    errSize (.Partial ⟨⟨1, .cons e .nil, hbound⟩⟩) = 1 + errSize e := rfl
private theorem Error.is_partial_aux :
    ∀ n (self : IgnoreError), errSize self ≤ n →
      Error.is_partial self ⦃ (result : Bool) => result = errorIsPartial self ⦄
  | _, .Partial _, _ => by
    unfold Error.is_partial; simp [errorIsPartial]
  | _, .Loop _ _, _ => by
    unfold Error.is_partial; simp [errorIsPartial]
  | _, .Io _, _ => by
    unfold Error.is_partial; simp [errorIsPartial]
  | _, .Glob _ _, _ => by
    unfold Error.is_partial; simp [errorIsPartial]
  | _, .UnrecognizedFileType _, _ => by
    unfold Error.is_partial; simp [errorIsPartial]
  | _, .InvalidDefinition, _ => by
    unfold Error.is_partial; simp [errorIsPartial]
  | n + 1, .WithLineNumber _ err, h => by
    unfold Error.is_partial
    exact Error.is_partial_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithLineNumber _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithPath _ err, h => by
    unfold Error.is_partial
    exact Error.is_partial_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithPath _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithDepth _ err, h => by
    unfold Error.is_partial
    exact Error.is_partial_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithDepth _ err, h => by
    dsimp only [errSize] at h; scalar_tac

/-- **Spec theorem for `ignore::Error::is_partial`**

Returns `true` iff `self` is `Error::Partial`, recursively unwrapping
`WithLineNumber`, `WithPath`, and `WithDepth`.
Claim: `exact`. -/
@[step]
theorem Error.is_partial_spec (self : IgnoreError) :
    Error.is_partial self ⦃ (result : Bool) =>
      result = errorIsPartial self ⦄ :=
  Error.is_partial_aux (errSize self) self (Nat.le_refl _)

private theorem Error.is_io_aux :
    ∀ n (self : IgnoreError), errSize self ≤ n →
      Error.is_io self ⦃ (result : Bool) => result = errorIsIo self ⦄
  | n, .Partial errs, h => by
    unfold Error.is_io
    rcases errs with ⟨⟨len, lst, hbound⟩⟩
    cases lst with
    | nil =>
      have hne : alloc.vec.Vec.len (⟨⟨0, .nil, hbound⟩⟩ : alloc.vec.Vec IgnoreError) ≠ 1#usize := by
        intro heq
        have hval := congrArg (·.val) heq
        simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_nil_toList] at hval
      simp [hne, errorIsIo, errorIoError]
    | cons e tail =>
      cases tail with
      | nil =>
        cases n with
        | zero => rw [errSize_partial_single] at h; scalar_tac
        | succ m =>
          have hlen : alloc.vec.Vec.len ⟨⟨1, .cons e .nil, hbound⟩⟩ = 1#usize := by
            apply UScalar.eq_of_val_eq
            simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_cons_toList, listN_nil_toList]
          simp only [hlen, ↓reduceIte]
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice IgnoreError)
              ⟨⟨1, .cons e .nil, hbound⟩⟩ 0#usize ⦃ (x : IgnoreError) => x = e ⦄ := by
            step*
            simpa [alloc.vec.Vec.val, Slice.val, listN_cons_toList, listN_nil_toList] using x_post
          apply WP.spec_bind hidx
          intro x hx
          rw [hx]
          have hih := Error.is_io_aux m e (by rw [errSize_partial_single] at h; scalar_tac)
          simpa [errorIsIo, errorIoError] using hih
      | cons e2 rest =>
        have hne : alloc.vec.Vec.len ⟨⟨_, .cons e (.cons e2 rest), hbound⟩⟩ ≠ 1#usize := by
          intro heq
          have hval := congrArg (·.val) heq
          simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_cons_toList] at hval
        simp [hne, errorIsIo, errorIoError]
  | _, .Loop _ _, _ => by
    unfold Error.is_io; simp [errorIsIo, errorIoError]
  | _, .Io _, _ => by
    unfold Error.is_io; simp [errorIsIo, errorIoError]
  | _, .Glob _ _, _ => by
    unfold Error.is_io; simp [errorIsIo, errorIoError]
  | _, .UnrecognizedFileType _, _ => by
    unfold Error.is_io; simp [errorIsIo, errorIoError]
  | _, .InvalidDefinition, _ => by
    unfold Error.is_io; simp [errorIsIo, errorIoError]
  | n + 1, .WithLineNumber _ err, h => by
    unfold Error.is_io
    exact Error.is_io_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithLineNumber _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithPath _ err, h => by
    unfold Error.is_io
    exact Error.is_io_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithPath _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithDepth _ err, h => by
    unfold Error.is_io
    exact Error.is_io_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithDepth _ err, h => by
    dsimp only [errSize] at h; scalar_tac

/-- **Spec theorem for `ignore::Error::is_io`**

Returns `true` iff `self` wraps an `Error::Io` (unwrapping `WithLineNumber`,
`WithPath`, `WithDepth`, and single-element `Partial` only).
Claim: `exact`. -/
@[step]
theorem Error.is_io_spec (self : IgnoreError) :
    Error.is_io self ⦃ (result : Bool) =>
      result = errorIsIo self ⦄ :=
  Error.is_io_aux (errSize self) self (Nat.le_refl _)

private theorem Error.io_error_aux :
    ∀ n (self : IgnoreError), errSize self ≤ n →
      Error.io_error self ⦃ (result : Option IoError) => result = errorIoError self ⦄
  | n, .Partial errs, h => by
    unfold Error.io_error
    rcases errs with ⟨⟨len, lst, hbound⟩⟩
    cases lst with
    | nil =>
      have hne : alloc.vec.Vec.len (⟨⟨0, .nil, hbound⟩⟩ : alloc.vec.Vec IgnoreError) ≠ 1#usize := by
        intro heq
        have hval := congrArg (·.val) heq
        simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_nil_toList] at hval
      simp [hne, errorIoError]
    | cons e tail =>
      cases tail with
      | nil =>
        cases n with
        | zero => rw [errSize_partial_single] at h; scalar_tac
        | succ m =>
          have hlen : alloc.vec.Vec.len ⟨⟨1, .cons e .nil, hbound⟩⟩ = 1#usize := by
            apply UScalar.eq_of_val_eq
            simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_cons_toList, listN_nil_toList]
          simp only [hlen, ↓reduceIte]
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice IgnoreError)
              ⟨⟨1, .cons e .nil, hbound⟩⟩ 0#usize ⦃ (x : IgnoreError) => x = e ⦄ := by
            step*
            simpa [alloc.vec.Vec.val, Slice.val, listN_cons_toList, listN_nil_toList] using x_post
          apply WP.spec_bind hidx
          intro x hx
          rw [hx]
          exact Error.io_error_aux m e (by rw [errSize_partial_single] at h; scalar_tac)
      | cons e2 rest =>
        have hne : alloc.vec.Vec.len ⟨⟨_, .cons e (.cons e2 rest), hbound⟩⟩ ≠ 1#usize := by
          intro heq
          have hval := congrArg (·.val) heq
          simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_cons_toList] at hval
        simp [hne, errorIoError]
  | _, .Loop _ _, _ => by
    unfold Error.io_error; simp [errorIoError]
  | _, .Io _, _ => by
    unfold Error.io_error; simp [errorIoError]
  | _, .Glob _ _, _ => by
    unfold Error.io_error; simp [errorIoError]
  | _, .UnrecognizedFileType _, _ => by
    unfold Error.io_error; simp [errorIoError]
  | _, .InvalidDefinition, _ => by
    unfold Error.io_error; simp [errorIoError]
  | n + 1, .WithLineNumber _ err, h => by
    unfold Error.io_error
    exact Error.io_error_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithLineNumber _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithPath _ err, h => by
    unfold Error.io_error
    exact Error.io_error_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithPath _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithDepth _ err, h => by
    unfold Error.io_error
    exact Error.io_error_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithDepth _ err, h => by
    dsimp only [errSize] at h; scalar_tac

/-- **Spec theorem for `ignore::Error::io_error`**

Returns `some ioErr` iff `self` wraps `Error::Io ioErr` (unwrapping context
layers and single-element `Partial` only).
Claim: `exact`. -/
@[step]
theorem Error.io_error_spec (self : IgnoreError) :
    Error.io_error self ⦃ (result : Option IoError) =>
      result = errorIoError self ⦄ :=
  Error.io_error_aux (errSize self) self (Nat.le_refl _)

private theorem Error.into_io_error_aux (h_rem : VecRemoveSingletonClause) :
    ∀ n (self : IgnoreError), errSize self ≤ n →
      Error.into_io_error self ⦃ (result : Option IoError) => result = errorIoError self ⦄
  | n, .Partial errs, h => by
    unfold Error.into_io_error
    rcases errs with ⟨⟨len, lst, hbound⟩⟩
    cases lst with
    | nil =>
      have hne : alloc.vec.Vec.len (⟨⟨0, .nil, hbound⟩⟩ : alloc.vec.Vec IgnoreError) ≠ 1#usize := by
        intro heq
        have hval := congrArg (·.val) heq
        simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_nil_toList] at hval
      simp [hne, errorIoError]
    | cons e tail =>
      cases tail with
      | nil =>
        cases n with
        | zero => rw [errSize_partial_single] at h; scalar_tac
        | succ m =>
          let v : alloc.vec.Vec IgnoreError := ⟨⟨1, .cons e .nil, hbound⟩⟩
          have hlen : alloc.vec.Vec.len v = 1#usize := by
            apply UScalar.eq_of_val_eq
            simp [v, alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_cons_toList, listN_nil_toList]
          have hval : v.val = [e] := by
            simp [v, alloc.vec.Vec.val, Slice.val, listN_cons_toList, listN_nil_toList]
          simp only [show alloc.vec.Vec.len ⟨⟨1, .cons e .nil, hbound⟩⟩ = 1#usize from hlen,
            ↓reduceIte]
          apply WP.spec_bind (h_rem v e hval)
          rintro ⟨x, rest⟩ ⟨hx, _⟩
          rw [hx]
          exact Error.into_io_error_aux h_rem m e (by rw [errSize_partial_single] at h; scalar_tac)
      | cons e2 rest =>
        have hne : alloc.vec.Vec.len ⟨⟨_, .cons e (.cons e2 rest), hbound⟩⟩ ≠ 1#usize := by
          intro heq
          have hval := congrArg (·.val) heq
          simp [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.val, listN_cons_toList] at hval
        simp [hne, errorIoError]
  | _, .Loop _ _, _ => by
    unfold Error.into_io_error; simp [errorIoError]
  | _, .Io _, _ => by
    unfold Error.into_io_error; simp [errorIoError]
  | _, .Glob _ _, _ => by
    unfold Error.into_io_error; simp [errorIoError]
  | _, .UnrecognizedFileType _, _ => by
    unfold Error.into_io_error; simp [errorIoError]
  | _, .InvalidDefinition, _ => by
    unfold Error.into_io_error; simp [errorIoError]
  | n + 1, .WithLineNumber _ err, h => by
    unfold Error.into_io_error
    exact Error.into_io_error_aux h_rem n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithLineNumber _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithPath _ err, h => by
    unfold Error.into_io_error
    exact Error.into_io_error_aux h_rem n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithPath _ err, h => by
    dsimp only [errSize] at h; scalar_tac
  | n + 1, .WithDepth _ err, h => by
    unfold Error.into_io_error
    exact Error.into_io_error_aux h_rem n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithDepth _ err, h => by
    dsimp only [errSize] at h; scalar_tac

/-- **Spec theorem for `ignore::Error::into_io_error`**

Owned variant of `Error::io_error`, extracting the same `Option IoError`.
On singleton `Error::Partial`, calls axiomatic `alloc::vec::Vec::remove` at
index `0` (hence conditional on `VecRemoveSingletonClause`). Note: source
transfer assumes non-panicking `Drop` for discarded errors on multi-element
`Partial`.
Claim: `conditional` on `h_rem` (`VecRemoveSingletonClause`). -/
@[step]
theorem Error.into_io_error_spec (self : IgnoreError)
    (h_rem : VecRemoveSingletonClause) :
    Error.into_io_error self ⦃ (result : Option IoError) =>
      result = errorIoError self ⦄ :=
  Error.into_io_error_aux h_rem (errSize self) self (Nat.le_refl _)

private theorem Error.depth_aux :
    ∀ n (self : IgnoreError), errSize self ≤ n →
      Error.depth self ⦃ (result : Option Usize) => result = errorDepth self ⦄
  | _, .Partial _, _ => by unfold Error.depth; simp [errorDepth]
  | _, .WithLineNumber _ _, _ => by unfold Error.depth; simp [errorDepth]
  | _, .WithDepth _ _, _ => by unfold Error.depth; simp [errorDepth]
  | _, .Loop _ _, _ => by unfold Error.depth; simp [errorDepth]
  | _, .Io _, _ => by unfold Error.depth; simp [errorDepth]
  | _, .Glob _ _, _ => by unfold Error.depth; simp [errorDepth]
  | _, .UnrecognizedFileType _, _ => by unfold Error.depth; simp [errorDepth]
  | _, .InvalidDefinition, _ => by unfold Error.depth; simp [errorDepth]
  | n + 1, .WithPath _ err, h => by
    unfold Error.depth
    exact Error.depth_aux n err (by dsimp only [errSize] at h; scalar_tac)
  | 0, .WithPath _ err, h => by
    dsimp only [errSize] at h; scalar_tac

/-- **Spec theorem for `ignore::Error::depth`**

Unwraps `WithPath` layers and returns `some d` if `WithDepth d _` is reached,
otherwise `none`.
Claim: `exact`. -/
@[step]
theorem Error.depth_spec (self : IgnoreError) :
    Error.depth self ⦃ (result : Option Usize) =>
      result = errorDepth self ⦄ :=
  Error.depth_aux (errSize self) self (Nat.le_refl _)

/-- **Spec theorem for `<ignore::Error as From<io::Error>>::from`**

Wraps an I/O error directly in `Error::Io err`.
Claim: `exact`. -/
@[step]
theorem Error.from_io_error_spec (err : IoError) :
    errFromIo err ⦃ (result : IgnoreError) =>
      result = .Io err ⦄ := by
  unfold errFromIo Error.Insts.CoreConvertFromError.from
  simp

-- ============================================================================
-- Match<T> (is_none, is_ignore, is_whitelist, invert, inner, map, or)
-- ============================================================================

-- ============================================================================
-- Match<T> (is_none, is_ignore, is_whitelist, invert, inner, map, or)
-- ============================================================================

/-- **Spec theorem for `ignore::Match::is_none`**
Claim: `exact`. -/
@[step]
theorem Match.is_none_spec {T : Type _} (self : Match T) :
    Match.is_none self ⦃ (result : Bool) =>
      result = matchIsNone self ⦄ := by
  unfold Match.is_none
  cases self <;> simp [matchIsNone]

/-- **Spec theorem for `ignore::Match::is_ignore`**
Claim: `exact`. -/
@[step]
theorem Match.is_ignore_spec {T : Type _} (self : Match T) :
    Match.is_ignore self ⦃ (result : Bool) =>
      result = matchIsIgnore self ⦄ := by
  unfold Match.is_ignore
  cases self <;> simp [matchIsIgnore]

/-- **Spec theorem for `ignore::Match::is_whitelist`**
Claim: `exact`. -/
@[step]
theorem Match.is_whitelist_spec {T : Type _} (self : Match T) :
    Match.is_whitelist self ⦃ (result : Bool) =>
      result = matchIsWhitelist self ⦄ := by
  unfold Match.is_whitelist
  cases self <;> simp [matchIsWhitelist]

/-- **Spec theorem for `ignore::Match::invert`**

Involution swapping `Ignore t` and `Whitelist t` while preserving `None`.
Claim: `exact`. -/
@[step]
theorem Match.invert_spec {T : Type _} (self : Match T) :
    Match.invert self ⦃ (result : Match T) =>
      result = matchInvert self ⦄ := by
  unfold Match.invert
  cases self <;> simp [matchInvert]

/-- **Spec theorem for `ignore::Match::inner`**

Returns `none` on `Match::None` and `some t` on `Ignore t` or `Whitelist t`.
Claim: `exact`. -/
@[step]
theorem Match.inner_spec {T : Type _} (self : Match T) :
    Match.inner self ⦃ (result : Option T) =>
      result = matchInner self ⦄ := by
  unfold Match.inner
  cases self <;> simp [matchInner]

/-- **Spec theorem for `ignore::Match::map`**

Preserves the `Match` variant, invoking `f` only on a present payload (`Ignore t`
or `Whitelist t`). On `Match::None`, `f` is never called and need not return on
any input. Note: source transfer assumes non-panicking `Drop` on the unused
closure when `self = Match::None`.
Claim: `conditional` on `h_f` (payload-scoped `f` termination). -/
@[step]
theorem Match.map_spec {T U F : Type _} (fnInst : FnOnceTy F T U)
    (self : Match T) (f : F)
    (h_f : match self with
      | .None => True
      | .Ignore t | .Whitelist t =>
        ∃ u : U, fnInst.call_once f t ⦃ (r : U) => r = u ⦄) :
    Match.map fnInst self f ⦃ (result : Match U) =>
      match self with
      | .None => result = .None
      | .Ignore t => ∃ u, fnInst.call_once f t ⦃ (r : U) => r = u ⦄ ∧ result = .Ignore u
      | .Whitelist t =>
        ∃ u, fnInst.call_once f t ⦃ (r : U) => r = u ⦄ ∧ result = .Whitelist u ⦄ := by
  unfold Match.map
  cases self with
  | None => simp
  | Ignore t =>
    rcases h_f with ⟨u, hu⟩
    apply WP.spec_bind hu
    intro r hr
    rw [hr]
    exact (WP.spec_ok _).mpr ⟨u, hu, rfl⟩
  | Whitelist t =>
    rcases h_f with ⟨u, hu⟩
    apply WP.spec_bind hu
    intro r hr
    rw [hr]
    exact (WP.spec_ok _).mpr ⟨u, hu, rfl⟩

/-- **Spec theorem for `ignore::Match::or`**

Returns `other` when `self = Match::None`, and `self` otherwise.
Note: source transfer assumes non-panicking, terminating `Drop` for the
discarded `Match` payload.
Claim: `exact`. -/
@[step]
theorem Match.or_spec {T : Type _} (self other : Match T) :
    Match.or self other ⦃ (result : Match T) =>
      result = matchOr self other ⦄ := by
  unfold Match.or
  cases self <;> simp [Match.is_none, matchOr]

end ignore
