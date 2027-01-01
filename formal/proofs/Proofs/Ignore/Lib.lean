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

/-- **Spec theorem for `ignore::Error::is_partial`**

Returns `true` iff `self` is `Error::Partial`, recursively unwrapping
`WithLineNumber`, `WithPath`, and `WithDepth`.
Claim: `exact`. -/
@[step]
theorem Error.is_partial_spec (self : IgnoreError) :
    Error.is_partial self ⦃ (result : Bool) =>
      result = errorIsPartial self ⦄ := by
  sorry

/-- **Spec theorem for `ignore::Error::is_io`**

Returns `true` iff `self` wraps an `Error::Io` (unwrapping `WithLineNumber`,
`WithPath`, `WithDepth`, and single-element `Partial` only).
Claim: `exact`. -/
@[step]
theorem Error.is_io_spec (self : IgnoreError) :
    Error.is_io self ⦃ (result : Bool) =>
      result = errorIsIo self ⦄ := by
  sorry

/-- **Spec theorem for `ignore::Error::io_error`**

Returns `some ioErr` iff `self` wraps `Error::Io ioErr` (unwrapping context
layers and single-element `Partial` only).
Claim: `exact`. -/
@[step]
theorem Error.io_error_spec (self : IgnoreError) :
    Error.io_error self ⦃ (result : Option IoError) =>
      result = errorIoError self ⦄ := by
  sorry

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
      result = errorIoError self ⦄ := by
  sorry

/-- **Spec theorem for `ignore::Error::depth`**

Unwraps `WithPath` layers and returns `some d` if `WithDepth d _` is reached,
otherwise `none`.
Claim: `exact`. -/
@[step]
theorem Error.depth_spec (self : IgnoreError) :
    Error.depth self ⦃ (result : Option Usize) =>
      result = errorDepth self ⦄ := by
  sorry

/-- **Spec theorem for `<ignore::Error as From<io::Error>>::from`**

Wraps an I/O error directly in `Error::Io err`.
Claim: `exact`. -/
@[step]
theorem Error.from_io_error_spec (err : IoError) :
    errFromIo err ⦃ (result : IgnoreError) =>
      result = .Io err ⦄ := by
  sorry

-- ============================================================================
-- Match<T> (is_none, is_ignore, is_whitelist, invert, inner, map, or)
-- ============================================================================

/-- **Spec theorem for `ignore::Match::is_none`**
Claim: `exact`. -/
@[step]
theorem Match.is_none_spec {T : Type _} (self : Match T) :
    Match.is_none self ⦃ (result : Bool) =>
      result = matchIsNone self ⦄ := by
  sorry

/-- **Spec theorem for `ignore::Match::is_ignore`**
Claim: `exact`. -/
@[step]
theorem Match.is_ignore_spec {T : Type _} (self : Match T) :
    Match.is_ignore self ⦃ (result : Bool) =>
      result = matchIsIgnore self ⦄ := by
  sorry

/-- **Spec theorem for `ignore::Match::is_whitelist`**
Claim: `exact`. -/
@[step]
theorem Match.is_whitelist_spec {T : Type _} (self : Match T) :
    Match.is_whitelist self ⦃ (result : Bool) =>
      result = matchIsWhitelist self ⦄ := by
  sorry

/-- **Spec theorem for `ignore::Match::invert`**

Involution swapping `Ignore t` and `Whitelist t` while preserving `None`.
Claim: `exact`. -/
@[step]
theorem Match.invert_spec {T : Type _} (self : Match T) :
    Match.invert self ⦃ (result : Match T) =>
      result = matchInvert self ⦄ := by
  sorry

/-- **Spec theorem for `ignore::Match::inner`**

Returns `none` on `Match::None` and `some t` on `Ignore t` or `Whitelist t`.
Claim: `exact`. -/
@[step]
theorem Match.inner_spec {T : Type _} (self : Match T) :
    Match.inner self ⦃ (result : Option T) =>
      result = matchInner self ⦄ := by
  sorry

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
  sorry

/-- **Spec theorem for `ignore::Match::or`**

Returns `other` when `self = Match::None`, and `self` otherwise.
Note: source transfer assumes non-panicking, terminating `Drop` for the
discarded `Match` payload.
Claim: `exact`. -/
@[step]
theorem Match.or_spec {T : Type _} (self other : Match T) :
    Match.or self other ⦃ (result : Match T) =>
      result = matchOr self other ⦄ := by
  sorry

end ignore
