import Aeneas
import Ripgrep.Extraction.GrepPcre2.GrepPcre2
import Specs.Defs.GrepPcre2

/-!
# Specifications for `grep_pcre2::error` (`Proofs.GrepPcre2.Error`)

Covers every extracted public item of `crates/pcre2/src/error.rs`:
- `Error::kind`
- `<Error as std::error::Error>::description`
- `<ErrorKind as Clone>::clone` and `<Error as Clone>::clone`
- `<ErrorKind as Debug>::fmt` and `<Error as Debug>::fmt`
- `<Error as Display>::fmt` (explicitly noting that Rust writes the inner
  `ErrorKind::Regex(s)` string, distinct from `Error::description`'s static
  `"regex error"`, while Aeneas erases `core.fmt.Arguments` to `Unit` in
  `Formatter::write_fmt`)
-/

open Aeneas Aeneas.Std Result
open Specs.GrepPcre2

namespace grep_pcre2

open error.Error error.Error.Insts

/-- **Spec theorem for `grep_pcre2::Error::kind`**

Returns the underlying `ErrorKind` of this error (`ErrorKind.Regex msg`).
Claim: `exact`. -/
@[step]
theorem error.Error.kind_spec (self : error.Error) :
    impl.kind self ⦃ (k : error.ErrorKind) =>
      match k with
      | .Regex msg => self.kind = .Regex msg ⦄ := by
  sorry

/-- **Spec theorem for `<grep_pcre2::Error as Error>::description`**

Always returns the static description `"regex error"` (matching
`strToString s = some "regex error"`), distinct from `Display::fmt` which
formats the inner regex error payload.
Claim: `exact`. -/
@[step]
theorem error.Error.description_spec (self : error.Error) :
    CoreErrorError.description self ⦃ (s : Str) =>
      s = toStr "regex error" ∧ strToString s = some "regex error" ⦄ := by
  sorry

open error.ErrorKind.Insts in
/-- **Spec theorem for `<grep_pcre2::ErrorKind as Clone>::clone`**

Clones the inner regex error message when representable, returning an identical
`ErrorKind`.
Claim: `conditional` (`opaque-passthrough` on `StringCloneModel` for
`alloc::string::String::clone` under `ext-grep_pcre2-alloc`). -/
@[step]
theorem error.ErrorKind.clone_spec (self : error.ErrorKind)
    (h_repr : match self with | .Regex msg => StringRepresentable msg)
    (h_clone : StringCloneModel pcre2StrClone) :
    CoreCloneClone.clone self ⦃ (k : error.ErrorKind) =>
      match k with
      | .Regex msg => self = .Regex msg ⦄ := by
  sorry

/-- **Spec theorem for `<grep_pcre2::Error as Clone>::clone`**

Clones `self.kind` when its inner message is representable, returning an
identical `Error`.
Claim: `conditional` on `StringCloneModel` (`ext-grep_pcre2-alloc`). -/
@[step]
theorem error.Error.clone_spec (self : error.Error)
    (h_repr : match self.kind with | .Regex msg => StringRepresentable msg)
    (h_clone : StringCloneModel pcre2StrClone) :
    CoreCloneClone.clone self ⦃ (e : error.Error) =>
      e = self ⦄ := by
  sorry

open error.ErrorKind.Insts in
/-- **Spec theorem for `<grep_pcre2::ErrorKind as Debug>::fmt`**

Formats `ErrorKind` via `Formatter::debug_tuple_field1_finish`, returning
`(.Ok (), f)` without panicking under Aeneas's simplified `Formatter` model.
Claim: `exact`. -/
@[step]
theorem error.ErrorKind.debug_fmt_spec (self : error.ErrorKind) (f : core.fmt.Formatter) :
    CoreFmtDebug.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      f' = f ∧
      match res with
      | .Ok u => u = ()
      | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<grep_pcre2::Error as Debug>::fmt`**

Formats `Error` via `Formatter::debug_struct_field1_finish`, returning
`(.Ok (), f)` without panicking under Aeneas's simplified `Formatter` model.
Claim: `exact`. -/
@[step]
theorem error.Error.debug_fmt_spec (self : error.Error) (f : core.fmt.Formatter) :
    CoreFmtDebug.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      f' = f ∧
      match res with
      | .Ok u => u = ()
      | .Err _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<grep_pcre2::Error as Display>::fmt`**

In Rust, `<Error as Display>::fmt` writes the inner payload string `s` of
`ErrorKind::Regex(s)` (unlike `Error::description`, which returns static
`"regex error"`). Because Aeneas erases `core.fmt.Arguments` to `Unit` and
`Formatter::write_fmt` returns `(.Ok (), f)`, the extracted function succeeds
and returns `(.Ok (), f)`; payload-text formatting is narrowed honestly under
Aeneas `fmt::Arguments` erasure.
Claim: `exact` (narrowed for `fmt::Arguments → Unit` erasure). -/
@[step]
theorem error.Error.display_fmt_spec (self : error.Error) (f : core.fmt.Formatter) :
    CoreFmtDisplay.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      f' = f ∧
      match res with
      | .Ok u => u = ()
      | .Err _ => False ⦄ := by
  sorry

end grep_pcre2
