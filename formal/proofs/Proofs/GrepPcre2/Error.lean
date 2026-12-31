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
- `<Error as Display>::fmt`

Formatter narrowing disclosure: Rust's `<Error as Display>::fmt` writes the
inner payload string `errorDisplayPayload self` (distinct from static
`Error::description` = `errorDescriptionText = "regex error"`), and all
`Debug`/`Display` `fmt` methods can propagate `core::fmt::Error` from the
underlying sink. Because pinned Aeneas stubs `Formatter::write_fmt` and
`Formatter::debug_*_finish` to constant `ok (.Ok (), f)` and erases
`core.fmt.Arguments` to `Unit`, the three `fmt` theorems below are honestly
classified as `narrowed` using the shared `AeneasFmtStubPost` helper.
-/

open Aeneas Aeneas.Std Result
open Specs.Utf8 Specs.GrepPcre2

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
  unfold impl.kind
  rw [WP.spec_ok]

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  have hloop : ∀ k i r, bs.size - i ≤ k → i ≤ bs.size →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hle hi
      have hnotlt : ¬ i < bs.size := by scalar_tac
      rw [ByteArray.toList.loop]
      split
      · rename_i hlt; exact absurd hlt hnotlt
      · have hdrop : bs.data.toList.drop i = [] :=
          List.drop_eq_nil_of_le (Nat.le_of_not_lt hnotlt)
        rw [hdrop, List.append_nil]
    | succ k ih =>
      intro i r hle hi
      rw [ByteArray.toList.loop]
      split
      · rename_i hlt
        rw [ih (i + 1) (bs.get! i :: r) (by scalar_tac) (by scalar_tac)]
        have hlt' : i < bs.data.toList.length := hlt
        have hget : bs.get! i = bs.data.toList[i]'hlt' := by
          change bs.data[i]! = bs.data[i]'hlt
          exact getElem!_pos bs.data i hlt
        rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
          List.getElem_cons_drop]
      · rename_i hnotlt
        have hdrop : bs.data.toList.drop i = [] :=
          List.drop_eq_nil_of_le (Nat.le_of_not_lt hnotlt)
        rw [hdrop, List.append_nil]
  simpa [ByteArray.toList] using hloop bs.size 0 [] (Nat.le_refl _) (Nat.zero_le _)

/-- **Spec theorem for `<grep_pcre2::Error as Error>::description`**

Always returns the static description `errorDescriptionText = "regex error"`
(matching `strToString s = some errorDescriptionText`), distinct from Rust's
`Display` payload `errorDisplayPayload self`.
Claim: `exact`. -/
@[step]
theorem error.Error.description_spec (self : error.Error) :
    CoreErrorError.description self ⦃ (s : Str) =>
      s = toStr errorDescriptionText ∧ strToString s = some errorDescriptionText ⦄ := by
  unfold CoreErrorError.description errorDescriptionText
  rw [WP.spec_ok]
  refine ⟨rfl, ?_⟩
  unfold strToString toStr
  rw [Slice.from_val, byteArray_toList_eq_data_toList]
  have hba : ("regex error").toByteArray.data.toList =
      "regex error".toList.flatMap String.utf8EncodeChar := by
    rw [show ("regex error" : String) = String.ofList "regex error".toList from rfl,
      String.toByteArray_ofList]
    simp [List.utf8Encode]
  rw [hba]
  decide

open error.ErrorKind.Insts in

open error.ErrorKind.Insts in
/-- **Spec theorem for `<grep_pcre2::ErrorKind as Clone>::clone`**

Clones the inner regex error message when representable, returning an identical
`ErrorKind`.
Claim: `conditional`, `opaque-passthrough` on `StringCloneModel` for
`alloc::string::String::clone` (`ext-grep_pcre2-alloc`). -/
@[step]
theorem error.ErrorKind.clone_spec (self : error.ErrorKind)
    (h_repr : match self with | .Regex msg => StringRepresentable msg)
    (h_clone : StringCloneModel pcre2StrClone) :
    CoreCloneClone.clone self ⦃ (k : error.ErrorKind) =>
      match k with
      | .Regex msg => self = .Regex msg ⦄ := by
  unfold error.ErrorKind.Insts.CoreCloneClone.clone
  cases self with
  | Regex msg =>
    dsimp only at h_repr ⊢
    apply WP.spec_bind (h_clone msg h_repr)
    intro s hs
    subst hs
    simp

/-- **Spec theorem for `<grep_pcre2::Error as Clone>::clone`**

Clones `self.kind` when its inner message is representable, returning an
identical `Error`.
Claim: `conditional`, `opaque-passthrough` on `StringCloneModel` for
`alloc::string::String::clone` (`ext-grep_pcre2-alloc`). -/
@[step]
theorem error.Error.clone_spec (self : error.Error)
    (h_repr : match self.kind with | .Regex msg => StringRepresentable msg)
    (h_clone : StringCloneModel pcre2StrClone) :
    CoreCloneClone.clone self ⦃ (e : error.Error) =>
      match e.kind with
      | .Regex msg => self.kind = .Regex msg ⦄ := by
  unfold CoreCloneClone.clone
  apply WP.spec_bind (error.ErrorKind.clone_spec self.kind h_repr h_clone)
  intro ek hek
  rw [WP.spec_ok]
  cases ek with
  | Regex msg => exact hek

open error.ErrorKind.Insts in

open error.ErrorKind.Insts in
/-- **Spec theorem for `<grep_pcre2::ErrorKind as Debug>::fmt`**

Formats `ErrorKind` via `Formatter::debug_tuple_field1_finish`. Because Aeneas
stubs `Formatter` finish helpers to `ok (.Ok (), f)`, emitted text and sink
`core.fmt.Error` propagation are unobservable in the extracted model.
Claim: `narrowed` (Aeneas `core.fmt.Formatter` stub). -/
@[step]
theorem error.ErrorKind.debug_fmt_spec (self : error.ErrorKind) (f : core.fmt.Formatter) :
    CoreFmtDebug.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      AeneasFmtStubPost f res f' ⦄ := by
  unfold error.ErrorKind.Insts.CoreFmtDebug.fmt
  cases self with
  | Regex msg =>
    simp [core.fmt.Formatter.debug_tuple_field1_finish, AeneasFmtStubPost]

/-- **Spec theorem for `<grep_pcre2::Error as Debug>::fmt`**

Formats `Error` via `Formatter::debug_struct_field1_finish`. Because Aeneas
stubs `Formatter` finish helpers to `ok (.Ok (), f)`, emitted text and sink
`core.fmt.Error` propagation are unobservable in the extracted model.
Claim: `narrowed` (Aeneas `core.fmt.Formatter` stub). -/
@[step]
theorem error.Error.debug_fmt_spec (self : error.Error) (f : core.fmt.Formatter) :
    CoreFmtDebug.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      AeneasFmtStubPost f res f' ⦄ := by
  unfold CoreFmtDebug.fmt
  simp [core.fmt.Formatter.debug_struct_field1_finish, AeneasFmtStubPost]

/-- **Spec theorem for `<grep_pcre2::Error as Display>::fmt`**

In Rust, `<Error as Display>::fmt` writes `errorDisplayPayload self` (unlike
`Error::description`, which returns static `errorDescriptionText = "regex error"`)
and propagates any `core::fmt::Error` returned by the formatter sink. Because
Aeneas erases `core.fmt.Arguments` to `Unit` and stubs `Formatter::write_fmt`
to `ok (.Ok (), f)`, emitted payload text and sink error propagation are
unobservable in the extracted model.
Claim: `narrowed` (Aeneas `core.fmt.Arguments` erasure and `Formatter` stub). -/
@[step]
theorem error.Error.display_fmt_spec (self : error.Error) (f : core.fmt.Formatter) :
    CoreFmtDisplay.fmt self f ⦃
      ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      AeneasFmtStubPost f res f' ⦄ := by
  unfold CoreFmtDisplay.fmt
  cases self.kind with
  | Regex s =>
    simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt, AeneasFmtStubPost]
    apply WP.spec_bind ((WP.spec_ok (p := fun _ => True) ()).mpr trivial)
    intro _ _
    apply WP.spec_bind ((WP.spec_ok (p := fun _ => True) ()).mpr trivial)
    intro _ _
    simp

end grep_pcre2
