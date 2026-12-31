import Proofs.GrepPcre2.Error

/-!
# Public API Specification Restatements for `grep_pcre2::error` (`Specs.GrepPcre2.Error`)

Restates every theorem declared in `Proofs.GrepPcre2.Error` using full
type-bearing Lean 4.35 `recall` declarations. Guarded `#print axioms` checks
are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Specs.Utf8 Specs.GrepPcre2

namespace grep_pcre2

open error.Error error.Error.Insts

recall error.Error.kind_spec (self : error.Error) :
  impl.kind self ⦃ (k : error.ErrorKind) =>
    match k with
    | .Regex msg => self.kind = .Regex msg ⦄

recall error.Error.description_spec (self : error.Error) :
  CoreErrorError.description self ⦃ (s : Str) =>
    s = toStr errorDescriptionText ∧ strToString s = some errorDescriptionText ⦄

open error.ErrorKind.Insts in
recall error.ErrorKind.clone_spec (self : error.ErrorKind)
  (h_repr : match self with | .Regex msg => StringRepresentable msg)
  (h_clone : StringCloneModel pcre2StrClone) :
  CoreCloneClone.clone self ⦃ (k : error.ErrorKind) =>
    match k with
    | .Regex msg => self = .Regex msg ⦄

recall error.Error.clone_spec (self : error.Error)
  (h_repr : match self.kind with | .Regex msg => StringRepresentable msg)
  (h_clone : StringCloneModel pcre2StrClone) :
  CoreCloneClone.clone self ⦃ (e : error.Error) =>
    match e.kind with
    | .Regex msg => self.kind = .Regex msg ⦄

open error.ErrorKind.Insts in
recall error.ErrorKind.debug_fmt_spec (self : error.ErrorKind) (f : core.fmt.Formatter) :
  CoreFmtDebug.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    AeneasFmtStubPost f res f' ⦄

recall error.Error.debug_fmt_spec (self : error.Error) (f : core.fmt.Formatter) :
  CoreFmtDebug.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    AeneasFmtStubPost f res f' ⦄

recall error.Error.display_fmt_spec (self : error.Error) (f : core.fmt.Formatter) :
  CoreFmtDisplay.fmt self f ⦃
    ((res, f') : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
    AeneasFmtStubPost f res f' ⦄

end grep_pcre2
