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

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_pcre2.error.Error.kind_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms error.Error.kind_spec

/--
info: 'grep_pcre2.error.Error.description_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms error.Error.description_spec

/--
info: 'grep_pcre2.error.ErrorKind.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms error.ErrorKind.clone_spec

/--
info: 'grep_pcre2.error.Error.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms error.Error.clone_spec

/--
info: 'grep_pcre2.error.ErrorKind.debug_fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms error.ErrorKind.debug_fmt_spec

/--
info: 'grep_pcre2.error.Error.debug_fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs in
#print axioms error.Error.debug_fmt_spec

/--
info: 'grep_pcre2.error.Error.display_fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt]
-/
#guard_msgs in
#print axioms error.Error.display_fmt_spec

-- === End axiom guards ===

end grep_pcre2
