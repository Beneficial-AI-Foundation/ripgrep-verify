import Aeneas

/-!
# Extraction-Independent Common Models (`Specs.Defs.AeneasCommon`)

Pure Aeneas-only helpers shared by `Specs.Defs.GrepRegex`,
`Specs.Defs.GrepSearcher`, and `Specs.Defs.Ignore` without importing any
extracted crate (avoiding Aeneas's root-namespace discriminant-instance
collisions such as `instDiscriminantLineMatchKindIsize` between
`Specs.Defs.ExternalContracts` / `GrepMatcher` and downstream crates).

Provides:
- 7-bit ASCII classification (`isAsciiByte`) and `isize::MAX` byte ceiling;
- RFC 3629 UTF-8 byte encoding (`charUtf8Bytes`, `stringUtf8Bytes`) and
  representability guards (`ValidUtf8`, `StringFitsUsize`, `StringFitsIsize`);
- Generic builder-setter postconditions (`builderSetterPost`,
  `MutSetterReturns`, `PureSetterReturns`);
- Reusable parameterized external-operation models (`U8IsAsciiModel`,
  `HintMustUseModel`, `StrAsRefModel`, `SharedAsRefModel`, `LogHookReturns`,
  `FindIterModel`, `listNext`).
-/

open Aeneas Aeneas.Std Result

namespace Specs.Defs.AeneasCommon

/-- Maximum Rust allocation size (`isize::MAX`) as `Nat` (`Usize.max / 2`). -/
def isizeMaxNat : Nat := Usize.max / 2

/-- Whether a byte is 7-bit ASCII (`< 128`). -/
def isAsciiByte (b : U8) : Bool :=
  b.val < 128

theorem isAsciiByte_iff (b : U8) : isAsciiByte b = true ↔ b.val < 128 := by
  simp [isAsciiByte]

/-- Pure RFC 3629 UTF-8 byte encoding of a Unicode scalar value. -/
def charUtf8Bytes (c : Char) : List U8 :=
  let n := c.toNat
  if h1 : n ≤ 0x7F then
    [UScalar.ofNatCore n (by scalar_tac)]
  else if h2 : n ≤ 0x7FF then
    [UScalar.ofNatCore (0xC0 + n / 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else if h3 : n ≤ 0xFFFF then
    [UScalar.ofNatCore (0xE0 + n / 4096) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else
    [UScalar.ofNatCore (0xF0 + (n / 262144) % 8) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 4096) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]

/-- UTF-8 byte sequence of a Lean `String`. -/
def stringUtf8Bytes (s : String) : List U8 :=
  s.toList.flatMap charUtf8Bytes

/-- Valid UTF-8 witness for an Aeneas `Str` byte slice. -/
def ValidUtf8 (s : Str) (str : String) : Prop :=
  stringUtf8Bytes str = s.val

/-- Representability guard ensuring `str` fits in an Aeneas `Str` (`≤ usize::MAX`). -/
def StringFitsUsize (str : String) : Prop :=
  (stringUtf8Bytes str).length ≤ Usize.max

/-- Representability guard ensuring `str` fits in a Rust `String` allocation (`≤ isize::MAX`). -/
def StringFitsIsize (str : String) : Prop :=
  (stringUtf8Bytes str).length ≤ isizeMaxNat

/-- Generic postcondition for pure single-field `&mut self -> &mut Self` builder
setters parameterized by the builder's configuration projection `cfgOf`. -/
def builderSetterPost {B C : Type u} (cfgOf : B → C) (expected : C)
    (res : B) (back : B → B) : Prop :=
  cfgOf res = expected ∧ back = id

/-- Generic returning triple for external `&mut self` builder setters. -/
def MutSetterReturns {B A : Type u} (f : B → A → Result (B × (B → B))) : Prop :=
  ∀ (b : B) (a : A), f b a ⦃ (_ : B) (_ : B → B) => True ⦄

/-- Generic returning triple for external by-value config setters. -/
def PureSetterReturns {C A : Type u} (f : C → A → Result C) : Prop :=
  ∀ (c : C) (a : A), f c a ⦃ (_ : C) => True ⦄

/-- Parameterized `U8::is_ascii` model. -/
def U8IsAsciiModel (fn : U8 → Result Bool) : Prop :=
  ∀ b : U8, fn b ⦃ (r : Bool) => r = isAsciiByte b ⦄

/-- Parameterized `core::hint::must_use` identity model. -/
def HintMustUseModel (fn : {T : Type} → T → Result T) : Prop :=
  ∀ {T : Type} (x : T), fn x ⦃ (r : T) => r = x ⦄

/-- Parameterized `<Str as AsRef<Str>>::as_ref` identity model. -/
def StrAsRefModel (fn : Str → Result Str) : Prop :=
  ∀ s : Str, fn s ⦃ (r : Str) => r = s ⦄

/-- Parameterized `<&T as AsRef<U>>::as_ref` forwarding model supporting
arbitrary postconditions `P`. -/
def SharedAsRefModel
    (fn : {T U : Type} → core.convert.AsRef T U → T → Result U) : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ (u : U) => P u ⦄ →
    fn inst x ⦃ (r : U) => P r ⦄

/-- Target-polymorphic `AsRef` contract fixing the exact returned target. -/
def asRefReturns {P T : Type _} (inst : core.convert.AsRef P T) (p : P) (out : T) : Prop :=
  inst.as_ref p ⦃ (r : T) => r = out ⦄

/-- Target-polymorphic `AsRef` returning-only contract. -/
def asRefOk {P T : Type _} (inst : core.convert.AsRef P T) (p : P) : Prop :=
  inst.as_ref p ⦃ (_ : T) => True ⦄

/-- Projection from exact `asRefReturns` to returning-only `asRefOk`. -/
theorem asRefReturns_to_ok {P T : Type _} (inst : core.convert.AsRef P T) (p : P) (out : T)
    (h : asRefReturns inst p out) : asRefOk inst p :=
  WP.spec_mono h (fun _ _ => trivial)

/-- Parameterized returning-Unit logging hook model (diagnostic log output is
erased by the pure `Result Unit` extraction boundary). -/
def LogHookReturns {α : Type _} (f : α → Result Unit) : Prop :=
  ∀ x : α, f x ⦃ (_ : Unit) => True ⦄

/-- Reusable list-backed iterator step returning the head element and tail. -/
@[reducible]
def listNext {α : Type u} : List α → Result (Option α × List α)
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

/-- Finite, deterministic iterator trace: stepping `nextFn` from `it` yields
exactly the elements `xs` in order and terminates with `none`. -/
def iterYields {It T : Type} (nextFn : It → Result (Option T × It)) :
    It → List T → Prop
  | it, [] => nextFn it ⦃ (opt : Option T) (_ : It) => opt = none ⦄
  | it, x :: xs =>
    nextFn it ⦃ (opt : Option T) (it' : It) =>
      opt = some x ∧ iterYields nextFn it' xs ⦄

/-- Concrete 0-`sorry` witness showing `listNext` realizes `iterYields` on every
finite list. -/
theorem iterYields_list {T : Type} :
    ∀ xs : List T, iterYields listNext xs xs
  | [] => by simp [iterYields, listNext]
  | x :: xs => by
    simp only [iterYields, listNext, WP.spec_ok]
    exact ⟨rfl, iterYields_list xs⟩

/-- Parameterized finite iterator progress model driven by a remaining-list view. -/
def FindIterModel (It M : Type) (remOf : It → List M)
    (nextFn : It → Result (Option M × It)) : Prop :=
  ∀ it : It, nextFn it ⦃ (o : Option M) (it' : It) =>
    match remOf it with
    | [] => o = none ∧ remOf it' = []
    | m :: rest => o = some m ∧ remOf it' = rest ⦄

/-- Equivalence connecting `FindIterModel` to `iterYields` along the finite
remaining-element view `remOf`. -/
theorem findIterModel_to_iterYields {It M : Type} (remOf : It → List M)
    (nextFn : It → Result (Option M × It))
    (h : FindIterModel It M remOf nextFn) :
    ∀ (xs : List M) (it : It), remOf it = xs → iterYields nextFn it xs
  | [], it, hrem =>
    WP.spec_mono (h it) (fun ⟨o, _⟩ hpost => by
      simp only [hrem] at hpost
      exact hpost.1)
  | x :: xs, it, hrem =>
    WP.spec_mono (h it) (fun ⟨o, it'⟩ hpost => by
      simp only [hrem] at hpost
      exact ⟨hpost.1, findIterModel_to_iterYields remOf nextFn h xs it' hpost.2⟩)

theorem listNext_satisfies_findIterModel (α : Type) :
    FindIterModel (List α) α (fun xs => xs) listNext := by
  intro xs
  cases xs with
  | nil => simp [listNext]
  | cons x rest => simp [listNext]

end Specs.Defs.AeneasCommon
