import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::util`

Stage 2 specification statement for the public utility function `replace_controls`.
-/

namespace Proofs.GrepPrinter.Util

open Aeneas Aeneas.Std Result
open grep_printer
open Specs.Defs.GrepPrinter

/-- `replace_controls` returns `Cow::Borrowed(bytes)` zero-copy when no C0, DEL, or C1 control
byte/character is present, and `Cow::Owned(out)` with every such control unit replaced by the
UTF-8 encoding of `U+FFFD` (`[0xEF, 0xBF, 0xBD]`) otherwise. -/
@[step]
theorem replace_controls_spec
    (bytes : Slice Std.U8)
    (decode : List Std.U8 → Option Char × Nat)
    (isCtrl : Char → Bool)
    (hDeps : ReplaceControlsDepsContract decode isCtrl) :
    util.replace_controls bytes ⦃ res =>
      let expected := replaceControlsList decode isCtrl bytes.val
      match res with
      | .Borrowed s => s = bytes ∧ expected = bytes.val
      | .Owned v => v.val = expected ∧ v.val ≠ bytes.val ⦄ := by
  sorry

end Proofs.GrepPrinter.Util
