import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::escape` (`Proofs.GrepCli.Escape`)

Covers all 4 public functions of `crates/cli/src/escape.rs`:
- `escape` (`opaque-passthrough`)
- `escape_os` (`opaque-passthrough`)
- `unescape` (`opaque-passthrough`)
- `unescape_os` (`opaque-passthrough` + `OsStr::to_string_lossy` + `Cow::deref`
  via `GrepCliAllocContract`)
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.Utf8 Specs.GrepCli

namespace grep_cli

open std.ffi.os_str

/-- **Spec theorem for `grep_cli::escape`**

`opaque-passthrough`: forwards directly to `escape.escape`
(`opaque-024-grep_cli-escape-escape`), assuming `EscapeContract`; produces
UTF-8 bytes matching pinned `bstr 1.14.0` `escapeBytesSpec bytes.val`
(which mathematically inverts under `unescapeBytesSpec` for all byte lists via
`unescape_escape_roundtrip`, and round-trips executably through `unescape` on
the representable intermediate domain `EscapeFitsUsize bytes.val`, guaranteed
whenever `4 * bytes.val.length ≤ Usize.max`).
Claim: `conditional` on `EscapeContract`. -/
@[step]
theorem escape.escape_spec (bytes : Slice U8)
    (h_esc : EscapeContract) :
    escape.escape bytes ⦃ (s : String) =>
      stringUtf8Bytes s = escapeBytesSpec bytes.val ⦄ :=
  h_esc bytes

/-- **Spec theorem for `grep_cli::escape_os`**

`opaque-passthrough`: forwards directly to `escape.escape_os`
(`opaque-025-grep_cli-escape-escape_os`), assuming `EscapeModel stdv.osBytes`
under the unified `GrepCliStdViews.osBytes` observation; produces UTF-8 bytes
matching `escapeBytesSpec (stdv.osBytes string)`.
Claim: `conditional` on `EscapeModel`. -/
@[step]
theorem escape.escape_os_spec (stdv : GrepCliStdViews) (string : OsStr)
    (h_esc : EscapeModel stdv.osBytes escape.escape_os) :
    escape.escape_os string ⦃ (s : String) =>
      stringUtf8Bytes s = escapeBytesSpec (stdv.osBytes string) ⦄ :=
  h_esc string

/-- **Spec theorem for `grep_cli::unescape`**

`opaque-passthrough`: forwards directly to `escape.unescape`
(`opaque-026-grep_cli-escape-unescape`), assuming `UnescapeContract`; returns
pinned `bstr 1.14.0` char-level `unescapeBytesSpec s.val` for every `Str`
(always representable by `unescapeBytesSpec_length_le`).
Claim: `conditional` on `UnescapeContract`. -/
@[step]
theorem escape.unescape_spec (s : Str)
    (h_unesc : UnescapeContract) :
    escape.unescape s ⦃ (v : Vec U8) => v.val = unescapeBytesSpec s.val ⦄ :=
  h_unesc s

/-- **Spec theorem for `grep_cli::unescape_os`**

`opaque-passthrough` over `OsStr::to_string_lossy`, `Cow::deref` (modeled in
`GrepCliAllocContract`), and `escape::unescape`: handles BOTH `.Borrowed`
(valid UTF-8) and `.Owned` (lossy-replaced invalid UTF-8, e.g. Unix
`abc \xFF xyz`), unescaping the lossy byte view via
`unescapeBytesSpec (lossyUtf8Bytes (stdv.osBytes string))` under the unified
`stdv.osBytes` observation.
Claim: `conditional` on `h_lossy`, `GrepCliAllocContract`, and
`UnescapeContract`. -/
@[step]
theorem escape.unescape_os_spec (stdv : GrepCliStdViews) (string : OsStr)
    (h_lossy : OsStr.to_string_lossy string ⦃ (c : alloc.borrow.Cow Str String) =>
      match c with
      | .Borrowed s =>
        utf8FirstError (stdv.osBytes string) = none ∧
        s.val = lossyUtf8Bytes (stdv.osBytes string)
      | .Owned st =>
        StringFitsUsize st ∧
        stringUtf8Bytes st = lossyUtf8Bytes (stdv.osBytes string) ⦄)
    (h_alloc : GrepCliAllocContract)
    (h_unesc : UnescapeContract) :
    escape.unescape_os string ⦃ (v : Vec U8) =>
      v.val = unescapeBytesSpec (lossyUtf8Bytes (stdv.osBytes string)) ⦄ := by
  unfold escape.unescape_os
  apply WP.spec_bind h_lossy
  intro c hc
  cases c with
  | Borrowed s =>
    rcases hc with ⟨_, hs⟩
    apply WP.spec_bind (h_alloc.2.2.2.1 (.Borrowed s) (by trivial))
    intro s' hs'
    dsimp only at hs'
    apply WP.spec_mono (h_unesc s')
    intro v hv
    rw [hv, hs', hs]
  | Owned st =>
    rcases hc with ⟨hfit, hst⟩
    apply WP.spec_bind (h_alloc.2.2.2.1 (.Owned st) hfit)
    intro s' hs'
    dsimp only at hs'
    apply WP.spec_mono (h_unesc s')
    intro v hv
    rw [hv, hs', hst]

end grep_cli
