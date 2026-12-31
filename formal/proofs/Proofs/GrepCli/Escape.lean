import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::escape` (`Proofs.GrepCli.Escape`)

Covers all 4 public functions of `crates/cli/src/escape.rs`:
- `escape` (`opaque-passthrough`)
- `escape_os` (`opaque-passthrough`)
- `unescape` (`opaque-passthrough`)
- `unescape_os` (`opaque-passthrough` + transparent `Cow` deref)
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.GrepCli

namespace grep_cli

open std.ffi.os_str

/-- **Spec theorem for `grep_cli::escape`**

`opaque-passthrough`: forwards directly to `escape.escape`
(`opaque-024-grep_cli-escape-escape`), assuming `EscapeContract`; produces
UTF-8 bytes matching `escapeBytesSpec bytes.val` (round-tripping with
`unescapeBytesSpec`).
Claim: `conditional` on `EscapeContract`. -/
@[step]
theorem escape.escape_spec (bytes : Slice U8)
    (h_esc : EscapeContract) :
    escape.escape bytes ⦃ (s : String) =>
      stringUtf8Bytes s = escapeBytesSpec bytes.val ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::escape_os`**

`opaque-passthrough`: forwards directly to `escape.escape_os`
(`opaque-025-grep_cli-escape-escape_os`), assuming `EscapeModel osBytes`;
produces UTF-8 bytes matching `escapeBytesSpec (osBytes string)`.
Claim: `conditional` on `EscapeModel`. -/
@[step]
theorem escape.escape_os_spec (osBytes : OsStr → List U8) (string : OsStr)
    (h_esc : EscapeModel osBytes escape.escape_os) :
    escape.escape_os string ⦃ (s : String) =>
      stringUtf8Bytes s = escapeBytesSpec (osBytes string) ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::unescape`**

`opaque-passthrough`: forwards directly to `escape.unescape`
(`opaque-026-grep_cli-escape-unescape`), assuming `UnescapeContract`; returns
`unescapeBytesSpec s.val` for every `Str` (always representable by
`unescapeBytesSpec_length_le`).
Claim: `conditional` on `UnescapeContract`. -/
@[step]
theorem escape.unescape_spec (s : Str)
    (h_unesc : UnescapeContract) :
    escape.unescape s ⦃ (v : Vec U8) => v.val = unescapeBytesSpec s.val ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::unescape_os`**

`opaque-passthrough` over `OsStr::to_string_lossy`, `Cow::deref`, and
`escape::unescape`: handles BOTH `.Borrowed` (valid UTF-8) and `.Owned`
(lossy-replaced invalid UTF-8, e.g. Unix `abc \xFF xyz`), unescaping the
lossy byte view via `unescapeBytesSpec (lossyUtf8Bytes (osBytes string))`.
Claim: `conditional` on `h_lossy`, `GrepCliAllocContract`, and
`UnescapeContract`. -/
@[step]
theorem escape.unescape_os_spec (osBytes : OsStr → List U8) (string : OsStr)
    (h_lossy : OsStr.to_string_lossy string ⦃ (c : alloc.borrow.Cow Str String) =>
      match c with
      | .Borrowed s =>
        utf8FirstError (osBytes string) = none ∧ s.val = lossyUtf8Bytes (osBytes string)
      | .Owned st =>
        StringFitsUsize st ∧ stringUtf8Bytes st = lossyUtf8Bytes (osBytes string) ⦄)
    (h_alloc : GrepCliAllocContract)
    (h_unesc : UnescapeContract) :
    escape.unescape_os string ⦃ (v : Vec U8) =>
      v.val = unescapeBytesSpec (lossyUtf8Bytes (osBytes string)) ⦄ := by
  sorry

end grep_cli
