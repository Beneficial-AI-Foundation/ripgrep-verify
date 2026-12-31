import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::escape` (`Proofs.GrepCli.Escape`)

Covers all 4 public functions of `crates/cli/src/escape.rs`:
- `escape` (`opaque-passthrough`)
- `escape_os` (`opaque-passthrough`)
- `unescape` (`opaque-passthrough`)
- `unescape_os` (transparent wrapper via `to_string_lossy` + `unescape`)
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.GrepCli

namespace grep_cli

open std.ffi.os_str

/-- **Spec theorem for `grep_cli::escape`**

`opaque-passthrough`: forwards directly to the opaque extraction declaration
`escape.escape` (`opaque-024-grep_cli-escape-escape`), assuming
`EscapeBytesModel`; no additional translated glue exists.
Claim: `conditional` on `EscapeBytesModel`. -/
@[step]
theorem escape.escape_spec (escFn : List U8 → String) (bytes : Slice U8)
    (h_esc : EscapeBytesModel escFn escape.escape) :
    escape.escape bytes ⦃ (s : String) => s = escFn bytes.val ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::escape_os`**

`opaque-passthrough`: forwards directly to the opaque extraction declaration
`escape.escape_os` (`opaque-025-grep_cli-escape-escape_os`), assuming
`EscapeOsModel`; no additional translated glue exists.
Claim: `conditional` on `EscapeOsModel`. -/
@[step]
theorem escape.escape_os_spec (escOsFn : OsStr → String) (string : OsStr)
    (h_esc : EscapeOsModel escOsFn escape.escape_os) :
    escape.escape_os string ⦃ (s : String) => s = escOsFn string ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::unescape`**

`opaque-passthrough`: forwards directly to the opaque extraction declaration
`escape.unescape` (`opaque-026-grep_cli-escape-unescape`), assuming
`UnescapeModel`; no additional translated glue exists.
Claim: `conditional` on `UnescapeModel` and `h_len`. -/
@[step]
theorem escape.unescape_spec (unescFn : List U8 → List U8) (s : Str)
    (h_unesc : UnescapeModel unescFn escape.unescape)
    (h_len : (unescFn s.val).length ≤ Usize.max) :
    escape.unescape s ⦃ (v : Vec U8) => v.val = unescFn s.val ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::unescape_os`**

Lossily decodes `string` to UTF-8 via `OsStr::to_string_lossy`, dereferences
the `Cow<str>`, and unescapes it via `escape::unescape`.
Claim: `conditional` on `h_lossy`, `GrepCliAllocContract`, `UnescapeModel`, and
`h_len`. -/
@[step]
theorem escape.unescape_os_spec (unescFn : List U8 → List U8)
    (string : OsStr) (lossyStr : Str)
    (h_lossy : OsStr.to_string_lossy string ⦃ c => c = .Borrowed lossyStr ⦄)
    (h_alloc : GrepCliAllocContract)
    (h_unesc : UnescapeModel unescFn escape.unescape)
    (h_len : (unescFn lossyStr.val).length ≤ Usize.max) :
    escape.unescape_os string ⦃ (v : Vec U8) => v.val = unescFn lossyStr.val ⦄ := by
  sorry

end grep_cli
