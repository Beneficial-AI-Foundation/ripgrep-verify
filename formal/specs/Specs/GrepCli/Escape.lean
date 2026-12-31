import Proofs.GrepCli.Escape

/-!
# Public API Specification Restatements for `grep_cli::escape` (`Specs.GrepCli.Escape`)

Restates every theorem declared in `Proofs.GrepCli.Escape` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.GrepCli

namespace grep_cli

open std.ffi.os_str

recall escape.escape_spec (escFn : List U8 → String) (bytes : Slice U8)
  (h_esc : EscapeBytesModel escFn escape.escape) :
  escape.escape bytes ⦃ (s : String) => s = escFn bytes.val ⦄

recall escape.escape_os_spec (escOsFn : OsStr → String) (string : OsStr)
  (h_esc : EscapeOsModel escOsFn escape.escape_os) :
  escape.escape_os string ⦃ (s : String) => s = escOsFn string ⦄

recall escape.unescape_spec (unescFn : List U8 → List U8) (s : Str)
  (h_unesc : UnescapeModel unescFn escape.unescape)
  (h_len : (unescFn s.val).length ≤ Usize.max) :
  escape.unescape s ⦃ (v : Vec U8) => v.val = unescFn s.val ⦄

recall escape.unescape_os_spec (unescFn : List U8 → List U8)
  (string : OsStr) (lossyStr : Str)
  (h_lossy : OsStr.to_string_lossy string ⦃ c => c = .Borrowed lossyStr ⦄)
  (h_alloc : GrepCliAllocContract)
  (h_unesc : UnescapeModel unescFn escape.unescape)
  (h_len : (unescFn lossyStr.val).length ≤ Usize.max) :
  escape.unescape_os string ⦃ (v : Vec U8) => v.val = unescFn lossyStr.val ⦄

end grep_cli
