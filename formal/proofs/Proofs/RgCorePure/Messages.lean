import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Message & Path/Error Escaping Specifications (`rg::messages`)

Covers path and error-tree control-character escaping (`escape_path`,
`stderr_path`, `escape_error`, `stderr_error`) plus the out-of-bound stack
overflow companion (`escape_error_stack_overflow_spec`). The six global
`AtomicBool` flag accessors (`messages`, `set_messages`, `ignore_messages`,
`set_ignore_messages`, `errored`, `set_errored`) are intentionally deferred
because pinned Aeneas translates global statics as pure `new false` calls
without threading global mutable state.
-/

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.Defs.RgCorePure

namespace rg.messages

/-- **Spec theorem for `rg::messages::escape_path`**

Converts `path` lossily to bytes and replaces control bytes via
`grep_printer::util::replace_controls` (guarded by representable escaped byte
length `≤ isizeMaxNat`), returning `Cow::Borrowed path` when clean and
`Cow::Owned pb` matching `escapePathOwned path` when control bytes occur.
Claim: `conditional` on `h_fit`, `h_p2b`, `h_b2p`, `h_alloc`, and `h_prn`. -/
@[step]
theorem escape_path_spec (path : FsPath)
    (h_fit : (replaceControlBytes (pathLossyBytes path)).length ≤ isizeMaxNat)
    (h_p2b : RgPathToBytesLossyContract)
    (h_b2p : RgBytesToPathLossyContract)
    (h_alloc : RgAllocContract)
    (h_prn : RgGrepPrinterContract) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      escapedPathPost path (pathHasCtrl path) (escapePathOwned path) result ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::stderr_path`**

Escapes `path` via `escape_path` iff `stderr().is_terminal()` is true
(`stderrIsTermView = true`), and otherwise returns `Cow::Borrowed path`
unchanged.
Claim: `conditional` on `h_fit`, `h_p2b`, `h_b2p`, `h_alloc`, `h_prn`, and
`h_std`. -/
@[step]
theorem stderr_path_spec (path : FsPath)
    (h_fit : (replaceControlBytes (pathLossyBytes path)).length ≤ isizeMaxNat)
    (h_p2b : RgPathToBytesLossyContract)
    (h_b2p : RgBytesToPathLossyContract)
    (h_alloc : RgAllocContract)
    (h_prn : RgGrepPrinterContract)
    (h_std : RgStdContract) :
    stderr_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      if stderrIsTermView then
        escapedPathPost path (pathHasCtrl path) (escapePathOwned path) result
      else
        result = .Borrowed path ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::escape_error`**

Iteratively walks an `ignore::Error` tree whose live frame stack fits within
`isize::MAX` bytes (`errTreeLiveFrames err * 64 ≤ isizeMaxNat`) and whose
embedded paths have representable escaped bytes (`errTreePathsFit err`),
returning the structure-preserving tree `escapeErrorTree escapePathBufView err`
(preserving child order and all non-path payloads).
Claim: `conditional` on `h_depth`, `h_paths`, `h_p2b`, `h_b2p`, `h_alloc`,
`h_prn`, and `h_std`. -/
@[step]
theorem escape_error_spec (err : IgnoreErr)
    (h_depth : errTreeLiveFrames err * 64 ≤ isizeMaxNat)
    (h_paths : errTreePathsFit err)
    (h_p2b : RgPathToBytesLossyContract)
    (h_b2p : RgBytesToPathLossyContract)
    (h_alloc : RgAllocContract)
    (h_prn : RgGrepPrinterContract)
    (h_std : RgStdContract) :
    escape_error err ⦃ (result : IgnoreErr) =>
      result = escapeErrorTree escapePathBufView err ⦄ := by
  sorry

/-- **Out-of-bound failure companion for `rg::messages::escape_error`**

Accounts for inputs outside `escape_error_spec`'s live-frame bound: a finite
chain of `Usize.max + 1` nested `WithDepth` wrappers invokes no path conversion
and fails when the explicit `Frame` stack push exceeds `Usize.max`.
Claim: `exact`. -/
theorem escape_error_stack_overflow_spec :
    ∃ e : Error, escape_error (mkDeepDepthErr (Usize.max + 1)) = fail e := by
  sorry

/-- **Spec theorem for `rg::messages::stderr_error`**

When `stderr().is_terminal()` is true (`stderrIsTermView = true`), escapes all
embedded paths via `escape_error` under its live-frame and path-capacity
bounds; when stderr is not a terminal, returns `err` unchanged.
Claim: `conditional` on `h_depth`, `h_paths`, `h_p2b`, `h_b2p`, `h_alloc`,
`h_prn`, and `h_std`. -/
@[step]
theorem stderr_error_spec (err : IgnoreErr)
    (h_depth : errTreeLiveFrames err * 64 ≤ isizeMaxNat)
    (h_paths : errTreePathsFit err)
    (h_p2b : RgPathToBytesLossyContract)
    (h_b2p : RgBytesToPathLossyContract)
    (h_alloc : RgAllocContract)
    (h_prn : RgGrepPrinterContract)
    (h_std : RgStdContract) :
    stderr_error err ⦃ (result : IgnoreErr) =>
      result = if stderrIsTermView then escapeErrorTree escapePathBufView err
               else err ⦄ := by
  sorry

end rg.messages
