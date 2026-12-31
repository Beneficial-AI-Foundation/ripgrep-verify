import Proofs.RgCorePure.Messages

/-!
# Public Spec Recalls for `rg::messages`

The six global `AtomicBool` switch functions (`messages`, `set_messages`,
`ignore_messages`, `set_ignore_messages`, `errored`, `set_errored`) are
deferred due to Aeneas global-mutable-state erasure.
-/

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Messages

recall rg.messages.escape_path_spec (path : FsPath)
    (h_fit : (replaceControlBytes (pathLossyBytes path)).length ≤ isizeMaxNat)
    (h_p2b : RgPathToBytesLossyContract)
    (h_b2p : RgBytesToPathLossyContract)
    (h_alloc : RgAllocContract)
    (h_prn : RgGrepPrinterContract) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      escapedPathPost path (pathHasCtrl path) (escapePathOwned path) result ⦄

recall rg.messages.stderr_path_spec (path : FsPath)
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
        result = .Borrowed path ⦄

recall rg.messages.escape_error_spec (err : IgnoreErr)
    (h_depth : errTreeLiveFrames err * 64 ≤ isizeMaxNat)
    (h_paths : errTreePathsFit err)
    (h_p2b : RgPathToBytesLossyContract)
    (h_b2p : RgBytesToPathLossyContract)
    (h_alloc : RgAllocContract)
    (h_prn : RgGrepPrinterContract)
    (h_std : RgStdContract) :
    escape_error err ⦃ (result : IgnoreErr) =>
      result = escapeErrorTree escapePathBufView err ⦄

recall rg.messages.escape_error_stack_overflow_spec :
    ∃ e : Error, escape_error (mkDeepDepthErr (Usize.max + 1)) = fail e

recall rg.messages.stderr_error_spec (err : IgnoreErr)
    (h_depth : errTreeLiveFrames err * 64 ≤ isizeMaxNat)
    (h_paths : errTreePathsFit err)
    (h_p2b : RgPathToBytesLossyContract)
    (h_b2p : RgBytesToPathLossyContract)
    (h_alloc : RgAllocContract)
    (h_prn : RgGrepPrinterContract)
    (h_std : RgStdContract) :
    stderr_error err ⦃ (result : IgnoreErr) =>
      result = if stderrIsTermView then escapeErrorTree escapePathBufView err
               else err ⦄

end Specs.RgCorePure.Messages
