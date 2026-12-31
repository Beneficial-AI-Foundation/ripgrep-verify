import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.Defs.RgCorePure

namespace rg.messages

/-- **Spec theorem for `rg::messages::messages`**

Loads the global `MESSAGES` atomic flag with `Relaxed` ordering.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `AtomicBool::load`;
assumed contract: `RgStdExtContract`). -/
@[step]
theorem messages_spec (h_std : RgStdExtContract) :
    messages ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::set_messages`**

Stores `yes` to the global `MESSAGES` atomic flag with `Relaxed` ordering.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `AtomicBool::store`;
assumed contract: `RgStdExtContract`). -/
@[step]
theorem set_messages_spec (yes : Bool) (h_std : RgStdExtContract) :
    set_messages yes ⦃ (_ : Unit) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::ignore_messages`**

Loads the global `IGNORE_MESSAGES` atomic flag with `Relaxed` ordering.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `AtomicBool::load`;
assumed contract: `RgStdExtContract`). -/
@[step]
theorem ignore_messages_spec (h_std : RgStdExtContract) :
    ignore_messages ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::set_ignore_messages`**

Stores `yes` to the global `IGNORE_MESSAGES` atomic flag with `Relaxed` ordering.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `AtomicBool::store`;
assumed contract: `RgStdExtContract`). -/
@[step]
theorem set_ignore_messages_spec (yes : Bool) (h_std : RgStdExtContract) :
    set_ignore_messages yes ⦃ (_ : Unit) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::errored`**

Loads the global `ERRORED` atomic flag with `Relaxed` ordering.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `AtomicBool::load`;
assumed contract: `RgStdExtContract`). -/
@[step]
theorem errored_spec (h_std : RgStdExtContract) :
    errored ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::set_errored`**

Stores `true` to the global `ERRORED` atomic flag with `Relaxed` ordering.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `AtomicBool::store`;
assumed contract: `RgStdExtContract`). -/
@[step]
theorem set_errored_spec (h_std : RgStdExtContract) :
    set_errored ⦃ (_ : Unit) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::escape_path`**

Replaces ASCII/Unicode control characters in `path` via `replace_controls`,
returning `Cow::Borrowed path` when no escaping was needed and `Cow::Owned`
otherwise.
Claim: `conditional` on `h_msg` and `h_std`. -/
@[step]
theorem escape_path_spec (path : FsPath)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      match result with
      | .Borrowed p => p = path
      | .Owned _ => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::stderr_path`**

Escapes `path` via `escape_path` when stderr is a terminal, and returns
`Cow::Borrowed path` directly when stderr is not a terminal.
Claim: `conditional` on `h_msg` and `h_std`. -/
@[step]
theorem stderr_path_spec (path : FsPath)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    stderr_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      match result with
      | .Borrowed p => p = path
      | .Owned _ => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::escape_error`**

Iteratively walks an `ignore::Error` tree (using an explicit `Frame` stack)
and escapes all embedded paths via `escape_path`, preserving the error tree
structure.
Claim: `conditional` on `h_msg` and `h_std`. -/
@[step]
theorem escape_error_spec (err : IgnoreErr)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    escape_error err ⦃ (_ : IgnoreErr) => True ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::stderr_error`**

Escapes embedded paths via `escape_error` when stderr is a terminal, and
returns `err` unchanged when stderr is not a terminal.
Claim: `conditional` on `h_msg` and `h_std`. -/
@[step]
theorem stderr_error_spec (err : IgnoreErr)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    stderr_error err ⦃ (_ : IgnoreErr) => True ⦄ := by
  sorry

end rg.messages
