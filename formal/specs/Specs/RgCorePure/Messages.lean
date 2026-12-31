import Proofs.RgCorePure.Messages

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.Defs.RgCorePure

namespace rg.messages

recall messages_spec (h_std : RgStdExtContract) :
    messages ⦃ (_ : Bool) => True ⦄

recall set_messages_spec (yes : Bool) (h_std : RgStdExtContract) :
    set_messages yes ⦃ (_ : Unit) => True ⦄

recall ignore_messages_spec (h_std : RgStdExtContract) :
    ignore_messages ⦃ (_ : Bool) => True ⦄

recall set_ignore_messages_spec (yes : Bool) (h_std : RgStdExtContract) :
    set_ignore_messages yes ⦃ (_ : Unit) => True ⦄

recall errored_spec (h_std : RgStdExtContract) :
    errored ⦃ (_ : Bool) => True ⦄

recall set_errored_spec (h_std : RgStdExtContract) :
    set_errored ⦃ (_ : Unit) => True ⦄

recall escape_path_spec (path : FsPath)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      match result with
      | .Borrowed p => p = path
      | .Owned _ => True ⦄

recall stderr_path_spec (path : FsPath)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    stderr_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      match result with
      | .Borrowed p => p = path
      | .Owned _ => True ⦄

recall escape_error_spec (err : IgnoreErr)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    escape_error err ⦃ (_ : IgnoreErr) => True ⦄

recall stderr_error_spec (err : IgnoreErr)
    (h_msg : RgMessagesOpaqueContract) (h_std : RgStdExtContract) :
    stderr_error err ⦃ (_ : IgnoreErr) => True ⦄

end rg.messages
