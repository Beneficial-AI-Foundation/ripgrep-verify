import Proofs.RgCorePure.Messages

/-!
# Public Spec Recalls for `rg::messages`

The six global `AtomicBool` switch functions (`messages`, `set_messages`,
`ignore_messages`, `set_ignore_messages`, `errored`, `set_errored`) are
deferred due to Aeneas global-mutable-state erasure.
-/

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace Specs.RgCorePure.Messages

recall rg.messages.escape_path_spec (env : RgEnv) (path : FsPath)
    (h_rep : (platformLossyBytes env.platform (env.pathBytes path)).length ≤ Usize.max)
    (h_fit : pathBytesEscapeFits env.platform (env.pathBytes path))
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      escapedPathPost env path result ⦄

recall rg.messages.stderr_path_spec (env : RgEnv) (path : FsPath)
    (h_rep : env.stderrIsTerm = true →
      (platformLossyBytes env.platform (env.pathBytes path)).length ≤ Usize.max)
    (h_fit : env.stderrIsTerm = true →
      pathBytesEscapeFits env.platform (env.pathBytes path))
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (h_fs : RgFsEnvSortModel env) :
    stderr_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      if env.stderrIsTerm then
        escapedPathPost env path result
      else
        result = .Borrowed path ⦄

recall rg.messages.escape_error_spec (env : RgEnv) (err : IgnoreErr)
    (h_depth : NativeGrowFitsIsize (errTreeMaxStack err) 64)
    (h_rep : ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_paths : errTreePathsFit env err)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_error err ⦃ (result : IgnoreErr) =>
      escapeErrorTreeRel env err result ⦄

recall rg.messages.escape_error_stack_overflow_spec :
    escape_error (mkDeepDepthErr (Usize.max + 1)) = fail .maximumSizeExceeded

recall rg.messages.stderr_error_spec (env : RgEnv) (err : IgnoreErr)
    (h_depth : env.stderrIsTerm = true →
      NativeGrowFitsIsize (errTreeMaxStack err) 64)
    (h_rep : env.stderrIsTerm = true → ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_paths : env.stderrIsTerm = true → errTreePathsFit env err)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (h_fs : RgFsEnvSortModel env) :
    stderr_error err ⦃ (result : IgnoreErr) =>
      if env.stderrIsTerm then
        escapeErrorTreeRel env err result
      else
        result = err ⦄

end Specs.RgCorePure.Messages
