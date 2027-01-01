import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Message & Path/Error Escaping Specifications (`rg::messages`)

Covers path and error-tree control-character escaping (`escape_path`,
`stderr_path`, `escape_error`, `stderr_error`) plus the exact out-of-bound
extracted stack-limit companion (`escape_error_stack_overflow_spec`).

## Scope, Patched Traversal, and Deferred Boundaries
- **Control-unit semantics**: uses `Specs.PureCodecs.{hasControlUnit,
  replaceControlsBytes}` matching `grep_printer::util::replace_controls`
  (replaces all C0 incl. `\t`/`\n`/`\r`, DEL, 2-byte encoded UTF-8 C1
  `U+0080..=U+009F` as one unit, and standalone invalid bytes `0x80..=0x9F`).
- **Patched iterative vs original recursive `escape_error`**: translation patch
  `0052-rg-core-messages.patch` replaces upstream recursive `escape_error` with
  an iterative heap `Vec<Frame>` traversal (`sizeof(Frame) ≤ 64` bytes).
  `escape_error_spec` certifies the **extracted patched iterative traversal**
  under `NativeGrowFitsIsize (errTreeMaxStack err) 64` (exact live frame count
  `0` for leaves / empty `Partial`, `1 + max child` for non-empty `Partial` and
  unary wrappers). Stack safety of the unpatched recursive Rust source
  (`crates/core/messages.rs:177`) additionally requires `errTreeMaxStack err` to
  fit within the target OS thread-stack frame budget (a separate native runtime
  assumption not implied by heap-vector capacity).
- **Deferred global statics**: the six global `AtomicBool` flag accessors
  (`messages`, `set_messages`, `ignore_messages`, `set_ignore_messages`,
  `errored`, `set_errored`) are explicitly deferred because pinned Aeneas
  translates global statics as pure `new false` calls without threading global
  mutable state.
-/

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace rg.messages

/-- **Spec theorem for `rg::messages::escape_path`**

Converts `path` via platform-indexed `path_to_bytes_lossy` (`RgPathLossyModel`)
and replaces UTF-8 control units via `grep_printer::util::replace_controls`
(`ReplaceControlsModel`), returning `Cow::Borrowed path` when clean and
`Cow::Owned pb` with `env.pathBufBytes pb = escapePathExpectedBytes
env.platform (env.pathBytes path)` when any control unit occurs. Growth guard
`h_fit` applies only when a control unit triggers allocation.
Claim: `conditional` on `h_rep`, `h_fit`, `h_lossy` (`RgPathLossyModel env`),
and `h_ctrl` (`ReplaceControlsModel rgReplaceControls`). -/
@[step]
theorem escape_path_spec (env : RgEnv) (path : FsPath)
    (h_rep : (platformLossyBytes env.platform (env.pathBytes path)).length ≤ Usize.max)
    (h_fit : pathBytesEscapeFits env.platform (env.pathBytes path))
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      escapedPathPost env path result ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::stderr_path`**

Escapes `path` via `escape_path` iff `stderr().is_terminal()` is true
(`env.stderrIsTerm = true`), and otherwise returns `Cow::Borrowed path`
unchanged without requiring path-lossy or allocation-growth preconditions.
Claim: `conditional` on `h_rep`, `h_fit`, `h_lossy` (`RgPathLossyModel env`),
`h_ctrl` (`ReplaceControlsModel rgReplaceControls`), and `h_fs`
(`RgFsEnvSortModel env`). -/
@[step]
theorem stderr_path_spec (env : RgEnv) (path : FsPath)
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
        result = .Borrowed path ⦄ := by
  sorry

/-- **Spec theorem for `rg::messages::escape_error`**

Certifies the **extracted patched iterative traversal** (`0052-rg-core-messages.patch`)
on an `ignore::Error` tree whose exact maximum live `Frame` stack satisfies
amortized heap growth `NativeGrowFitsIsize (errTreeMaxStack err) 64` and whose
embedded paths satisfy representability (`h_rep`) and control-branch growth
(`h_paths`), returning an error tree related to `err` by `escapeErrorTreeRel env`
(preserving tree shape, child order, and non-path payloads while transforming
every embedded `PathBuf` via `escapePathExpectedBytes`). Native call-stack
safety of the unpatched recursive Rust source additionally requires a native
thread-stack depth assumption outside this heap-vector bound.
Claim: `conditional` on `h_depth`, `h_rep`, `h_paths`, `h_path`
(`RgPathModel env`), `h_lossy` (`RgPathLossyModel env`), `h_pop`
(`VecPopModel`), and `h_ctrl` (`ReplaceControlsModel rgReplaceControls`). -/
@[step]
theorem escape_error_spec (env : RgEnv) (err : IgnoreErr)
    (h_depth : NativeGrowFitsIsize (errTreeMaxStack err) 64)
    (h_rep : ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_paths : errTreePathsFit env err)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_error err ⦃ (result : IgnoreErr) =>
      escapeErrorTreeRel env err result ⦄ := by
  sorry

/-- **Extracted vector-limit failure companion for `rg::messages::escape_error`**

Accounts for inputs exceeding the extracted Aeneas `Vec<Frame>` length bound
(separate from native Rust allocation failure or unpatched call-stack
exhaustion): `mkDeepDepthErr (Usize.max + 1)` pushes `Usize.max` `Frame::Depth`
entries without invoking any path conversion, then fails on the `(Usize.max +
1)`-th push with the exact Aeneas error `Error.maximumSizeExceeded`.
Claim: `exact`. -/
theorem escape_error_stack_overflow_spec :
    escape_error (mkDeepDepthErr (Usize.max + 1)) = fail .maximumSizeExceeded := by
  sorry

/-- **Spec theorem for `rg::messages::stderr_error`**

When `stderr().is_terminal()` is true (`env.stderrIsTerm = true`), escapes all
embedded paths via the patched iterative `escape_error` traversal under its
live-frame and path-capacity bounds (delineated from unpatched native recursive
call-stack limits as in `escape_error_spec`); when stderr is not a terminal,
returns `err` unchanged without requiring traversal or growth bounds.
Claim: `conditional` on `h_depth`, `h_rep`, `h_paths`, `h_path`
(`RgPathModel env`), `h_lossy` (`RgPathLossyModel env`), `h_pop`
(`VecPopModel`), `h_ctrl` (`ReplaceControlsModel rgReplaceControls`), and
`h_fs` (`RgFsEnvSortModel env`). -/
@[step]
theorem stderr_error_spec (env : RgEnv) (err : IgnoreErr)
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
        result = err ⦄ := by
  sorry

end rg.messages
