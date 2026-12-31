import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli` root module (`Proofs.GrepCli.Lib`)

Covers the 4 public top-level functions of `crates/cli/src/lib.rs`:
- `is_readable_stdin`
- `is_tty_stdin`
- `is_tty_stdout`
- `is_tty_stderr`
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open std.io.stdio std.os.fd.owned std.fs
open std.io.stdio.Stdin.Insts std.io.stdio.Stdout.Insts std.io.stdio.Stderr.Insts
open std.fs.File.Insts std.fs.FileType.Insts

/-- **Spec theorem for `grep_cli::is_tty_stdin`**

Returns whether standard input is connected to a terminal.
Claim: `conditional` on `h_stdin` and `h_tty`. -/
@[step]
theorem is_tty_stdin_spec (isTty : Bool)
    (h_stdin : stdin ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄) :
    is_tty_stdin ⦃ (b : Bool) => b = isTty ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::is_tty_stdout`**

Returns whether standard output is connected to a terminal.
Claim: `conditional` on `h_stdout`. -/
@[step]
theorem is_tty_stdout_spec (isTty : Bool)
    (h_stdout : stdout ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄) :
    is_tty_stdout ⦃ (b : Bool) => b = isTty ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::is_tty_stderr`**

Returns whether standard error is connected to a terminal.
Claim: `conditional` on `h_stderr`. -/
@[step]
theorem is_tty_stderr_spec (isTty : Bool)
    (h_stderr : stderr ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄) :
    is_tty_stderr ⦃ (b : Bool) => b = isTty ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::is_readable_stdin` (terminal case)**

When stdin is a terminal, immediately returns `false` without inspecting file
descriptors or metadata.
Claim: `conditional` on `h_tty`. -/
@[step]
theorem is_readable_stdin_terminal_spec
    (h_tty : stdin ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = true ⦄ ⦄) :
    is_readable_stdin ⦃ (b : Bool) => b = false ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::is_readable_stdin` (non-terminal Unix case)**

When stdin is not a terminal on Unix, inspects the cloned stdin fd metadata and
returns `isFile || isFifo || isSocket`, falling back conservatively to `false`
if fd cloning or metadata lookup fails.
Claim: `conditional` on `LogStdinResContract`, `LogStdinErrContract`, and the
Unix stdio/fd/metadata boundary contracts. -/
@[step]
theorem is_readable_stdin_unix_spec (cloneOk mdOk isFile isFifo isSock : Bool)
    (h_log_res : LogStdinResContract)
    (h_log_err : LogStdinErrContract)
    (h_not_tty : stdin ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = false ⦄ ⦄)
    (h_fd : stdin ⦃ s => StdOsFdOwnedAsFd.as_fd s ⦃ bf =>
      BorrowedFd.try_clone_to_owned bf ⦃ r =>
        match r with
        | .Ok fd => cloneOk = true ∧ CoreConvertFromOwnedFd.from fd ⦃ f =>
            File.metadata f ⦃ r1 =>
              match r1 with
              | .Ok md => mdOk = true ∧ Metadata.file_type md ⦃ ft =>
                  FileType.is_file ft ⦃ b1 => b1 = isFile ⦄ ∧
                  StdOsUnixFsFileTypeExt.is_fifo ft ⦃ b2 => b2 = isFifo ⦄ ∧
                  StdOsUnixFsFileTypeExt.is_socket ft ⦃ b3 => b3 = isSock ⦄ ⦄
              | .Err _ => mdOk = false ⦄ ⦄
        | .Err _ => cloneOk = false ⦄ ⦄ ⦄) :
    is_readable_stdin ⦃ (b : Bool) =>
      b = (cloneOk && mdOk && (isFile || isFifo || isSock)) ⦄ := by
  sorry

end grep_cli
