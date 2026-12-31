import Proofs.GrepCli.Lib

/-!
# Public API Specification Restatements for `grep_cli` root (`Specs.GrepCli.Lib`)

Restates every theorem declared in `Proofs.GrepCli.Lib` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open std.io.stdio std.os.fd.owned std.fs
open std.io.stdio.Stdin.Insts std.io.stdio.Stdout.Insts std.io.stdio.Stderr.Insts
open std.fs.File.Insts std.fs.FileType.Insts

recall is_tty_stdin_spec (isTty : Bool)
  (h_stdin : stdin ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄) :
  is_tty_stdin ⦃ (b : Bool) => b = isTty ⦄

recall is_tty_stdout_spec (isTty : Bool)
  (h_stdout : stdout ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄) :
  is_tty_stdout ⦃ (b : Bool) => b = isTty ⦄

recall is_tty_stderr_spec (isTty : Bool)
  (h_stderr : stderr ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄) :
  is_tty_stderr ⦃ (b : Bool) => b = isTty ⦄

recall is_readable_stdin_terminal_spec
  (h_tty : stdin ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = true ⦄ ⦄) :
  is_readable_stdin ⦃ (b : Bool) => b = false ⦄

recall is_readable_stdin_unix_spec (cloneOk mdOk isFile isFifo isSock : Bool)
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
    b = (cloneOk && mdOk && (isFile || isFifo || isSock)) ⦄

end grep_cli
