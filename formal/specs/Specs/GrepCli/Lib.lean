import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Lib

/-!
# Specifications for `grep_cli` root module (`Proofs.GrepCli.Lib`)

Covers the 4 public top-level functions of `crates/cli/src/lib.rs`:
- `is_readable_stdin`
- `is_tty_stdin` (`opaque-passthrough`)
- `is_tty_stdout` (`opaque-passthrough`)
- `is_tty_stderr` (`opaque-passthrough`)
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open std.io.stdio std.os.fd.owned std.fs
open std.io.stdio.Stdin.Insts std.io.stdio.Stdout.Insts std.io.stdio.Stderr.Insts
open std.fs.File.Insts std.fs.FileType.Insts

/-- **Spec theorem for `grep_cli::is_tty_stdin`**

`opaque-passthrough`: forwards directly to `std::io::stdin().is_terminal()`
(`ext-grep_cli-std`), assuming `h_stdin`; no additional translated logic
exists.
Claim: `conditional` on `h_stdin`. -/
recall is_tty_stdin_spec (isTty : Bool)
    (h_stdin : stdin ⦃ (s : Stdin) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = isTty ⦄ ⦄) :
    is_tty_stdin ⦃ (b : Bool) => b = isTty ⦄

/-- **Spec theorem for `grep_cli::is_tty_stdout`**

`opaque-passthrough`: forwards directly to `std::io::stdout().is_terminal()`
(`ext-grep_cli-std`), assuming `h_stdout`; no additional translated logic
exists.
Claim: `conditional` on `h_stdout`. -/
recall is_tty_stdout_spec (isTty : Bool)
    (h_stdout : stdout ⦃ (s : Stdout) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = isTty ⦄ ⦄) :
    is_tty_stdout ⦃ (b : Bool) => b = isTty ⦄

/-- **Spec theorem for `grep_cli::is_tty_stderr`**

`opaque-passthrough`: forwards directly to `std::io::stderr().is_terminal()`
(`ext-grep_cli-std`), assuming `h_stderr`; no additional translated logic
exists.
Claim: `conditional` on `h_stderr`. -/
recall is_tty_stderr_spec (isTty : Bool)
    (h_stderr : stderr ⦃ (s : Stderr) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = isTty ⦄ ⦄) :
    is_tty_stderr ⦃ (b : Bool) => b = isTty ⦄

/-- **Spec theorem for `grep_cli::is_readable_stdin` (terminal case)**

When stdin is a terminal, immediately returns `false` without inspecting file
descriptors or metadata.
Claim: `conditional` on `h_tty`. -/
recall is_readable_stdin_terminal_spec
    (h_tty : stdin ⦃ (s : Stdin) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = true ⦄ ⦄) :
    is_readable_stdin ⦃ (b : Bool) => b = false ⦄

/-- **Spec theorem for `grep_cli::is_readable_stdin` (non-terminal Unix case)**

When stdin is not a terminal on Unix, inspects the cloned stdin fd metadata and
returns `isFile || isFifo || isSocket`, falling back conservatively to `false`
if fd cloning or metadata lookup fails.
Claim: `conditional` on `LogStdinResContract`, `LogStdinErrContract`,
`h_not_tty`, and `h_fd`. -/
recall is_readable_stdin_unix_spec (cloneOk mdOk isFile isFifo isSock : Bool)
    (h_log_res : LogStdinResContract)
    (h_log_err : LogStdinErrContract)
    (h_not_tty : stdin ⦃ (s : Stdin) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = false ⦄ ⦄)
    (h_fd : stdin ⦃ (s : Stdin) => StdOsFdOwnedAsFd.as_fd s ⦃ (bf : BorrowedFd) =>
      BorrowedFd.try_clone_to_owned bf ⦃ (r : core.result.Result OwnedFd IoErr) =>
        match r with
        | .Ok fd => cloneOk = true ∧ CoreConvertFromOwnedFd.from fd ⦃ (f : File) =>
            File.metadata f ⦃ (r1 : core.result.Result Metadata IoErr) =>
              match r1 with
              | .Ok md => mdOk = true ∧ Metadata.file_type md ⦃ (ft : FileType) =>
                  FileType.is_file ft ⦃ (b1 : Bool) => b1 = isFile ⦄ ∧
                  StdOsUnixFsFileTypeExt.is_fifo ft ⦃ (b2 : Bool) => b2 = isFifo ⦄ ∧
                  StdOsUnixFsFileTypeExt.is_socket ft ⦃ (b3 : Bool) => b3 = isSock ⦄ ⦄
              | .Err _ => mdOk = false ⦄ ⦄
        | .Err _ => cloneOk = false ⦄ ⦄ ⦄) :
    is_readable_stdin ⦃ (b : Bool) =>
      b = (cloneOk && mdOk && (isFile || isFifo || isSock)) ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_cli.is_tty_stdin_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Stdin,
 stdin,
 Stdin.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms is_tty_stdin_spec

/--
info: 'grep_cli.is_tty_stdout_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Stdout,
 stdout,
 Stdout.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms is_tty_stdout_spec

/--
info: 'grep_cli.is_tty_stderr_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Stderr,
 stderr,
 Stderr.Insts.StdIoStdioIsTerminal.is_terminal]
-/
#guard_msgs in
#print axioms is_tty_stderr_spec

/--
info: 'grep_cli.is_readable_stdin_terminal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log_stdin_err,
 log_stdin_res,
 File,
 FileType,
 Metadata,
 core.io.error.Error,
 File.metadata,
 FileType.is_file,
 Metadata.file_type,
 Stdin,
 stdin,
 BorrowedFd,
 OwnedFd,
 CoreConvertFromOwnedFd.from,
 StdOsUnixFsFileTypeExt.is_fifo,
 StdOsUnixFsFileTypeExt.is_socket,
 BorrowedFd.try_clone_to_owned,
 Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 StdOsFdOwnedAsFd.as_fd]
-/
#guard_msgs in
#print axioms is_readable_stdin_terminal_spec

/--
info: 'grep_cli.is_readable_stdin_unix_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log_stdin_err,
 log_stdin_res,
 File,
 FileType,
 Metadata,
 core.io.error.Error,
 File.metadata,
 FileType.is_file,
 Metadata.file_type,
 Stdin,
 stdin,
 BorrowedFd,
 OwnedFd,
 CoreConvertFromOwnedFd.from,
 StdOsUnixFsFileTypeExt.is_fifo,
 StdOsUnixFsFileTypeExt.is_socket,
 BorrowedFd.try_clone_to_owned,
 Stdin.Insts.StdIoStdioIsTerminal.is_terminal,
 StdOsFdOwnedAsFd.as_fd]
-/
#guard_msgs in
#print axioms is_readable_stdin_unix_spec

-- === End axiom guards ===

end grep_cli
