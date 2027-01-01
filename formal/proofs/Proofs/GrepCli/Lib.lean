import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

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
@[step]
theorem is_tty_stdin_spec (isTty : Bool)
    (h_stdin : stdin ⦃ (s : Stdin) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = isTty ⦄ ⦄) :
    is_tty_stdin ⦃ (b : Bool) => b = isTty ⦄ := by
  unfold is_tty_stdin
  apply WP.spec_bind h_stdin
  intro s hs
  exact hs

/-- **Spec theorem for `grep_cli::is_tty_stdout`**

`opaque-passthrough`: forwards directly to `std::io::stdout().is_terminal()`
(`ext-grep_cli-std`), assuming `h_stdout`; no additional translated logic
exists.
Claim: `conditional` on `h_stdout`. -/
@[step]
theorem is_tty_stdout_spec (isTty : Bool)
    (h_stdout : stdout ⦃ (s : Stdout) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = isTty ⦄ ⦄) :
    is_tty_stdout ⦃ (b : Bool) => b = isTty ⦄ := by
  unfold is_tty_stdout
  apply WP.spec_bind h_stdout
  intro s hs
  exact hs

/-- **Spec theorem for `grep_cli::is_tty_stderr`**

`opaque-passthrough`: forwards directly to `std::io::stderr().is_terminal()`
(`ext-grep_cli-std`), assuming `h_stderr`; no additional translated logic
exists.
Claim: `conditional` on `h_stderr`. -/
@[step]
theorem is_tty_stderr_spec (isTty : Bool)
    (h_stderr : stderr ⦃ (s : Stderr) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = isTty ⦄ ⦄) :
    is_tty_stderr ⦃ (b : Bool) => b = isTty ⦄ := by
  unfold is_tty_stderr
  apply WP.spec_bind h_stderr
  intro s hs
  exact hs

/-- **Spec theorem for `grep_cli::is_readable_stdin` (terminal case)**

When stdin is a terminal, immediately returns `false` without inspecting file
descriptors or metadata.
Claim: `conditional` on `h_tty`. -/
@[step]
theorem is_readable_stdin_terminal_spec
    (h_tty : stdin ⦃ (s : Stdin) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = true ⦄ ⦄) :
    is_readable_stdin ⦃ (b : Bool) => b = false ⦄ := by
  unfold is_readable_stdin
  apply WP.spec_bind h_tty
  intro s hs
  apply WP.spec_bind hs
  intro b hb
  subst hb
  simp

/-- **Spec theorem for `grep_cli::is_readable_stdin` (non-terminal Unix case)**

When stdin is not a terminal on Unix, inspects the cloned stdin fd metadata and
returns `isFile || isFifo || isSocket`, falling back conservatively to `false`
if fd cloning or metadata lookup fails.
Claim: `conditional` on `LogStdinResContract`, `LogStdinErrContract`,
`h_not_tty`, and `h_fd`. -/
@[step]
theorem is_readable_stdin_unix_spec (cloneOk mdOk isFile isFifo isSock : Bool)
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
      b = (cloneOk && mdOk && (isFile || isFifo || isSock)) ⦄ := by
  unfold is_readable_stdin
  apply WP.spec_bind h_not_tty
  intro s hs
  apply WP.spec_bind hs
  intro b hb
  subst hb
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold is_readable_stdin.imp
  apply WP.spec_bind h_fd
  intro s1 hs1
  apply WP.spec_bind hs1
  intro bf hbf
  apply WP.spec_bind hbf
  intro r hr
  cases r with
  | Err err =>
    subst hr
    dsimp only
    step as ⟨i, hi⟩
    apply WP.spec_bind (h_log_err i false err)
    intro _ _
    simp
  | Ok fd =>
    rcases hr with ⟨hclone, hfile⟩
    subst hclone
    apply WP.spec_bind hfile
    intro f hf
    apply WP.spec_bind hf
    intro r1 hr1
    cases r1 with
    | Err err =>
      subst hr1
      dsimp only
      step as ⟨i, hi⟩
      apply WP.spec_bind (h_log_err i true err)
      intro _ _
      simp
    | Ok md =>
      rcases hr1 with ⟨hmd, hft⟩
      subst hmd
      apply WP.spec_bind hft
      intro ft ⟨h1, h2, h3⟩
      apply WP.spec_bind h1
      intro b1 hb1; subst hb1
      apply WP.spec_bind h2
      intro b2 hb2; subst hb2
      apply WP.spec_bind h3
      intro b3 hb3; subst hb3
      have hcomb :
          (if b1 = true then ok true else if b2 = true then ok true else ok b3) ⦃
            (r : Bool) => r = (b1 || b2 || b3) ⦄ := by
        cases b1 <;> cases b2 <;> simp
      apply WP.spec_bind hcomb
      intro is_readable hread
      subst hread
      apply WP.spec_bind (h_log_res 209#u32 b1 b2 b3 (b1 || b2 || b3))
      intro _ _
      simp

end grep_cli
