import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::wtr` (`Proofs.GrepCli.Wtr`)

Covers all public items of `crates/cli/src/wtr.rs`:
- `stdout`, `stdout_buffered_line`, `stdout_buffered_block`
- `<StandardStream as io::Write>::{write, flush}`
- `<StandardStream as termcolor::WriteColor>::{supports_color,
  supports_hyperlinks, set_color, set_hyperlink, reset, is_synchronous}`
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open wtr.StandardStream.Insts std.io std.io.stdio.Stdout.Insts

/-- **Spec theorem for `grep_cli::stdout_buffered_line`**

Always constructs a `LineBuffered` `StandardStream`.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.stdout_buffered_line_spec (choice : termcolor.ColorChoice)
    (h_tc : GrepCliTermcolorContract) :
    wtr.stdout_buffered_line choice ⦃ (s : wtr.StandardStream) =>
      match s with
      | .LineBuffered _ => True
      | .BlockBuffered _ => False ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::stdout_buffered_block`**

Always constructs a `BlockBuffered` `StandardStream`.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.stdout_buffered_block_spec (choice : termcolor.ColorChoice)
    (h_tc : GrepCliTermcolorContract) :
    wtr.stdout_buffered_block choice ⦃ (s : wtr.StandardStream) =>
      match s with
      | .LineBuffered _ => False
      | .BlockBuffered _ => True ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::stdout`**

Selects `LineBuffered` iff stdout is connected to a terminal, and
`BlockBuffered` otherwise.
Claim: `conditional` on `h_tty` and `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.stdout_spec (choice : termcolor.ColorChoice) (isTty : Bool)
    (h_tty : stdio.stdout ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄)
    (h_tc : GrepCliTermcolorContract) :
    wtr.stdout choice ⦃ (s : wtr.StandardStream) =>
      match s with
      | .LineBuffered _ => isTty = true
      | .BlockBuffered _ => isTty = false ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as io::Write>::write`**

Writes at most `buf.length` bytes and preserves the buffering variant
(`LineBuffered` vs `BlockBuffered`).
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.write_spec (self : wtr.StandardStream) (buf : Slice U8)
    (h_tc : GrepCliTermcolorContract) :
    CoreIoWriteWrite.write self buf ⦃
      (res : core.result.Result Usize IoErr × wtr.StandardStream) =>
      (match res.1 with | .Ok n => n.val ≤ buf.val.length | .Err _ => True) ∧
      (match self, res.2 with
       | .LineBuffered _, .LineBuffered _ => True
       | .BlockBuffered _, .BlockBuffered _ => True
       | _, _ => False) ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as io::Write>::flush`**

Flushes the underlying writer while preserving the buffering variant.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.flush_spec (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorContract) :
    CoreIoWriteWrite.flush self ⦃
      (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, res.2 with
      | .LineBuffered _, .LineBuffered _ => True
      | .BlockBuffered _, .BlockBuffered _ => True
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::supports_color`**

Dispatches color-support check to the active backend writer without panicking.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.supports_color_spec (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorContract) :
    TermcolorWriteColor.supports_color self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::supports_hyperlinks`**

Dispatches hyperlink-support check to the active backend writer.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.supports_hyperlinks_spec (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorContract) :
    TermcolorWriteColor.supports_hyperlinks self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::set_color`**

Applies `spec` on the active backend writer while preserving the buffering
variant.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.set_color_spec (self : wtr.StandardStream)
    (spec : termcolor.ColorSpec) (h_tc : GrepCliTermcolorContract) :
    TermcolorWriteColor.set_color self spec ⦃
      (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, res.2 with
      | .LineBuffered _, .LineBuffered _ => True
      | .BlockBuffered _, .BlockBuffered _ => True
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::set_hyperlink`**

Applies `link` on the active backend writer while preserving the buffering
variant.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.set_hyperlink_spec (self : wtr.StandardStream)
    (link : termcolor.HyperlinkSpec) (h_tc : GrepCliTermcolorContract) :
    TermcolorWriteColor.set_hyperlink self link ⦃
      (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, res.2 with
      | .LineBuffered _, .LineBuffered _ => True
      | .BlockBuffered _, .BlockBuffered _ => True
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::reset`**

Resets color state on the active backend writer while preserving the buffering
variant.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.reset_spec (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorContract) :
    TermcolorWriteColor.reset self ⦃
      (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, res.2 with
      | .LineBuffered _, .LineBuffered _ => True
      | .BlockBuffered _, .BlockBuffered _ => True
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::is_synchronous`**

Queries synchronicity of the active backend writer without panicking.
Claim: `conditional` on `GrepCliTermcolorContract`. -/
@[step]
theorem wtr.StandardStream.is_synchronous_spec (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorContract) :
    TermcolorWriteColor.is_synchronous self ⦃ (_ : Bool) => True ⦄ := by
  sorry

end grep_cli
