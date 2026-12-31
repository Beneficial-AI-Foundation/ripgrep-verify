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

Constructs a `LineBuffered` `StandardStream` wrapping
`termcolor::StandardStream::stdout choice` and preserving `choice`.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.stdout_buffered_line_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (choice : termcolor.ColorChoice)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    wtr.stdout_buffered_line choice ⦃ (s : wtr.StandardStream) =>
      match s with
      | .LineBuffered inner => vStd.choice inner = choice
      | .BlockBuffered _ => False ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::stdout_buffered_block`**

Constructs a `BlockBuffered` `StandardStream` wrapping
`termcolor::BufferedStandardStream::stdout choice` and preserving `choice`.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.stdout_buffered_block_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (choice : termcolor.ColorChoice)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    wtr.stdout_buffered_block choice ⦃ (s : wtr.StandardStream) =>
      match s with
      | .LineBuffered _ => False
      | .BlockBuffered inner => vBuf.choice inner = choice ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::stdout`**

Selects `LineBuffered` iff stdout is connected to a terminal and
`BlockBuffered` otherwise, preserving `choice` on the selected backend.
Claim: `conditional` on `h_tty` and `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.stdout_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (choice : termcolor.ColorChoice) (isTty : Bool)
    (h_tty : stdio.stdout ⦃ (s : stdio.Stdout) =>
      StdIoStdioIsTerminal.is_terminal s ⦃ (b : Bool) => b = isTty ⦄ ⦄)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    wtr.stdout choice ⦃ (s : wtr.StandardStream) =>
      StandardStream.isLineBuffered s = isTty ∧
      match s with
      | .LineBuffered inner => isTty = true ∧ vStd.choice inner = choice
      | .BlockBuffered inner => isTty = false ∧ vBuf.choice inner = choice ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as io::Write>::write`**

Dispatches `write` to the active backend, preserving the buffering variant,
exact backend result (including errors and bounded byte count), and updated
backend state.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.write_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream) (buf : Slice U8)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    CoreIoWriteWrite.write self buf ⦃
      ((res, self') : core.result.Result Usize IoErr × wtr.StandardStream) =>
      match self, self' with
      | .LineBuffered s, .LineBuffered s' =>
        s' = (vStd.writeStep s buf.val).2 ∧
        match res, (vStd.writeStep s buf.val).1 with
        | .Ok n, .Ok k => n.val = k ∧ k ≤ buf.val.length
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.writeStep s buf.val).2 ∧
        match res, (vBuf.writeStep s buf.val).1 with
        | .Ok n, .Ok k => n.val = k ∧ k ≤ buf.val.length
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as io::Write>::flush`**

Dispatches `flush` to the active backend, preserving the buffering variant,
exact backend result (including flush errors), and updated backend state.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.flush_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    CoreIoWriteWrite.flush self ⦃
      ((res, self') : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, self' with
      | .LineBuffered s, .LineBuffered s' =>
        s' = (vStd.flushStep s).2 ∧
        match res, (vStd.flushStep s).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.flushStep s).2 ∧
        match res, (vBuf.flushStep s).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::supports_color`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`supports_color` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`;
thin translated wrapper matches on the buffering variant and forwards the
backend's Boolean answer unchanged.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.supports_color_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    TermcolorWriteColor.supports_color self ⦃ (b : Bool) =>
      match self with
      | .LineBuffered s => b = vStd.supportsColor s
      | .BlockBuffered s => b = vBuf.supportsColor s ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::supports_hyperlinks`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`supports_hyperlinks` (`ext-grep_cli-termcolor`), assuming
`GrepCliTermcolorModel`; thin translated wrapper matches on the buffering
variant and forwards the backend's Boolean answer unchanged.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.supports_hyperlinks_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    TermcolorWriteColor.supports_hyperlinks self ⦃ (b : Bool) =>
      match self with
      | .LineBuffered s => b = vStd.supportsHyperlinks s
      | .BlockBuffered s => b = vBuf.supportsHyperlinks s ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::set_color`**

Dispatches `set_color` to the active backend, preserving the buffering variant,
exact backend result, and updated backend state.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.set_color_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream) (spec : termcolor.ColorSpec)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    TermcolorWriteColor.set_color self spec ⦃
      ((res, self') : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, self' with
      | .LineBuffered s, .LineBuffered s' =>
        s' = (vStd.setColorStep s spec).2 ∧
        match res, (vStd.setColorStep s spec).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.setColorStep s spec).2 ∧
        match res, (vBuf.setColorStep s spec).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::set_hyperlink`**

Dispatches `set_hyperlink` to the active backend, preserving the buffering
variant, exact backend result, and updated backend state.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.set_hyperlink_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream) (link : termcolor.HyperlinkSpec)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    TermcolorWriteColor.set_hyperlink self link ⦃
      ((res, self') : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, self' with
      | .LineBuffered s, .LineBuffered s' =>
        s' = (vStd.setHyperlinkStep s link).2 ∧
        match res, (vStd.setHyperlinkStep s link).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.setHyperlinkStep s link).2 ∧
        match res, (vBuf.setHyperlinkStep s link).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::reset`**

Dispatches `reset` to the active backend, preserving the buffering variant,
exact backend result, and updated backend state.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.reset_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    TermcolorWriteColor.reset self ⦃
      ((res, self') : core.result.Result Unit IoErr × wtr.StandardStream) =>
      match self, self' with
      | .LineBuffered s, .LineBuffered s' =>
        s' = (vStd.resetStep s).2 ∧
        match res, (vStd.resetStep s).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.resetStep s).2 ∧
        match res, (vBuf.resetStep s).1 with
        | .Ok (), .Ok () => True
        | .Err e1, .Err e2 => e1 = e2
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::is_synchronous`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`is_synchronous` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`;
thin translated wrapper matches on the buffering variant and forwards the
backend's Boolean answer unchanged.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.StandardStream.is_synchronous_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (self : wtr.StandardStream)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    TermcolorWriteColor.is_synchronous self ⦃ (b : Bool) =>
      match self with
      | .LineBuffered s => b = vStd.isSync s
      | .BlockBuffered s => b = vBuf.isSync s ⦄ := by
  sorry

end grep_cli
