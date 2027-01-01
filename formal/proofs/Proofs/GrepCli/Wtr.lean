import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::wtr` (`Proofs.GrepCli.Wtr`)

Covers all public items of `crates/cli/src/wtr.rs`:
- `stdout`, `stdout_buffered_line`, `stdout_buffered_block`
- `<StandardStream as io::Write>::{write, flush}` (`opaque-passthrough`)
- `<StandardStream as termcolor::WriteColor>::{supports_color,
  supports_hyperlinks, set_color, set_hyperlink, reset, is_synchronous}`
  (`opaque-passthrough`)
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open wtr.StandardStream.Insts std.io std.io.stdio.Stdout.Insts

/-- **Spec theorem for `grep_cli::stdout_buffered_line`**

Constructs a `LineBuffered` `StandardStream` wrapping
`termcolor::StandardStream::stdout choice` with initial empty event trace and
constructor-time `choice` recorded in `vStd.choice`.
Claim: `conditional` on `GrepCliTermcolorModel`. -/
@[step]
theorem wtr.stdout_buffered_line_spec
    (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream)
    (choice : termcolor.ColorChoice)
    (h_tc : GrepCliTermcolorModel vStd vBuf) :
    wtr.stdout_buffered_line choice ⦃ (s : wtr.StandardStream) =>
      match s with
      | .LineBuffered inner => vStd.choice inner = choice ∧ vStd.trace inner = []
      | .BlockBuffered _ => False ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::stdout_buffered_block`**

Constructs a `BlockBuffered` `StandardStream` wrapping
`termcolor::BufferedStandardStream::stdout choice` with initial empty event
trace and constructor-time `choice` recorded in `vBuf.choice`.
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
      | .BlockBuffered inner => vBuf.choice inner = choice ∧ vBuf.trace inner = [] ⦄ := by
  sorry

/-- **Spec theorem for `grep_cli::stdout`**

Selects `LineBuffered` iff stdout is connected to a terminal and
`BlockBuffered` otherwise, recording `choice` and empty initial trace on the
selected backend.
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
      | .LineBuffered inner =>
        isTty = true ∧ vStd.choice inner = choice ∧ vStd.trace inner = []
      | .BlockBuffered inner =>
        isTty = false ∧ vBuf.choice inner = choice ∧ vBuf.trace inner = [] ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as io::Write>::write`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`write` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`; preserves
buffering variant, constructor `choice`, exact backend result (including errors
and bounded byte count), updated state, and appended `.write` event trace.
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
        vStd.choice s' = vStd.choice s ∧
        match res, (vStd.writeStep s buf.val).1 with
        | .Ok n, .Ok k =>
          n.val = k ∧ k ≤ buf.val.length ∧
          vStd.trace s' = vStd.trace s ++ [.write (buf.val.take k)]
        | .Err e1, .Err e2 => e1 = e2 ∧ vStd.trace s' = vStd.trace s
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.writeStep s buf.val).2 ∧
        vBuf.choice s' = vBuf.choice s ∧
        match res, (vBuf.writeStep s buf.val).1 with
        | .Ok n, .Ok k =>
          n.val = k ∧ k ≤ buf.val.length ∧
          vBuf.trace s' = vBuf.trace s ++ [.write (buf.val.take k)]
        | .Err e1, .Err e2 => e1 = e2 ∧ vBuf.trace s' = vBuf.trace s
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as io::Write>::flush`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`flush` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`; preserves
buffering variant, constructor `choice`, exact backend result, updated state,
and appended `.flush` event trace on success.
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
        vStd.choice s' = vStd.choice s ∧
        match res, (vStd.flushStep s).1 with
        | .Ok (), .Ok () => vStd.trace s' = vStd.trace s ++ [.flush]
        | .Err e1, .Err e2 => e1 = e2 ∧ vStd.trace s' = vStd.trace s
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.flushStep s).2 ∧
        vBuf.choice s' = vBuf.choice s ∧
        match res, (vBuf.flushStep s).1 with
        | .Ok (), .Ok () => vBuf.trace s' = vBuf.trace s ++ [.flush]
        | .Err e1, .Err e2 => e1 = e2 ∧ vBuf.trace s' = vBuf.trace s
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::supports_color`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`supports_color` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`.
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
`GrepCliTermcolorModel`.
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

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`set_color` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`;
preserves buffering variant, constructor `choice`, exact backend result,
updated state, and appended `.setColor spec` event trace on success.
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
        vStd.choice s' = vStd.choice s ∧
        match res, (vStd.setColorStep s spec).1 with
        | .Ok (), .Ok () => vStd.trace s' = vStd.trace s ++ [.setColor spec]
        | .Err e1, .Err e2 => e1 = e2 ∧ vStd.trace s' = vStd.trace s
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.setColorStep s spec).2 ∧
        vBuf.choice s' = vBuf.choice s ∧
        match res, (vBuf.setColorStep s spec).1 with
        | .Ok (), .Ok () => vBuf.trace s' = vBuf.trace s ++ [.setColor spec]
        | .Err e1, .Err e2 => e1 = e2 ∧ vBuf.trace s' = vBuf.trace s
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::set_hyperlink`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`set_hyperlink` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`;
preserves buffering variant, constructor `choice`, exact backend result,
updated state, and appended `.setHyperlink link` event trace on success.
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
        vStd.choice s' = vStd.choice s ∧
        match res, (vStd.setHyperlinkStep s link).1 with
        | .Ok (), .Ok () => vStd.trace s' = vStd.trace s ++ [.setHyperlink link]
        | .Err e1, .Err e2 => e1 = e2 ∧ vStd.trace s' = vStd.trace s
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.setHyperlinkStep s link).2 ∧
        vBuf.choice s' = vBuf.choice s ∧
        match res, (vBuf.setHyperlinkStep s link).1 with
        | .Ok (), .Ok () => vBuf.trace s' = vBuf.trace s ++ [.setHyperlink link]
        | .Err e1, .Err e2 => e1 = e2 ∧ vBuf.trace s' = vBuf.trace s
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::reset`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`reset` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`; preserves
buffering variant, constructor `choice`, exact backend result, updated state,
and appended `.reset` event trace on success.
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
        vStd.choice s' = vStd.choice s ∧
        match res, (vStd.resetStep s).1 with
        | .Ok (), .Ok () => vStd.trace s' = vStd.trace s ++ [.reset]
        | .Err e1, .Err e2 => e1 = e2 ∧ vStd.trace s' = vStd.trace s
        | _, _ => False
      | .BlockBuffered s, .BlockBuffered s' =>
        s' = (vBuf.resetStep s).2 ∧
        vBuf.choice s' = vBuf.choice s ∧
        match res, (vBuf.resetStep s).1 with
        | .Ok (), .Ok () => vBuf.trace s' = vBuf.trace s ++ [.reset]
        | .Err e1, .Err e2 => e1 = e2 ∧ vBuf.trace s' = vBuf.trace s
        | _, _ => False
      | _, _ => False ⦄ := by
  sorry

/-- **Spec theorem for `<StandardStream as WriteColor>::is_synchronous`**

`opaque-passthrough`: dispatches directly to the active `termcolor` backend's
`is_synchronous` (`ext-grep_cli-termcolor`), assuming `GrepCliTermcolorModel`.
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
