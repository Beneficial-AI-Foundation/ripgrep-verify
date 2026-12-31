import Proofs.GrepCli.Wtr

/-!
# Public API Specification Restatements for `grep_cli::wtr` (`Specs.GrepCli.Wtr`)

Restates every theorem declared in `Proofs.GrepCli.Wtr` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open wtr.StandardStream.Insts std.io std.io.stdio.Stdout.Insts

recall wtr.stdout_buffered_line_spec (choice : termcolor.ColorChoice)
  (h_tc : GrepCliTermcolorContract) :
  wtr.stdout_buffered_line choice ⦃ (s : wtr.StandardStream) =>
    match s with
    | .LineBuffered _ => True
    | .BlockBuffered _ => False ⦄

recall wtr.stdout_buffered_block_spec (choice : termcolor.ColorChoice)
  (h_tc : GrepCliTermcolorContract) :
  wtr.stdout_buffered_block choice ⦃ (s : wtr.StandardStream) =>
    match s with
    | .LineBuffered _ => False
    | .BlockBuffered _ => True ⦄

recall wtr.stdout_spec (choice : termcolor.ColorChoice) (isTty : Bool)
  (h_tty : stdio.stdout ⦃ s => StdIoStdioIsTerminal.is_terminal s ⦃ b => b = isTty ⦄ ⦄)
  (h_tc : GrepCliTermcolorContract) :
  wtr.stdout choice ⦃ (s : wtr.StandardStream) =>
    match s with
    | .LineBuffered _ => isTty = true
    | .BlockBuffered _ => isTty = false ⦄

recall wtr.StandardStream.write_spec (self : wtr.StandardStream) (buf : Slice U8)
  (h_tc : GrepCliTermcolorContract) :
  CoreIoWriteWrite.write self buf ⦃
    (res : core.result.Result Usize IoErr × wtr.StandardStream) =>
    (match res.1 with | .Ok n => n.val ≤ buf.val.length | .Err _ => True) ∧
    (match self, res.2 with
     | .LineBuffered _, .LineBuffered _ => True
     | .BlockBuffered _, .BlockBuffered _ => True
     | _, _ => False) ⦄

recall wtr.StandardStream.flush_spec (self : wtr.StandardStream)
  (h_tc : GrepCliTermcolorContract) :
  CoreIoWriteWrite.flush self ⦃
    (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
    match self, res.2 with
    | .LineBuffered _, .LineBuffered _ => True
    | .BlockBuffered _, .BlockBuffered _ => True
    | _, _ => False ⦄

recall wtr.StandardStream.supports_color_spec (self : wtr.StandardStream)
  (h_tc : GrepCliTermcolorContract) :
  TermcolorWriteColor.supports_color self ⦃ (_ : Bool) => True ⦄

recall wtr.StandardStream.supports_hyperlinks_spec (self : wtr.StandardStream)
  (h_tc : GrepCliTermcolorContract) :
  TermcolorWriteColor.supports_hyperlinks self ⦃ (_ : Bool) => True ⦄

recall wtr.StandardStream.set_color_spec (self : wtr.StandardStream)
  (spec : termcolor.ColorSpec) (h_tc : GrepCliTermcolorContract) :
  TermcolorWriteColor.set_color self spec ⦃
    (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
    match self, res.2 with
    | .LineBuffered _, .LineBuffered _ => True
    | .BlockBuffered _, .BlockBuffered _ => True
    | _, _ => False ⦄

recall wtr.StandardStream.set_hyperlink_spec (self : wtr.StandardStream)
  (link : termcolor.HyperlinkSpec) (h_tc : GrepCliTermcolorContract) :
  TermcolorWriteColor.set_hyperlink self link ⦃
    (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
    match self, res.2 with
    | .LineBuffered _, .LineBuffered _ => True
    | .BlockBuffered _, .BlockBuffered _ => True
    | _, _ => False ⦄

recall wtr.StandardStream.reset_spec (self : wtr.StandardStream)
  (h_tc : GrepCliTermcolorContract) :
  TermcolorWriteColor.reset self ⦃
    (res : core.result.Result Unit IoErr × wtr.StandardStream) =>
    match self, res.2 with
    | .LineBuffered _, .LineBuffered _ => True
    | .BlockBuffered _, .BlockBuffered _ => True
    | _, _ => False ⦄

recall wtr.StandardStream.is_synchronous_spec (self : wtr.StandardStream)
  (h_tc : GrepCliTermcolorContract) :
  TermcolorWriteColor.is_synchronous self ⦃ (_ : Bool) => True ⦄

end grep_cli
