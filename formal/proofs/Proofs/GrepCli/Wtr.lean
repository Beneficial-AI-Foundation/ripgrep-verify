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
  unfold wtr.stdout_buffered_line
  apply WP.spec_bind (h_tc.1 choice)
  intro out hout
  simp only [WP.spec_ok]
  exact hout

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
  unfold wtr.stdout_buffered_block
  apply WP.spec_bind (h_tc.2.1 choice)
  intro out hout
  simp only [WP.spec_ok]
  exact hout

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
  unfold wtr.stdout
  apply WP.spec_bind h_tty
  intro so hso
  apply WP.spec_bind hso
  intro b hb
  rw [hb]
  cases isTty with
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_mono (wtr.stdout_buffered_line_spec vStd vBuf choice h_tc)
    intro s hs
    cases s with
    | LineBuffered inner => exact ⟨rfl, trivial, hs⟩
    | BlockBuffered _ => exact False.elim hs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_mono (wtr.stdout_buffered_block_spec vStd vBuf choice h_tc)
    intro s hs
    cases s with
    | LineBuffered _ => exact False.elim hs
    | BlockBuffered inner => exact ⟨rfl, trivial, hs⟩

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
  unfold CoreIoWriteWrite.write
  cases self with
  | LineBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.1.1 w buf)
    rintro ⟨r, w1⟩ hw
    exact (WP.spec_ok _).mpr hw
  | BlockBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.2.1 w buf)
    rintro ⟨r, w1⟩ hw
    exact (WP.spec_ok _).mpr hw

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
  unfold CoreIoWriteWrite.flush
  cases self with
  | LineBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.1.2.1 w)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vStd.flushStep w).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩
  | BlockBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.2.2.1 w)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vBuf.flushStep w).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩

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
  unfold TermcolorWriteColor.supports_color
  cases self with
  | LineBuffered w => exact h_tc.2.2.1.2.2.1 w
  | BlockBuffered w => exact h_tc.2.2.2.2.2.1 w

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
  unfold TermcolorWriteColor.supports_hyperlinks
  cases self with
  | LineBuffered w => exact h_tc.2.2.1.2.2.2.1 w
  | BlockBuffered w => exact h_tc.2.2.2.2.2.2.1 w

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
  unfold TermcolorWriteColor.set_color
  cases self with
  | LineBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.1.2.2.2.2.1 w spec)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vStd.setColorStep w spec).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩
  | BlockBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.2.2.2.2.2.1 w spec)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vBuf.setColorStep w spec).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩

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
  unfold TermcolorWriteColor.set_hyperlink
  cases self with
  | LineBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.1.2.2.2.2.2.1 w link)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vStd.setHyperlinkStep w link).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩
  | BlockBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.2.2.2.2.2.2.1 w link)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vBuf.setHyperlinkStep w link).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩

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
  unfold TermcolorWriteColor.reset
  cases self with
  | LineBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.1.2.2.2.2.2.2.1 w)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vStd.resetStep w).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩
  | BlockBuffered w =>
    dsimp only
    apply WP.spec_bind (h_tc.2.2.2.2.2.2.2.2.2.1 w)
    rintro ⟨r, w1⟩ ⟨hr, hw1, hch, htr⟩
    apply (WP.spec_ok _).mpr
    refine ⟨hw1, hch, ?_⟩
    rw [hr] at htr ⊢
    cases hst : (vBuf.resetStep w).1 with
    | Ok u => cases u; rw [hst] at htr; exact htr
    | Err e => rw [hst] at htr; exact ⟨rfl, htr⟩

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
  unfold TermcolorWriteColor.is_synchronous
  cases self with
  | LineBuffered w => exact h_tc.2.2.1.2.2.2.2.2.2.2 w
  | BlockBuffered w => exact h_tc.2.2.2.2.2.2.2.2.2.2 w

end grep_cli
