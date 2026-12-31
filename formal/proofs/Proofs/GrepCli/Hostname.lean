import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli

/-!
# Specifications for `grep_cli::hostname` (`Proofs.GrepCli.Hostname`)

Covers the public API of `crates/cli/src/hostname.rs`:
- `hostname` (`opaque-passthrough` to Unix `gethostname`)
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open std.ffi.os_str

/-- **Spec theorem for `grep_cli::hostname`**

`opaque-passthrough`: on Unix, delegates directly to the opaque `gethostname`
libc wrapper (`opaque-027-grep_cli-hostname-gethostname`), assuming
`GethostnameModel`; thin translated wrapper forwards both `Ok` hostname and
`Err` (libc / `sysconf` / missing NUL terminator) results verbatim.
Claim: `conditional` on `GethostnameModel`. -/
@[step]
theorem hostname.hostname_spec
    (res : core.result.Result OsString IoErr)
    (h_get : GethostnameModel res hostname.gethostname) :
    hostname.hostname ⦃ (r : core.result.Result OsString IoErr) =>
      match r, res with
      | .Ok h1, .Ok h2 => h1 = h2
      | .Err e1, .Err e2 => e1 = e2
      | _, _ => False ⦄ := by
  unfold hostname.hostname
  apply WP.spec_mono h_get
  intro r hr
  subst hr
  cases r <;> rfl

end grep_cli
