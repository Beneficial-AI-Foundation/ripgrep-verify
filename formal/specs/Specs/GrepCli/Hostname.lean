import Proofs.GrepCli.Hostname

/-!
# Public API Specification Restatements for `grep_cli::hostname` (`Specs.GrepCli.Hostname`)

Restates every theorem declared in `Proofs.GrepCli.Hostname` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Specs.GrepCli

namespace grep_cli

open std.ffi.os_str

recall hostname.hostname_spec
  (res : core.result.Result OsString IoErr)
  (h_get : GethostnameModel res hostname.gethostname) :
  hostname.hostname ⦃ (r : core.result.Result OsString IoErr) =>
    r = res ⦄

end grep_cli
