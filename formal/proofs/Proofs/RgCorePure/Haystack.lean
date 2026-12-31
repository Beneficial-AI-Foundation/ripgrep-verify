import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Haystack Selection & Path Specifications (`rg::haystack`)

Pure return-value specifications for `HaystackBuilder` and `Haystack`, using
the coherent walker and `FileType` model (`CoherentDirEntry`, `RgDirEntryModel`)
and component-wise POSIX/Rust path model (`RgPathModel`).

## Stderr Emission & Logging Domain
Pure return-value assumptions for `emit_haystack_err` (`err_message!`),
`emit_haystack_ignore` (`ignore_message!`), and `log_haystack_ignored`
(`log::debug!`) are scoped strictly to **disabled emission OR successful stderr
writes** (excluding BOTH `BrokenPipe` `std::process::exit(0)` and other write
error `std::process::exit(2)` exits of `eprintln_locked!`). Side-effect
distinctions (outside the pure Lean return model):
- `emit_haystack_err` (`err_message!`): unconditionally calls `set_errored()`
  (setting global `ERRORED`), then writes to stderr iff `messages()` is true.
- `emit_haystack_ignore` (`ignore_message!`): gated on
  `messages() && ignore_messages()`; does NOT set `ERRORED`.
- `log_haystack_ignored` (`log::debug!`): diagnostic log only; does NOT set
  `ERRORED`.
-/

open Aeneas Aeneas.Std Result
open rg rg.haystack
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace rg.haystack

/-- **Spec theorem for `HaystackBuilder::new`**

Creates a default `HaystackBuilder` with `strip_dot_prefix = false`.
Claim: `exact`. -/
@[step]
theorem HaystackBuilder.new_spec :
    HaystackBuilder.new ⦃ (result : HaystackBuilder) =>
      result = { strip_dot_prefix := false } ⦄ := by
  sorry

/-- **Spec theorem for `HaystackBuilder::strip_dot_prefix`**

Sets `strip_dot_prefix := yes` with identity backward closure.
Claim: `exact`. -/
@[step]
theorem HaystackBuilder.strip_dot_prefix_spec (self : HaystackBuilder) (yes : Bool) :
    HaystackBuilder.impl.strip_dot_prefix self yes
      ⦃ (res : HaystackBuilder) (back : HaystackBuilder → HaystackBuilder) =>
        res = { strip_dot_prefix := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `HaystackBuilder::build`**

Returns `some { dent, strip_dot_prefix := self.strip_dot_prefix }` iff
`entryShouldSearch (env.dirView dent)` holds on the coherent walker entry
(mutually exclusive regular-file vs directory classification and fixed `<stdin>`
invariants), and `none` otherwise. Scoped to disabled emission or successful
stderr writes for `emit_haystack_ignore` (`ignore_message!`, no `ERRORED` side
effect) and `log_haystack_ignored`.
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`), `h_map`
(`OptMapOrModel`), `h_emit_ign` (`RgEmitHaystackIgnoreContract`), and `h_log`
(`RgLogHaystackIgnoredContract`). -/
@[step]
theorem HaystackBuilder.build_spec (env : RgEnv) (self : HaystackBuilder)
    (dent : IgnoreDirEntry)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      haystackBuildPost self dent (env.dirView dent) result ⦄ := by
  sorry

/-- **Spec theorem for `HaystackBuilder::build_from_result`**

Delegates `Ok dent` to `HaystackBuilder::build` (`haystackBuildPost`); emits
`Err err` via `emit_haystack_err` (`err_message!`, which unconditionally sets
global `ERRORED` outside the pure return model) and returns `none`. Scoped to
disabled emission or successful stderr writes (excluding both `exit(0)` and
`exit(2)`).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`), `h_map`
(`OptMapOrModel`), `h_emit_err` (`RgEmitHaystackErrContract`), `h_emit_ign`
(`RgEmitHaystackIgnoreContract`), and `h_log` (`RgLogHaystackIgnoredContract`). -/
@[step]
theorem HaystackBuilder.build_from_result_spec (env : RgEnv)
    (self : HaystackBuilder) (result : CoreResult IgnoreDirEntry IgnoreErr)
    (h_dir : RgDirEntryModel env)
    (h_map : OptMapOrModel (@rgOptMapOr))
    (h_emit_err : RgEmitHaystackErrContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent => haystackBuildPost self dent (env.dirView dent) out ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::path`**

Returns the entry's path with exact component-wise `./` prefix stripping when
`self.strip_dot_prefix = true` and `pathStripDotSlashComps` yields `some rem`
(discharging `Result::unwrap` safety via `RgPathModel`'s component-wise
`starts_with("./")` / `strip_prefix("./")` law, while preserving `<stdin>` and
paths without leading `./` unchanged).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`) and `h_path`
(`RgPathModel env`). -/
@[step]
theorem Haystack.path_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_path : RgPathModel env) :
    Haystack.path self ⦃ (result : FsPath) =>
      if self.strip_dot_prefix then
        match pathStripDotSlashComps (env.dirView self.dent).pathBytes with
        | some remComps => pathComponents (env.pathBytes result) = remComps
        | none => env.pathBytes result = (env.dirView self.dent).pathBytes
      else
        env.pathBytes result = (env.dirView self.dent).pathBytes ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_stdin`**

Delegates directly to `ignore::walk::DirEntry::is_stdin self.dent`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`ignore::walk::DirEntry::is_stdin`; assumed contract: `h_dir` from
`RgDirEntryModel env` / `ext-rg-ignore`). -/
@[step]
theorem Haystack.is_stdin_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_stdin self ⦃ (result : Bool) =>
      result = (env.dirView self.dent).isStdin ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_explicit`**

Returns `entryIsExplicit (env.dirView self.dent)` (true iff `self` is stdin or
has `depth = 0` and is not a directory under the coherent `FileKind` model).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`). -/
@[step]
theorem Haystack.is_explicit_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_explicit self ⦃ (result : Bool) =>
      result = entryIsExplicit (env.dirView self.dent) ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_dir`**

Returns `entryIsDir (env.dirView self.dent)` (true iff `self.dent` has
`FileKind.directory`, or `FileKind.symlink true` whose target satisfies
`Path::is_dir`).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`). -/
@[step]
theorem Haystack.is_dir_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) :
    Haystack.is_dir self ⦃ (result : Bool) =>
      result = entryIsDir (env.dirView self.dent) ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_file`**

Returns `entryIsFile (env.dirView self.dent)` (true iff `self.dent` has
`FileKind.regularFile`, mutually exclusive with `FileKind.directory`).
Claim: `conditional` on `h_dir` (`RgDirEntryModel env`) and `h_map`
(`OptMapOrModel`). -/
@[step]
theorem Haystack.is_file_spec (env : RgEnv) (self : Haystack)
    (h_dir : RgDirEntryModel env) (h_map : OptMapOrModel (@rgOptMapOr)) :
    Haystack.is_file self ⦃ (result : Bool) =>
      result = entryIsFile (env.dirView self.dent) ⦄ := by
  sorry

end rg.haystack
