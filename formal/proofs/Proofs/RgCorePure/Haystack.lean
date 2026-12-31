import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Haystack Selection & Path Specifications (`rg::haystack`)

Pure return-value specifications for `HaystackBuilder` and `Haystack`.
Stderr error emission (`emit_haystack_err`, `emit_haystack_ignore`) and
diagnostic logging (`log_haystack_ignored`) are scoped to the non-broken-pipe
stderr domain; broken-pipe exits and global `ERRORED` side-effects occur inside
those opaque `Result Unit` hooks and are outside the pure functional return
postconditions.
-/

open Aeneas Aeneas.Std Result
open rg rg.haystack
open Specs.Defs.RgCorePure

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
`entryShouldSearch (dirEntryViewOf dent)` holds (i.e., `dent` is explicit or a
regular file), and `none` otherwise (directories and non-file entries).
Scoped to non-broken-pipe stderr for `emit_haystack_ignore` /
`log_haystack_ignored`.
Claim: `conditional` on `h_ign`, `h_std`, `h_core`, `h_emit_ign`, and `h_log`. -/
@[step]
theorem HaystackBuilder.build_spec (self : HaystackBuilder) (dent : IgnoreDirEntry)
    (h_ign : RgIgnoreContract)
    (h_std : RgStdContract)
    (h_core : RgCoreContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      haystackBuildPost self dent (dirEntryViewOf dent) result ⦄ := by
  sorry

/-- **Spec theorem for `HaystackBuilder::build_from_result`**

Delegates `Ok dent` to `HaystackBuilder::build` (`haystackBuildPost`); emits
`Err err` via `emit_haystack_err` and returns `none`. Scoped to non-broken-pipe
stderr for diagnostic/error emission hooks.
Claim: `conditional` on `h_ign`, `h_std`, `h_core`, `h_emit_err`, `h_emit_ign`,
and `h_log`. -/
@[step]
theorem HaystackBuilder.build_from_result_spec (self : HaystackBuilder)
    (result : CoreResult IgnoreDirEntry IgnoreErr)
    (h_ign : RgIgnoreContract)
    (h_std : RgStdContract)
    (h_core : RgCoreContract)
    (h_emit_err : RgEmitHaystackErrContract)
    (h_emit_ign : RgEmitHaystackIgnoreContract)
    (h_log : RgLogHaystackIgnoredContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent => haystackBuildPost self dent (dirEntryViewOf dent) out ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::path`**

Returns the entry's path `p`, stripping a leading `"./"` prefix via
`pathStrippedDotSlash p` iff `self.strip_dot_prefix = true` (discharging
`Result::unwrap` safety via the `./` `starts_with` → `strip_prefix` coherence
clause in `RgStdContract`), and returning `p` unchanged otherwise.
Claim: `conditional` on `h_ign` and `h_std`. -/
@[step]
theorem Haystack.path_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) :
    Haystack.path self ⦃ (result : FsPath) =>
      ∃ p : FsPath, (dirEntryViewOf self.dent).path = some p ∧
        result = if self.strip_dot_prefix then pathStrippedDotSlash p else p ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_stdin`**

Delegates directly to `DirEntry::is_stdin self.dent`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`ignore::walk::DirEntry::is_stdin`; assumed contract: `RgIgnoreContract`). -/
@[step]
theorem Haystack.is_stdin_spec (self : Haystack) (h_ign : RgIgnoreContract) :
    Haystack.is_stdin self ⦃ (result : Bool) =>
      result = (dirEntryViewOf self.dent).isStdin ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_explicit`**

Returns `entryIsExplicit (dirEntryViewOf self.dent)` (true iff `self` is stdin
or has `depth = 0` and is not a directory).
Claim: `conditional` on `h_ign` and `h_std`. -/
@[step]
theorem Haystack.is_explicit_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) :
    Haystack.is_explicit self ⦃ (result : Bool) =>
      result = entryIsExplicit (dirEntryViewOf self.dent) ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_dir`**

Returns `entryIsDir (dirEntryViewOf self.dent)` (true iff `self.dent` has a
directory `FileType`, or is a symlink whose target satisfies `Path::is_dir`).
Claim: `conditional` on `h_ign` and `h_std`. -/
@[step]
theorem Haystack.is_dir_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) :
    Haystack.is_dir self ⦃ (result : Bool) =>
      result = entryIsDir (dirEntryViewOf self.dent) ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_file`**

Returns `entryIsFile (dirEntryViewOf self.dent)` (true iff
`self.dent.file_type` is `some ft` with `ft.is_file = true`).
Claim: `conditional` on `h_ign`, `h_std`, and `h_core`. -/
@[step]
theorem Haystack.is_file_spec (self : Haystack)
    (h_ign : RgIgnoreContract) (h_std : RgStdContract) (h_core : RgCoreContract) :
    Haystack.is_file self ⦃ (result : Bool) =>
      result = entryIsFile (dirEntryViewOf self.dent) ⦄ := by
  sorry

end rg.haystack
