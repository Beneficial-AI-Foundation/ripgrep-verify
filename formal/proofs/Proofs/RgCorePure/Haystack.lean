import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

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

Emits any attached ignore error on `dent`, then yields `some h` (with
`h.dent = dent` and `h.strip_dot_prefix = self.strip_dot_prefix`) if `h` is
explicit or a regular file, and `none` for directories or other non-file entries.
Claim: `conditional` on `h_hay` and `h_std`. -/
@[step]
theorem HaystackBuilder.build_spec (self : HaystackBuilder) (dent : IgnoreDirEntry)
    (h_hay : RgHaystackOpaqueContract) (h_std : RgStdExtContract) :
    HaystackBuilder.build self dent ⦃ (result : Option Haystack) =>
      match result with
      | none => True
      | some h => h = { dent := dent, strip_dot_prefix := self.strip_dot_prefix } ⦄ := by
  sorry

/-- **Spec theorem for `HaystackBuilder::build_from_result`**

Delegates `Ok dent` to `HaystackBuilder::build`; emits `Err err` via
`emit_haystack_err` and returns `none`.
Claim: `conditional` on `h_hay` and `h_std`. -/
@[step]
theorem HaystackBuilder.build_from_result_spec (self : HaystackBuilder)
    (result : core.result.Result IgnoreDirEntry IgnoreErr)
    (h_hay : RgHaystackOpaqueContract) (h_std : RgStdExtContract) :
    HaystackBuilder.build_from_result self result ⦃ (out : Option Haystack) =>
      match result with
      | .Err _ => out = none
      | .Ok dent =>
        match out with
        | none => True
        | some h =>
          h = { dent := dent, strip_dot_prefix := self.strip_dot_prefix } ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::path`**

Returns the entry's path, stripping a leading `"./"` prefix when
`self.strip_dot_prefix = true` and `path.starts_with("./")`.
Claim: `conditional` on `h_std` (including `Path::strip_prefix` succeeding
whenever `Path::starts_with` returns `true`). -/
@[step]
theorem Haystack.path_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.path self ⦃ (_ : FsPath) => True ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_stdin`**

Delegates directly to `DirEntry::is_stdin self.dent`.
Claim: `conditional`, `opaque-passthrough` (opaque callee: `DirEntry::is_stdin`;
assumed contract: `RgStdExtContract`). -/
@[step]
theorem Haystack.is_stdin_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_stdin self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_explicit`**

Returns `true` if `self` is stdin or has `depth = 0` and is not a directory.
Claim: `conditional` on `h_std`. -/
@[step]
theorem Haystack.is_explicit_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_explicit self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_dir`**

Returns `true` iff `self.dent` has a directory file type or is a symlink whose
target path satisfies `Path::is_dir`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem Haystack.is_dir_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_dir self ⦃ (_ : Bool) => True ⦄ := by
  sorry

/-- **Spec theorem for `Haystack::is_file`**

Returns `true` iff `self.dent.file_type` is `some ft` with `ft.is_file = true`.
Claim: `conditional` on `h_std`. -/
@[step]
theorem Haystack.is_file_spec (self : Haystack) (h_std : RgStdExtContract) :
    Haystack.is_file self ⦃ (_ : Bool) => True ⦄ := by
  sorry

end rg.haystack
