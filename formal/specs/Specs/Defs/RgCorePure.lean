import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure

open Aeneas Aeneas.Std Result
open rg rg.flags.config rg.flags.defs.convert rg.flags.doc.version
open rg.flags.hiargs rg.flags.lowargs rg.haystack rg.messages
open core.convert core.io alloc.io.read std.fs

noncomputable section

namespace Specs.Defs.RgCorePure

section Aliases
open std.ffi.os_str
open std.path
open alloc.io.buffered.bufreader
open alloc.borrow
open bstr.bstring
open grep_printer.stats
open ignore.walk

/-- Alias for `anyhow::Error`. -/
abbrev AnyhowErr := anyhow.Error

/-- Alias for `std::ffi::OsStr`. -/
abbrev OsStrTy := OsStr

/-- Alias for `std::ffi::OsString`. -/
abbrev OsStringTy := OsString

/-- Alias for `std::path::Path`. -/
abbrev FsPath := Path

/-- Alias for `std::path::PathBuf`. -/
abbrev FsPathBuf := PathBuf

/-- Alias for `core::io::error::Error`. -/
abbrev IoError := error.Error

/-- Alias for `alloc::io::read::Read`. -/
abbrev IoRead := Read

/-- Alias for `alloc::io::buffered::bufreader::BufReader`. -/
abbrev BufRdr := BufReader

/-- Alias for `alloc::borrow::Cow`. -/
abbrev BorrowCow := Cow

/-- Alias for `bstr::BString`. -/
abbrev BStr := BString

/-- Alias for `termcolor::ColorChoice`. -/
abbrev TermColorChoice := termcolor.ColorChoice

/-- Alias for `grep_printer::stats::Stats`. -/
abbrev PrinterStats := Stats

/-- Alias for `ignore::walk::DirEntry`. -/
abbrev IgnoreDirEntry := DirEntry

/-- Alias for `ignore::Error`. -/
abbrev IgnoreErr := ignore.Error
end Aliases

section DefaultAliases
open flags.lowargs.ContextSeparator.Insts
abbrev ctxSepDefault := CoreDefaultDefault.default
end DefaultAliases

section FieldCtxDefaultAliases
open flags.lowargs.FieldContextSeparator.Insts
abbrev fieldCtxSepDefault := CoreDefaultDefault.default
end FieldCtxDefaultAliases

section FieldMatchDefaultAliases
open flags.lowargs.FieldMatchSeparator.Insts
abbrev fieldMatchSepDefault := CoreDefaultDefault.default
end FieldMatchDefaultAliases

section FileReadAliases
open std.fs.File.Insts
abbrev fileReadInst := AllocIoReadRead
abbrev FsFile := std.fs.File
end FileReadAliases

/-- Pure model for `ContextModeLimited::get`: `both` provides a fallback
default `(b, b)` (or `(0, 0)` when absent), overridden independently by
`before` and `after` when present. -/
def contextModeGet (cml : ContextModeLimited) : Usize × Usize :=
  let base := match cml.both with
    | some b => b
    | none => 0#usize
  let bef := match cml.before with
    | some x => x
    | none => base
  let aft := match cml.after with
    | some x => x
    | none => base
  (bef, aft)

/-- Pure mapping from `rg::flags::lowargs::ColorChoice` to `termcolor::ColorChoice`. -/
def colorChoiceToTermcolor : ColorChoice → TermColorChoice
  | .Never => .Never
  | .Auto => .Auto
  | .Always => .Always
  | .Ansi => .AlwaysAnsi

/-- Pure predicate deciding whether `flags::hiargs::stats` allocates a `Stats`
value: true iff `mode` is `Mode::Search` and either `low.stats` is true or
the search mode is `SearchMode::JSON`. -/
def wantsStats (low : LowArgs) : Bool :=
  match low.mode with
  | .Search .JSON => true
  | .Search _ => low.stats
  | _ => false

/-- Pure comma-joining model for `flags::doc::version::join_comma`. -/
def joinCommaModel (xs : List String) : String :=
  String.intercalate "," xs

-- ============================================================================
-- External & Opaque Boundary Contracts (1-to-1 with externals.json record IDs)
-- ============================================================================

section Contracts
open std.ffi.os_str
open std.path
open std.io.stdio
open bstr.bstring
open grep_cli.human
open grep_printer.stats
open grep_printer.util
open ignore.walk

/-- Opaque contract for `rg::flags::config::*` helpers (`read_config_lines`,
`trim_bytes`, `bytes_to_os_str`, `err_open_file`, `err_line`,
`log_no_config_env`, `log_loaded_args`, `emit_read_err`, `emit_parse_err`).
Records: `opaque-141`, `opaque-142`, `opaque-144`, `opaque-145`, `opaque-148`,
`opaque-149`, `opaque-151`, `opaque-152`, `opaque-155`. -/
def RgConfigOpaqueContract : Prop :=
  (∀ bs : Slice U8, trim_bytes bs ⦃ (_ : Slice U8) => True ⦄) ∧
  (∀ bs : Slice U8, bytes_to_os_str bs
    ⦃ (_ : core.result.Result OsStrTy bstr.utf8.Utf8Error) => True ⦄) ∧
  (∀ (p : FsPath) (e : IoError), err_open_file p e ⦃ (_ : AnyhowErr) => True ⦄) ∧
  (∀ (n : I32) (e : bstr.utf8.Utf8Error), err_line n e ⦃ (_ : AnyhowErr) => True ⦄) ∧
  (log_no_config_env ⦃ (_ : Unit) => True ⦄) ∧
  (∀ (p : FsPath) (xs : Slice OsStringTy), log_loaded_args p xs ⦃ (_ : Unit) => True ⦄) ∧
  (∀ e : AnyhowErr, emit_read_err e ⦃ (_ : Unit) => True ⦄) ∧
  (∀ (p : FsPath) (e : AnyhowErr), emit_parse_err p e ⦃ (_ : Unit) => True ⦄)

/-- Opaque contract for `rg::flags::{defs,lowargs,hiargs}::*` helpers.
Records: `opaque-138`, `opaque-139`, `opaque-140`, `opaque-143`, `opaque-156`,
`opaque-157`. -/
def RgFlagsOpaqueContract : Prop :=
  (∀ s : Str, err_msg s ⦃ (_ : AnyhowErr) => True ⦄) ∧
  (∀ s : Str, bail_utf8_sep s ⦃ (_ : AnyhowErr) => True ⦄) ∧
  (∀ (s : Str) (e : IoError), bail_sort_err s e ⦃ (_ : AnyhowErr) => True ⦄) ∧
  (∀ s : Str, unescape_bytes s ⦃ (_ : alloc.vec.Vec U8) => True ⦄) ∧
  (∀ a b : Str, str_contains a b ⦃ (_ : Bool) => True ⦄) ∧
  (∀ s : Str, contains_banned_nul_msg s ⦃ (_ : Bool) => True ⦄)

/-- Opaque contract for `rg::haystack::*` error/log helpers.
Records: `opaque-150`, `opaque-153`, `opaque-154`. -/
def RgHaystackOpaqueContract : Prop :=
  (∀ e : IgnoreErr, emit_haystack_err e ⦃ (_ : Unit) => True ⦄) ∧
  (∀ e : IgnoreErr, emit_haystack_ignore e ⦃ (_ : Unit) => True ⦄) ∧
  (∀ h : Haystack, log_haystack_ignored h ⦃ (_ : Unit) => True ⦄)

/-- Opaque contract for `rg::messages::{path_to_bytes_lossy, bytes_to_path_lossy}`.
Records: `opaque-146`, `opaque-147`. -/
def RgMessagesOpaqueContract : Prop :=
  (∀ p : FsPath, path_to_bytes_lossy p
    ⦃ (_ : BorrowCow (Slice U8) (alloc.vec.Vec U8)) => True ⦄) ∧
  (∀ bs : Slice U8, bytes_to_path_lossy bs ⦃ (_ : FsPathBuf) => True ⦄)

/-- External contract for `std`/`alloc`/`core`/`anyhow`/`bstr`/`grep_*`/`ignore`
APIs invoked by `RgCorePure`.
Records: `ext-rg-std`, `ext-rg-alloc`, `ext-rg-core`, `ext-rg-anyhow`,
`ext-rg-bstr`, `ext-rg-grep_cli`, `ext-rg-grep_printer`, `ext-rg-ignore`. -/
def RgStdExtContract : Prop :=
  (∀ os : OsStrTy, OsStr.to_str os ⦃ (_ : Option Str) => True ⦄) ∧
  (∀ os : OsStringTy, OsString.into_string os
    ⦃ (_ : core.result.Result String OsStringTy) => True ⦄) ∧
  (∀ s : Str, parse_human_readable_size s
    ⦃ (_ : core.result.Result U64 ParseSizeError) => True ⦄) ∧
  (Stats.new ⦃ (_ : PrinterStats) => True ⦄) ∧
  (∀ bs : Slice U8, replace_controls bs
    ⦃ (_ : BorrowCow (Slice U8) (alloc.vec.Vec U8)) => True ⦄) ∧
  (∀ d : IgnoreDirEntry, DirEntry.path d ⦃ (_ : FsPath) => True ⦄) ∧
  (∀ d : IgnoreDirEntry, DirEntry.is_stdin d ⦃ (_ : Bool) => True ⦄) ∧
  (∀ d : IgnoreDirEntry, DirEntry.depth d ⦃ (_ : Usize) => True ⦄) ∧
  (∀ d : IgnoreDirEntry, DirEntry.file_type d ⦃ (_ : Option FileType) => True ⦄) ∧
  (∀ d : IgnoreDirEntry, DirEntry.path_is_symlink d ⦃ (_ : Bool) => True ⦄) ∧
  (∀ d : IgnoreDirEntry, DirEntry.error d ⦃ (_ : Option IgnoreErr) => True ⦄) ∧
  (stderr ⦃ (_ : Stderr) => True ⦄) ∧
  (std.env.current_exe ⦃ (_ : core.result.Result FsPathBuf IoError) => True ⦄)

end Contracts

-- ============================================================================
-- Concrete Joint Returning Witnesses (0 sorry, non-vacuity)
-- ============================================================================

/-- Parameterized shape of a returning `str_contains` oracle. -/
def StrContainsModel (fn : Str → Str → Result Bool) : Prop :=
  ∀ a b : Str, fn a b ⦃ (_ : Bool) => True ⦄

/-- Concrete joint returning witness proving `StrContainsModel` is inhabited
and non-vacuous. -/
theorem rg_str_contains_model_witness : ∃ fn, StrContainsModel fn :=
  ⟨fun _ _ => ok false, fun _ _ => by simp⟩

/-- Concrete witness proving `contextModeGet`, `colorChoiceToTermcolor`, and
`joinCommaModel` reduce cleanly on representative inputs. -/
theorem rg_core_pure_witness :
    contextModeGet { before := none, after := some 5#usize, both := some 2#usize } =
      (2#usize, 5#usize) ∧
    colorChoiceToTermcolor .Ansi = .AlwaysAnsi ∧
    joinCommaModel ["+simd", "-pcre2"] = "+simd,-pcre2" := by
  exact ⟨by decide, rfl, by decide⟩

end Specs.Defs.RgCorePure
