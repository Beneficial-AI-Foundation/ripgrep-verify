import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.ExternalContracts
import Specs.Defs.PureCodecs

/-!
# Domain Models and Boundary Contracts for `RgCorePure` (`Specs.Defs.RgCorePure`)

Pure domain models, coherent cross-record environment (`RgEnv`), strict
1-record-1-`Prop` zero-parameter boundary contracts, and complete 0-`sorry`
joint returning witnesses (for both Unix and non-Unix platforms plus every
distinct combined local hypothesis domain) for the extracted pure-logic core of
`ripgrep` (`flags`, `version`, `haystack`, `messages`).

## Shared Extraction-Independent Codecs
This module reuses:
- `Specs.Utf8` and `Specs.External.parseAsciiDigitsAux` directly from
  `Specs.Defs.ExternalContracts` (full RFC 3629 UTF-8 validity and decoding,
  zero duplicate UTF-8 codec);
- `Specs.PureCodecs` (`Specs.Defs.PureCodecs`), an extraction-independent pure
  module providing single-source-of-truth models for `parseRustUintBytes`,
  `parseHumanSizeSpec`/`parseHumanSizeOpt`, `unescapeBytesSpec`,
  `hasControlUnit`/`replaceControlsBytes`, `trimUnicodeWsBytes`,
  `TargetPlatform`/`platformLossyBytes`, `pathComponents`/`pathEqByComps`/
  `pathHasDotSlashPrefix`/`pathStripDotSlashComps`, and `strContainsPure`/
  `bannedNulNeedle`.
  (Direct import of `Specs.Defs.GrepCli` or `Specs.Defs.GrepPrinter` is blocked
  by Aeneas's root-namespace `instDiscriminantCowIsize` collision across
  `Ripgrep.Extraction.{GrepCli,GrepPrinter,RgCorePure}`.)

## Allocation & Native Resource Assumptions
- **Extraction representability** (`l.length ≤ Usize.max`, `StringFitsUsize`)
  guards Aeneas's `Slice`/`Vec` length limits.
- **Native amortized growth safety (`NativeGrowFitsIsize`)**: Rust's
  `RawVec::grow_amortized` requests `max(2 * cap, required_cap)` elements and
  checks `new_cap * elem_size ≤ isize::MAX`. Bounding `2 * finalLen * elemBytes
  ≤ isizeMaxNat` prevents `isize::MAX` capacity overflow across any doubling
  sequence up to `finalLen`. Native OS OOM / allocator failure remains an
  explicit runtime assumption outside pure functional value models.
- **Patched iterative vs original recursive `escape_error`**: Translation patch
  `0052-rg-core-messages.patch` replaces upstream recursive `escape_error` with
  an iterative heap-allocated `Vec<Frame>` loop (`sizeof(Frame) ≤ 64` bytes).
  `NativeGrowFitsIsize (errTreeMaxStack err) 64` certifies the extracted
  iterative traversal; native call-stack safety of the unpatched recursive Rust
  source (`crates/core/messages.rs:177`) additionally depends on the target OS
  thread-stack frame budget, which is not implied by heap-vector capacity.

## Stderr Emission & Logging Domain
Pure return-value contracts for stderr emission hooks (`emit_read_err`,
`emit_parse_err`, `emit_haystack_err`, `emit_haystack_ignore`) are scoped
strictly to **emission disabled OR successful stderr writes** (both
`write!(stderr, "rg: ")` and `writeln!(stderr, ...)` succeed). Both process-exit
branches of `eprintln_locked!` — `BrokenPipe` (`std::process::exit(0)`) AND any
other stderr write error (`std::process::exit(2)`) — are explicitly excluded.
Side-effect distinctions (outside the pure Lean return model):
- `message!` (`emit_read_err`, `emit_parse_err`): gated on `messages()`; does
  NOT set `ERRORED`.
- `ignore_message!` (`emit_haystack_ignore`): gated on
  `messages() && ignore_messages()`; does NOT set `ERRORED`.
- `err_message!` (`emit_haystack_err`): unconditionally sets `ERRORED` via
  `set_errored()`, then invokes `message!`.
Global `AtomicBool` static accessors (`messages`, `set_messages`,
`ignore_messages`, `set_ignore_messages`, `errored`, `set_errored`) remain
explicitly deferred due to Aeneas global-mutable-state erasure.

## External Registry Accounting
Every active behavioral record in `externals.json` has a dedicated
zero-parameter `Prop` citing its exact full record ID:
- Opaque records: `opaque-138-rg-flags-defs-convert-err_msg` through
  `opaque-157-rg-flags-hiargs-contains_banned_nul_msg` (all 20).
- External records: `ext-rg-alloc`, `ext-rg-core` (including
  `core.result.Result.Insts.AnyhowContext.context`, grouped under `core.*` in
  `externals.json`), `ext-rg-anyhow` (the 3 `anyhow.*` axioms), `ext-rg-bstr`,
  `ext-rg-Usize`, `ext-rg-U64`, `ext-rg-grep_cli`, `ext-rg-grep_printer`,
  `ext-rg-ignore`, `ext-rg-std`, and `ext-rg-Shared0T`.
Three non-behavioral dictionary/carrier records (`ext-rg-Slice`, `ext-rg-Str`,
`ext-rg-grep_searcher`) carry only trait dictionaries or opaque types not
invoked directly by the target `rg` functions.
-/

open Aeneas Aeneas.Std Result Aeneas.Data.ListN Aeneas.Std.alloc.vec
open rg rg.flags.config rg.flags.defs.convert rg.flags.doc.version
open rg.flags.hiargs rg.flags.lowargs rg.haystack rg.messages
open core.convert core.io alloc.io.read std.fs
open Specs.Utf8 Specs.PureCodecs

noncomputable section

namespace Specs.Defs.RgCorePure

/-- Maximum Rust allocation size (`isize::MAX`) as `Nat` (`Usize.max / 2`). -/
def isizeMaxNat : Nat := Usize.max / 2

section Aliases
open std.ffi.os_str
open std.path
open std.io.stdio
open alloc.io.buffered.bufreader
open alloc.borrow
open bstr.bstring
open grep_printer.stats
open ignore.walk
open core.num.error
open core.ops.function
open anyhow.context.ext
open core.str.traits
open anyhow.Error.Insts

abbrev AnyhowErr := anyhow.Error
abbrev OsStrTy := OsStr
abbrev OsStringTy := OsString
abbrev FsPath := Path
abbrev FsPathBuf := PathBuf
abbrev FsFile := std.fs.File
abbrev FsMetadata := std.fs.Metadata
abbrev FsSystemTime := std.time.SystemTime
abbrev FsFileType := std.fs.FileType
abbrev StderrTy := Stderr
abbrev IoError := error.Error
abbrev IoRead := Read
abbrev BufRdr := BufReader
abbrev BorrowCow := Cow
abbrev OwnedBString := BString
abbrev TermColorChoice := termcolor.ColorChoice
abbrev PrinterStats := Stats
abbrev IgnoreDirEntry := DirEntry
abbrev IgnoreErr := ignore.Error
abbrev ParseIntErr := ParseIntError
abbrev TryFromIntErr := TryFromIntError
abbrev StripPrefixErr := StripPrefixError
abbrev FnOnceTy := FnOnce
abbrev AnyhowStdErr := StdError
abbrev BstrUtf8Err := bstr.utf8.Utf8Error
abbrev ParseSizeErr := grep_cli.human.ParseSizeError
abbrev CoreResult := core.result.Result
abbrev StrFromStr := FromStr
end Aliases

section DirectCalls
open flags.lowargs.ContextSeparator.Insts
open std
open std.fs.File.Insts
open std.fs
open std.io.stdio
open std.io.stdio.Stderr.Insts
open std.ffi
open std.ffi.os_str
open std.ffi.os_str.OsString.Insts
open std.path
open std.path.PathBuf.Insts
open std.path.Path.Insts
open std.path.PathBuf.Insts.CoreConvertAsRefPath
open alloc
open alloc.string.String.Insts
open alloc.borrow.Cow.Insts
open alloc.vec
open alloc.vec.VecU8.Insts
open alloc.io.buffered.bufreader
open Slice.Insts
open Str.Insts
open bstr.bstring.BString.Insts
open grep_printer.stats
open grep_printer.util
open grep_cli.human
open ignore.walk
open anyhow.Error
open anyhow.context.ext
open core
open core.io.error
open core.num.error
open core.result.Result.Insts
open Usize.Insts
open Usize.Insts.CoreStrTraitsFromStrParseIntError
open Shared0T.Insts

abbrev ctxSepDefault := CoreDefaultDefault.default
abbrev fileReadInst := AllocIoReadRead

-- alloc operations (retaining only allocator/dictionary-specialized adapters)
abbrev rgStrNew : Result String := string.String.new
abbrev rgStrPush (s : String) (c : Char) : Result String := string.String.push s c
abbrev rgStrPushStr (s : String) (t : Str) : Result String := string.String.push_str s t
abbrev rgStrFrom (t : Str) : Result String := CoreConvertFromShared0Str.from t
abbrev rgStrDeref (s : String) : Result Str := CoreOpsDerefDerefStr.deref s
abbrev rgCowDerefBytes (c : BorrowCow (Slice U8) (Vec U8)) : Result (Slice U8) :=
  CoreOpsDerefDeref.deref (AllocBorrowToOwnedVec core.clone.CloneU8) c
abbrev rgCowIntoOwnedPath (c : BorrowCow FsPath FsPathBuf) : Result FsPathBuf :=
  borrow.Cow.into_owned AllocBorrowToOwnedPathBuf c
abbrev rgVecPop {T : Type _} (v : Vec T) : Result (Option T × Vec T) :=
  Vec.pop alloc.Global v
abbrev rgBufReaderNew {R : Type _} (inst : IoRead R) (rdr : R) : Result (BufRdr R) :=
  BufReader.new inst rdr
abbrev rgVecFromBString (b : OwnedBString) : Result (Vec U8) :=
  CoreConvertFromBString.from b

-- bstr operations
abbrev rgBStringFromVec (v : Vec U8) : Result OwnedBString :=
  CoreConvertFromVecU8.from v
abbrev rgBStringFromStr (s : Str) : Result OwnedBString :=
  CoreConvertFromSharedAStr.from s

-- core operations (includes `AnyhowContext.context`, grouped under `ext-rg-core`)
abbrev rgOptMapOr {T U F : Type _} (inst : FnOnceTy F T U)
    (o : Option T) (d : U) (f : F) : Result U :=
  option.Option.map_or inst o d f
abbrev rgResAndThen {T E U F : Type _} (inst : FnOnceTy F T (CoreResult U E))
    (r : CoreResult T E) (f : F) : Result (CoreResult U E) :=
  result.Result.and_then inst r f
abbrev rgStrParse {F E : Type _} (inst : StrFromStr F E) (s : Str) :
    Result (CoreResult F E) :=
  str.Str.parse inst s
abbrev rgResContext {T E C : Type _} (se : AnyhowStdErr E)
    (disp : core.fmt.Display C) (r : CoreResult T E) (ctx : C) :
    Result (CoreResult T AnyhowErr) :=
  AnyhowContext.context se disp r ctx

-- anyhow operations (strictly the `anyhow.*` axioms in `ext-rg-anyhow`)
abbrev rgAnyhowFrom {E : Type _} (inst : core.error.Error E) (e : E) :
    Result AnyhowErr :=
  (Insts.CoreConvertFrom (E := E) inst).«from» e
abbrev rgAnyhowFromIo : IoError → Result AnyhowErr :=
  rgAnyhowFrom Error.Insts.CoreErrorError
abbrev rgStdErrBlanket {E : Type _} (inst : core.error.Error E) :
    AnyhowStdErr E :=
  StdError.Blanket inst
abbrev rgParseIntErrInst : core.error.Error ParseIntErr :=
  ParseIntError.Insts.CoreErrorError
abbrev rgParseSizeErrInst : core.error.Error ParseSizeErr :=
  ParseSizeError.Insts.CoreErrorError

-- Usize / U64 operations
abbrev rgUsizeTryFromU64 (n : U64) : Result (CoreResult Usize TryFromIntErr) :=
  CoreConvertTryFromU64TryFromIntError.try_from n
abbrev rgUsizeFromStr (s : Str) : Result (CoreResult Usize ParseIntErr) :=
  CoreStrTraitsFromStrParseIntError.from_str s
abbrev rgU64FromStr (s : Str) : Result (CoreResult U64 ParseIntErr) :=
  U64.Insts.CoreStrTraitsFromStrParseIntError |>.from_str s

-- Shared0T operations
abbrev rgSharedAsRef {T U : Type _} (inst : AsRef T U) (x : T) : Result U :=
  CoreConvertAsRef.as_ref inst x

-- grep_cli / grep_printer / ignore operations
abbrev rgParseHumanSize (s : Str) : Result (CoreResult U64 ParseSizeErr) :=
  grep_cli.human.parse_human_readable_size s
abbrev rgStatsNew : Result PrinterStats := Stats.new
abbrev rgReplaceControls (bs : Slice U8) : Result (BorrowCow (Slice U8) (Vec U8)) :=
  replace_controls bs
abbrev rgDirPath (d : IgnoreDirEntry) : Result FsPath := DirEntry.path d
abbrev rgDirIsStdin (d : IgnoreDirEntry) : Result Bool := DirEntry.is_stdin d
abbrev rgDirDepth (d : IgnoreDirEntry) : Result Usize := DirEntry.depth d
abbrev rgDirFileType (d : IgnoreDirEntry) : Result (Option FsFileType) :=
  DirEntry.file_type d
abbrev rgDirIsSymlink (d : IgnoreDirEntry) : Result Bool :=
  DirEntry.path_is_symlink d
abbrev rgDirError (d : IgnoreDirEntry) : Result (Option IgnoreErr) :=
  DirEntry.error d

-- std operations
abbrev rgOsStrToStr (os : OsStrTy) : Result (Option Str) := OsStr.to_str os
abbrev rgOsStrToOsString (os : OsStrTy) : Result OsStringTy := OsStr.to_os_string os
abbrev rgOsStrIsEmpty (os : OsStrTy) : Result Bool := OsStr.is_empty os
abbrev rgOsStrNewStr (s : Str) : Result OsStrTy := OsStr.new CoreConvertAsRefOsStr s
abbrev rgOsStringDeref (os : OsStringTy) : Result OsStrTy :=
  CoreOpsDerefDerefOsStr.deref os
abbrev rgOsStringIntoStr (os : OsStringTy) : Result (CoreResult String OsStringTy) :=
  OsString.into_string os
abbrev rgOsStringEq (a : OsStringTy) (b : OsStrTy) : Result Bool :=
  CoreCmpPartialEqOsStr.eq a b
abbrev rgPathNewStr (s : Str) : Result FsPath := Path.new CoreConvertAsRefOsStr s
abbrev rgPathBufFromOsStr (os : OsStringTy) : Result FsPathBuf :=
  CoreConvertFromOsString.from os
abbrev rgPathBufAsRefPath (p : FsPathBuf) : Result FsPath :=
  CoreConvertAsRefPath.as_ref p
abbrev rgPathBufDeref (p : FsPathBuf) : Result FsPath :=
  CoreOpsDerefDerefPath.deref p
abbrev rgPathBufEq (a : FsPathBuf) (b : FsPath) : Result Bool :=
  CoreCmpPartialEqPath.eq a b
abbrev rgPathToOwned (p : FsPath) : Result FsPathBuf :=
  AllocBorrowToOwnedPathBuf.to_owned p
abbrev rgPathStartsWithStr (p : FsPath) (s : Str) : Result Bool :=
  path.Path.starts_with (CoreConvertAsRef Str.Insts.CoreConvertAsRefPath) p s
abbrev rgPathStripPrefixStr (p : FsPath) (s : Str) :
    Result (CoreResult FsPath StripPrefixErr) :=
  path.Path.strip_prefix (CoreConvertAsRef Str.Insts.CoreConvertAsRefPath) p s
abbrev rgPathIsDir (p : FsPath) : Result Bool := path.Path.is_dir p
abbrev rgPathMetadata (p : FsPath) : Result (CoreResult FsMetadata IoError) :=
  path.Path.metadata p
abbrev rgFileOpenPath (p : FsPath) : Result (CoreResult FsFile IoError) :=
  File.open (CoreConvertAsRef (CoreConvertAsRef Path.Insts.CoreConvertAsRefPath)) p
abbrev rgFtIsDir (ft : FsFileType) : Result Bool := fs.FileType.is_dir ft
abbrev rgFtIsFile (ft : FsFileType) : Result Bool := fs.FileType.is_file ft
abbrev rgMdModified (md : FsMetadata) : Result (CoreResult FsSystemTime IoError) :=
  Metadata.modified md
abbrev rgMdAccessed (md : FsMetadata) : Result (CoreResult FsSystemTime IoError) :=
  Metadata.accessed md
abbrev rgMdCreated (md : FsMetadata) : Result (CoreResult FsSystemTime IoError) :=
  Metadata.created md
abbrev rgVarOsStr (s : Str) : Result (Option OsStringTy) :=
  std.env.var_os (CoreConvertAsRef CoreConvertAsRefOsStr) s
abbrev rgCurrentExe : Result (CoreResult FsPathBuf IoError) := std.env.current_exe
abbrev rgStderr : Result StderrTy := stderr
abbrev rgStderrIsTerm (s : StderrTy) : Result Bool :=
  StdIoStdioIsTerminal.is_terminal s
end DirectCalls

section FieldCtxDefaultAliases
open flags.lowargs.FieldContextSeparator.Insts
abbrev fieldCtxSepDefault := CoreDefaultDefault.default
end FieldCtxDefaultAliases

section FieldMatchDefaultAliases
open flags.lowargs.FieldMatchSeparator.Insts
abbrev fieldMatchSepDefault := CoreDefaultDefault.default
end FieldMatchDefaultAliases

-- ============================================================================
-- Capacity & Amortized Allocation Guards (AR-0023, AR-0001)
-- ============================================================================

/-- Native Rust `RawVec::grow_amortized` capacity-overflow-free guard for an
append sequence reaching `finalLen` elements of byte size `elemBytes > 0`:
since doubling from any `cap < finalLen` requests at most `2 * finalLen`
elements, `2 * finalLen * elemBytes ≤ isizeMaxNat` prevents `isize::MAX` layout
overflow (and implies extraction representability `finalLen ≤ Usize.max`).
OS OOM / allocator failure remains an explicit runtime assumption. -/
def NativeGrowFitsIsize (finalLen elemBytes : Nat) : Prop :=
  elemBytes > 0 ∧ 2 * finalLen * elemBytes ≤ isizeMaxNat

/-- Native amortized growth guard for a Rust `String` (`elemBytes = 1`). -/
def StringGrowFitsIsize (s : String) : Prop :=
  NativeGrowFitsIsize (stringUtf8Bytes s).length 1

/-- Native amortized growth guard for a Rust `Vec<u8>` (`elemBytes = 1`). -/
def BytesGrowFitsIsize (bs : List U8) : Prop :=
  NativeGrowFitsIsize bs.length 1

/-- `NativeGrowFitsIsize` implies Aeneas extraction representability (`≤ Usize.max`). -/
theorem nativeGrowFitsIsize_le_usize {n b : Nat} (h : NativeGrowFitsIsize n b) :
    n ≤ Usize.max := by
  rcases h with ⟨hb, hle⟩
  unfold isizeMaxNat at hle
  have h1 : 2 * n * 1 ≤ 2 * n * b := Nat.mul_le_mul_left (2 * n) hb
  scalar_tac

/-- Valid RFC 3629 UTF-8 witness for an Aeneas `Str` byte slice, built directly
on `Specs.Utf8.stringUtf8Bytes`. -/
def ValidUtf8 (s : Str) (str : String) : Prop :=
  stringUtf8Bytes str = s.val

-- ============================================================================
-- Pure Domain Models for `rg` (0 sorry)
-- ============================================================================

/-- Exact suggestion banner appended by `format_suggest_pcre2`. -/
def pcre2Banner : String :=
  "\n\nConsider enabling PCRE2 with the --pcre2 flag, which can handle " ++
  "backreferences\nand look-around."

/-- Exact suggestion banner appended by `format_suggest_multiline`. -/
def multilineBanner : String :=
  "\n\nConsider enabling multiline mode with the --multiline flag (or -U " ++
  "for short).\nWhen multiline mode is enabled, new line characters can be matched."

/-- Exact suggestion banner appended by `format_suggest_text`. -/
def textBanner : String :=
  "\n\nConsider enabling text mode with the --text flag (or -a for short). " ++
  "Otherwise,\nbinary detection is enabled and matching a NUL byte is impossible."

/-- Factored bounded suggestion-formatter postcondition (`AR-0063`). -/
def formatSuggestPost (banner : String) (str result : String) : Prop :=
  result = str ++ banner

/-- Pure model for `ContextModeLimited::get` using `Option.getD`. -/
def contextModeGet (cml : ContextModeLimited) : Usize × Usize :=
  let base := cml.both.getD 0#usize
  (cml.before.getD base, cml.after.getD base)

/-- Empty `ContextModeLimited` record. -/
def emptyContextModeLimited : ContextModeLimited :=
  { before := none, after := none, both := none }

/-- Factored `ContextMode` setter transition. -/
def contextModeUpdate (f : ContextModeLimited → ContextModeLimited) :
    ContextMode → ContextMode
  | .Passthru => .Limited (f emptyContextModeLimited)
  | .Limited cml => .Limited (f cml)

/-- Pure mapping from `rg::flags::lowargs::ColorChoice` to `termcolor::ColorChoice`. -/
def colorChoiceToTermcolor : ColorChoice → TermColorChoice
  | .Never => .Never
  | .Auto => .Auto
  | .Always => .Always
  | .Ansi => .AlwaysAnsi

/-- Pure mapping from `InputSource` to its optional CLI flag string. -/
def inputSourceFlag : InputSource → Option Str
  | .PositionalArgument _ => none
  | .LineTerminated _ => some (toStr "--in")
  | .NulTerminated _ => some (toStr "--in0")

/-- Pure predicate deciding whether `flags::hiargs::stats` allocates `Stats`. -/
def wantsStats (low : LowArgs) : Bool :=
  match low.mode with
  | .Search .JSON => true
  | .Search _ => low.stats
  | _ => false

/-- Pure comma-joining model for `flags::doc::version::join_comma`. -/
def joinCommaModel (xs : List String) : String :=
  String.intercalate "," xs

/-- Exact message returned by `flags::doc::version::generate_pcre2` in non-PCRE2 builds. -/
def pcre2UnavailableMsg : String :=
  "PCRE2 is not available in this build of ripgrep.\n"

/-- Exact diagnostic prefix emitted by `SortMode::supported` for each timestamp
kind (`crates/core/flags/lowargs.rs:745-770`). -/
def sortErrPrefix : SortModeKind → String
  | .Path => ""
  | .LastModified => "sorting by last modified isn't supported"
  | .LastAccessed => "sorting by last accessed isn't supported"
  | .Created => "sorting by creation time isn't supported"

/-- Exact error message used by all three separator `new` constructors on
non-UTF-8 `OsStr`. -/
def sepUtf8ErrMsg : String :=
  "separator must be valid UTF-8 (use escape sequences to provide a separator " ++
  "that is not valid UTF-8)"

/-- Structured error provenance observation preserving source-specific context
and underlying causes across conversion, file, line, sort, and reader branches
(`AR-0014`, `AR-0047`). -/
inductive RgErrorTag where
  | msg (text : String) : RgErrorTag
  | withContext (ctx : String) (cause : String) : RgErrorTag
  | openFile (path : List U8) (ioErr : String) : RgErrorTag
  | configLine (lineNum : I32) (validUpTo : Nat) : RgErrorTag
  | sortUnsupported (prefixMsg : String) (ioErr : String) : RgErrorTag
  | fromIo (ioErr : String) : RgErrorTag
  | other : RgErrorTag
  deriving DecidableEq, Repr

/-- Zero-initialized observation of `grep_printer::stats::Stats` (`AR-0025`). -/
structure StatsView where
  elapsedNanos : Nat
  searches : Nat
  searchesWithMatch : Nat
  bytesSearched : Nat
  bytesPrinted : Nat
  matchedLines : Nat
  matchCount : Nat
  deriving DecidableEq, Repr

/-- All-zero fresh `Stats::new()` value. -/
def StatsView.zero : StatsView :=
  ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Mutually exclusive filesystem entry classification (`AR-0007`): a `FileType`
cannot simultaneously classify an entry as both a regular file and a directory. -/
inductive FileKind where
  | regularFile : FileKind
  | directory : FileKind
  | symlink (targetIsDir : Bool) : FileKind
  | other : FileKind
  deriving DecidableEq, Repr

/-- Coherent `ignore::walk::DirEntry` + `FileType` view (`AR-0007`, `AR-0006`,
`AR-0062`), enforcing mutually exclusive file/directory classification and the
walker's fixed `<stdin>` invariants (`path = "<stdin>"`, `depth = 0`,
`fileKind = none`). -/
structure CoherentDirEntry where
  pathBytes : List U8
  isStdin : Bool
  depth : Usize
  fileKind : Option FileKind
  stdinInvariant :
    isStdin = true →
      pathBytes = stringUtf8Bytes "<stdin>" ∧
      depth = 0#usize ∧
      fileKind = none

/-- Pure `Haystack::is_dir` decision on a `CoherentDirEntry`. -/
def entryIsDir (v : CoherentDirEntry) : Bool :=
  match v.fileKind with
  | some .directory => true
  | some (.symlink targetIsDir) => targetIsDir
  | _ => false

/-- Pure `Haystack::is_file` decision on a `CoherentDirEntry`. -/
def entryIsFile (v : CoherentDirEntry) : Bool :=
  match v.fileKind with
  | some .regularFile => true
  | _ => false

/-- Pure `Haystack::is_explicit` decision on a `CoherentDirEntry`. -/
def entryIsExplicit (v : CoherentDirEntry) : Bool :=
  v.isStdin || (v.depth == 0#usize && !entryIsDir v)

/-- Whether `HaystackBuilder::build` accepts an entry for searching. -/
def entryShouldSearch (v : CoherentDirEntry) : Bool :=
  entryIsExplicit v || entryIsFile v

/-- Factored `HaystackBuilder::build` postcondition. -/
def haystackBuildPost (b : HaystackBuilder) (dent : IgnoreDirEntry)
    (v : CoherentDirEntry) (res : Option Haystack) : Prop :=
  if entryShouldSearch v then
    res = some { dent := dent, strip_dot_prefix := b.strip_dot_prefix }
  else
    res = none

/-- Any coherent directory entry (even at `depth = 0`) is never searched. -/
theorem coherent_dir_never_searched (v : CoherentDirEntry)
    (h : v.fileKind = some .directory) :
    entryIsDir v = true ∧ entryIsFile v = false ∧ entryShouldSearch v = false := by
  have hnotStdin : v.isStdin = false := by
    cases hs : v.isStdin with
    | false => rfl
    | true =>
      have ⟨_, _, hnone⟩ := v.stdinInvariant hs
      rw [h] at hnone
      cases hnone
  simp [entryIsDir, entryIsFile, entryShouldSearch, entryIsExplicit, h, hnotStdin]

/-- Any coherent regular-file entry is always searched (and never a directory). -/
theorem coherent_file_always_searched (v : CoherentDirEntry)
    (h : v.fileKind = some .regularFile) :
    entryIsFile v = true ∧ entryIsDir v = false ∧ entryShouldSearch v = true := by
  simp [entryIsFile, entryIsDir, entryShouldSearch, h]

/-- Any coherent stdin entry has `<stdin>` path, is explicit, is searched, and
has no leading `./` prefix. -/
theorem coherent_stdin_always_explicit (v : CoherentDirEntry)
    (h : v.isStdin = true) :
    v.pathBytes = stringUtf8Bytes "<stdin>" ∧
    entryIsExplicit v = true ∧
    entryShouldSearch v = true ∧
    pathHasDotSlashPrefix v.pathBytes = false := by
  have ⟨hp, _, _⟩ := v.stdinInvariant h
  refine ⟨hp, by simp [entryIsExplicit, h], by simp [entryShouldSearch, entryIsExplicit, h], ?_⟩
  rw [hp]
  decide

-- ============================================================================
-- Independent Finite Config-Reader Trace Model (AR-0003, AR-0004, AR-0009)
-- ============================================================================

/-- Finite reader trace for `flags::config::read_config_lines`: an ordered list
of raw byte lines followed by either clean EOF (`tailErr = none`) or a terminal
I/O error (`tailErr = some errDesc`). -/
structure ConfigReaderTrace where
  lines : List (List U8)
  tailErr : Option String
  deriving DecidableEq, Repr

/-- Pure ordered line-accumulation fold matching `flags::config::read_config_lines`
delegating each line (`1`-based `i32` line counter) to `parse_line`:
- Trims leading/trailing Unicode `White_Space` (`trimUnicodeWsBytes`).
- Skips empty or `#`-prefixed trimmed lines.
- On `TargetPlatform.unix`: preserves arbitrary trimmed bytes verbatim as an
  argument (including invalid UTF-8 like `0xFF`).
- On `TargetPlatform.nonUnix`: accepts valid RFC 3629 UTF-8 as an argument and
  records `(lineNum, validUpTo)` in `errs` on invalid UTF-8. -/
def foldConfigLines (plat : TargetPlatform) (lines : List (List U8)) :
    List (List U8) × List (I32 × Nat) :=
  go 0 lines [] []
where
  go (n : Nat) : List (List U8) → List (List U8) → List (I32 × Nat) →
      List (List U8) × List (I32 × Nat)
    | [], argsRev, errsRev => (argsRev.reverse, errsRev.reverse)
    | line :: rest, argsRev, errsRev =>
      let lineNumNat := n + 1
      let lineNum : I32 :=
        if lineNumNat ≤ 2147483647 then ⟨BitVec.ofInt 32 (Int.ofNat lineNumNat)⟩
        else 0#i32
      let trimmed := trimUnicodeWsBytes line
      if trimmed.isEmpty || trimmed.head? == some 35#u8 then
        go lineNumNat rest argsRev errsRev
      else
        match plat with
        | .unix => go lineNumNat rest (trimmed :: argsRev) errsRev
        | .nonUnix =>
          match utf8FirstError trimmed with
          | none => go lineNumNat rest (trimmed :: argsRev) errsRev
          | some k => go lineNumNat rest argsRev ((lineNum, k) :: errsRev)

/-- Admissible finite bounded config-reader domain:
- `lines.length ≤ I32.max` (no `i32` line-counter overflow),
- every raw line fits in `Usize.max`,
- final accumulated `args` and `errs` vectors satisfy native amortized growth
  bounds (`NativeGrowFitsIsize` for 24-byte `OsString` and 16-byte `anyhow::Error`). -/
def ConfigReaderAdmissible (plat : TargetPlatform) (tr : ConfigReaderTrace) : Prop :=
  tr.lines.length ≤ I32.max ∧
  (∀ l ∈ tr.lines, l.length ≤ Usize.max) ∧
  NativeGrowFitsIsize (foldConfigLines plat tr.lines).1.length 24 ∧
  NativeGrowFitsIsize (foldConfigLines plat tr.lines).2.length 16

-- ============================================================================
-- Independent Path-Escaping & Error-Tree Traversal Models (AR-0001, AR-0008, AR-0043)
-- ============================================================================

/-- Independent platform-indexed escaped byte sequence for a path:
returns `bs` unchanged when `platformLossyBytes plat bs` has no control units,
and `platformLossyBytes plat (replaceControlsBytes (platformLossyBytes plat bs))`
otherwise (on Unix, simply `replaceControlsBytes bs`). -/
def escapePathExpectedBytes (plat : TargetPlatform) (bs : List U8) : List U8 :=
  let raw := platformLossyBytes plat bs
  if hasControlUnit raw then platformLossyBytes plat (replaceControlsBytes raw)
  else bs

/-- Whether a path's platform lossy bytes contain at least one Unicode control
unit (C0 incl. `\t`/`\n`/`\r`, DEL, encoded UTF-8 C1, or standalone `0x80..0x9F`). -/
def pathBytesHasCtrl (plat : TargetPlatform) (bs : List U8) : Bool :=
  hasControlUnit (platformLossyBytes plat bs)

/-- Capacity guard for escaping a path's bytes: vacuous when no control unit
occurs (zero allocation), and requires `BytesGrowFitsIsize` on the replaced
byte vector when control replacement allocates (`AR-0049`). -/
def pathBytesEscapeFits (plat : TargetPlatform) (bs : List U8) : Prop :=
  let raw := platformLossyBytes plat bs
  hasControlUnit raw = true → BytesGrowFitsIsize (replaceControlsBytes raw)

mutual
/-- Exact maximum number of live `Frame` elements simultaneously stored on
patched iterative `escape_error`'s explicit heap stack (`AR-0001`, `AR-0048`):
leaves (`Io`, `Glob`, `UnrecognizedFileType`, `InvalidDefinition`, `Loop`, and
empty `Partial []`) push `0` frames; unary wrappers and non-empty `Partial`
push `1` frame while descending into each child sequentially. -/
def errTreeMaxStack : IgnoreErr → Nat
  | .Partial ⟨0, _, _⟩ => 0
  | .Partial ⟨_ + 1, xs, _⟩ => 1 + errListMaxStack xs
  | .WithLineNumber _ e => 1 + errTreeMaxStack e
  | .WithPath _ e => 1 + errTreeMaxStack e
  | .WithDepth _ e => 1 + errTreeMaxStack e
  | _ => 0

private def errListMaxStack : {n : Nat} → ListN IgnoreErr n → Nat
  | _, .nil => 0
  | _, .cons e rest => max (errTreeMaxStack e) (errListMaxStack rest)
end

/-- Chain of `n` nested `WithDepth 0` wrappers around `InvalidDefinition`. -/
def mkDeepDepthErr : Nat → IgnoreErr
  | 0 => .InvalidDefinition
  | n + 1 => .WithDepth 0#usize (mkDeepDepthErr n)

/-- `mkDeepDepthErr n` has exact live frame stack depth `n`. -/
theorem errTreeMaxStack_mkDeepDepthErr (n : Nat) :
    errTreeMaxStack (mkDeepDepthErr n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [mkDeepDepthErr, errTreeMaxStack, ih]
    scalar_tac

-- ============================================================================
-- Coherent Shared Environment Structure (`RgEnv`, strictly in `Type`)
-- ============================================================================

/-- Coherent cross-record abstract environment sharing ONE platform tag,
OS-string/path/BString byte views, error provenance observer, coherent
directory/FileType views, stats view, terminal/env/filesystem views, and
config-file traces across all `rg` opaque and external contracts. -/
structure RgEnv where
  platform : TargetPlatform
  -- OS-string & UTF-8 error views (AR-0009, AR-0013, AR-0020)
  osStrBytes : OsStrTy → List U8
  osStringBytes : OsStringTy → List U8
  utf8ErrValidUpTo : BstrUtf8Err → Nat
  -- Path views (AR-0006, AR-0013, AR-0043)
  pathBytes : FsPath → List U8
  pathBufBytes : FsPathBuf → List U8
  -- BString view (AR-0010, AR-0060)
  bstrBytes : OwnedBString → List U8
  -- Error provenance views (AR-0014, AR-0047)
  anyhowTag : AnyhowErr → RgErrorTag
  ioErrDesc : IoError → String
  parseIntErrDesc : ParseIntErr → String
  parseSizeErrDesc : ParseSizeErr → String
  -- Stats view (AR-0025)
  statsView : PrinterStats → StatsView
  -- Coherent walker & FileType views (AR-0007, AR-0062)
  dirView : IgnoreDirEntry → CoherentDirEntry
  ftKind : FsFileType → FileKind
  pathIsDirVal : FsPath → Bool
  -- Terminal, env, filesystem & config-file trace views (AR-0003, AR-0045, AR-0047)
  stderrIsTerm : Bool
  configEnvVar : Option (List U8)
  fileOpenRes : List U8 → CoreResult FsFile String
  fileTrace : FsFile → ConfigReaderTrace
  -- Sort timestamp probe views (AR-0047)
  currentExeRes : CoreResult FsPathBuf String
  metadataByBytes : List U8 → CoreResult FsMetadata String
  mdModifiedRes : FsMetadata → CoreResult FsSystemTime String
  mdAccessedRes : FsMetadata → CoreResult FsSystemTime String
  mdCreatedRes : FsMetadata → CoreResult FsSystemTime String

/-- Factored `escape_path` / `stderr_path` postcondition using `env`'s
independent `pathBytes`, `pathBufBytes`, and `escapePathExpectedBytes`
(`AR-0008`, `AR-0043`). -/
def escapedPathPost (env : RgEnv) (path : FsPath)
    (res : BorrowCow FsPath FsPathBuf) : Prop :=
  if pathBytesHasCtrl env.platform (env.pathBytes path) then
    ∃ pb : FsPathBuf, res = .Owned pb ∧
      env.pathBufBytes pb = escapePathExpectedBytes env.platform (env.pathBytes path)
  else
    res = .Borrowed path

mutual
/-- Independent structural relation for `escape_error` / `stderr_error`
(`AR-0008`, `AR-0043`): preserves tree shape, child ordering, and all non-path
payloads, while transforming every embedded `PathBuf` `pb` to a `pb'` whose
bytes equal `escapePathExpectedBytes env.platform (env.pathBufBytes pb)`. -/
def escapeErrorTreeRel (env : RgEnv) : IgnoreErr → IgnoreErr → Prop
  | .Partial ⟨n, xs, _⟩, .Partial ⟨n', ys, _⟩ =>
    ∃ h : n = n', escapeErrorListRel env (h ▸ xs) ys
  | .WithLineNumber ln e, .WithLineNumber ln' e' =>
    ln = ln' ∧ escapeErrorTreeRel env e e'
  | .WithPath p e, .WithPath p' e' =>
    env.pathBufBytes p' = escapePathExpectedBytes env.platform (env.pathBufBytes p) ∧
    escapeErrorTreeRel env e e'
  | .WithDepth d e, .WithDepth d' e' =>
    d = d' ∧ escapeErrorTreeRel env e e'
  | .Loop a c, .Loop a' c' =>
    env.pathBufBytes a' = escapePathExpectedBytes env.platform (env.pathBufBytes a) ∧
    env.pathBufBytes c' = escapePathExpectedBytes env.platform (env.pathBufBytes c)
  | .Io e, .Io e' => e = e'
  | .Glob g m, .Glob g' m' => g = g' ∧ m = m'
  | .UnrecognizedFileType t, .UnrecognizedFileType t' => t = t'
  | .InvalidDefinition, .InvalidDefinition => True
  | _, _ => False

private def escapeErrorListRel (env : RgEnv) :
    {n : Nat} → ListN IgnoreErr n → ListN IgnoreErr n → Prop
  | _, .nil, .nil => True
  | _, .cons e erest, .cons e' erest' =>
    escapeErrorTreeRel env e e' ∧ escapeErrorListRel env erest erest'
end

mutual
/-- Recursive capacity guard ensuring every path embedded in an `ignore::Error`
tree whose lossy bytes contain a control unit has growth-safe escaped bytes
(`AR-0023`, `AR-0049`). -/
def errTreePathsFit (env : RgEnv) : IgnoreErr → Prop
  | .Partial ⟨_, xs, _⟩ => errListPathsFit env xs
  | .WithLineNumber _ e => errTreePathsFit env e
  | .WithPath p e =>
    pathBytesEscapeFits env.platform (env.pathBufBytes p) ∧ errTreePathsFit env e
  | .WithDepth _ e => errTreePathsFit env e
  | .Loop a c =>
    pathBytesEscapeFits env.platform (env.pathBufBytes a) ∧
    pathBytesEscapeFits env.platform (env.pathBufBytes c)
  | _ => True

private def errListPathsFit (env : RgEnv) : {n : Nat} → ListN IgnoreErr n → Prop
  | _, .nil => True
  | _, .cons e rest => errTreePathsFit env e ∧ errListPathsFit env rest
end

/-- Factored `InputSource::is_stdin` decision built on `env`'s independent
`osStringBytes` (exact byte equality with `"-"`) and `pathBufBytes`
(component-wise equality `pathEqByComps` with `"-"`) (`AR-0013`). -/
def inputSourceIsStdin (env : RgEnv) : InputSource → Bool
  | .PositionalArgument os => decide (env.osStringBytes os = stringUtf8Bytes "-")
  | .LineTerminated p => pathEqByComps (env.pathBufBytes p) (stringUtf8Bytes "-")
  | .NulTerminated p => pathEqByComps (env.pathBufBytes p) (stringUtf8Bytes "-")

/-- Factored `SortMode::supported` probe outcome distinguishing `Ok ()` from
the exact failing I/O error description (`AR-0047`). -/
def sortProbeOutcome (env : RgEnv) : SortModeKind → CoreResult Unit String
  | .Path => .Ok ()
  | kind =>
    match env.currentExeRes with
    | .Err err => .Err err
    | .Ok pb =>
      match env.metadataByBytes (env.pathBufBytes pb) with
      | .Err err => .Err err
      | .Ok md =>
        match kind with
        | .Path => .Ok ()
        | .LastModified =>
          match env.mdModifiedRes md with | .Ok _ => .Ok () | .Err err => .Err err
        | .LastAccessed =>
          match env.mdAccessedRes md with | .Ok _ => .Ok () | .Err err => .Err err
        | .Created =>
          match env.mdCreatedRes md with | .Ok _ => .Ok () | .Err err => .Err err

/-- Factored postcondition for `config::read_config_lines` / `parse_reader`
(`AR-0003`, `AR-0014`, `AR-0050`). -/
def configReadPost {OsO AnyE IoE : Type} (plat : TargetPlatform)
    (osStringBytes : OsO → List U8) (anyhowTag : AnyE → RgErrorTag)
    (ioErrDesc : IoE → String) (tr : ConfigReaderTrace)
    (r : CoreResult Unit IoE) (a : alloc.vec.Vec OsO)
    (e : alloc.vec.Vec AnyE) : Prop :=
  match tr.tailErr, r with
  | none, .Ok () =>
    a.val.map osStringBytes = (foldConfigLines plat tr.lines).1 ∧
    e.val.map anyhowTag =
      (foldConfigLines plat tr.lines).2.map (fun p => .configLine p.1 p.2)
  | some errDesc, .Err ioErr => ioErrDesc ioErr = errDesc
  | _, _ => False

/-- Factored postcondition for `config::parse_reader` on a reader trace `tr`. -/
def parseReaderPost (env : RgEnv) (tr : ConfigReaderTrace)
    (res : CoreResult (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) :
    Prop :=
  match tr.tailErr, res with
  | none, .Ok (a, e) =>
    a.val.map env.osStringBytes = (foldConfigLines env.platform tr.lines).1 ∧
    e.val.map env.anyhowTag =
      (foldConfigLines env.platform tr.lines).2.map (fun p => .configLine p.1 p.2)
  | some errDesc, .Err aerr => env.anyhowTag aerr = .fromIo errDesc
  | _, _ => False

/-- Factored postcondition for `config::parse` on path bytes `pBytes`. -/
def parseFilePost (env : RgEnv) (pBytes : List U8)
    (res : CoreResult (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) :
    Prop :=
  match env.fileOpenRes pBytes with
  | .Err ioErr =>
    match res with
    | .Err aerr => env.anyhowTag aerr = .openFile pBytes ioErr
    | .Ok _ => False
  | .Ok f => parseReaderPost env (env.fileTrace f) res

/-- Factored bounded-file hypothesis for path bytes `pBytes`: whenever
`File::open` succeeds on `pBytes`, the opened file has an admissible config
reader trace. -/
def fileReaderAdmissible (env : RgEnv) (pBytes : List U8) : Prop :=
  ∀ f : FsFile, env.fileOpenRes pBytes = .Ok f →
    ConfigReaderAdmissible env.platform (env.fileTrace f)

/-- Bounded-config-env hypothesis for `config::args` (`AR-0045`): applies ONLY
when `RIPGREP_CONFIG_PATH` is set AND non-empty (vacuous on unset and empty
branches!). -/
def configEnvFileAdmissible (env : RgEnv) : Prop :=
  ∀ pBytes : List U8, env.configEnvVar = some pBytes → ¬ pBytes.isEmpty →
    fileReaderAdmissible env pBytes

/-- Expected argument byte sequences returned by `config::args` across unset,
empty, open-error, read-error, and successful config-file branches. -/
def configArgsExpectedBytes (env : RgEnv) : List (List U8) :=
  match env.configEnvVar with
  | none => []
  | some pBytes =>
    if pBytes.isEmpty then []
    else
      match env.fileOpenRes pBytes with
      | .Err _ => []
      | .Ok f =>
        let tr := env.fileTrace f
        match tr.tailErr with
        | none => (foldConfigLines env.platform tr.lines).1
        | some _ => []

/-- Factored optional-UTF-8 numeric conversion postcondition (`AR-0014`,
`AR-0042`, `AR-0054`, `AR-0061`) shared across `defs.convert.{usize, u64,
human_readable_u64}`: distinguishes UTF-8 error (`"value is not valid UTF-8"`)
from parse/overflow error with exact context string and underlying cause. -/
def convertNumericPost {IntTy : Type} (env : RgEnv) (os : OsStrTy)
    (maxVal : Nat) (toNat : IntTy → Nat) (parser : List U8 → Option Nat)
    (ctxStr : String) (res : CoreResult IntTy AnyhowErr) : Prop :=
  if utf8FirstError (env.osStrBytes os) = none then
    match parser (env.osStrBytes os), res with
    | some n, .Ok u => n ≤ maxVal ∧ toNat u = n
    | some n, .Err a => n > maxVal ∧ ∃ cause, env.anyhowTag a = .withContext ctxStr cause
    | none, .Err a => ∃ cause, env.anyhowTag a = .withContext ctxStr cause
    | _, _ => False
  else
    match res with
    | .Err a => env.anyhowTag a = .msg "value is not valid UTF-8"
    | .Ok _ => False

/-- Factored postcondition for UTF-8-validated separator constructors
(`ContextSeparator::new` inner `BString`, `FieldContextSeparator::new`, and
`FieldMatchSeparator::new`), binding `unescape_bytes` directly to
`Specs.PureCodecs.unescapeBytesSpec` and preserving `sepUtf8ErrMsg` on non-UTF-8
(`AR-0010`, `AR-0014`, `AR-0039`). -/
def sepFromOsStrPost (env : RgEnv) (os : OsStrTy)
    (res : CoreResult OwnedBString AnyhowErr) : Prop :=
  if utf8FirstError (env.osStrBytes os) = none then
    ∃ b : OwnedBString, res = .Ok b ∧ env.bstrBytes b = unescapeBytesSpec (env.osStrBytes os)
  else
    ∃ a : AnyhowErr, res = .Err a ∧ env.anyhowTag a = .msg sepUtf8ErrMsg

-- ============================================================================
-- Parameterized Operation Models (Shared by Live Contracts & Joint Witnesses)
-- ============================================================================

/-- Parameterized substring containment model (`StrContainsModel`). -/
def StrContainsModel (fn : Str → Str → Result Bool) : Prop :=
  ∀ (a b : Str) (sa sb : String),
    ValidUtf8 a sa → ValidUtf8 b sb →
    fn a b ⦃ (res : Bool) => res = strContainsPure sa sb ⦄

/-- Parameterized banned-NUL substring model (`AR-0012`). -/
def ContainsBannedNulModel (fn : Str → Result Bool) : Prop :=
  ∀ (s : Str) (str : String),
    ValidUtf8 s str →
    fn s ⦃ (b : Bool) => b = strContainsPure str bannedNulNeedle ⦄

/-- Parameterized Unicode `White_Space` trimming model (`AR-0004`). -/
def TrimBytesModel (fn : Slice U8 → Result (Slice U8)) : Prop :=
  ∀ bs : Slice U8, fn bs ⦃ (r : Slice U8) => r.val = trimUnicodeWsBytes bs.val ⦄

/-- Parameterized `bstr 1.14.0` `unescape_bytes` model (`AR-0010`). -/
def UnescapeBytesModel (fn : Str → Result (alloc.vec.Vec U8)) : Prop :=
  ∀ s : Str, fn s ⦃ (v : alloc.vec.Vec U8) => v.val = unescapeBytesSpec s.val ⦄

/-- Parameterized `Vec::pop` exact last-element and residual-prefix law. -/
def VecPopModel (popFn : ∀ {T : Type}, alloc.vec.Vec T → Result (Option T × alloc.vec.Vec T)) :
    Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T),
    popFn v ⦃ (o : Option T) (v' : alloc.vec.Vec T) =>
      match v.val.reverse with
      | [] => o = none ∧ v'.val = []
      | x :: revRest => o = some x ∧ v'.val = revRest.reverse ⦄

/-- Parameterized bounded `String` operations model using `StringFitsUsize` and
amortized-growth-safe `StringGrowFitsIsize` (`AR-0023`). -/
def StringOpsModel
    (sNew : Result String)
    (sDeref : String → Result Str)
    (sFrom : Str → Result String)
    (sPush : String → Char → Result String)
    (sPushStr : String → Str → Result String) : Prop :=
  (sNew ⦃ (r : String) => r = "" ⦄) ∧
  (∀ s : String, StringFitsUsize s →
    sDeref s ⦃ (r : Str) => r.val = stringUtf8Bytes s ⦄) ∧
  (∀ (t : Str) (str : String), ValidUtf8 t str →
    sFrom t ⦃ (r : String) => r = str ⦄) ∧
  (∀ (s : String) (c : Char), StringGrowFitsIsize (s.push c) →
    sPush s c ⦃ (r : String) => r = s.push c ⦄) ∧
  (∀ (s : String) (t : Str) (str : String),
    ValidUtf8 t str → StringGrowFitsIsize (s ++ str) →
    sPushStr s t ⦃ (r : String) => r = s ++ str ⦄)

/-- Parameterized `BString` constructor model shared by `RgBstrContract` and
joint witnesses (`AR-0060`). -/
def BstrFromModel {B : Type} (bstrBytes : B → List U8)
    (fromVec : alloc.vec.Vec U8 → Result B)
    (fromStr : Str → Result B) : Prop :=
  (∀ v : alloc.vec.Vec U8, fromVec v ⦃ (b : B) => bstrBytes b = v.val ⦄) ∧
  (∀ s : Str, fromStr s ⦃ (b : B) => bstrBytes b = s.val ⦄)

/-- Parameterized `Vec<u8>::from(BString)` projection model shared by
`RgAllocContract` and joint witnesses (`AR-0060`). -/
def BstrToVecModel {B : Type} (bstrBytes : B → List U8)
    (toVec : B → Result (alloc.vec.Vec U8)) : Prop :=
  ∀ b : B, (bstrBytes b).length ≤ Usize.max →
    toVec b ⦃ (v : alloc.vec.Vec U8) => v.val = bstrBytes b ⦄

/-- Parameterized `Usize::try_from(u64)` narrowing model. -/
def UsizeTryFromModel {E : Type}
    (fn : U64 → Result (CoreResult Usize E)) : Prop :=
  ∀ n : U64, fn n ⦃ (res : CoreResult Usize E) =>
    if n.val ≤ Usize.max then
      ∃ u : Usize, res = .Ok u ∧ u.val = n.val
    else
      match res with | .Err _ => True | .Ok _ => False ⦄

/-- Parameterized unsigned integer/size parser model polymorphic over carrier
`IntTy`, `maxVal`, projection `toNat`, and pure `parser` (`AR-0042`, `AR-0054`,
`AR-0061`). -/
def ParseIntModel {IntTy E : Type} (maxVal : Nat)
    (toNat : IntTy → Nat) (parser : List U8 → Option Nat)
    (fn : Str → Result (CoreResult IntTy E)) : Prop :=
  ∀ s : Str, fn s ⦃ (res : CoreResult IntTy E) =>
    match parser s.val, res with
    | some n, .Ok u => n ≤ maxVal ∧ toNat u = n
    | some n, .Err _ => n > maxVal
    | none, .Err _ => True
    | _, _ => False ⦄

/-- Parameterized `grep_cli::human::parse_human_readable_size` model,
instantiating `ParseIntModel` with the single consumer projection
`Specs.PureCodecs.parseHumanSizeOpt` (`AR-0054`). -/
def HumanSizeModel {E : Type} (fn : Str → Result (CoreResult U64 E)) : Prop :=
  ParseIntModel U64.max (fun u => u.val) parseHumanSizeOpt fn

/-- Parameterized `grep_printer::util::replace_controls` model using exact
UTF-8-unit `hasControlUnit` / `replaceControlsBytes` and amortized growth guard
`BytesGrowFitsIsize` (`AR-0008`, `AR-0023`, `AR-0049`). -/
def ReplaceControlsModel
    (fn : Slice U8 → Result (BorrowCow (Slice U8) (alloc.vec.Vec U8))) : Prop :=
  ∀ bs : Slice U8,
    (hasControlUnit bs.val = true → BytesGrowFitsIsize (replaceControlsBytes bs.val)) →
    fn bs ⦃ (res : BorrowCow (Slice U8) (alloc.vec.Vec U8)) =>
      if hasControlUnit bs.val then
        ∃ out : alloc.vec.Vec U8, res = .Owned out ∧ out.val = replaceControlsBytes bs.val
      else
        res = .Borrowed bs ⦄

/-- Parameterized `Stats::new()` all-zero model (`AR-0025`). -/
def StatsNewModel {St : Type} (statsView : St → StatsView) (fn : Result St) : Prop :=
  fn ⦃ (s : St) => statsView s = StatsView.zero ⦄

/-- Parameterized platform-indexed OS-string operations model (`AR-0009`,
`AR-0013`): enforces exact byte preservation across borrowed/owned conversions,
RFC 3629 UTF-8 acceptance for `to_str`/`into_string`, and byte-exact equality
including invalid encodings. -/
def OsStrOpsModel {OsS OsO : Type}
    (osStrBytes : OsS → List U8) (osStringBytes : OsO → List U8)
    (toStrFn : OsS → Result (Option Str))
    (toOsStringFn : OsS → Result OsO)
    (isEmptyFn : OsS → Result Bool)
    (newStrFn : Str → Result OsS)
    (derefFn : OsO → Result OsS)
    (intoStrFn : OsO → Result (CoreResult String OsO))
    (eqFn : OsO → OsS → Result Bool) : Prop :=
  (∀ os : OsS, (osStrBytes os).length ≤ Usize.max →
    toStrFn os ⦃ (o : Option Str) =>
      if utf8FirstError (osStrBytes os) = none then
        ∃ s : Str, o = some s ∧ s.val = osStrBytes os
      else o = none ⦄) ∧
  (∀ os : OsS, toOsStringFn os ⦃ (owned : OsO) =>
    osStringBytes owned = osStrBytes os ⦄) ∧
  (∀ os : OsS, isEmptyFn os ⦃ (b : Bool) => b = (osStrBytes os).isEmpty ⦄) ∧
  (∀ s : Str, newStrFn s ⦃ (os : OsS) => osStrBytes os = s.val ⦄) ∧
  (∀ os : OsO, derefFn os ⦃ (s : OsS) => osStrBytes s = osStringBytes os ⦄) ∧
  (∀ os : OsO, intoStrFn os ⦃ (r : CoreResult String OsO) =>
    match decodeUtf8Chars (osStringBytes os), r with
    | some cs, .Ok str => str = String.ofList cs
    | none, .Err orig => orig = os
    | _, _ => False ⦄) ∧
  (∀ (a : OsO) (b : OsS), eqFn a b ⦃ (eq : Bool) =>
    eq = decide (osStringBytes a = osStrBytes b) ⦄)

/-- Parameterized platform-dependent `bytes_to_os_str` model (`AR-0009`,
`AR-0020`): preserves arbitrary raw bytes verbatim on Unix (`0xFF` accepted),
and validates RFC 3629 UTF-8 on non-Unix (recording exact `utf8FirstError`). -/
def BytesToOsStrModel {OsS UErr : Type} (plat : TargetPlatform)
    (osStrBytes : OsS → List U8) (utf8ErrValidUpTo : UErr → Nat)
    (fn : Slice U8 → Result (CoreResult OsS UErr)) : Prop :=
  ∀ bs : Slice U8, fn bs ⦃ (r : CoreResult OsS UErr) =>
    match plat with
    | .unix => ∃ os : OsS, r = .Ok os ∧ osStrBytes os = bs.val
    | .nonUnix =>
      match utf8FirstError bs.val, r with
      | none, .Ok os => osStrBytes os = bs.val
      | some k, .Err uerr => utf8ErrValidUpTo uerr = k
      | _, _ => False ⦄

/-- Parameterized component-wise `Path` / `PathBuf` model (`AR-0006`,
`AR-0013`): relates `starts_with("./")`, `strip_prefix("./")`, and `PathBuf::eq`
to `Specs.PureCodecs.pathComponents`, giving exact remainder components AND
guaranteeing `strip_prefix("./")` unwrap safety. -/
def PathOpsModel {OsO Pth PthB StripE : Type}
    (osStringBytes : OsO → List U8)
    (pathBytes : Pth → List U8) (pathBufBytes : PthB → List U8)
    (newStrFn : Str → Result Pth)
    (fromOsFn : OsO → Result PthB)
    (asRefFn : PthB → Result Pth)
    (derefFn : PthB → Result Pth)
    (eqFn : PthB → Pth → Result Bool)
    (toOwnedFn : Pth → Result PthB)
    (startsDotFn : Pth → Result Bool)
    (stripDotFn : Pth → Result (CoreResult Pth StripE)) : Prop :=
  (∀ s : Str, newStrFn s ⦃ (p : Pth) => pathBytes p = s.val ⦄) ∧
  (∀ os : OsO, fromOsFn os ⦃ (pb : PthB) => pathBufBytes pb = osStringBytes os ⦄) ∧
  (∀ pb : PthB, asRefFn pb ⦃ (p : Pth) => pathBytes p = pathBufBytes pb ⦄) ∧
  (∀ pb : PthB, derefFn pb ⦃ (p : Pth) => pathBytes p = pathBufBytes pb ⦄) ∧
  (∀ (a : PthB) (b : Pth), eqFn a b ⦃ (eq : Bool) =>
    eq = pathEqByComps (pathBufBytes a) (pathBytes b) ⦄) ∧
  (∀ p : Pth, toOwnedFn p ⦃ (pb : PthB) => pathBufBytes pb = pathBytes p ⦄) ∧
  (∀ p : Pth, startsDotFn p ⦃ (b : Bool) =>
    b = pathHasDotSlashPrefix (pathBytes p) ⦄) ∧
  (∀ p : Pth, stripDotFn p ⦃ (r : CoreResult Pth StripE) =>
    match pathStripDotSlashComps (pathBytes p), r with
    | some remComps, .Ok rem => pathComponents (pathBytes rem) = remComps
    | none, .Err _ => True
    | _, _ => False ⦄)

/-- Shared `Cow::into_owned` postcondition for `Cow<Path, PathBuf>`. -/
def cowIntoOwnedPost {Pth PthB : Type}
    (pathBytes : Pth → List U8) (pathBufBytes : PthB → List U8)
    (c : BorrowCow Pth PthB) (pb : PthB) : Prop :=
  match c with
  | .Owned orig => pb = orig
  | .Borrowed p => pathBufBytes pb = pathBytes p

/-- Parameterized platform-indexed lossy path byte conversion & `Cow` model
(`AR-0043`). -/
def PathLossyOpsModel {Pth PthB : Type} (plat : TargetPlatform)
    (pathBytes : Pth → List U8) (pathBufBytes : PthB → List U8)
    (p2bFn : Pth → Result (BorrowCow (Slice U8) (alloc.vec.Vec U8)))
    (cowDerefFn : BorrowCow (Slice U8) (alloc.vec.Vec U8) → Result (Slice U8))
    (b2pFn : Slice U8 → Result PthB)
    (cowIntoOwnedFn : BorrowCow Pth PthB → Result PthB) : Prop :=
  (∀ p : Pth, (platformLossyBytes plat (pathBytes p)).length ≤ Usize.max →
    p2bFn p ⦃ (c : BorrowCow (Slice U8) (alloc.vec.Vec U8)) =>
      match c with
      | .Borrowed sl => sl.val = platformLossyBytes plat (pathBytes p)
      | .Owned v => v.val = platformLossyBytes plat (pathBytes p) ⦄) ∧
  (∀ c : BorrowCow (Slice U8) (alloc.vec.Vec U8),
    cowDerefFn c ⦃ (r : Slice U8) =>
      match c with | .Borrowed s => r = s | .Owned v => r.val = v.val ⦄) ∧
  (∀ bs : Slice U8, b2pFn bs ⦃ (pb : PthB) =>
    pathBufBytes pb = platformLossyBytes plat bs.val ⦄) ∧
  (∀ c : BorrowCow Pth PthB, cowIntoOwnedFn c ⦃ (pb : PthB) =>
    cowIntoOwnedPost pathBytes pathBufBytes c pb ⦄)

/-- Parameterized coherent `ignore::walk::DirEntry` + `FileType` + `Path::is_dir`
model (`AR-0007`, `AR-0006`, `AR-0062`). -/
def DirEntryOpsModel {DirE Pth Ft IgnE : Type}
    (dirView : DirE → CoherentDirEntry)
    (pathBytes : Pth → List U8)
    (ftKind : Ft → FileKind)
    (pathIsDirVal : Pth → Bool)
    (dirPathFn : DirE → Result Pth)
    (dirIsStdinFn : DirE → Result Bool)
    (dirDepthFn : DirE → Result Usize)
    (dirFtFn : DirE → Result (Option Ft))
    (dirIsSymFn : DirE → Result Bool)
    (dirErrFn : DirE → Result (Option IgnE))
    (ftIsDirFn : Ft → Result Bool)
    (ftIsFileFn : Ft → Result Bool)
    (pathIsDirFn : Pth → Result Bool) : Prop :=
  (∀ d : DirE, dirPathFn d ⦃ (p : Pth) =>
    pathBytes p = (dirView d).pathBytes ∧
    (∀ td : Bool, (dirView d).fileKind = some (.symlink td) → pathIsDirVal p = td) ⦄) ∧
  (∀ d : DirE, dirIsStdinFn d ⦃ (b : Bool) => b = (dirView d).isStdin ⦄) ∧
  (∀ d : DirE, dirDepthFn d ⦃ (u : Usize) => u = (dirView d).depth ⦄) ∧
  (∀ d : DirE, dirFtFn d ⦃ (o : Option Ft) =>
    match (dirView d).fileKind, o with
    | none, none => True
    | some k, some ft => ftKind ft = k
    | _, _ => False ⦄) ∧
  (∀ d : DirE, dirIsSymFn d ⦃ (b : Bool) =>
    b = match (dirView d).fileKind with | some (.symlink _) => true | _ => false ⦄) ∧
  (∀ d : DirE, dirErrFn d ⦃ (_ : Option IgnE) => True ⦄) ∧
  (∀ ft : Ft, ftIsDirFn ft ⦃ (b : Bool) => b = (ftKind ft == .directory) ⦄) ∧
  (∀ ft : Ft, ftIsFileFn ft ⦃ (b : Bool) => b = (ftKind ft == .regularFile) ⦄) ∧
  (∀ p : Pth, pathIsDirFn p ⦃ (b : Bool) => b = pathIsDirVal p ⦄)

/-- Parameterized `BufReader::new` model preserving the reader trace (`AR-0017`). -/
def BufReaderNewModel {R BufR : Type}
    (tr : R → ConfigReaderTrace) (btr : BufR → ConfigReaderTrace)
    (newFn : R → Result BufR) : Prop :=
  ∀ r : R, newFn r ⦃ (br : BufR) => btr br = tr r ⦄

/-- Parameterized direct-step-triple model for `flags::config::read_config_lines`
over finite admissible traces (`AR-0003`, `AR-0017`, `AR-0050`). -/
def ReadConfigLinesModel {BufR OsO AnyE IoE : Type} (plat : TargetPlatform)
    (btr : BufR → ConfigReaderTrace)
    (osStringBytes : OsO → List U8)
    (anyhowTag : AnyE → RgErrorTag)
    (ioErrDesc : IoE → String)
    (readFn : BufR → alloc.vec.Vec OsO → alloc.vec.Vec AnyE →
      Result (CoreResult Unit IoE × BufR × alloc.vec.Vec OsO × alloc.vec.Vec AnyE)) :
    Prop :=
  ∀ br : BufR, ConfigReaderAdmissible plat (btr br) →
    readFn br (Vec.new OsO) (Vec.new AnyE)
      ⦃ (r : CoreResult Unit IoE) (_ : BufR)
        (a : alloc.vec.Vec OsO) (e : alloc.vec.Vec AnyE) =>
        configReadPost plat osStringBytes anyhowTag ioErrDesc (btr br) r a e ⦄

/-- Parameterized error provenance models for `err_msg`, `bail_utf8_sep`,
`bail_sort_err`, `err_open_file`, `err_line`, `anyhow::Error::from<io::Error>`,
and `Result::context` (`AR-0014`, `AR-0027`, `AR-0047`). -/
def ErrMsgModel {AnyE : Type} (anyhowTag : AnyE → RgErrorTag)
    (fn : Str → Result AnyE) : Prop :=
  ∀ (s : Str) (str : String), ValidUtf8 s str →
    fn s ⦃ (a : AnyE) => anyhowTag a = .msg str ⦄

def BailSortErrModel {IoE AnyE : Type}
    (ioErrDesc : IoE → String) (anyhowTag : AnyE → RgErrorTag)
    (fn : Str → IoE → Result AnyE) : Prop :=
  ∀ (s : Str) (pstr : String) (e : IoE), ValidUtf8 s pstr →
    fn s e ⦃ (a : AnyE) => anyhowTag a = .sortUnsupported pstr (ioErrDesc e) ⦄

def ErrOpenFileModel {Pth IoE AnyE : Type}
    (pathBytes : Pth → List U8) (ioErrDesc : IoE → String)
    (anyhowTag : AnyE → RgErrorTag)
    (fn : Pth → IoE → Result AnyE) : Prop :=
  ∀ (p : Pth) (e : IoE),
    fn p e ⦃ (a : AnyE) => anyhowTag a = .openFile (pathBytes p) (ioErrDesc e) ⦄

def ErrLineModel {UErr AnyE : Type}
    (utf8ErrValidUpTo : UErr → Nat) (anyhowTag : AnyE → RgErrorTag)
    (fn : I32 → UErr → Result AnyE) : Prop :=
  ∀ (n : I32) (e : UErr),
    fn n e ⦃ (a : AnyE) => anyhowTag a = .configLine n (utf8ErrValidUpTo e) ⦄

def AnyhowFromIoModel {IoE AnyE : Type}
    (ioErrDesc : IoE → String) (anyhowTag : AnyE → RgErrorTag)
    (fn : IoE → Result AnyE) : Prop :=
  ∀ e : IoE, fn e ⦃ (a : AnyE) => anyhowTag a = .fromIo (ioErrDesc e) ⦄

def ResContextStrModel {T E AnyE : Type}
    (errDesc : E → String) (anyhowTag : AnyE → RgErrorTag)
    (fn : CoreResult T E → Str → Result (CoreResult T AnyE)) : Prop :=
  ∀ (r : CoreResult T E) (ctx : Str) (ctxStr : String),
    ValidUtf8 ctx ctxStr →
    fn r ctx ⦃ (res : CoreResult T AnyE) =>
      match r, res with
      | .Ok x, .Ok y => x = y
      | .Err e, .Err a => anyhowTag a = .withContext ctxStr (errDesc e)
      | _, _ => False ⦄

/-- Parameterized `core` combinator models (`Option::map_or`,
`Result::and_then`, direct-step-triple `Str::parse` per `AR-0050`, and
`Shared0T::as_ref`). -/
def OptMapOrModel
    (fn : ∀ {T U F : Type}, FnOnceTy F T U → Option T → U → F → Result U) : Prop :=
  ∀ {T U F : Type} (inst : FnOnceTy F T U) (o : Option T) (d : U) (f : F),
    (∀ x, o = some x → ∃ y, inst.call_once f x ⦃ (r : U) => r = y ⦄) →
    fn inst o d f ⦃ (res : U) =>
      match o with
      | none => res = d
      | some x => inst.call_once f x ⦃ (r : U) => r = res ⦄ ⦄

def ResAndThenModel
    (fn : ∀ {T E U F : Type}, FnOnceTy F T (CoreResult U E) →
      CoreResult T E → F → Result (CoreResult U E)) : Prop :=
  ∀ {T E U F : Type} (inst : FnOnceTy F T (CoreResult U E))
    (r : CoreResult T E) (f : F),
    (∀ x, r = .Ok x → inst.call_once f x ⦃ (_ : CoreResult U E) => True ⦄) →
    fn inst r f ⦃ (res : CoreResult U E) =>
      match r with
      | .Err e => res = .Err e
      | .Ok x => inst.call_once f x ⦃ (y : CoreResult U E) => y = res ⦄ ⦄

def StrParseStepModel
    (fn : ∀ {F E : Type}, StrFromStr F E → Str → Result (CoreResult F E)) : Prop :=
  ∀ {F E : Type} (inst : StrFromStr F E) (s : Str) (P : CoreResult F E → Prop),
    inst.from_str s ⦃ P ⦄ → fn inst s ⦃ P ⦄

def SharedAsRefModel
    (fn : ∀ {T U : Type}, AsRef T U → T → Result U) : Prop :=
  ∀ {T U : Type} (inst : AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ P ⦄ → fn inst x ⦃ P ⦄

/-- Parameterized filesystem, environment, terminal, and sort-timestamp probe
model (`AR-0045`, `AR-0047`). -/
def FsEnvSortOpsModel {OsO Pth PthB Fl Md SysT Serr IoE : Type}
    (osStringBytes : OsO → List U8)
    (pathBytes : Pth → List U8)
    (ioErrDesc : IoE → String)
    (stderrIsTerm : Bool)
    (configEnvVar : Option (List U8))
    (fileOpenRes : List U8 → CoreResult Fl String)
    (currentExeRes : CoreResult PthB String)
    (metadataByBytes : List U8 → CoreResult Md String)
    (mdModifiedRes : Md → CoreResult SysT String)
    (mdAccessedRes : Md → CoreResult SysT String)
    (mdCreatedRes : Md → CoreResult SysT String)
    (fileOpenFn : Pth → Result (CoreResult Fl IoE))
    (varOsFn : Str → Result (Option OsO))
    (currentExeFn : Result (CoreResult PthB IoE))
    (metadataFn : Pth → Result (CoreResult Md IoE))
    (mdModFn : Md → Result (CoreResult SysT IoE))
    (mdAccFn : Md → Result (CoreResult SysT IoE))
    (mdCreFn : Md → Result (CoreResult SysT IoE))
    (stderrFn : Result Serr)
    (stderrTermFn : Serr → Result Bool) : Prop :=
  (∀ p : Pth, fileOpenFn p ⦃ (r : CoreResult Fl IoE) =>
    match fileOpenRes (pathBytes p), r with
    | .Ok f1, .Ok f2 => f2 = f1
    | .Err desc, .Err e => ioErrDesc e = desc
    | _, _ => False ⦄) ∧
  (varOsFn (toStr "RIPGREP_CONFIG_PATH") ⦃ (o : Option OsO) =>
    match configEnvVar, o with
    | none, none => True
    | some bs, some os => osStringBytes os = bs
    | _, _ => False ⦄) ∧
  (currentExeFn ⦃ (r : CoreResult PthB IoE) =>
    match currentExeRes, r with
    | .Ok pb1, .Ok pb2 => pb2 = pb1
    | .Err desc, .Err e => ioErrDesc e = desc
    | _, _ => False ⦄) ∧
  (∀ p : Pth, metadataFn p ⦃ (r : CoreResult Md IoE) =>
    match metadataByBytes (pathBytes p), r with
    | .Ok md1, .Ok md2 => md2 = md1
    | .Err desc, .Err e => ioErrDesc e = desc
    | _, _ => False ⦄) ∧
  (∀ md : Md, mdModFn md ⦃ (r : CoreResult SysT IoE) =>
    match mdModifiedRes md, r with
    | .Ok t1, .Ok t2 => t2 = t1
    | .Err desc, .Err e => ioErrDesc e = desc
    | _, _ => False ⦄) ∧
  (∀ md : Md, mdAccFn md ⦃ (r : CoreResult SysT IoE) =>
    match mdAccessedRes md, r with
    | .Ok t1, .Ok t2 => t2 = t1
    | .Err desc, .Err e => ioErrDesc e = desc
    | _, _ => False ⦄) ∧
  (∀ md : Md, mdCreFn md ⦃ (r : CoreResult SysT IoE) =>
    match mdCreatedRes md, r with
    | .Ok t1, .Ok t2 => t2 = t1
    | .Err desc, .Err e => ioErrDesc e = desc
    | _, _ => False ⦄) ∧
  (stderrFn ⦃ (s : Serr) => stderrTermFn s ⦃ (b : Bool) => b = stderrIsTerm ⦄ ⦄)

/-- Parameterized diagnostic logging and stderr-emission hooks model (scoped
to disabled emission or successful stderr writes; excludes both `exit(0)` and
`exit(2)` per `AR-0005`). -/
def HookOpsModel {Pth OsO Hay AnyE IgnE : Type}
    (logNoCfg : Result Unit)
    (logLoaded : Pth → Slice OsO → Result Unit)
    (logIgn : Hay → Result Unit)
    (emitRead : AnyE → Result Unit)
    (emitParse : Pth → AnyE → Result Unit)
    (emitHayErr : IgnE → Result Unit)
    (emitHayIgn : IgnE → Result Unit) : Prop :=
  (logNoCfg ⦃ (_ : Unit) => True ⦄) ∧
  (∀ p xs, logLoaded p xs ⦃ (_ : Unit) => True ⦄) ∧
  (∀ h, logIgn h ⦃ (_ : Unit) => True ⦄) ∧
  (∀ e, emitRead e ⦃ (_ : Unit) => True ⦄) ∧
  (∀ p e, emitParse p e ⦃ (_ : Unit) => True ⦄) ∧
  (∀ e, emitHayErr e ⦃ (_ : Unit) => True ⦄) ∧
  (∀ e, emitHayIgn e ⦃ (_ : Unit) => True ⦄)

-- ============================================================================
-- Live Specialized Sub-Models Bound to `RgEnv`
-- ============================================================================

/-- Live `OsStr` / `OsString` boundary model tied to `env`. -/
def RgOsStrModel (env : RgEnv) : Prop :=
  OsStrOpsModel env.osStrBytes env.osStringBytes
    rgOsStrToStr rgOsStrToOsString rgOsStrIsEmpty rgOsStrNewStr
    rgOsStringDeref rgOsStringIntoStr rgOsStringEq

/-- Live `Path` / `PathBuf` component boundary model tied to `env`. -/
def RgPathModel (env : RgEnv) : Prop :=
  PathOpsModel env.osStringBytes env.pathBytes env.pathBufBytes
    rgPathNewStr rgPathBufFromOsStr rgPathBufAsRefPath rgPathBufDeref
    rgPathBufEq rgPathToOwned
    (fun p => rgPathStartsWithStr p (toStr "./"))
    (fun p => rgPathStripPrefixStr p (toStr "./"))

/-- Live lossy path byte adapter + `Cow` model tied to `env`. -/
def RgPathLossyModel (env : RgEnv) : Prop :=
  PathLossyOpsModel env.platform env.pathBytes env.pathBufBytes
    path_to_bytes_lossy rgCowDerefBytes bytes_to_path_lossy rgCowIntoOwnedPath

/-- Live coherent `DirEntry` + `FileType` + `Path::is_dir` model tied to `env`. -/
def RgDirEntryModel (env : RgEnv) : Prop :=
  DirEntryOpsModel env.dirView env.pathBytes env.ftKind env.pathIsDirVal
    rgDirPath rgDirIsStdin rgDirDepth rgDirFileType rgDirIsSymlink rgDirError
    rgFtIsDir rgFtIsFile rgPathIsDir

/-- Live filesystem, environment, terminal, and sort-probe model tied to `env`. -/
def RgFsEnvSortModel (env : RgEnv) : Prop :=
  FsEnvSortOpsModel env.osStringBytes env.pathBytes env.ioErrDesc
    env.stderrIsTerm env.configEnvVar env.fileOpenRes env.currentExeRes
    env.metadataByBytes env.mdModifiedRes env.mdAccessedRes env.mdCreatedRes
    rgFileOpenPath rgVarOsStr rgCurrentExe rgPathMetadata
    rgMdModified rgMdAccessed rgMdCreated rgStderr rgStderrIsTerm

/-- Live `Result::context` models for `ParseIntErr` and `ParseSizeErr` (grouped
under `ext-rg-core` per `AR-0027`). -/
def RgCoreContextModel (env : RgEnv) : Prop :=
  ResContextStrModel env.parseIntErrDesc env.anyhowTag
    (fun (r : CoreResult Usize ParseIntErr) (ctx : Str) =>
      rgResContext (rgStdErrBlanket rgParseIntErrInst)
        (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) r ctx) ∧
  ResContextStrModel env.parseIntErrDesc env.anyhowTag
    (fun (r : CoreResult U64 ParseIntErr) (ctx : Str) =>
      rgResContext (rgStdErrBlanket rgParseIntErrInst)
        (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) r ctx) ∧
  ResContextStrModel env.parseSizeErrDesc env.anyhowTag
    (fun (r : CoreResult U64 ParseSizeErr) (ctx : Str) =>
      rgResContext (rgStdErrBlanket rgParseSizeErrInst)
        (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) r ctx)

-- ============================================================================
-- Opaque Boundary Contracts (Strict 1-Record-1-Prop, Exact Full Registry IDs)
-- ============================================================================

/-- Opaque contract for `rg::flags::defs::convert::err_msg`.
Record: `opaque-138-rg-flags-defs-convert-err_msg`. -/
def RgErrMsgContract : Prop :=
  ∃ env : RgEnv, ErrMsgModel env.anyhowTag err_msg

/-- Opaque contract for `rg::flags::lowargs::bail_utf8_sep`.
Record: `opaque-139-rg-flags-lowargs-bail_utf8_sep`. -/
def RgBailUtf8SepContract : Prop :=
  ∃ env : RgEnv, ErrMsgModel env.anyhowTag bail_utf8_sep

/-- Opaque contract for `rg::flags::lowargs::bail_sort_err`.
Record: `opaque-140-rg-flags-lowargs-bail_sort_err`. -/
def RgBailSortErrContract : Prop :=
  ∃ env : RgEnv, BailSortErrModel env.ioErrDesc env.anyhowTag bail_sort_err

/-- Opaque contract for `rg::flags::config::err_open_file`.
Record: `opaque-141-rg-flags-config-err_open_file`. -/
def RgErrOpenFileContract : Prop :=
  ∃ env : RgEnv, ErrOpenFileModel env.pathBytes env.ioErrDesc env.anyhowTag err_open_file

/-- Opaque contract for `rg::flags::config::err_line`.
Record: `opaque-142-rg-flags-config-err_line`. -/
def RgErrLineContract : Prop :=
  ∃ env : RgEnv, ErrLineModel env.utf8ErrValidUpTo env.anyhowTag err_line

/-- Opaque contract for `rg::flags::lowargs::unescape_bytes` (exact pinned
`bstr 1.14.0` semantics via `Specs.PureCodecs.unescapeBytesSpec`).
Record: `opaque-143-rg-flags-lowargs-unescape_bytes`. -/
def RgUnescapeBytesContract : Prop :=
  UnescapeBytesModel unescape_bytes

/-- Opaque contract for `rg::flags::config::trim_bytes` (exact pinned
`bstr 1.14.0` Unicode `White_Space` trimming via
`Specs.PureCodecs.trimUnicodeWsBytes`).
Record: `opaque-144-rg-flags-config-trim_bytes`. -/
def RgTrimBytesContract : Prop :=
  TrimBytesModel trim_bytes

/-- Opaque contract for `rg::flags::config::bytes_to_os_str` (platform-indexed:
byte-preserving on Unix, RFC 3629 UTF-8 validated on non-Unix).
Record: `opaque-145-rg-flags-config-bytes_to_os_str`. -/
def RgBytesToOsStrContract : Prop :=
  ∃ env : RgEnv, BytesToOsStrModel env.platform env.osStrBytes env.utf8ErrValidUpTo
    bytes_to_os_str

/-- Opaque contract for `rg::messages::path_to_bytes_lossy`.
Record: `opaque-146-rg-messages-path_to_bytes_lossy`. -/
def RgPathToBytesLossyContract : Prop :=
  ∃ env : RgEnv, ∀ p : FsPath,
    (platformLossyBytes env.platform (env.pathBytes p)).length ≤ Usize.max →
    path_to_bytes_lossy p ⦃ (c : BorrowCow (Slice U8) (alloc.vec.Vec U8)) =>
      match c with
      | .Borrowed sl => sl.val = platformLossyBytes env.platform (env.pathBytes p)
      | .Owned v => v.val = platformLossyBytes env.platform (env.pathBytes p) ⦄

/-- Opaque contract for `rg::messages::bytes_to_path_lossy`.
Record: `opaque-147-rg-messages-bytes_to_path_lossy`. -/
def RgBytesToPathLossyContract : Prop :=
  ∃ env : RgEnv, ∀ bs : Slice U8,
    bytes_to_path_lossy bs ⦃ (pb : FsPathBuf) =>
      env.pathBufBytes pb = platformLossyBytes env.platform bs.val ⦄

/-- Opaque diagnostic-log contract for `rg::flags::config::log_no_config_env`
(log output erased by pure `Result Unit` boundary).
Record: `opaque-148-rg-flags-config-log_no_config_env`. -/
def RgLogNoConfigEnvContract : Prop :=
  log_no_config_env ⦃ (_ : Unit) => True ⦄

/-- Opaque diagnostic-log contract for `rg::flags::config::log_loaded_args`
(log output erased by pure `Result Unit` boundary).
Record: `opaque-149-rg-flags-config-log_loaded_args`. -/
def RgLogLoadedArgsContract : Prop :=
  ∀ (p : FsPath) (xs : Slice OsStringTy), log_loaded_args p xs ⦃ (_ : Unit) => True ⦄

/-- Opaque diagnostic-log contract for `rg::haystack::log_haystack_ignored`
(log output erased by pure `Result Unit` boundary).
Record: `opaque-150-rg-haystack-log_haystack_ignored`. -/
def RgLogHaystackIgnoredContract : Prop :=
  ∀ h : Haystack, log_haystack_ignored h ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::flags::config::emit_read_err`
(calls `message!`, does NOT set `ERRORED`; scoped to disabled emission or
successful stderr writes, excluding both `exit(0)` and `exit(2)`).
Record: `opaque-151-rg-flags-config-emit_read_err`. -/
def RgEmitReadErrContract : Prop :=
  ∀ e : AnyhowErr, emit_read_err e ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::flags::config::emit_parse_err`
(calls `message!`, does NOT set `ERRORED`; scoped to disabled emission or
successful stderr writes, excluding both `exit(0)` and `exit(2)`).
Record: `opaque-152-rg-flags-config-emit_parse_err`. -/
def RgEmitParseErrContract : Prop :=
  ∀ (p : FsPath) (e : AnyhowErr), emit_parse_err p e ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::haystack::emit_haystack_err`
(calls `err_message!`, setting global `ERRORED` outside the pure return model;
scoped to disabled emission or successful stderr writes, excluding both
`exit(0)` and `exit(2)`).
Record: `opaque-153-rg-haystack-emit_haystack_err`. -/
def RgEmitHaystackErrContract : Prop :=
  ∀ e : IgnoreErr, emit_haystack_err e ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::haystack::emit_haystack_ignore`
(calls `ignore_message!`, does NOT set `ERRORED`; scoped to disabled emission
or successful stderr writes, excluding both `exit(0)` and `exit(2)`).
Record: `opaque-154-rg-haystack-emit_haystack_ignore`. -/
def RgEmitHaystackIgnoreContract : Prop :=
  ∀ e : IgnoreErr, emit_haystack_ignore e ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `rg::flags::config::read_config_lines` on finite
admissible traces (`R : Type`), relating output directly to ordered
`foldConfigLines` accumulation and terminal I/O error (`AR-0003`, `AR-0017`,
`AR-0050`).
Record: `opaque-155-rg-flags-config-read_config_lines`. -/
def RgReadConfigLinesContract : Prop :=
  ∃ (env : RgEnv) (btr : ∀ {R : Type}, BufRdr R → ConfigReaderTrace),
    ∀ {R : Type} (inst : IoRead R),
      ReadConfigLinesModel env.platform btr env.osStringBytes env.anyhowTag
        env.ioErrDesc (read_config_lines inst)

/-- Opaque contract for `rg::flags::hiargs::str_contains`.
Record: `opaque-156-rg-flags-hiargs-str_contains`. -/
def RgStrContainsContract : Prop :=
  StrContainsModel str_contains

/-- Opaque contract for `rg::flags::hiargs::contains_banned_nul_msg` (exact
source literal `bannedNulNeedle` over valid UTF-8, `AR-0012`).
Record: `opaque-157-rg-flags-hiargs-contains_banned_nul_msg`. -/
def RgContainsBannedNulContract : Prop :=
  ContainsBannedNulModel contains_banned_nul_msg

-- ============================================================================
-- External Dependency Contracts (Strict 1-Record-1-Prop, Exact Full Registry IDs)
-- ============================================================================

/-- External contract for `alloc` string, `Cow`, `Vec::pop`, `BufReader::new`,
and `Vec<u8>::from(BString)` operations (`AR-0023`, `AR-0060`).
Record: `ext-rg-alloc`. -/
def RgAllocContract : Prop :=
  ∃ (env : RgEnv) (tr : ∀ {R : Type}, R → ConfigReaderTrace)
    (btr : ∀ {R : Type}, BufRdr R → ConfigReaderTrace),
    StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr ∧
    (∀ c : BorrowCow (Slice U8) (alloc.vec.Vec U8),
      rgCowDerefBytes c ⦃ (r : Slice U8) =>
        match c with | .Borrowed s => r = s | .Owned v => r.val = v.val ⦄) ∧
    (∀ c : BorrowCow FsPath FsPathBuf, rgCowIntoOwnedPath c ⦃ (pb : FsPathBuf) =>
      cowIntoOwnedPost env.pathBytes env.pathBufBytes c pb ⦄) ∧
    VecPopModel (@rgVecPop) ∧
    (∀ {R : Type} (inst : IoRead R), BufReaderNewModel tr btr (rgBufReaderNew inst)) ∧
    BstrToVecModel env.bstrBytes rgVecFromBString

/-- External contract for `core` option/result combinators, direct-step-triple
`Str::parse`, and `core.result.Result.Insts.AnyhowContext.context` (grouped
under `core.*` in `externals.json`, `AR-0027`, `AR-0050`).
Record: `ext-rg-core`. -/
def RgCoreContract : Prop :=
  ∃ env : RgEnv,
    OptMapOrModel (@rgOptMapOr) ∧
    ResAndThenModel (@rgResAndThen) ∧
    StrParseStepModel (@rgStrParse) ∧
    RgCoreContextModel env

/-- External contract for `anyhow::Error::from<io::Error>` (strictly covering
the 3 `anyhow.*` axioms in `externals.json`, `AR-0027`).
Record: `ext-rg-anyhow`. -/
def RgAnyhowContract : Prop :=
  ∃ env : RgEnv,
    AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo

/-- External contract for `bstr::BString` constructors preserving exact byte
content (`AR-0060`).
Record: `ext-rg-bstr`. -/
def RgBstrContract : Prop :=
  ∃ env : RgEnv, BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr

/-- External contract for `Usize` `TryFrom<u64>` narrowing and `FromStr`
(supporting Rust's optional leading `'+'` via `parseRustUintBytes`, `AR-0042`,
`AR-0061`).
Record: `ext-rg-Usize`. -/
def RgUsizeContract : Prop :=
  UsizeTryFromModel rgUsizeTryFromU64 ∧
  ParseIntModel Usize.max (fun u => u.val) parseRustUintBytes rgUsizeFromStr

/-- External contract for `U64` `FromStr` (supporting Rust's optional leading
`'+'` via `parseRustUintBytes`, `AR-0042`, `AR-0061`).
Record: `ext-rg-U64`. -/
def RgU64Contract : Prop :=
  ParseIntModel U64.max (fun u => u.val) parseRustUintBytes rgU64FromStr

/-- External contract for `<&T as AsRef<U>>::as_ref` forwarding.
Record: `ext-rg-Shared0T`. -/
def RgSharedAsRefContract : Prop :=
  SharedAsRefModel (@rgSharedAsRef)

/-- External contract for `grep_cli::human::parse_human_readable_size` via
`Specs.PureCodecs.parseHumanSizeOpt` (`AR-0054`).
Record: `ext-rg-grep_cli`. -/
def RgGrepCliContract : Prop :=
  HumanSizeModel rgParseHumanSize

/-- External contract for `grep_printer::{Stats::new, util::replace_controls}`
(`AR-0008`, `AR-0025`).
Record: `ext-rg-grep_printer`. -/
def RgGrepPrinterContract : Prop :=
  (∃ env : RgEnv, StatsNewModel env.statsView rgStatsNew) ∧
  ReplaceControlsModel rgReplaceControls

/-- External contract for `ignore::walk::DirEntry` accessors coherent with
`CoherentDirEntry` (`AR-0007`, `AR-0062`).
Record: `ext-rg-ignore`. -/
def RgIgnoreContract : Prop :=
  ∃ env : RgEnv, RgDirEntryModel env

/-- External contract for `std` OS-string, component-wise path, file,
FileType, metadata, env, and stderr operations (`AR-0006`, `AR-0007`,
`AR-0009`, `AR-0013`, `AR-0047`).
Record: `ext-rg-std`. -/
def RgStdContract : Prop :=
  ∃ env : RgEnv,
    RgOsStrModel env ∧ RgPathModel env ∧ RgDirEntryModel env ∧ RgFsEnvSortModel env

-- ============================================================================
-- Unified Coherent Environment Bundle & Record Projection Theorem
-- ============================================================================

/-- Coherent cross-record boundary model sharing ONE `env : RgEnv` and ONE
reader trace family `(tr, btr)` across every live `rg` opaque and external
contract. -/
def RgCoherentEnvModel (env : RgEnv)
    (tr : ∀ {R : Type}, R → ConfigReaderTrace)
    (btr : ∀ {R : Type}, BufRdr R → ConfigReaderTrace) : Prop :=
  -- Opaque contracts
  ErrMsgModel env.anyhowTag err_msg ∧
  ErrMsgModel env.anyhowTag bail_utf8_sep ∧
  BailSortErrModel env.ioErrDesc env.anyhowTag bail_sort_err ∧
  ErrOpenFileModel env.pathBytes env.ioErrDesc env.anyhowTag err_open_file ∧
  ErrLineModel env.utf8ErrValidUpTo env.anyhowTag err_line ∧
  RgUnescapeBytesContract ∧
  RgTrimBytesContract ∧
  BytesToOsStrModel env.platform env.osStrBytes env.utf8ErrValidUpTo bytes_to_os_str ∧
  RgPathLossyModel env ∧
  HookOpsModel log_no_config_env log_loaded_args log_haystack_ignored
    emit_read_err emit_parse_err emit_haystack_err emit_haystack_ignore ∧
  (∀ {R : Type} (inst : IoRead R),
    ReadConfigLinesModel env.platform btr env.osStringBytes env.anyhowTag
      env.ioErrDesc (read_config_lines inst)) ∧
  RgStrContainsContract ∧
  RgContainsBannedNulContract ∧
  -- External contracts
  StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr ∧
  VecPopModel (@rgVecPop) ∧
  (∀ {R : Type} (inst : IoRead R), BufReaderNewModel tr btr (rgBufReaderNew inst)) ∧
  BstrToVecModel env.bstrBytes rgVecFromBString ∧
  BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr ∧
  OptMapOrModel (@rgOptMapOr) ∧
  ResAndThenModel (@rgResAndThen) ∧
  StrParseStepModel (@rgStrParse) ∧
  RgCoreContextModel env ∧
  AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo ∧
  RgUsizeContract ∧
  RgU64Contract ∧
  RgSharedAsRefContract ∧
  RgGrepCliContract ∧
  StatsNewModel env.statsView rgStatsNew ∧
  ReplaceControlsModel rgReplaceControls ∧
  RgOsStrModel env ∧
  RgPathModel env ∧
  RgDirEntryModel env ∧
  RgFsEnvSortModel env ∧
  (∀ f : FsFile, tr f = env.fileTrace f)

/-- Projection theorem: ONE coherent `RgCoherentEnvModel` entails ALL 31
individual record-bound zero-parameter contracts (`opaque-138..157` +
`ext-rg-*`). -/
theorem rgCoherentEnv_implies_all_records (env : RgEnv)
    (tr : ∀ {R : Type}, R → ConfigReaderTrace)
    (btr : ∀ {R : Type}, BufRdr R → ConfigReaderTrace)
    (h : RgCoherentEnvModel env tr btr) :
    RgErrMsgContract ∧ RgBailUtf8SepContract ∧ RgBailSortErrContract ∧
    RgErrOpenFileContract ∧ RgErrLineContract ∧ RgUnescapeBytesContract ∧
    RgTrimBytesContract ∧ RgBytesToOsStrContract ∧ RgPathToBytesLossyContract ∧
    RgBytesToPathLossyContract ∧ RgLogNoConfigEnvContract ∧
    RgLogLoadedArgsContract ∧ RgLogHaystackIgnoredContract ∧
    RgEmitReadErrContract ∧ RgEmitParseErrContract ∧
    RgEmitHaystackErrContract ∧ RgEmitHaystackIgnoreContract ∧
    RgReadConfigLinesContract ∧ RgStrContainsContract ∧
    RgContainsBannedNulContract ∧ RgAllocContract ∧ RgCoreContract ∧
    RgAnyhowContract ∧ RgBstrContract ∧ RgUsizeContract ∧ RgU64Contract ∧
    RgSharedAsRefContract ∧ RgGrepCliContract ∧ RgGrepPrinterContract ∧
    RgIgnoreContract ∧ RgStdContract := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27,
    h28, h29, h30, h31, h32, h33, _⟩
  exact ⟨⟨env, h1⟩, ⟨env, h2⟩, ⟨env, h3⟩, ⟨env, h4⟩, ⟨env, h5⟩, h6, h7,
    ⟨env, h8⟩, ⟨env, h9.1⟩, ⟨env, h9.2.2.1⟩,
    h10.1, h10.2.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2.1,
    h10.2.2.2.2.2.1, h10.2.2.2.2.2.2,
    ⟨env, @btr, @h11⟩, h12, h13,
    ⟨env, @tr, @btr, h14, h9.2.1, h9.2.2.2, h15, @h16, h17⟩,
    ⟨env, h19, h20, h21, h22⟩, ⟨env, h23⟩, ⟨env, h18⟩, h24, h25, h26, h27,
    ⟨⟨env, h28⟩, h29⟩, ⟨env, h32⟩, ⟨env, h30, h31, h32, h33⟩⟩

-- ============================================================================
-- Complete Carrier-Polymorphic Joint Model & 0-Sorry Returning Witnesses
-- (AR-0021 BLOCKER: realizes EVERY live shared contract + EVERY local domain!)
-- ============================================================================

/-- Complete carrier-polymorphic realization predicate covering EVERY live
shared contract family simultaneously (`StringOps`, `VecPop`, `BstrFrom`,
`BstrToVec`, `UsizeTryFrom`, `ParseInt` for `Usize` & `U64`, `HumanSize`,
`ReplaceControls`, `StatsNew`, `StrContains`, `ContainsBannedNul`, `TrimBytes`,
`UnescapeBytes`, `OsStrOps`, `BytesToOsStr`, `PathOps`, `PathLossyOps`,
`DirEntryOps`, `BufReaderNew`, `ReadConfigLines`, `ErrMsg`, `BailSortErr`,
`ErrOpenFile`, `ErrLine`, `AnyhowFromIo`, `ResContextStr`, `OptMapOr`,
`ResAndThen`, `StrParseStep`, `SharedAsRef`, `FsEnvSortOps`, `HookOps`). -/
structure RgConcreteModel (plat : TargetPlatform) where
  -- Concrete carriers
  OsS : Type
  OsO : Type
  Pth : Type
  PthB : Type
  Fl : Type
  Md : Type
  SysT : Type
  Ft : Type
  Serr : Type
  IoE : Type
  AnyE : Type
  Bstr : Type
  St : Type
  DirE : Type
  IgnE : Type
  UErr : Type
  StripE : Type
  BufR : Type
  -- Views
  osStrBytes : OsS → List U8
  osStringBytes : OsO → List U8
  utf8ErrValidUpTo : UErr → Nat
  pathBytes : Pth → List U8
  pathBufBytes : PthB → List U8
  bstrBytes : Bstr → List U8
  anyhowTag : AnyE → RgErrorTag
  ioErrDesc : IoE → String
  parseErrDesc : String → String
  statsView : St → StatsView
  dirView : DirE → CoherentDirEntry
  ftKind : Ft → FileKind
  pathIsDirVal : Pth → Bool
  stderrIsTerm : Bool
  configEnvVar : Option (List U8)
  fileOpenRes : List U8 → CoreResult Fl String
  fileTrace : Fl → ConfigReaderTrace
  bufTrace : BufR → ConfigReaderTrace
  currentExeRes : CoreResult PthB String
  metadataByBytes : List U8 → CoreResult Md String
  mdModifiedRes : Md → CoreResult SysT String
  mdAccessedRes : Md → CoreResult SysT String
  mdCreatedRes : Md → CoreResult SysT String
  -- All operations
  sNew : Result String
  sDeref : String → Result Str
  sFrom : Str → Result String
  sPush : String → Char → Result String
  sPushStr : String → Str → Result String
  popFn : ∀ {T : Type}, alloc.vec.Vec T → Result (Option T × alloc.vec.Vec T)
  bFromVec : alloc.vec.Vec U8 → Result Bstr
  bFromStr : Str → Result Bstr
  bToVec : Bstr → Result (alloc.vec.Vec U8)
  uTry : U64 → Result (CoreResult Usize Unit)
  pUsize : Str → Result (CoreResult Usize String)
  pU64 : Str → Result (CoreResult U64 String)
  pHum : Str → Result (CoreResult U64 String)
  repCtrl : Slice U8 → Result (BorrowCow (Slice U8) (alloc.vec.Vec U8))
  statsNewFn : Result St
  sCont : Str → Str → Result Bool
  banNul : Str → Result Bool
  trimFn : Slice U8 → Result (Slice U8)
  unescFn : Str → Result (alloc.vec.Vec U8)
  osToStr : OsS → Result (Option Str)
  osToOwned : OsS → Result OsO
  osIsEmpty : OsS → Result Bool
  osNewStr : Str → Result OsS
  osDeref : OsO → Result OsS
  osIntoStr : OsO → Result (CoreResult String OsO)
  osEq : OsO → OsS → Result Bool
  b2osFn : Slice U8 → Result (CoreResult OsS UErr)
  pNewStr : Str → Result Pth
  pFromOs : OsO → Result PthB
  pAsRef : PthB → Result Pth
  pDeref : PthB → Result Pth
  pEq : PthB → Pth → Result Bool
  pToOwned : Pth → Result PthB
  pStartsDot : Pth → Result Bool
  pStripDot : Pth → Result (CoreResult Pth StripE)
  p2bFn : Pth → Result (BorrowCow (Slice U8) (alloc.vec.Vec U8))
  cowDerefFn : BorrowCow (Slice U8) (alloc.vec.Vec U8) → Result (Slice U8)
  b2pFn : Slice U8 → Result PthB
  cowIntoOwnedFn : BorrowCow Pth PthB → Result PthB
  dPath : DirE → Result Pth
  dStdin : DirE → Result Bool
  dDepth : DirE → Result Usize
  dFt : DirE → Result (Option Ft)
  dSym : DirE → Result Bool
  dErr : DirE → Result (Option IgnE)
  ftIsDir : Ft → Result Bool
  ftIsFile : Ft → Result Bool
  pIsDir : Pth → Result Bool
  bufNewFn : Fl → Result BufR
  readLinesFn : BufR → alloc.vec.Vec OsO → alloc.vec.Vec AnyE →
    Result (CoreResult Unit IoE × BufR × alloc.vec.Vec OsO × alloc.vec.Vec AnyE)
  errMsgFn : Str → Result AnyE
  bailSepFn : Str → Result AnyE
  bailSortFn : Str → IoE → Result AnyE
  errOpenFn : Pth → IoE → Result AnyE
  errLineFn : I32 → UErr → Result AnyE
  anyhowFromIoFn : IoE → Result AnyE
  resCtxUsizeFn : CoreResult Usize String → Str → Result (CoreResult Usize AnyE)
  resCtxU64Fn : CoreResult U64 String → Str → Result (CoreResult U64 AnyE)
  optMapOrFn : ∀ {T U F : Type}, FnOnceTy F T U → Option T → U → F → Result U
  resAndThenFn : ∀ {T E U F : Type}, FnOnceTy F T (CoreResult U E) →
    CoreResult T E → F → Result (CoreResult U E)
  strParseFn : ∀ {F E : Type}, StrFromStr F E → Str → Result (CoreResult F E)
  sharedAsRefFn : ∀ {T U : Type}, AsRef T U → T → Result U
  fileOpenFn : Pth → Result (CoreResult Fl IoE)
  varOsFn : Str → Result (Option OsO)
  currentExeFn : Result (CoreResult PthB IoE)
  metadataFn : Pth → Result (CoreResult Md IoE)
  mdModFn : Md → Result (CoreResult SysT IoE)
  mdAccFn : Md → Result (CoreResult SysT IoE)
  mdCreFn : Md → Result (CoreResult SysT IoE)
  stderrFn : Result Serr
  stderrTermFn : Serr → Result Bool
  logNoCfg : Result Unit
  logLoaded : Pth → Slice OsO → Result Unit
  logIgn : DirE → Result Unit
  emitRead : AnyE → Result Unit
  emitParse : Pth → AnyE → Result Unit
  emitHayErr : IgnE → Result Unit
  emitHayIgn : IgnE → Result Unit

/-- Complete behavioral satisfaction predicate for an `RgConcreteModel plat`:
simultaneously enforces EVERY live behavioral contract family. -/
def RgConcreteModelValid {plat : TargetPlatform} (m : RgConcreteModel plat) : Prop :=
  StringOpsModel m.sNew m.sDeref m.sFrom m.sPush m.sPushStr ∧
  VecPopModel (@m.popFn) ∧
  BstrFromModel m.bstrBytes m.bFromVec m.bFromStr ∧
  BstrToVecModel m.bstrBytes m.bToVec ∧
  UsizeTryFromModel m.uTry ∧
  ParseIntModel Usize.max (fun u => u.val) parseRustUintBytes m.pUsize ∧
  ParseIntModel U64.max (fun u => u.val) parseRustUintBytes m.pU64 ∧
  HumanSizeModel m.pHum ∧
  ReplaceControlsModel m.repCtrl ∧
  StatsNewModel m.statsView m.statsNewFn ∧
  StrContainsModel m.sCont ∧
  ContainsBannedNulModel m.banNul ∧
  TrimBytesModel m.trimFn ∧
  UnescapeBytesModel m.unescFn ∧
  OsStrOpsModel m.osStrBytes m.osStringBytes m.osToStr m.osToOwned m.osIsEmpty
    m.osNewStr m.osDeref m.osIntoStr m.osEq ∧
  BytesToOsStrModel plat m.osStrBytes m.utf8ErrValidUpTo m.b2osFn ∧
  PathOpsModel m.osStringBytes m.pathBytes m.pathBufBytes m.pNewStr m.pFromOs
    m.pAsRef m.pDeref m.pEq m.pToOwned m.pStartsDot m.pStripDot ∧
  PathLossyOpsModel plat m.pathBytes m.pathBufBytes m.p2bFn m.cowDerefFn
    m.b2pFn m.cowIntoOwnedFn ∧
  DirEntryOpsModel m.dirView m.pathBytes m.ftKind m.pathIsDirVal
    m.dPath m.dStdin m.dDepth m.dFt m.dSym m.dErr m.ftIsDir m.ftIsFile m.pIsDir ∧
  BufReaderNewModel m.fileTrace m.bufTrace m.bufNewFn ∧
  ReadConfigLinesModel plat m.bufTrace m.osStringBytes m.anyhowTag m.ioErrDesc
    m.readLinesFn ∧
  ErrMsgModel m.anyhowTag m.errMsgFn ∧
  ErrMsgModel m.anyhowTag m.bailSepFn ∧
  BailSortErrModel m.ioErrDesc m.anyhowTag m.bailSortFn ∧
  ErrOpenFileModel m.pathBytes m.ioErrDesc m.anyhowTag m.errOpenFn ∧
  ErrLineModel m.utf8ErrValidUpTo m.anyhowTag m.errLineFn ∧
  AnyhowFromIoModel m.ioErrDesc m.anyhowTag m.anyhowFromIoFn ∧
  ResContextStrModel m.parseErrDesc m.anyhowTag m.resCtxUsizeFn ∧
  ResContextStrModel m.parseErrDesc m.anyhowTag m.resCtxU64Fn ∧
  OptMapOrModel (@m.optMapOrFn) ∧
  ResAndThenModel (@m.resAndThenFn) ∧
  StrParseStepModel (@m.strParseFn) ∧
  SharedAsRefModel (@m.sharedAsRefFn) ∧
  FsEnvSortOpsModel m.osStringBytes m.pathBytes m.ioErrDesc m.stderrIsTerm
    m.configEnvVar m.fileOpenRes m.currentExeRes m.metadataByBytes
    m.mdModifiedRes m.mdAccessedRes m.mdCreatedRes
    m.fileOpenFn m.varOsFn m.currentExeFn m.metadataFn
    m.mdModFn m.mdAccFn m.mdCreFn m.stderrFn m.stderrTermFn ∧
  HookOpsModel m.logNoCfg m.logLoaded m.logIgn
    m.emitRead m.emitParse m.emitHayErr m.emitHayIgn

/-- Concrete sample config file trace exercising comments, blank lines,
Unicode whitespace, valid arguments, AND a raw Unix `0xFF` argument
(`config.rs::tests::{basic, error}`). -/
def sampleConfigTraceOk : ConfigReaderTrace :=
  { lines := [
      stringUtf8Bytes "# Test\n",
      stringUtf8Bytes "--context=0\n",
      stringUtf8Bytes "   --smart-case\n",
      [0xE2#u8, 0x80#u8, 0x83#u8, 35#u8, 99#u8, 10#u8],
      [102#u8, 111#u8, 111#u8, 0xFF#u8, 98#u8, 97#u8, 114#u8, 10#u8],
      stringUtf8Bytes "--foo\n"
    ],
    tailErr := none }

/-- Concrete sample config reader trace terminating in an I/O error. -/
def sampleConfigTraceErr : ConfigReaderTrace :=
  { lines := [stringUtf8Bytes "--foo\n"], tailErr := some "permission denied" }

/-- Concrete path carrier pairing raw path bytes with a directory-target flag
for coherent symlink target resolution in the joint witness. -/
structure WitnessPath where
  bytes : List U8
  isDirTarget : Bool
  deriving DecidableEq

private def okCfgPathBytes : List U8 := stringUtf8Bytes "/etc/ripgreprc"
private def errCfgPathBytes : List U8 := stringUtf8Bytes "/etc/unreadable"

private def joinPathSegs : List (List U8) → List U8
  | [] => []
  | [s] => s
  | s :: r => s ++ (47#u8 :: joinPathSegs r)

private theorem stringUtf8Bytes_length_le_four_mul (s : String) :
    (stringUtf8Bytes s).length ≤ 4 * s.length := by
  unfold stringUtf8Bytes
  have hchar : ∀ c : Char, (charUtf8Bytes c).length ≤ 4 := by
    intro c
    unfold charUtf8Bytes
    dsimp only
    split
    · simp
    · split
      · simp
      · split
        · simp
        · split <;> simp
  have hflat : ∀ cs : List Char, (cs.flatMap charUtf8Bytes).length ≤ 4 * cs.length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hc := hchar c
      scalar_tac
  simpa [String.length_toList] using hflat s.toList

/-- Concrete witness model realizing every live behavioral contract on
platform `plat` (`TargetPlatform.unix` or `TargetPlatform.nonUnix`). -/
@[reducible]
def mkConcreteModel (plat : TargetPlatform) : RgConcreteModel plat :=
  { OsS := List U8
    OsO := List U8
    Pth := WitnessPath
    PthB := WitnessPath
    Fl := ConfigReaderTrace
    Md := Bool
    SysT := Unit
    Ft := FileKind
    Serr := Unit
    IoE := String
    AnyE := RgErrorTag
    Bstr := List U8
    St := StatsView
    DirE := CoherentDirEntry
    IgnE := Unit
    UErr := Nat
    StripE := Unit
    BufR := ConfigReaderTrace
    osStrBytes := fun x => x
    osStringBytes := fun x => x
    utf8ErrValidUpTo := fun x => x
    pathBytes := (·.bytes)
    pathBufBytes := (·.bytes)
    bstrBytes := fun x => x
    anyhowTag := fun x => x
    ioErrDesc := fun x => x
    parseErrDesc := fun x => x
    statsView := fun x => x
    dirView := fun x => x
    ftKind := fun x => x
    pathIsDirVal := (·.isDirTarget)
    stderrIsTerm := true
    configEnvVar := some okCfgPathBytes
    fileOpenRes := fun p =>
      if p = okCfgPathBytes then .Ok sampleConfigTraceOk
      else if p = errCfgPathBytes then .Ok sampleConfigTraceErr
      else .Err "no such file"
    fileTrace := fun x => x
    bufTrace := fun x => x
    currentExeRes := .Ok ⟨stringUtf8Bytes "/usr/bin/rg", false⟩
    metadataByBytes := fun p =>
      if p = stringUtf8Bytes "/usr/bin/rg" then .Ok true else .Err "stat failed"
    mdModifiedRes := fun okFlag => if okFlag then .Ok () else .Err "no mtime"
    mdAccessedRes := fun okFlag => if okFlag then .Ok () else .Err "no atime"
    mdCreatedRes := fun _ => .Err "btime unsupported"
    sNew := ok ""
    sDeref := fun s =>
      if h : (stringUtf8Bytes s).length ≤ Usize.max then ok (Slice.from (stringUtf8Bytes s) h)
      else fail .panic
    sFrom := fun t =>
      match decodeUtf8Chars t.val with
      | some cs => ok (String.ofList cs)
      | none => ok ""
    sPush := fun s c => ok (s.push c)
    sPushStr := fun s t =>
      match decodeUtf8Chars t.val with
      | some cs => ok (s ++ String.ofList cs)
      | none => ok s
    popFn := fun {T} v =>
      match h : v.val.reverse with
      | [] => ok (none, Vec.new T)
      | x :: revRest =>
        have hle : revRest.reverse.length ≤ Usize.max := by
          have hv := v.slice.property
          have hlen : v.val.length = revRest.reverse.length + 1 := by
            have h1 := congrArg List.length h
            simp only [List.length_reverse, List.length_cons] at h1
            rw [h1, List.length_reverse]
          scalar_tac
        ok (some x, Vec.from revRest.reverse hle)
    bFromVec := fun v => ok v.val
    bFromStr := fun s => ok s.val
    bToVec := fun bs =>
      if h : bs.length ≤ Usize.max then ok (Vec.from bs h) else fail .panic
    uTry := fun n =>
      if h : n.val ≤ Usize.max then ok (.Ok (UScalar.ofNatCore n.val (by scalar_tac)))
      else ok (.Err ())
    pUsize := fun s =>
      match parseRustUintBytes s.val with
      | some n =>
        if h : n ≤ Usize.max then ok (.Ok (UScalar.ofNatCore n (by scalar_tac)))
        else ok (.Err "overflow")
      | none => ok (.Err "invalid digit")
    pU64 := fun s =>
      match parseRustUintBytes s.val with
      | some n =>
        if h : n ≤ U64.max then ok (.Ok (UScalar.ofNatCore n (by scalar_tac)))
        else ok (.Err "overflow")
      | none => ok (.Err "invalid digit")
    pHum := fun s =>
      match parseHumanSizeOpt s.val with
      | some n =>
        if h : n ≤ U64.max then ok (.Ok (UScalar.ofNatCore n (by scalar_tac)))
        else ok (.Err "overflow")
      | none => ok (.Err "invalid size")
    repCtrl := fun bs =>
      if hasControlUnit bs.val then
        let out := replaceControlsBytes bs.val
        if h : out.length ≤ Usize.max then ok (.Owned (Vec.from out h))
        else fail .panic
      else ok (.Borrowed bs)
    statsNewFn := ok StatsView.zero
    sCont := fun a b => ok (bytesContains a.val b.val)
    banNul := fun s => ok (bytesContains s.val (stringUtf8Bytes bannedNulNeedle))
    trimFn := fun bs =>
      ok (Slice.from (trimUnicodeWsBytes bs.val)
        (Nat.le_trans (trimUnicodeWsBytes_length_le bs.val) bs.property))
    unescFn := fun s =>
      ok (Vec.from (unescapeBytesSpec s.val)
        (Nat.le_trans (unescapeBytesSpec_length_le s.val) s.property))
    osToStr := fun bs =>
      if utf8FirstError bs = none then
        if h : bs.length ≤ Usize.max then ok (some (Slice.from bs h)) else fail .panic
      else ok none
    osToOwned := fun bs => ok bs
    osIsEmpty := fun bs => ok bs.isEmpty
    osNewStr := fun s => ok s.val
    osDeref := fun bs => ok bs
    osIntoStr := fun bs =>
      match decodeUtf8Chars bs with
      | some cs => ok (.Ok (String.ofList cs))
      | none => ok (.Err bs)
    osEq := fun a b => ok (decide (a = b))
    b2osFn := fun bs =>
      match plat with
      | .unix => ok (.Ok bs.val)
      | .nonUnix =>
        match utf8FirstError bs.val with
        | none => ok (.Ok bs.val)
        | some k => ok (.Err k)
    pNewStr := fun s => ok ⟨s.val, false⟩
    pFromOs := fun bs => ok ⟨bs, false⟩
    pAsRef := fun pb => ok pb
    pDeref := fun pb => ok pb
    pEq := fun a b => ok (pathEqByComps a.bytes b.bytes)
    pToOwned := fun p => ok p
    pStartsDot := fun p => ok (pathHasDotSlashPrefix p.bytes)
    pStripDot := fun p =>
      match pathStripDotSlashComps p.bytes with
      | some remComps =>
        letI := Classical.propDecidable (∃ bs : List U8, pathComponents bs = remComps)
        if h : ∃ bs : List U8, pathComponents bs = remComps then
          ok (.Ok ⟨Classical.choose h, p.isDirTarget⟩)
        else ok (.Err ())
      | none => ok (.Err ())
    p2bFn := fun p =>
      let raw := platformLossyBytes plat p.bytes
      if h : raw.length ≤ Usize.max then ok (.Borrowed (Slice.from raw h))
      else fail .panic
    cowDerefFn := fun c =>
      match c with
      | .Borrowed sl => ok sl
      | .Owned v => ok (Vec.deref v)
    b2pFn := fun bs => ok ⟨platformLossyBytes plat bs.val, false⟩
    cowIntoOwnedFn := fun c =>
      match c with
      | .Owned pb => ok pb
      | .Borrowed p => ok p
    dPath := fun d =>
      let td := match d.fileKind with | some (.symlink b) => b | _ => false
      ok ⟨d.pathBytes, td⟩
    dStdin := fun d => ok d.isStdin
    dDepth := fun d => ok d.depth
    dFt := fun d => ok d.fileKind
    dSym := fun d => ok (match d.fileKind with | some (.symlink _) => true | _ => false)
    dErr := fun _ => ok none
    ftIsDir := fun k => ok (k == .directory)
    ftIsFile := fun k => ok (k == .regularFile)
    pIsDir := fun p => ok p.isDirTarget
    bufNewFn := fun f => ok f
    readLinesFn := fun br _ _ =>
      match br.tailErr with
      | some desc => ok (.Err desc, br, Vec.new _, Vec.new _)
      | none =>
        let folded := foldConfigLines plat br.lines
        let tags := folded.2.map (fun p => RgErrorTag.configLine p.1 p.2)
        if h1 : folded.1.length ≤ Usize.max then
          if h2 : tags.length ≤ Usize.max then
            ok (.Ok (), br, Vec.from folded.1 h1, Vec.from tags h2)
          else fail .panic
        else fail .panic
    errMsgFn := fun s =>
      match decodeUtf8Chars s.val with
      | some cs => ok (.msg (String.ofList cs))
      | none => ok .other
    bailSepFn := fun s =>
      match decodeUtf8Chars s.val with
      | some cs => ok (.msg (String.ofList cs))
      | none => ok .other
    bailSortFn := fun s e =>
      match decodeUtf8Chars s.val with
      | some cs => ok (.sortUnsupported (String.ofList cs) e)
      | none => ok .other
    errOpenFn := fun p e => ok (.openFile p.bytes e)
    errLineFn := fun n k => ok (.configLine n k)
    anyhowFromIoFn := fun e => ok (.fromIo e)
    resCtxUsizeFn := fun r ctx =>
      match r with
      | .Ok x => ok (.Ok x)
      | .Err e =>
        match decodeUtf8Chars ctx.val with
        | some cs => ok (.Err (.withContext (String.ofList cs) e))
        | none => ok (.Err .other)
    resCtxU64Fn := fun r ctx =>
      match r with
      | .Ok x => ok (.Ok x)
      | .Err e =>
        match decodeUtf8Chars ctx.val with
        | some cs => ok (.Err (.withContext (String.ofList cs) e))
        | none => ok (.Err .other)
    optMapOrFn := fun {_T _U _F} inst o d f =>
      match o with
      | none => ok d
      | some x => inst.call_once f x
    resAndThenFn := fun {_T _E _U _F} inst r f =>
      match r with
      | .Err e => ok (.Err e)
      | .Ok x => inst.call_once f x
    strParseFn := fun {_F _E} inst s => inst.from_str s
    sharedAsRefFn := fun {_T _U} inst x => inst.as_ref x
    fileOpenFn := fun p =>
      if p.bytes = okCfgPathBytes then ok (.Ok sampleConfigTraceOk)
      else if p.bytes = errCfgPathBytes then ok (.Ok sampleConfigTraceErr)
      else ok (.Err "no such file")
    varOsFn := fun _ => ok (some okCfgPathBytes)
    currentExeFn := ok (.Ok ⟨stringUtf8Bytes "/usr/bin/rg", false⟩)
    metadataFn := fun p =>
      if p.bytes = stringUtf8Bytes "/usr/bin/rg" then ok (.Ok true)
      else ok (.Err "stat failed")
    mdModFn := fun okFlag => if okFlag then ok (.Ok ()) else ok (.Err "no mtime")
    mdAccFn := fun okFlag => if okFlag then ok (.Ok ()) else ok (.Err "no atime")
    mdCreFn := fun _ => ok (.Err "btime unsupported")
    stderrFn := ok ()
    stderrTermFn := fun _ => ok true
    logNoCfg := ok ()
    logLoaded := fun _ _ => ok ()
    logIgn := fun _ => ok ()
    emitRead := fun _ => ok ()
    emitParse := fun _ _ => ok ()
    emitHayErr := fun _ => ok ()
    emitHayIgn := fun _ => ok () }

/-- Helper: every suffix `remComps` returned by `pathStripDotSlashComps bs` is
realized by some byte list. -/
private theorem exists_bytes_of_stripDotSlash (bs : List U8) (remComps : List PathComp)
    (h : pathStripDotSlashComps bs = some remComps) :
    ∃ bs' : List U8, pathComponents bs' = remComps := by
  have hnorm_kept : ∀ (segs : List (List U8)),
      pathComponents.normSegs false false (segs.filter (fun s => !(s == [46#u8]))) =
      pathComponents.normSegs false false segs := by
    intro segs
    induction segs with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.filter_cons]
      by_cases hs : s = [46#u8]
      · subst hs
        simp [pathComponents.normSegs, ih]
      · have hne : (!(s == [46#u8])) = true := by simp [hs]
        simp only [hne, ↓reduceIte]
        unfold pathComponents.normSegs
        simp only [hs, ↓reduceIte, ih]
  have hsplit_go : ∀ (xs : List (List U8)) (cur : List U8) (acc : List (List U8)),
      (∀ s ∈ xs, s ≠ [] ∧ 47#u8 ∉ s) →
      47#u8 ∉ cur →
      splitPathSegments.go (joinPathSegs xs) cur acc =
        match xs with
        | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
        | s :: r =>
          let first := cur.reverse ++ s
          (acc.reverse) ++ (first :: r) := by
    intro xs
    induction xs with
    | nil =>
      intro cur acc _ _
      simp [joinPathSegs, splitPathSegments.go]
    | cons s r ih =>
      intro cur acc hxs hcur
      have ⟨hsne, hsns⟩ := hxs s (List.mem_cons_self ..)
      have hscan : ∀ (bs tail cur0 : List U8) (acc0 : List (List U8)),
          47#u8 ∉ bs →
          splitPathSegments.go (bs ++ tail) cur0 acc0 =
            splitPathSegments.go tail (bs.reverse ++ cur0) acc0 := by
        intro bs
        induction bs with
        | nil => intro tail cur0 acc0 _; rfl
        | cons b bs' ihb =>
          intro tail cur0 acc0 hnb
          have hbne : b ≠ 47#u8 := fun heq => hnb (heq ▸ List.mem_cons_self ..)
          have hnb' : 47#u8 ∉ bs' := fun hm => hnb (List.mem_cons_of_mem _ hm)
          simp only [List.cons_append, splitPathSegments.go, hbne, ↓reduceIte,
            List.reverse_cons, List.append_assoc]
          exact ihb tail (b :: cur0) acc0 hnb'
      cases r with
      | nil =>
        simp only [joinPathSegs]
        have h1 := hscan s [] cur acc hsns
        simp only [List.append_nil] at h1
        rw [h1]
        simp only [splitPathSegments.go]
        have hne_app : (s.reverse ++ cur).isEmpty = false := by
          cases hs_eq : s.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hs_eq) hsne
          | cons _ _ => rfl
        simp [hne_app]
      | cons s2 r2 =>
        simp only [joinPathSegs]
        have h1 := hscan s (47#u8 :: joinPathSegs (s2 :: r2)) cur acc hsns
        rw [h1]
        simp only [splitPathSegments.go, ↓reduceIte]
        have hne_app : (s.reverse ++ cur).isEmpty = false := by
          cases hs_eq : s.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hs_eq) hsne
          | cons _ _ => rfl
        simp only [hne_app, Bool.false_eq_true, ↓reduceIte]
        have hr' : ∀ x ∈ s2 :: r2, x ≠ [] ∧ 47#u8 ∉ x :=
          fun x hx => hxs x (List.mem_cons_of_mem _ hx)
        rw [ih [] ((s.reverse ++ cur).reverse :: acc) hr' (by simp)]
        simp [List.reverse_append, List.append_assoc]
  have hnorm_inv : ∀ (segs : List (List U8)),
      (∀ s ∈ segs, s ≠ [] ∧ 47#u8 ∉ s) →
      ∃ bs' : List U8, pathComponents bs' = pathComponents.normSegs false false segs := by
    intro segs hsegs
    let kept := segs.filter (fun s => !(s == [46#u8]))
    have hkept_props : ∀ s ∈ kept, s ≠ [] ∧ 47#u8 ∉ s ∧ s ≠ [46#u8] := by
      intro s hs
      have hm := List.mem_filter.mp hs
      have ⟨hne, hns⟩ := hsegs s hm.1
      have hne46 : s ≠ [46#u8] := by
        intro heq; subst heq; simp at hm
      exact ⟨hne, hns, hne46⟩
    have hkept_split : splitPathSegments (joinPathSegs kept) = kept := by
      unfold splitPathSegments
      have hsub : ∀ s ∈ kept, s ≠ [] ∧ 47#u8 ∉ s :=
        fun s hs => ⟨(hkept_props s hs).1, (hkept_props s hs).2.1⟩
      rw [hsplit_go kept [] [] hsub (by simp)]
      cases kept with
      | nil => rfl
      | cons _ _ => simp
    have hhead_not_slash : ((joinPathSegs kept).head? == some 47#u8) = false := by
      cases hk : kept with
      | nil => simp [joinPathSegs]
      | cons s r =>
        have ⟨hsne, hsns, _⟩ := hkept_props s (hk ▸ List.mem_cons_self ..)
        cases hs : s with
        | nil => exact absurd hs hsne
        | cons b bs' =>
          have hbne : b ≠ 47#u8 := fun heq => hsns (hs ▸ heq ▸ List.mem_cons_self ..)
          cases r with
          | nil => simp [joinPathSegs, hbne]
          | cons _ _ => simp [joinPathSegs, hbne]
    refine ⟨joinPathSegs kept, ?_⟩
    unfold pathComponents
    rw [hhead_not_slash, hkept_split]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hnorm_kept segs]
    change pathComponents.normSegs false true kept = pathComponents.normSegs false false kept
    cases hk : kept with
    | nil => rfl
    | cons s r =>
      have hsne46 : s ≠ [46#u8] := (hkept_props s (hk ▸ List.mem_cons_self ..)).2.2
      simp [pathComponents.normSegs, hsne46]
  have hsplit_valid : ∀ (l cur : List U8) (acc : List (List U8)),
      (47#u8 ∉ cur) →
      (∀ s ∈ acc, s ≠ [] ∧ 47#u8 ∉ s) →
      ∀ s ∈ splitPathSegments.go l cur acc, s ≠ [] ∧ 47#u8 ∉ s := by
    intro l
    induction l with
    | nil =>
      intro cur acc hcur hacc s hs
      simp only [splitPathSegments.go] at hs
      split at hs
      · exact hacc s (List.mem_reverse.mp hs)
      · rename_i hne
        rw [List.mem_reverse] at hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · refine ⟨?_, fun hm => hcur (List.mem_reverse.mp hm)⟩
          intro hnil
          have := List.reverse_eq_nil_iff.mp hnil
          subst this
          exact hne rfl
        · exact hacc s hmem
    | cons b rest ih =>
      intro cur acc hcur hacc s hs
      simp only [splitPathSegments.go] at hs
      split at hs
      · split at hs
        · exact ih [] acc (by simp) hacc s hs
        · rename_i _ hne
          apply ih [] (cur.reverse :: acc) (by simp) _ s hs
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · refine ⟨?_, fun hm => hcur (List.mem_reverse.mp hm)⟩
            intro hnil
            have := List.reverse_eq_nil_iff.mp hnil
            subst this
            exact hne rfl
          · exact hacc x hmem
      · rename_i hbne
        apply ih (b :: cur) acc _ hacc s hs
        intro hm
        rcases List.mem_cons.mp hm with heq | hmem
        · exact hbne heq.symm
        · exact hcur hmem
  unfold pathStripDotSlashComps at h
  cases hpc : pathComponents bs with
  | nil => simp [hpc] at h
  | cons c restComps =>
    cases c with
    | rootDir => simp [hpc] at h
    | parentDir => simp [hpc] at h
    | normal _ => simp [hpc] at h
    | curDir =>
      simp only [hpc, Option.some.injEq] at h
      subst h
      unfold pathComponents at hpc
      by_cases hroot : (bs.head? == some 47#u8) = true
      · simp [hroot] at hpc
      · simp only [hroot, Bool.false_eq_true, ↓reduceIte] at hpc
        have hsegs := hsplit_valid bs [] [] (by simp) (by simp)
        cases hsp : splitPathSegments bs with
        | nil => simp [hsp, pathComponents.normSegs] at hpc
        | cons s0 rest =>
          simp only [hsp, pathComponents.normSegs] at hpc
          by_cases hs0 : s0 = [46#u8]
          · simp only [hs0, Bool.not_false, Bool.and_self, ↓reduceIte,
              List.cons.injEq, true_and] at hpc
            rw [← hpc]
            have hsp' : splitPathSegments.go bs [] [] = s0 :: rest := hsp
            exact hnorm_inv rest (fun x hx => hsegs x (hsp'.symm ▸ List.mem_cons_of_mem _ hx))
          · simp only [hs0, ↓reduceIte] at hpc
            split at hpc <;> cases hpc

/-- Proof that `mkConcreteModel plat` satisfies EVERY live behavioral contract
simultaneously (`0 sorry`), for BOTH `TargetPlatform.unix` and
`TargetPlatform.nonUnix` (`AR-0021` BLOCKER). -/
theorem mkConcreteModel_valid (plat : TargetPlatform) :
    RgConcreteModelValid (mkConcreteModel plat) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- StringOpsModel
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro s hfit
      dsimp only [mkConcreteModel]
      unfold StringFitsUsize at hfit
      simp only [hfit, ↓reduceDIte]
      change ok (Slice.from (stringUtf8Bytes s) hfit)
        ⦃ (r : Slice U8) => r.val = stringUtf8Bytes s ⦄
      simp
    · intro t str hv
      dsimp only [mkConcreteModel]
      rw [← hv, decodeUtf8Chars_stringUtf8Bytes]
      simp [String.ofList_toList]
    · intro s c _; simp
    · intro s t str hv _
      dsimp only [mkConcreteModel]
      rw [← hv, decodeUtf8Chars_stringUtf8Bytes]
      simp [String.ofList_toList]
  · -- VecPopModel
    intro T v
    dsimp only [mkConcreteModel]
    split
    · rename_i h; simp [h]
    · rename_i x revRest h; simp [h]
  · -- BstrFromModel
    exact ⟨fun v => by simp [mkConcreteModel], fun s => by simp [mkConcreteModel]⟩
  · -- BstrToVecModel
    intro bs hle
    dsimp only [mkConcreteModel]
    simp only [hle, ↓reduceDIte, WP.spec_ok, Vec.from_val]
  · -- UsizeTryFromModel
    intro n
    dsimp only [mkConcreteModel]
    split <;> simp
  · -- ParseIntModel Usize
    intro s
    dsimp only [mkConcreteModel]
    cases h : parseRustUintBytes s.val with
    | none => simp
    | some n =>
      dsimp only
      split
      · rename_i hle; simp [hle]
      · rename_i hgt
        have hgt' : n > Usize.max := by scalar_tac
        simp [hgt']
  · -- ParseIntModel U64
    intro s
    dsimp only [mkConcreteModel]
    cases h : parseRustUintBytes s.val with
    | none => simp
    | some n =>
      dsimp only
      split
      · rename_i hle; simp [hle]
      · rename_i hgt
        have hgt' : n > U64.max := by scalar_tac
        simp [hgt']
  · -- HumanSizeModel
    intro s
    dsimp only [mkConcreteModel]
    cases h : parseHumanSizeOpt s.val with
    | none => simp
    | some n =>
      have hle := parseHumanSizeOpt_le_u64 s.val n h
      simp [hle]
  · -- ReplaceControlsModel
    intro bs hfit
    dsimp only [mkConcreteModel]
    cases hc : hasControlUnit bs.val with
    | false => simp
    | true =>
      have hgrow := hfit hc
      have hle : (replaceControlsBytes bs.val).length ≤ Usize.max :=
        nativeGrowFitsIsize_le_usize hgrow
      simp [hle]
  · -- StatsNewModel
    simp [StatsNewModel, mkConcreteModel]
  · -- StrContainsModel
    intro a b sa sb ha hb
    unfold ValidUtf8 at ha hb
    simp [strContainsPure, ha, hb]
  · -- ContainsBannedNulModel
    intro s str hutf
    unfold ValidUtf8 at hutf
    simp [strContainsPure, hutf]
  · -- TrimBytesModel
    intro bs; simp
  · -- UnescapeBytesModel
    intro s; simp
  · -- OsStrOpsModel
    refine ⟨?_, fun _ => by simp, fun _ => by simp,
      fun _ => by simp, fun _ => by simp, ?_,
      fun _ _ => by simp⟩
    · intro bs hle
      dsimp only [mkConcreteModel]
      split
      · simp only [WP.spec_ok]
        exact ⟨Slice.from bs hle, rfl, Slice.from_val bs hle⟩
      · simp
    · intro bs
      dsimp only [mkConcreteModel]
      cases decodeUtf8Chars bs <;> simp
  · -- BytesToOsStrModel
    intro bs
    dsimp only [mkConcreteModel]
    cases plat with
    | unix => simp
    | nonUnix =>
      cases utf8FirstError bs.val <;> simp
  · -- PathOpsModel
    refine ⟨fun _ => by simp, fun _ => by simp,
      fun _ => by simp, fun _ => by simp,
      fun _ _ => by simp, fun _ => by simp,
      fun _ => by simp, ?_⟩
    intro p
    dsimp only [mkConcreteModel]
    cases hs : pathStripDotSlashComps p.bytes with
    | none => simp
    | some remComps =>
      have hex := exists_bytes_of_stripDotSlash p.bytes remComps hs
      dsimp only
      simp only [hex, ↓reduceDIte, WP.spec_ok]
      exact Classical.choose_spec hex
  · -- PathLossyOpsModel
    refine ⟨?_, ?_, fun _ => by simp, ?_⟩
    · intro p hle
      dsimp only [mkConcreteModel]
      simp [hle]
    · intro c
      dsimp only [mkConcreteModel]
      cases c with
      | Borrowed _ => simp
      | Owned _ => simp [Vec.deref]
    · intro c
      dsimp only [mkConcreteModel, cowIntoOwnedPost]
      cases c <;> simp
  · -- DirEntryOpsModel
    refine ⟨?_, fun _ => by simp, fun _ => by simp,
      ?_, fun _ => by simp, fun _ => by simp,
      fun _ => by simp, fun _ => by simp,
      fun _ => by simp⟩
    · intro d
      dsimp only [mkConcreteModel]
      simp only [WP.spec_ok]
      exact ⟨trivial, fun td hk => by simp [hk]⟩
    · intro d
      dsimp only [mkConcreteModel]
      cases d.fileKind <;> simp
  · -- BufReaderNewModel
    intro f; simp
  · -- ReadConfigLinesModel
    intro br hadm
    dsimp only [mkConcreteModel]
    rcases hadm with ⟨_, _, hgArgs, hgErrs⟩
    cases htail : br.tailErr with
    | some desc => simp [configReadPost, htail]
    | none =>
      have h1 : (foldConfigLines plat br.lines).1.length ≤ Usize.max :=
        nativeGrowFitsIsize_le_usize hgArgs
      have h2 : (foldConfigLines plat br.lines).2.length ≤ Usize.max :=
        nativeGrowFitsIsize_le_usize hgErrs
      simp [h1, h2, configReadPost, htail]
  · -- ErrMsgModel (err_msg)
    intro s str hv
    dsimp only [mkConcreteModel]
    rw [← hv, decodeUtf8Chars_stringUtf8Bytes]
    simp [String.ofList_toList]
  · -- ErrMsgModel (bail_utf8_sep)
    intro s str hv
    dsimp only [mkConcreteModel]
    rw [← hv, decodeUtf8Chars_stringUtf8Bytes]
    simp [String.ofList_toList]
  · -- BailSortErrModel
    intro s pstr e hv
    dsimp only [mkConcreteModel]
    rw [← hv, decodeUtf8Chars_stringUtf8Bytes]
    simp [String.ofList_toList]
  · -- ErrOpenFileModel
    intro p e; simp
  · -- ErrLineModel
    intro n e; simp
  · -- AnyhowFromIoModel
    intro e; simp
  · -- ResContextStrModel (Usize)
    intro r ctx ctxStr hv
    dsimp only [mkConcreteModel]
    cases r with
    | Ok x => simp
    | Err e =>
      rw [← hv, decodeUtf8Chars_stringUtf8Bytes]
      simp [String.ofList_toList]
  · -- ResContextStrModel (U64)
    intro r ctx ctxStr hv
    dsimp only [mkConcreteModel]
    cases r with
    | Ok x => simp
    | Err e =>
      rw [← hv, decodeUtf8Chars_stringUtf8Bytes]
      simp [String.ofList_toList]
  · -- OptMapOrModel
    intro T U F inst o d f hcall
    dsimp only [mkConcreteModel]
    cases o with
    | none => simp
    | some x =>
      rcases hcall x rfl with ⟨y, hy⟩
      exact WP.spec_mono hy (fun r hr => hr ▸ hy)
  · -- ResAndThenModel
    intro T E U F inst r f hcall
    dsimp only [mkConcreteModel]
    cases r with
    | Err e => simp
    | Ok x =>
      have hx := hcall x rfl
      cases hres : inst.call_once f x with
      | ret v =>
        dsimp only
        have hok : inst.call_once f x = ok v := hres
        rw [hok]
        simp [WP.spec_ok]
      | div => simp [hres] at hx
      | vis _ _ => simp [hres] at hx
  · -- StrParseStepModel
    intro F E inst s P hP
    exact hP
  · -- SharedAsRefModel
    intro T U inst x P hP
    exact hP
  · -- FsEnvSortOpsModel
    refine ⟨?_, by simp, by simp, ?_, ?_, ?_,
      fun _ => by simp, by simp⟩
    · intro p
      dsimp only [mkConcreteModel]
      split
      · simp
      · split <;> simp
    · intro p
      dsimp only [mkConcreteModel]
      split <;> simp
    · intro okFlag
      dsimp only [mkConcreteModel]
      cases okFlag <;> simp
    · intro okFlag
      dsimp only [mkConcreteModel]
      cases okFlag <;> simp
  · -- HookOpsModel
    refine ⟨by simp, fun _ _ => by simp,
      fun _ => by simp, fun _ => by simp,
      fun _ _ => by simp, fun _ => by simp,
      fun _ => by simp⟩

/-- Complete joint returning witness on **`TargetPlatform.unix`** realizing
EVERY live shared behavioral contract simultaneously (`AR-0021`). -/
theorem rg_joint_returning_witness_unix :
    ∃ m : RgConcreteModel .unix, RgConcreteModelValid m :=
  ⟨mkConcreteModel .unix, mkConcreteModel_valid .unix⟩

/-- Complete joint returning witness on **`TargetPlatform.nonUnix`** realizing
EVERY live shared behavioral contract simultaneously (`AR-0021`, `AR-0009`). -/
theorem rg_joint_returning_witness_nonunix :
    ∃ m : RgConcreteModel .nonUnix, RgConcreteModelValid m :=
  ⟨mkConcreteModel .nonUnix, mkConcreteModel_valid .nonUnix⟩

-- ============================================================================
-- Inhabited Local Domains & Domain-Model Regression Vectors (0 sorry)
-- ============================================================================

/-- Concrete inhabited instances of EVERY distinct combined local hypothesis
domain across the 41 conditional theorems (`AR-0021`, `AR-0003`, `AR-0007`,
`AR-0023`), plus regression vectors for `foldConfigLines` (`basic`, Unix &
non-Unix `error`), `CoherentDirEntry` (directory, regular file, symlink-to-file,
symlink-to-dir, stdin), `errTreeMaxStack`, `NativeGrowFitsIsize` doubling
boundary, `contextModeGet`, `colorChoiceToTermcolor`, and `joinCommaModel`. -/
theorem rg_local_domains_and_vectors :
    -- (1) Admissible config reader traces (both success and I/O error) on BOTH platforms
    ConfigReaderAdmissible .unix sampleConfigTraceOk ∧
    ConfigReaderAdmissible .unix sampleConfigTraceErr ∧
    ConfigReaderAdmissible .nonUnix sampleConfigTraceOk ∧
    ConfigReaderAdmissible .nonUnix sampleConfigTraceErr ∧
    -- (2) foldConfigLines verifies Unix raw-0xFF preservation AND non-Unix line-5 error
    (foldConfigLines .unix sampleConfigTraceOk.lines).1 =
      [stringUtf8Bytes "--context=0", stringUtf8Bytes "--smart-case",
       [102#u8, 111#u8, 111#u8, 0xFF#u8, 98#u8, 97#u8, 114#u8],
       stringUtf8Bytes "--foo"] ∧
    (foldConfigLines .unix sampleConfigTraceOk.lines).2 = [] ∧
    (foldConfigLines .nonUnix sampleConfigTraceOk.lines).1 =
      [stringUtf8Bytes "--context=0", stringUtf8Bytes "--smart-case",
       stringUtf8Bytes "--foo"] ∧
    (foldConfigLines .nonUnix sampleConfigTraceOk.lines).2 = [(5#i32, 3)] ∧
    -- (3) Inhabited AsRef + combined representation + growth domains
    (∃ (asRef : AsRef WitnessPath WitnessPath),
      ∀ p : WitnessPath, asRef.as_ref p ⦃ (q : WitnessPath) => q = p ⦄) ∧
    (∃ (s : Str) (str : String),
      ValidUtf8 s str ∧ StringGrowFitsIsize (str ++ pcre2Banner) ∧
      StringGrowFitsIsize (str ++ multilineBanner) ∧
      StringGrowFitsIsize (str ++ textBanner)) ∧
    (∃ (xs : List String),
      (∀ s ∈ xs, StringFitsUsize s) ∧ StringGrowFitsIsize (joinCommaModel xs)) ∧
    -- (4) Growth-boundary check (AR-0023): excludes 2^58*24 doubling overflow on 64-bit,
    -- while admitting ordinary append lengths
    NativeGrowFitsIsize 100 24 ∧
    (Usize.numBits = 64 → ¬ NativeGrowFitsIsize (2 ^ 58) 24) ∧
    -- (5) CoherentDirEntry exercises directory, regular file, symlinks (file/dir), and stdin
    (∃ dDir dFile dSymFile dSymDir dStdin : CoherentDirEntry,
      entryIsDir dDir = true ∧ entryShouldSearch dDir = false ∧
      entryIsFile dFile = true ∧ entryShouldSearch dFile = true ∧
      entryIsDir dSymFile = false ∧ entryShouldSearch dSymFile = false ∧
      entryIsDir dSymDir = true ∧ entryShouldSearch dSymDir = false ∧
      dStdin.isStdin = true ∧ dStdin.pathBytes = stringUtf8Bytes "<stdin>" ∧
      entryIsExplicit dStdin = true ∧ entryShouldSearch dStdin = true) ∧
    -- (6) Exact live frame count (AR-0001, AR-0048) & pure rg models
    errTreeMaxStack .InvalidDefinition = 0 ∧
    errTreeMaxStack (.WithDepth 0#usize .InvalidDefinition) = 1 ∧
    errTreeMaxStack (mkDeepDepthErr 4) = 4 ∧
    contextModeGet { before := none, after := some 5#usize, both := some 2#usize } =
      (2#usize, 5#usize) ∧
    colorChoiceToTermcolor .Ansi = .AlwaysAnsi ∧
    joinCommaModel ["+simd", "-pcre2"] = "+simd,-pcre2" := by
  have hI32 : 6 ≤ I32.max := by scalar_tac
  have hI32_1 : 1 ≤ I32.max := by scalar_tac
  have hUsize8 : 8 ≤ Usize.max := by scalar_tac
  have hIsize100 : 2 * 100 * 24 ≤ isizeMaxNat := by
    unfold isizeMaxNat; scalar_tac
  have hGrow4 : NativeGrowFitsIsize 4 24 := ⟨by decide, by unfold isizeMaxNat; scalar_tac⟩
  have hGrow3 : NativeGrowFitsIsize 3 24 := ⟨by decide, by unfold isizeMaxNat; scalar_tac⟩
  have hGrow1 : NativeGrowFitsIsize 1 24 := ⟨by decide, by unfold isizeMaxNat; scalar_tac⟩
  have hGrow0 : NativeGrowFitsIsize 0 16 := ⟨by decide, by unfold isizeMaxNat; scalar_tac⟩
  have hGrow1e : NativeGrowFitsIsize 1 16 := ⟨by decide, by unfold isizeMaxNat; scalar_tac⟩
  have hFoldUnix : foldConfigLines .unix sampleConfigTraceOk.lines =
      ([stringUtf8Bytes "--context=0", stringUtf8Bytes "--smart-case",
        [102#u8, 111#u8, 111#u8, 0xFF#u8, 98#u8, 97#u8, 114#u8],
        stringUtf8Bytes "--foo"], []) := by
    simp [foldConfigLines, foldConfigLines.go, sampleConfigTraceOk]
    decide
  have hFoldNonUnix : foldConfigLines .nonUnix sampleConfigTraceOk.lines =
      ([stringUtf8Bytes "--context=0", stringUtf8Bytes "--smart-case",
        stringUtf8Bytes "--foo"], [(5#i32, 3)]) := by
    simp [foldConfigLines, foldConfigLines.go, sampleConfigTraceOk]
    decide
  have hFoldErrUnix : foldConfigLines .unix sampleConfigTraceErr.lines =
      ([stringUtf8Bytes "--foo"], []) := by
    simp [foldConfigLines, foldConfigLines.go, sampleConfigTraceErr]
    decide
  have hFoldErrNonUnix : foldConfigLines .nonUnix sampleConfigTraceErr.lines =
      ([stringUtf8Bytes "--foo"], []) := by
    simp [foldConfigLines, foldConfigLines.go, sampleConfigTraceErr]
    decide
  have hLinesOk : ∀ l ∈ sampleConfigTraceOk.lines, l.length ≤ Usize.max := by
    intro l hl
    simp only [sampleConfigTraceOk, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · have : (stringUtf8Bytes "# Test\n").length ≤ 32 := by decide
      scalar_tac
    · have : (stringUtf8Bytes "--context=0\n").length ≤ 32 := by decide
      scalar_tac
    · have : (stringUtf8Bytes "   --smart-case\n").length ≤ 32 := by decide
      scalar_tac
    · have : ([0xE2#u8, 0x80#u8, 0x83#u8, 35#u8, 99#u8, 10#u8]).length ≤ 32 := by decide
      scalar_tac
    · have : ([102#u8, 111#u8, 111#u8, 0xFF#u8, 98#u8, 97#u8, 114#u8, 10#u8]).length ≤ 32 := by
        decide
      scalar_tac
    · have : (stringUtf8Bytes "--foo\n").length ≤ 32 := by decide
      scalar_tac
  have hLinesErr : ∀ l ∈ sampleConfigTraceErr.lines, l.length ≤ Usize.max := by
    intro l hl
    simp only [sampleConfigTraceErr, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    have : (stringUtf8Bytes "--foo\n").length ≤ 16 := by decide
    scalar_tac
  refine ⟨?_, ?_, ?_, ?_,
    congrArg Prod.fst hFoldUnix, congrArg Prod.snd hFoldUnix,
    congrArg Prod.fst hFoldNonUnix, congrArg Prod.snd hFoldNonUnix,
    ?_, ?_, ?_,
    ⟨by decide, hIsize100⟩, ?_, ?_,
    rfl, rfl, errTreeMaxStack_mkDeepDepthErr 4, by decide, rfl, by decide⟩
  · exact ⟨hI32, hLinesOk, by simpa [hFoldUnix] using hGrow4, by simpa [hFoldUnix] using hGrow0⟩
  · exact ⟨hI32_1, hLinesErr, by simpa [hFoldErrUnix] using hGrow1,
      by simpa [hFoldErrUnix] using hGrow0⟩
  · exact ⟨hI32, hLinesOk, by simpa [hFoldNonUnix] using hGrow3,
      by simpa [hFoldNonUnix] using hGrow1e⟩
  · exact ⟨hI32_1, hLinesErr, by simpa [hFoldErrNonUnix] using hGrow1,
      by simpa [hFoldErrNonUnix] using hGrow0⟩
  · exact ⟨⟨fun p => ok p⟩, fun p => by simp⟩
  · have herrLe : (stringUtf8Bytes "err").length ≤ Usize.max := by
      have : (stringUtf8Bytes "err").length ≤ 16 := by decide
      scalar_tac
    refine ⟨Slice.from (stringUtf8Bytes "err") herrLe, "err", rfl, ?_, ?_, ?_⟩
    · refine ⟨by decide, ?_⟩
      have h1 := stringUtf8Bytes_length_le_four_mul ("err" ++ pcre2Banner)
      have h2 : ("err" ++ pcre2Banner).length ≤ 256 := by
        unfold pcre2Banner
        simp only [String.length_append]
        have ha : "err".length ≤ 10 := by decide
        have hb : String.length
            "\n\nConsider enabling PCRE2 with the --pcre2 flag, which can handle " ≤ 80 := by
          decide
        have hc : ("backreferences\nand look-around.").length ≤ 80 := by decide
        scalar_tac
      unfold isizeMaxNat; scalar_tac
    · refine ⟨by decide, ?_⟩
      have h1 := stringUtf8Bytes_length_le_four_mul ("err" ++ multilineBanner)
      have h2 : ("err" ++ multilineBanner).length ≤ 256 := by
        unfold multilineBanner
        simp only [String.length_append]
        have ha : "err".length ≤ 10 := by decide
        have hb : String.length
            "\n\nConsider enabling multiline mode with the --multiline flag (or -U " ≤ 80 := by
          decide
        have hc : String.length
            "for short).\nWhen multiline mode is enabled, new line characters can be matched."
            ≤ 100 := by decide
        scalar_tac
      unfold isizeMaxNat; scalar_tac
    · refine ⟨by decide, ?_⟩
      have h1 := stringUtf8Bytes_length_le_four_mul ("err" ++ textBanner)
      have h2 : ("err" ++ textBanner).length ≤ 256 := by
        unfold textBanner
        simp only [String.length_append]
        have ha : "err".length ≤ 10 := by decide
        have hb :
            ("\n\nConsider enabling text mode with the --text flag (or -a for short). ").length
            ≤ 80 := by decide
        have hc : String.length
            "Otherwise,\nbinary detection is enabled and matching a NUL byte is impossible."
            ≤ 100 := by decide
        scalar_tac
      unfold isizeMaxNat; scalar_tac
  · refine ⟨["+simd", "-pcre2"], ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · unfold StringFitsUsize; have : (stringUtf8Bytes "+simd").length ≤ 16 := by decide
        scalar_tac
      · unfold StringFitsUsize; have : (stringUtf8Bytes "-pcre2").length ≤ 16 := by decide
        scalar_tac
    · refine ⟨by decide, ?_⟩
      have hlen : (stringUtf8Bytes (joinCommaModel ["+simd", "-pcre2"])).length ≤ 64 := by decide
      unfold isizeMaxNat; scalar_tac
  · intro h64 hgrow
    rcases hgrow with ⟨_, hle⟩
    unfold isizeMaxNat at hle
    have hmax : Usize.max = 2 ^ 64 - 1 := by
      simp [Usize.max, h64]
    rw [hmax] at hle
    have hfalse : ¬ (2 * 2 ^ 58 * 24 ≤ (2 ^ 64 - 1) / 2) := by decide
    exact hfalse hle
  · let dDir : CoherentDirEntry :=
      ⟨stringUtf8Bytes "sub", false, 0#usize, some .directory, fun h => by cases h⟩
    let dFile : CoherentDirEntry :=
      ⟨stringUtf8Bytes "sub/a.rs", false, 1#usize, some .regularFile, fun h => by cases h⟩
    let dSymFile : CoherentDirEntry :=
      ⟨stringUtf8Bytes "sub/link_f", false, 1#usize, some (.symlink false), fun h => by cases h⟩
    let dSymDir : CoherentDirEntry :=
      ⟨stringUtf8Bytes "sub/link_d", false, 0#usize, some (.symlink true), fun h => by cases h⟩
    let dStdin : CoherentDirEntry :=
      ⟨stringUtf8Bytes "<stdin>", true, 0#usize, none, fun _ => ⟨rfl, rfl, rfl⟩⟩
    exact ⟨dDir, dFile, dSymFile, dSymDir, dStdin,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, rfl, rfl, by decide, by decide⟩

end Specs.Defs.RgCorePure
