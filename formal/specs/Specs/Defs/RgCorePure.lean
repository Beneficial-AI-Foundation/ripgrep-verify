import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure

/-!
# Domain Models and Boundary Contracts for `RgCorePure` (`Specs.Defs.RgCorePure`)

Pure models, canonical abstract views, strict 1-record-1-`Prop` boundary
contracts, and concrete 0-`sorry` joint returning witnesses for the extracted
pure-logic core of `ripgrep` (`flags`, `version`, `haystack`, `messages`).

## External Registry Accounting
Every behavioral external record in `externals.json` has a dedicated
parameterless `Prop` citing its exact full record ID:
`ext-rg-alloc`, `ext-rg-core`, `ext-rg-anyhow`, `ext-rg-bstr`, `ext-rg-Usize`,
`ext-rg-U64`, `ext-rg-grep_cli`, `ext-rg-grep_printer`, `ext-rg-ignore`,
`ext-rg-std`, and `ext-rg-Shared0T`.

Three additional external records carry only opaque types or trait dictionaries
passed into opaque `std`/`alloc`/`anyhow` callees and are not invoked directly
by the target `rg` functions:
- `ext-rg-Slice` (`Slice::to_owned` dictionary passed to `Cow::deref`),
- `ext-rg-Str` (`Str` `AsRef`/`Display`/`ToOwned` dictionaries),
- `ext-rg-grep_searcher` (opaque `Encoding` carrier type + `Debug` impl).
-/

open Aeneas Aeneas.Std Result Aeneas.Data.ListN
open rg rg.flags.config rg.flags.defs.convert rg.flags.doc.version
open rg.flags.hiargs rg.flags.lowargs rg.haystack rg.messages
open core.convert core.io alloc.io.read std.fs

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
open ignore.walk
open anyhow.Error
open core
open core.result.Result.Insts
open Usize.Insts
open Usize.Insts.CoreStrTraitsFromStrParseIntError
open Shared0T.Insts

abbrev ctxSepDefault := CoreDefaultDefault.default
abbrev fileReadInst := AllocIoReadRead

-- alloc operations
abbrev rgStrNew : Result String := string.String.new
abbrev rgStrPush (s : String) (c : Char) : Result String := string.String.push s c
abbrev rgStrPushStr (s : String) (t : Str) : Result String := string.String.push_str s t
abbrev rgStrFrom (t : Str) : Result String := CoreConvertFromShared0Str.from t
abbrev rgStrDeref (s : String) : Result Str := CoreOpsDerefDerefStr.deref s
abbrev rgCowDerefBytes (c : BorrowCow (Slice U8) (Vec U8)) : Result (Slice U8) :=
  CoreOpsDerefDeref.deref (AllocBorrowToOwnedVec core.clone.CloneU8) c
abbrev rgCowIntoOwnedPath (c : BorrowCow FsPath FsPathBuf) : Result FsPathBuf :=
  borrow.Cow.into_owned AllocBorrowToOwnedPathBuf c
abbrev rgVecNew (T : Type _) : Vec T := Vec.new T
abbrev rgVecFrom {T : Type _} (l : List T) (h : l.length ≤ Usize.max) : Vec T :=
  Vec.from l h
abbrev rgVecDeref {T : Type _} (v : Vec T) : Slice T := Vec.deref v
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

-- core operations
abbrev rgOptMapOr {T U F : Type _} (inst : FnOnceTy F T U)
    (o : Option T) (d : U) (f : F) : Result U :=
  option.Option.map_or inst o d f
abbrev rgResAndThen {T E U F : Type _} (inst : FnOnceTy F T (CoreResult U E))
    (r : CoreResult T E) (f : F) : Result (CoreResult U E) :=
  result.Result.and_then inst r f
abbrev rgStrParse {F E : Type _} (inst : StrFromStr F E) (s : Str) :
    Result (CoreResult F E) :=
  str.Str.parse inst s

-- anyhow operations
abbrev rgResContext {T E C : Type _} (se : AnyhowStdErr E)
    (disp : core.fmt.Display C) (r : CoreResult T E) (ctx : C) :
    Result (CoreResult T AnyhowErr) :=
  AnyhowContext.context se disp r ctx
abbrev rgAnyhowFrom {E : Type _} (inst : core.error.Error E) (e : E) :
    Result AnyhowErr :=
  (Insts.CoreConvertFrom (E := E) inst).«from» e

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
-- Pure Models (0 sorry)
-- ============================================================================

/-- Length of an `alloc.vec.Vec` as `Nat`. -/
def vecLen {α : Type _} (v : alloc.vec.Vec α) : Nat := v.val.length

/-- Byte-capacity guard ensuring `v` can absorb one more element of byte size
`elemBytes` without exceeding `isize::MAX` bytes (and hence `vecLen v < Usize.max`). -/
def VecPushFitsIsize {α : Type _} (v : alloc.vec.Vec α) (elemBytes : Nat) : Prop :=
  elemBytes > 0 ∧ (vecLen v + 1) * elemBytes ≤ isizeMaxNat

/-- Pure RFC 3629 UTF-8 byte encoding of a Unicode scalar value. -/
def charUtf8Bytes (c : Char) : List U8 :=
  let n := c.toNat
  if h1 : n ≤ 0x7F then
    [UScalar.ofNatCore n (by scalar_tac)]
  else if h2 : n ≤ 0x7FF then
    [UScalar.ofNatCore (0xC0 + n / 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else if h3 : n ≤ 0xFFFF then
    [UScalar.ofNatCore (0xE0 + n / 4096) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else
    [UScalar.ofNatCore (0xF0 + (n / 262144) % 8) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 4096) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]

/-- UTF-8 byte sequence of a Lean `String`. -/
def stringBytes (s : String) : List U8 :=
  s.toList.flatMap charUtf8Bytes

/-- Pure RFC 3629 UTF-8 decoder (left-inverse to `stringBytes`). -/
def utf8Decode : List U8 → Option (List Char)
  | [] => some []
  | b0 :: rest =>
    if b0.val ≤ 0x7F then
      (utf8Decode rest).map (Char.ofNat b0.val :: ·)
    else if b0.val ≤ 0xDF then
      match rest with
      | b1 :: rest' =>
        let n := (b0.val - 0xC0) * 64 + (b1.val - 0x80)
        (utf8Decode rest').map (Char.ofNat n :: ·)
      | _ => none
    else if b0.val ≤ 0xEF then
      match rest with
      | b1 :: b2 :: rest' =>
        let n := (b0.val - 0xE0) * 4096 + (b1.val - 0x80) * 64 + (b2.val - 0x80)
        (utf8Decode rest').map (Char.ofNat n :: ·)
      | _ => none
    else
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        let n := (b0.val - 0xF0) * 262144 + (b1.val - 0x80) * 4096 +
                 (b2.val - 0x80) * 64 + (b3.val - 0x80)
        (utf8Decode rest').map (Char.ofNat n :: ·)
      | _ => none

private theorem char_toNat_lt (c : Char) : c.toNat < 0x110000 := by
  have hv := c.valid
  rcases hv with h | ⟨_, h⟩
  · exact Nat.lt_trans h (by decide)
  · exact h

private theorem utf8Decode_char_append (c : Char) (rest : List U8) :
    utf8Decode (charUtf8Bytes c ++ rest) = (utf8Decode rest).map (c :: ·) := by
  have hlt := char_toNat_lt c
  unfold charUtf8Bytes
  dsimp only
  split
  · rename_i h1
    simp only [List.cons_append, List.nil_append]
    conv_lhs => unfold utf8Decode
    simp only [UScalar.ofNatCore_val_eq, h1, ↓reduceIte, Char.ofNat_toNat]
  · split
    · rename_i h1 h2
      simp only [List.cons_append, List.nil_append]
      conv_lhs => unfold utf8Decode
      have hne1 : ¬(0xC0 + c.toNat / 64 ≤ 0x7F) := by scalar_tac
      have hle2 : 0xC0 + c.toNat / 64 ≤ 0xDF := by scalar_tac
      have heq : (0xC0 + c.toNat / 64 - 0xC0) * 64 +
          (0x80 + c.toNat % 64 - 0x80) = c.toNat := by scalar_tac
      simp only [UScalar.ofNatCore_val_eq, hne1, hle2, ↓reduceIte, heq, Char.ofNat_toNat]
    · split
      · rename_i h1 h2 h3
        simp only [List.cons_append, List.nil_append]
        conv_lhs => unfold utf8Decode
        have hne1 : ¬(0xE0 + c.toNat / 4096 ≤ 0x7F) := by scalar_tac
        have hne2 : ¬(0xE0 + c.toNat / 4096 ≤ 0xDF) := by scalar_tac
        have hle3 : 0xE0 + c.toNat / 4096 ≤ 0xEF := by scalar_tac
        have heq : (0xE0 + c.toNat / 4096 - 0xE0) * 4096 +
            (0x80 + c.toNat / 64 % 64 - 0x80) * 64 +
            (0x80 + c.toNat % 64 - 0x80) = c.toNat := by scalar_tac
        simp only [UScalar.ofNatCore_val_eq, hne1, hne2, hle3, ↓reduceIte, heq, Char.ofNat_toNat]
      · rename_i h1 h2 h3
        simp only [List.cons_append, List.nil_append]
        conv_lhs => unfold utf8Decode
        have hne1 : ¬(0xF0 + c.toNat / 262144 % 8 ≤ 0x7F) := by scalar_tac
        have hne2 : ¬(0xF0 + c.toNat / 262144 % 8 ≤ 0xDF) := by scalar_tac
        have hne3 : ¬(0xF0 + c.toNat / 262144 % 8 ≤ 0xEF) := by scalar_tac
        have heq : (0xF0 + c.toNat / 262144 % 8 - 0xF0) * 262144 +
            (0x80 + c.toNat / 4096 % 64 - 0x80) * 4096 +
            (0x80 + c.toNat / 64 % 64 - 0x80) * 64 +
            (0x80 + c.toNat % 64 - 0x80) = c.toNat := by scalar_tac
        simp only [UScalar.ofNatCore_val_eq, hne1, hne2, hne3, ↓reduceIte, heq, Char.ofNat_toNat]

private theorem utf8Decode_flatMap (cs : List Char) :
    utf8Decode (cs.flatMap charUtf8Bytes) = some cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatMap_cons, utf8Decode_char_append, ih, Option.map_some]

/-- `utf8Decode` is an exact left inverse of `stringBytes`. -/
theorem utf8Decode_stringBytes (s : String) :
    utf8Decode (stringBytes s) = some s.toList :=
  utf8Decode_flatMap s.toList

/-- Valid UTF-8 witness for a `Str` byte slice. -/
def ValidUtf8 (s : Str) (str : String) : Prop :=
  stringBytes str = s.val

/-- Representability guard for Lean `String` fitting in Aeneas `Str`. -/
def StringFitsUsize (s : String) : Prop :=
  (stringBytes s).length ≤ Usize.max

/-- Representability guard for Rust `String` allocation (`≤ isize::MAX`). -/
def StringFitsIsize (s : String) : Prop :=
  (stringBytes s).length ≤ isizeMaxNat

/-- Pure sublist containment predicate on byte lists. -/
def bytesContains (hay needle : List U8) : Bool :=
  if needle.isEmpty then true
  else
    let rec go : List U8 → Bool
      | [] => false
      | b :: rest => needle.isPrefixOf (b :: rest) || go rest
    go hay

/-- Pure string substring containment predicate. -/
def strContainsPure (hay needle : String) : Bool :=
  bytesContains (stringBytes hay) (stringBytes needle)

/-- Pure ASCII whitespace predicate (space, tab, LF, CR, VT, FF). -/
def isAsciiSpace (b : U8) : Bool :=
  b == 32#u8 || b == 9#u8 || b == 10#u8 || b == 13#u8 || b == 11#u8 || b == 12#u8

/-- Trims leading and trailing ASCII whitespace bytes from `xs`. -/
def trimAsciiBytes (xs : List U8) : List U8 :=
  ((xs.dropWhile isAsciiSpace).reverse.dropWhile isAsciiSpace).reverse

/-- Pure ASCII decimal digit byte predicate (`'0'..'9'`). -/
def isAsciiDigitByte (b : U8) : Bool :=
  48 ≤ b.val && b.val ≤ 57

/-- Pure unsigned base-10 decimal parser on ASCII digit bytes. -/
def parseDecimalBytes (bs : List U8) : Option Nat :=
  if bs.isEmpty then none
  else
    bs.foldlM (fun acc b =>
      if isAsciiDigitByte b then some (acc * 10 + (b.val - 48))
      else none) 0

/-- Pure specification of `grep_cli::human::parse_human_readable_size`:
leading ASCII digits parsed as `u64`, followed by `""`, `"K"` (`2^10`),
`"M"` (`2^20`), or `"G"` (`2^30`), failing on bad format or `u64` overflow. -/
def parseHumanSizePure (bs : List U8) : Option Nat :=
  let digits := bs.takeWhile isAsciiDigitByte
  let suffix := bs.drop digits.length
  match parseDecimalBytes digits with
  | none => none
  | some v =>
    if v > U64.max then none
    else
      let mult? : Option Nat :=
        if suffix = [] then some 1
        else if suffix = [75#u8] then some (1 <<< 10)
        else if suffix = [77#u8] then some (1 <<< 20)
        else if suffix = [71#u8] then some (1 <<< 30)
        else none
      match mult? with
      | none => none
      | some m =>
        let total := v * m
        if total ≤ U64.max then some total else none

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

/-- Pure abstract view of an `ignore::walk::DirEntry` for `Haystack` classifiers. -/
structure DirEntryView where
  path : Option FsPath
  isStdin : Bool
  depth : Usize
  fileType : Option FsFileType
  isFileFt : Bool
  isDirFt : Bool
  isSymlink : Bool
  targetIsDir : Bool
  err : Option IgnoreErr

/-- Pure `Haystack::is_dir` decision on a `DirEntryView`. -/
def entryIsDir (v : DirEntryView) : Bool :=
  match v.fileType with
  | none => false
  | some _ => v.isDirFt || (v.isSymlink && v.targetIsDir)

/-- Pure `Haystack::is_file` decision on a `DirEntryView`. -/
def entryIsFile (v : DirEntryView) : Bool :=
  match v.fileType with
  | none => false
  | some _ => v.isFileFt

/-- Pure `Haystack::is_explicit` decision on a `DirEntryView`. -/
def entryIsExplicit (v : DirEntryView) : Bool :=
  v.isStdin || (v.depth == 0#usize && !entryIsDir v)

/-- Whether `HaystackBuilder::build` accepts an entry for searching. -/
def entryShouldSearch (v : DirEntryView) : Bool :=
  entryIsExplicit v || entryIsFile v

/-- Factored `HaystackBuilder::build` postcondition. -/
def haystackBuildPost (b : HaystackBuilder) (dent : IgnoreDirEntry)
    (v : DirEntryView) (res : Option Haystack) : Prop :=
  if entryShouldSearch v then
    res = some { dent := dent, strip_dot_prefix := b.strip_dot_prefix }
  else
    res = none

/-- Pure control-byte detector (ASCII C0/DEL control bytes except tab/LF/CR). -/
def isControlByte (b : U8) : Bool :=
  (b.val < 32 && b.val ≠ 9 && b.val ≠ 10 && b.val ≠ 13) || b.val == 127

/-- Pure byte-list control replacement (replaces control bytes with UTF-8 U+FFFD). -/
def replaceControlBytes (bs : List U8) : List U8 :=
  bs.flatMap fun b => if isControlByte b then [0xEF#u8, 0xBF#u8, 0xBD#u8] else [b]

/-- Factored `escape_path` / `stderr_path` postcondition. -/
def escapedPathPost (path : FsPath) (hasCtrl : Bool)
    (escapedPb? : Option FsPathBuf) (res : BorrowCow FsPath FsPathBuf) : Prop :=
  if hasCtrl then ∃ pb, escapedPb? = some pb ∧ res = .Owned pb
  else res = .Borrowed path

mutual
/-- Maximum number of live frames pushed onto `escape_error`'s explicit stack. -/
def errTreeLiveFrames : IgnoreErr → Nat
  | .Partial ⟨_, xs, _⟩ => 1 + errListMaxFrames xs
  | .WithLineNumber _ e => 1 + errTreeLiveFrames e
  | .WithPath _ e => 1 + errTreeLiveFrames e
  | .WithDepth _ e => 1 + errTreeLiveFrames e
  | _ => 1

private def errListMaxFrames : {n : Nat} → ListN IgnoreErr n → Nat
  | _, .nil => 0
  | _, .cons e rest => max (errTreeLiveFrames e) (errListMaxFrames rest)
end

/-- Chain of `n` nested `WithDepth 0` wrappers around `InvalidDefinition`
(witnesses stack-capacity failure when `n > Usize.max`). -/
def mkDeepDepthErr : Nat → IgnoreErr
  | 0 => .InvalidDefinition
  | n + 1 => .WithDepth 0#usize (mkDeepDepthErr n)

mutual
/-- Pure structure-preserving path escaping over `ignore::Error` trees,
mirroring `rg::messages::escape_error`. -/
def escapeErrorTree (escPb : FsPathBuf → FsPathBuf) : IgnoreErr → IgnoreErr
  | .Partial ⟨n, xs, h⟩ => .Partial ⟨n, escapeErrorListN escPb xs, h⟩
  | .WithLineNumber ln e => .WithLineNumber ln (escapeErrorTree escPb e)
  | .WithPath p e => .WithPath (escPb p) (escapeErrorTree escPb e)
  | .WithDepth d e => .WithDepth d (escapeErrorTree escPb e)
  | .Loop a c => .Loop (escPb a) (escPb c)
  | .Io e => .Io e
  | .Glob g m => .Glob g m
  | .UnrecognizedFileType t => .UnrecognizedFileType t
  | .InvalidDefinition => .InvalidDefinition

private def escapeErrorListN (escPb : FsPathBuf → FsPathBuf) :
    {n : Nat} → ListN IgnoreErr n → ListN IgnoreErr n
  | _, .nil => .nil
  | _, .cons e rest => .cons (escapeErrorTree escPb e) (escapeErrorListN escPb rest)
end

-- ============================================================================
-- Canonical Abstract Views over Extracted External / Opaque Types
-- ============================================================================

/-- Extracts the returned value of an Aeneas `Result` when it equals `ok x`. -/
def resultVal? {α : Type _} (r : Result α) : Option α :=
  letI := Classical.propDecidable (∃ x, r = ok x)
  if h : ∃ x, r = ok x then some (Classical.choose h) else none

/-- Canonical byte sequence of an owned `BString` via `Vec<u8>::from`. -/
def bstrBytesOf (b : OwnedBString) : Option (List U8) :=
  (resultVal? (rgVecFromBString b)).map (·.val)

/-- Canonical UTF-8 view of an `OsStr` via `OsStr::to_str`. -/
def osStrToStrView (os : OsStrTy) : Option Str :=
  match resultVal? (rgOsStrToStr os) with
  | some o => o
  | none => none

/-- Canonical UTF-8 `String` view of an `OsString` via `OsString::into_string`. -/
def osStringIntoStrView (os : OsStringTy) : Option String :=
  match resultVal? (rgOsStringIntoStr os) with
  | some (.Ok s) => some s
  | _ => none

/-- Canonical owned `OsString` cloned from `OsStr`. -/
def osStrToOsStringView (os : OsStrTy) : Option OsStringTy :=
  resultVal? (rgOsStrToOsString os)

/-- Canonical platform-dependent `bytes_to_os_str` view. -/
def bytesToOsStrView (bs : Slice U8) : Option (CoreResult OsStrTy BstrUtf8Err) :=
  resultVal? (bytes_to_os_str bs)

/-- Canonical `err_line` view. -/
def errLineView (n : I32) (e : BstrUtf8Err) : Option AnyhowErr :=
  resultVal? (err_line n e)

/-- Canonical `unescape_bytes` output byte sequence. -/
def unescapeBytesView (s : Str) : List U8 :=
  match resultVal? (unescape_bytes s) with
  | some v => v.val
  | none => []

/-- Canonical `contains_banned_nul_msg` Boolean result. -/
def containsBannedNulView (s : Str) : Bool :=
  (resultVal? (contains_banned_nul_msg s)).getD false

/-- Canonical fresh `grep_printer::stats::Stats` returned by `Stats::new`. -/
def freshStatsView : Option PrinterStats :=
  resultVal? rgStatsNew

/-- Canonical `stderr().is_terminal()` result. -/
def stderrIsTermView : Bool :=
  match resultVal? rgStderr with
  | some s => (resultVal? (rgStderrIsTerm s)).getD false
  | none => false

/-- Canonical `OsString == "-"` predicate. -/
def osStringIsDash (os : OsStringTy) : Bool :=
  match resultVal? (rgOsStrNewStr (toStr "-")) with
  | some dash => (resultVal? (rgOsStringEq os dash)).getD false
  | none => false

/-- Canonical `PathBuf == "-"` predicate. -/
def pathBufIsDash (p : FsPathBuf) : Bool :=
  match resultVal? (rgPathNewStr (toStr "-")) with
  | some dash => (resultVal? (rgPathBufEq p dash)).getD false
  | none => false

/-- Canonical `InputSource::is_stdin` decision across all three variants. -/
def inputSourceIsStdin : InputSource → Bool
  | .PositionalArgument os => osStringIsDash os
  | .LineTerminated p => pathBufIsDash p
  | .NulTerminated p => pathBufIsDash p

/-- Canonical `SortMode::supported` probe outcome (independent of `reverse`). -/
def sortProbeSucceeds : SortModeKind → Bool
  | .Path => true
  | kind =>
    match resultVal? rgCurrentExe with
    | some (.Ok pb) =>
      match resultVal? (rgPathBufDeref pb) with
      | some p =>
        match resultVal? (rgPathMetadata p) with
        | some (.Ok md) =>
          let ts : Result (CoreResult FsSystemTime IoError) := match kind with
            | .LastModified => rgMdModified md
            | .LastAccessed => rgMdAccessed md
            | .Created => rgMdCreated md
            | .Path => rgMdModified md
          match resultVal? ts with
          | some (.Ok _) => true
          | _ => false
        | _ => false
      | _ => false
    | _ => false

/-- Canonical `Path` with optional leading `"./"` stripped. -/
def pathStrippedDotSlash (p : FsPath) : FsPath :=
  match resultVal? (rgPathStartsWithStr p (toStr "./")) with
  | some true =>
    match resultVal? (rgPathStripPrefixStr p (toStr "./")) with
    | some (.Ok rem) => rem
    | _ => p
  | _ => p

/-- Canonical lossy bytes of `p` via `path_to_bytes_lossy` + `Cow::deref`. -/
def pathLossyBytes (p : FsPath) : List U8 :=
  match resultVal? (path_to_bytes_lossy p) with
  | some c =>
    match resultVal? (rgCowDerefBytes c) with
    | some sl => sl.val
    | none => []
  | none => []

/-- Whether `p`'s lossy byte representation contains a control byte. -/
def pathHasCtrl (p : FsPath) : Bool :=
  (pathLossyBytes p).any isControlByte

/-- Canonical owned escaped `PathBuf` produced by `escape_path` when control
bytes are present. -/
def escapePathOwned (p : FsPath) : Option FsPathBuf :=
  match resultVal? (path_to_bytes_lossy p) with
  | some c =>
    match resultVal? (rgCowDerefBytes c) with
    | some sl =>
      match resultVal? (rgReplaceControls sl) with
      | some (.Owned out) => resultVal? (bytes_to_path_lossy (rgVecDeref out))
      | _ => none
    | none => none
  | none => none

/-- Canonical `PathBuf`-to-`PathBuf` escaping used by `escape_error`. -/
def escapePathBufView (pb : FsPathBuf) : FsPathBuf :=
  match resultVal? (rgPathBufDeref pb) with
  | some p =>
    match resultVal? (escape_path p) with
    | some c => (resultVal? (rgCowIntoOwnedPath c)).getD pb
    | none => pb
  | none => pb

/-- Byte-capacity predicate ensuring a `PathBuf`'s lossy escaped bytes fit
within `isize::MAX`. -/
def pathBufEscapeFits (pb : FsPathBuf) : Prop :=
  ∀ p : FsPath, rgPathBufDeref pb ⦃ (p' : FsPath) => p' = p ⦄ →
    (replaceControlBytes (pathLossyBytes p)).length ≤ isizeMaxNat

mutual
/-- Recursive capacity guard ensuring every path embedded in an `ignore::Error`
tree has escaped lossy bytes fitting within `isize::MAX`. -/
def errTreePathsFit : IgnoreErr → Prop
  | .Partial ⟨_, xs, _⟩ => errListPathsFit xs
  | .WithLineNumber _ e => errTreePathsFit e
  | .WithPath p e => pathBufEscapeFits p ∧ errTreePathsFit e
  | .WithDepth _ e => errTreePathsFit e
  | .Loop a c => pathBufEscapeFits a ∧ pathBufEscapeFits c
  | _ => True

private def errListPathsFit : {n : Nat} → ListN IgnoreErr n → Prop
  | _, .nil => True
  | _, .cons e rest => errTreePathsFit e ∧ errListPathsFit rest
end

/-- Canonical `DirEntryView` extracted from an `ignore::walk::DirEntry`. -/
def dirEntryViewOf (d : IgnoreDirEntry) : DirEntryView :=
  let p := resultVal? (rgDirPath d)
  let stdin := (resultVal? (rgDirIsStdin d)).getD false
  let dp := (resultVal? (rgDirDepth d)).getD 0#usize
  let ft := match resultVal? (rgDirFileType d) with | some o => o | none => none
  let isF := match ft with
    | some f => (resultVal? (rgFtIsFile f)).getD false
    | none => false
  let isD := match ft with
    | some f => (resultVal? (rgFtIsDir f)).getD false
    | none => false
  let sym := (resultVal? (rgDirIsSymlink d)).getD false
  let tgtD := match p with
    | some px => (resultVal? (rgPathIsDir px)).getD false
    | none => false
  let er := match resultVal? (rgDirError d) with | some o => o | none => none
  { path := p, isStdin := stdin, depth := dp, fileType := ft,
    isFileFt := isF, isDirFt := isD, isSymlink := sym,
    targetIsDir := tgtD, err := er }

/-- Canonical trimmed slice returned by `flags::config::trim_bytes`. -/
def trimmedSliceView (line : Slice U8) : Option (Slice U8) :=
  resultVal? (trim_bytes line)

/-- Scoped bounded-reader domain predicate: `read_config_lines` starting from
empty vectors returns cleanly on `br` (excludes infinite streams, `i32::MAX`
line-counter overflow, and vector capacity overflow). -/
def configReaderReturns {R : Type _} (readInst : IoRead R) (br : BufRdr R) : Prop :=
  ∃ ioRes br' outArgs outErrs,
    read_config_lines readInst br (rgVecNew OsStringTy) (rgVecNew AnyhowErr) =
      ok (ioRes, br', outArgs, outErrs)

/-- Canonical outcome extracted from a bounded `read_config_lines` call. -/
def configReaderOutcome {R : Type _} (readInst : IoRead R) (br : BufRdr R) :
    Option (CoreResult Unit IoError × alloc.vec.Vec OsStringTy ×
      alloc.vec.Vec AnyhowErr) :=
  match resultVal? (read_config_lines readInst br
      (rgVecNew OsStringTy) (rgVecNew AnyhowErr)) with
  | some (r, _, a, e) => some (r, a, e)
  | none => none

/-- Factored bounded-reader hypothesis for a concrete reader `rdr`. -/
def readerIsBounded {R : Type _} (readInst : IoRead R) (rdr : R) : Prop :=
  ∀ br : BufRdr R, rgBufReaderNew readInst rdr ⦃ (br' : BufRdr R) => br' = br ⦄ →
    configReaderReturns readInst br

/-- Factored bounded-file hypothesis for a path `p` when `File::open` succeeds. -/
def fileReaderIsBounded (p : FsPath) : Prop :=
  ∀ f : FsFile, rgFileOpenPath p ⦃ (r : CoreResult FsFile IoError) => r = .Ok f ⦄ →
    readerIsBounded fileReadInst f

/-- Canonical outcome of `config::parse_reader` on a bounded reader `rdr`. -/
def parseReaderOutcome {R : Type _} (readInst : IoRead R) (rdr : R) :
    Option (CoreResult Unit IoError × alloc.vec.Vec OsStringTy ×
      alloc.vec.Vec AnyhowErr) :=
  match resultVal? (rgBufReaderNew readInst rdr) with
  | some br => configReaderOutcome readInst br
  | none => none

/-- Canonical outcome of `config::parse` on a resolved filesystem path `p`. -/
def parseFileOutcome (p : FsPath) :
    Option (CoreResult (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) Unit) :=
  match resultVal? (rgFileOpenPath p) with
  | some (.Ok f) =>
    match parseReaderOutcome fileReadInst f with
    | some (.Ok (), args, errs) => some (.Ok (args, errs))
    | some (.Err _, _, _) => some (.Err ())
    | none => none
  | some (.Err _) => some (.Err ())
  | none => none

/-- Canonical expected args of `config::args` across env-unset, env-empty,
open/read-error, and successful config-file branches. -/
def configArgsExpected : alloc.vec.Vec OsStringTy :=
  match resultVal? (rgVarOsStr (toStr "RIPGREP_CONFIG_PATH")) with
  | some none => rgVecNew OsStringTy
  | some (some cfgOs) =>
    match resultVal? (rgOsStringDeref cfgOs) with
    | some os =>
      match resultVal? (rgOsStrIsEmpty os) with
      | some true => rgVecNew OsStringTy
      | some false =>
        match resultVal? (rgPathBufFromOsStr cfgOs) with
        | some pb =>
          match resultVal? (rgPathBufAsRefPath pb) with
          | some p =>
            match resultVal? (rgFileOpenPath p) with
            | some (.Ok f) =>
              match parseReaderOutcome fileReadInst f with
              | some (.Ok (), args, _) => args
              | _ => rgVecNew OsStringTy
            | _ => rgVecNew OsStringTy
          | none => rgVecNew OsStringTy
        | none => rgVecNew OsStringTy
      | none => rgVecNew OsStringTy
    | none => rgVecNew OsStringTy
  | none => rgVecNew OsStringTy

/-- Bounded-config-env hypothesis for `config::args`: if `RIPGREP_CONFIG_PATH`
is set and non-empty and opens a file, that file is a bounded config reader. -/
def configEnvFileBounded : Prop :=
  ∀ cfgOs pb p,
    rgVarOsStr (toStr "RIPGREP_CONFIG_PATH") ⦃ (o : Option OsStringTy) =>
      o = some cfgOs ⦄ →
    rgPathBufFromOsStr cfgOs ⦃ (pb' : FsPathBuf) => pb' = pb ⦄ →
    rgPathBufAsRefPath pb ⦃ (p' : FsPath) => p' = p ⦄ →
    fileReaderIsBounded p

/-- Factored postcondition for UTF-8-validated separator constructors
(`FieldContextSeparator::new`, `FieldMatchSeparator::new`, and the inner
`BString` of `ContextSeparator::new`). -/
def sepFromOsStrPost (os : OsStrTy)
    (res : CoreResult OwnedBString AnyhowErr) : Prop :=
  match osStrToStrView os, res with
  | some s, .Ok b => bstrBytesOf b = some (unescapeBytesView s)
  | none, .Err _ => True
  | _, _ => False

-- ============================================================================
-- Parameterized Operation Models (Shared by Live Contracts & Joint Witnesses)
-- ============================================================================

/-- Parameterized substring containment model. -/
def StrContainsModel (fn : Str → Str → Result Bool) : Prop :=
  ∀ (a b : Str) (sa sb : String),
    ValidUtf8 a sa → ValidUtf8 b sb →
    fn a b ⦃ (res : Bool) => res = strContainsPure sa sb ⦄

/-- Parameterized `trim_bytes` model. -/
def TrimBytesModel (fn : Slice U8 → Result (Slice U8)) : Prop :=
  ∀ bs : Slice U8, fn bs ⦃ (r : Slice U8) => r.val = trimAsciiBytes bs.val ⦄

/-- Parameterized `Vec::pop` exact last-element and residual-prefix law. -/
def VecPopModel (popFn : ∀ {T : Type}, alloc.vec.Vec T → Result (Option T × alloc.vec.Vec T)) :
    Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T),
    popFn v ⦃ (o : Option T) (v' : alloc.vec.Vec T) =>
      match v.val.reverse with
      | [] => o = none ∧ v'.val = []
      | x :: revRest => o = some x ∧ v'.val = revRest.reverse ⦄

/-- Parameterized bounded `String` operations model (`≤ Usize.max` / `isizeMaxNat`). -/
def StringOpsModel
    (sNew : Result String)
    (sDeref : String → Result Str)
    (sFrom : Str → Result String)
    (sPush : String → Char → Result String)
    (sPushStr : String → Str → Result String) : Prop :=
  (sNew ⦃ (r : String) => r = "" ⦄) ∧
  (∀ s : String, StringFitsUsize s →
    sDeref s ⦃ (r : Str) => r.val = stringBytes s ⦄) ∧
  (∀ (t : Str) (str : String), ValidUtf8 t str →
    sFrom t ⦃ (r : String) => r = str ⦄) ∧
  (∀ (s : String) (c : Char), StringFitsIsize (s.push c) →
    sPush s c ⦃ (r : String) => r = s.push c ⦄) ∧
  (∀ (s : String) (t : Str) (str : String),
    ValidUtf8 t str → StringFitsIsize (s ++ str) →
    sPushStr s t ⦃ (r : String) => r = s ++ str ⦄)

/-- Parameterized `Usize::try_from(u64)` narrowing model. -/
def UsizeTryFromModel {E : Type}
    (fn : U64 → Result (CoreResult Usize E)) : Prop :=
  ∀ n : U64, fn n ⦃ (res : CoreResult Usize E) =>
    if n.val ≤ Usize.max then
      ∃ u : Usize, res = .Ok u ∧ u.val = n.val
    else
      match res with | .Err _ => True | .Ok _ => False ⦄

/-- Parameterized decimal integer parser model (`usize` / `u64`). -/
def ParseIntModel {E : Type} (maxVal : Nat)
    (toNat : U64 → Nat) (fn : Str → Result (CoreResult U64 E)) : Prop :=
  ∀ s : Str, fn s ⦃ (res : CoreResult U64 E) =>
    match parseDecimalBytes s.val, res with
    | some n, .Ok u => n ≤ maxVal ∧ toNat u = n
    | some n, .Err _ => n > maxVal
    | none, .Err _ => True
    | _, _ => False ⦄

/-- Parameterized `parse_human_readable_size` model. -/
def HumanSizeModel {E : Type} (fn : Str → Result (CoreResult U64 E)) : Prop :=
  ∀ s : Str, fn s ⦃ (res : CoreResult U64 E) =>
    match parseHumanSizePure s.val, res with
    | some n, .Ok u => n ≤ U64.max ∧ u.val = n
    | none, .Err _ => True
    | _, _ => False ⦄

/-- Parameterized `replace_controls` model on representable outputs
(`(replaceControlBytes bs.val).length ≤ isizeMaxNat`). -/
def ReplaceControlsModel
    (fn : Slice U8 → Result (BorrowCow (Slice U8) (alloc.vec.Vec U8))) : Prop :=
  ∀ bs : Slice U8, (replaceControlBytes bs.val).length ≤ isizeMaxNat →
    fn bs ⦃ (res : BorrowCow (Slice U8) (alloc.vec.Vec U8)) =>
      if bs.val.any isControlByte then
        ∃ out : alloc.vec.Vec U8, res = .Owned out ∧ out.val = replaceControlBytes bs.val
      else
        res = .Borrowed bs ⦄

/-- Parameterized `BString` byte-view round-trip model. -/
def BstrRoundTripModel (B : Type)
    (fromVec : alloc.vec.Vec U8 → Result B)
    (fromStr : Str → Result B)
    (toVec : B → Result (alloc.vec.Vec U8)) : Prop :=
  (∀ b : B, toVec b ⦃ (_ : alloc.vec.Vec U8) => True ⦄) ∧
  (∀ v : alloc.vec.Vec U8, fromVec v ⦃ (b : B) =>
    toVec b ⦃ (v' : alloc.vec.Vec U8) => v'.val = v.val ⦄ ⦄) ∧
  (∀ s : Str, fromStr s ⦃ (b : B) =>
    toVec b ⦃ (v' : alloc.vec.Vec U8) => v'.val = s.val ⦄ ⦄)

/-- Parameterized `./` `Path::starts_with` / `Path::strip_prefix` coherence model. -/
def PathDotSlashModel (P E : Type)
    (startsFn : P → Result Bool)
    (stripFn : P → Result (CoreResult P E)) : Prop :=
  ∀ p : P, startsFn p ⦃ (b : Bool) =>
    b = true → ∃ rem : P, stripFn p ⦃ (r : CoreResult P E) => r = .Ok rem ⦄ ⦄

-- ============================================================================
-- Opaque Boundary Contracts (Strict 1-Record-1-Prop, Exact Full Registry IDs)
-- ============================================================================

/-- Opaque contract for `rg::flags::defs::convert::err_msg`.
Record: `opaque-138-rg-flags-defs-convert-err_msg`. -/
def RgErrMsgContract : Prop :=
  ∀ s : Str, err_msg s ⦃ (_ : AnyhowErr) => True ⦄

/-- Opaque contract for `rg::flags::lowargs::bail_utf8_sep`.
Record: `opaque-139-rg-flags-lowargs-bail_utf8_sep`. -/
def RgBailUtf8SepContract : Prop :=
  ∀ s : Str, bail_utf8_sep s ⦃ (_ : AnyhowErr) => True ⦄

/-- Opaque contract for `rg::flags::lowargs::bail_sort_err`.
Record: `opaque-140-rg-flags-lowargs-bail_sort_err`. -/
def RgBailSortErrContract : Prop :=
  ∀ (s : Str) (e : IoError), bail_sort_err s e ⦃ (_ : AnyhowErr) => True ⦄

/-- Opaque contract for `rg::flags::config::err_open_file`.
Record: `opaque-141-rg-flags-config-err_open_file`. -/
def RgErrOpenFileContract : Prop :=
  ∀ (p : FsPath) (e : IoError), err_open_file p e ⦃ (_ : AnyhowErr) => True ⦄

/-- Opaque contract for `rg::flags::config::err_line`.
Record: `opaque-142-rg-flags-config-err_line`. -/
def RgErrLineContract : Prop :=
  ∀ (n : I32) (e : BstrUtf8Err),
    err_line n e ⦃ (a : AnyhowErr) => errLineView n e = some a ⦄

/-- Opaque contract for `rg::flags::lowargs::unescape_bytes`.
Record: `opaque-143-rg-flags-lowargs-unescape_bytes`. -/
def RgUnescapeBytesContract : Prop :=
  ∀ s : Str, unescape_bytes s ⦃ (v : alloc.vec.Vec U8) => v.val = unescapeBytesView s ⦄

/-- Opaque contract for `rg::flags::config::trim_bytes`.
Record: `opaque-144-rg-flags-config-trim_bytes`. -/
def RgTrimBytesContract : Prop :=
  TrimBytesModel trim_bytes

/-- Opaque contract for `rg::flags::config::bytes_to_os_str` (platform-dependent:
on Unix accepts arbitrary bytes verbatim; on non-Unix requires valid UTF-8).
Record: `opaque-145-rg-flags-config-bytes_to_os_str`. -/
def RgBytesToOsStrContract : Prop :=
  ∀ bs : Slice U8, bytes_to_os_str bs
    ⦃ (r : CoreResult OsStrTy BstrUtf8Err) => bytesToOsStrView bs = some r ⦄

/-- Opaque contract for `rg::messages::path_to_bytes_lossy`.
Record: `opaque-146-rg-messages-path_to_bytes_lossy`. -/
def RgPathToBytesLossyContract : Prop :=
  ∀ p : FsPath, path_to_bytes_lossy p
    ⦃ (_ : BorrowCow (Slice U8) (alloc.vec.Vec U8)) => True ⦄

/-- Opaque contract for `rg::messages::bytes_to_path_lossy`.
Record: `opaque-147-rg-messages-bytes_to_path_lossy`. -/
def RgBytesToPathLossyContract : Prop :=
  ∀ bs : Slice U8, bytes_to_path_lossy bs ⦃ (_ : FsPathBuf) => True ⦄

/-- Opaque diagnostic-log contract for `rg::flags::config::log_no_config_env`
(diagnostic log output is erased by the pure `Result Unit` extraction boundary).
Record: `opaque-148-rg-flags-config-log_no_config_env`. -/
def RgLogNoConfigEnvContract : Prop :=
  log_no_config_env ⦃ (_ : Unit) => True ⦄

/-- Opaque diagnostic-log contract for `rg::flags::config::log_loaded_args`
(diagnostic log output is erased by the pure `Result Unit` extraction boundary).
Record: `opaque-149-rg-flags-config-log_loaded_args`. -/
def RgLogLoadedArgsContract : Prop :=
  ∀ (p : FsPath) (xs : Slice OsStringTy), log_loaded_args p xs ⦃ (_ : Unit) => True ⦄

/-- Opaque diagnostic-log contract for `rg::haystack::log_haystack_ignored`
(diagnostic log output is erased by the pure `Result Unit` extraction boundary).
Record: `opaque-150-rg-haystack-log_haystack_ignored`. -/
def RgLogHaystackIgnoredContract : Prop :=
  ∀ h : Haystack, log_haystack_ignored h ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::flags::config::emit_read_err`
(scoped to non-broken-pipe stderr where emission returns cleanly; broken-pipe
exits and global `ERRORED` transitions are erased by the pure `Result Unit` boundary).
Record: `opaque-151-rg-flags-config-emit_read_err`. -/
def RgEmitReadErrContract : Prop :=
  ∀ e : AnyhowErr, emit_read_err e ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::flags::config::emit_parse_err`
(scoped to non-broken-pipe stderr where emission returns cleanly).
Record: `opaque-152-rg-flags-config-emit_parse_err`. -/
def RgEmitParseErrContract : Prop :=
  ∀ (p : FsPath) (e : AnyhowErr), emit_parse_err p e ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::haystack::emit_haystack_err`
(scoped to non-broken-pipe stderr where emission returns cleanly).
Record: `opaque-153-rg-haystack-emit_haystack_err`. -/
def RgEmitHaystackErrContract : Prop :=
  ∀ e : IgnoreErr, emit_haystack_err e ⦃ (_ : Unit) => True ⦄

/-- Opaque stderr-emission contract for `rg::haystack::emit_haystack_ignore`
(scoped to non-broken-pipe stderr where emission returns cleanly).
Record: `opaque-154-rg-haystack-emit_haystack_ignore`. -/
def RgEmitHaystackIgnoreContract : Prop :=
  ∀ e : IgnoreErr, emit_haystack_ignore e ⦃ (_ : Unit) => True ⦄

/-- Opaque contract for `rg::flags::config::read_config_lines` scoped strictly
to bounded readers starting from empty vectors (`configReaderReturns`).
Record: `opaque-155-rg-flags-config-read_config_lines`. -/
def RgReadConfigLinesContract : Prop :=
  ∀ {R : Type} (inst : IoRead R) (br : BufRdr R),
    configReaderReturns inst br →
    ∃ ioRes outArgs outErrs,
      configReaderOutcome inst br = some (ioRes, outArgs, outErrs) ∧
      read_config_lines inst br (rgVecNew OsStringTy) (rgVecNew AnyhowErr)
        ⦃ (r : CoreResult Unit IoError) (_ : BufRdr R)
          (a : alloc.vec.Vec OsStringTy) (e : alloc.vec.Vec AnyhowErr) =>
          r = ioRes ∧ a = outArgs ∧ e = outErrs ⦄

/-- Opaque contract for `rg::flags::hiargs::str_contains`.
Record: `opaque-156-rg-flags-hiargs-str_contains`. -/
def RgStrContainsContract : Prop :=
  StrContainsModel str_contains

/-- Opaque contract for `rg::flags::hiargs::contains_banned_nul_msg`.
Record: `opaque-157-rg-flags-hiargs-contains_banned_nul_msg`. -/
def RgContainsBannedNulContract : Prop :=
  ∀ s : Str, contains_banned_nul_msg s ⦃ (b : Bool) => b = containsBannedNulView s ⦄

-- ============================================================================
-- External Dependency Contracts (Strict 1-Record-1-Prop, Exact Full Registry IDs)
-- ============================================================================

/-- External contract for `alloc` string, `Cow`, `Vec::pop`, `BufReader::new`,
and `Vec<u8>::from(BString)` operations on representable sizes.
Record: `ext-rg-alloc`. -/
def RgAllocContract : Prop :=
  StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr ∧
  (∀ c : BorrowCow (Slice U8) (alloc.vec.Vec U8),
    rgCowDerefBytes c ⦃ (r : Slice U8) =>
      match c with | .Borrowed s => r = s | .Owned v => r.val = v.val ⦄) ∧
  (∀ c : BorrowCow FsPath FsPathBuf,
    match c with
    | .Owned pb => rgCowIntoOwnedPath c ⦃ (r : FsPathBuf) => r = pb ⦄
    | .Borrowed p =>
      ∀ pb, rgPathToOwned p ⦃ (r : FsPathBuf) => r = pb ⦄ →
        rgCowIntoOwnedPath c ⦃ (r : FsPathBuf) => r = pb ⦄) ∧
  VecPopModel (@rgVecPop) ∧
  (∀ {R : Type} (inst : IoRead R) (rdr : R),
    rgBufReaderNew inst rdr ⦃ (_ : BufRdr R) => True ⦄) ∧
  (∀ b : OwnedBString,
    rgVecFromBString b ⦃ (v : alloc.vec.Vec U8) => bstrBytesOf b = some v.val ⦄)

/-- External contract for `core` option/result combinators and `Str::parse`
trait dispatch. Record: `ext-rg-core`. -/
def RgCoreContract : Prop :=
  (∀ {T U F : Type} (inst : FnOnceTy F T U) (o : Option T) (d : U) (f : F),
    (∀ x, o = some x → ∃ y, inst.call_once f x ⦃ (r : U) => r = y ⦄) →
    rgOptMapOr inst o d f ⦃ (res : U) =>
      match o with
      | none => res = d
      | some x => inst.call_once f x ⦃ (r : U) => r = res ⦄ ⦄) ∧
  (∀ {T E U F : Type} (inst : FnOnceTy F T (CoreResult U E))
     (r : CoreResult T E) (f : F),
    (∀ x, r = .Ok x → inst.call_once f x ⦃ (_ : CoreResult U E) => True ⦄) →
    rgResAndThen inst r f ⦃ (res : CoreResult U E) =>
      match r with
      | .Err e => res = .Err e
      | .Ok x => inst.call_once f x ⦃ (y : CoreResult U E) => y = res ⦄ ⦄) ∧
  (∀ {F E : Type} (inst : StrFromStr F E) (s : Str),
    rgStrParse inst s = inst.from_str s)

/-- External contract for `anyhow::Error::from` and `Result::context`.
Record: `ext-rg-anyhow`. -/
def RgAnyhowContract : Prop :=
  (∀ {E : Type} (inst : core.error.Error E) (e : E),
    rgAnyhowFrom inst e ⦃ (_ : AnyhowErr) => True ⦄) ∧
  (∀ {T E C : Type} (se : AnyhowStdErr E) (disp : core.fmt.Display C)
     (r : CoreResult T E) (ctx : C),
    rgResContext se disp r ctx ⦃ (res : CoreResult T AnyhowErr) =>
      match r, res with
      | .Ok x, .Ok y => x = y
      | .Err _, .Err _ => True
      | _, _ => False ⦄)

/-- External contract for `bstr::BString` constructors preserving exact byte
content (`bstrBytesOf`). Record: `ext-rg-bstr`. -/
def RgBstrContract : Prop :=
  (∀ v : alloc.vec.Vec U8,
    rgBStringFromVec v ⦃ (b : OwnedBString) => bstrBytesOf b = some v.val ⦄) ∧
  (∀ s : Str,
    rgBStringFromStr s ⦃ (b : OwnedBString) => bstrBytesOf b = some s.val ⦄)

/-- External contract for `Usize` `TryFrom<u64>` narrowing and `FromStr`.
Record: `ext-rg-Usize`. -/
def RgUsizeContract : Prop :=
  UsizeTryFromModel rgUsizeTryFromU64 ∧
  (∀ s : Str, rgUsizeFromStr s ⦃ (res : CoreResult Usize ParseIntErr) =>
    match parseDecimalBytes s.val, res with
    | some n, .Ok u => n ≤ Usize.max ∧ u.val = n
    | some n, .Err _ => n > Usize.max
    | none, .Err _ => True
    | _, _ => False ⦄)

/-- External contract for `U64` `FromStr`.
Record: `ext-rg-U64`. -/
def RgU64Contract : Prop :=
  ParseIntModel U64.max (fun u => u.val) rgU64FromStr

/-- External contract for `<&T as AsRef<U>>::as_ref` forwarding.
Record: `ext-rg-Shared0T`. -/
def RgSharedAsRefContract : Prop :=
  ∀ {T U : Type} (inst : AsRef T U) (x : T) (u : U),
    inst.as_ref x ⦃ (r : U) => r = u ⦄ →
    rgSharedAsRef inst x ⦃ (r : U) => r = u ⦄

/-- External contract for `grep_cli::human::parse_human_readable_size`.
Record: `ext-rg-grep_cli`. -/
def RgGrepCliContract : Prop :=
  HumanSizeModel rgParseHumanSize

/-- External contract for `grep_printer::{Stats::new, util::replace_controls}`.
Record: `ext-rg-grep_printer`. -/
def RgGrepPrinterContract : Prop :=
  (rgStatsNew ⦃ (s : PrinterStats) => freshStatsView = some s ⦄) ∧
  ReplaceControlsModel rgReplaceControls

/-- External contract for `ignore::walk::DirEntry` accessors.
Record: `ext-rg-ignore`. -/
def RgIgnoreContract : Prop :=
  ∀ d : IgnoreDirEntry,
    rgDirPath d ⦃ (_ : FsPath) => True ⦄ ∧
    rgDirIsStdin d ⦃ (_ : Bool) => True ⦄ ∧
    rgDirDepth d ⦃ (_ : Usize) => True ⦄ ∧
    rgDirFileType d ⦃ (_ : Option FsFileType) => True ⦄ ∧
    rgDirIsSymlink d ⦃ (_ : Bool) => True ⦄ ∧
    rgDirError d ⦃ (_ : Option IgnoreErr) => True ⦄

/-- External contract for `std` OS-string, path (including `./` `starts_with` /
`strip_prefix` coherence), file, metadata, env, and stderr operations.
Record: `ext-rg-std`. -/
def RgStdContract : Prop :=
  (∀ os : OsStrTy, rgOsStrToStr os ⦃ (o : Option Str) => o = osStrToStrView os ⦄) ∧
  (∀ os : OsStrTy, rgOsStrToOsString os ⦃ (s : OsStringTy) =>
    osStrToOsStringView os = some s ⦄) ∧
  (∀ os : OsStrTy, rgOsStrIsEmpty os ⦃ (_ : Bool) => True ⦄) ∧
  (∀ s : Str, rgOsStrNewStr s ⦃ (_ : OsStrTy) => True ⦄) ∧
  (∀ os : OsStringTy, rgOsStringDeref os ⦃ (_ : OsStrTy) => True ⦄) ∧
  (∀ os : OsStringTy, rgOsStringIntoStr os
    ⦃ (r : CoreResult String OsStringTy) =>
      match r, osStringIntoStrView os with
      | .Ok s, some s' => s = s'
      | .Err _, none => True
      | _, _ => False ⦄) ∧
  (∀ (a : OsStringTy) (b : OsStrTy), rgOsStringEq a b ⦃ (_ : Bool) => True ⦄) ∧
  (∀ os : OsStringTy, ∀ s : String, osStringIntoStrView os = some s →
    osStringIsDash os = (s == "-")) ∧
  (∀ s : Str, rgPathNewStr s ⦃ (_ : FsPath) => True ⦄) ∧
  (∀ os : OsStringTy, rgPathBufFromOsStr os ⦃ (_ : FsPathBuf) => True ⦄) ∧
  (∀ p : FsPathBuf, rgPathBufAsRefPath p ⦃ (_ : FsPath) => True ⦄) ∧
  (∀ p : FsPathBuf, rgPathBufDeref p ⦃ (_ : FsPath) => True ⦄) ∧
  (∀ (a : FsPathBuf) (b : FsPath), rgPathBufEq a b ⦃ (_ : Bool) => True ⦄) ∧
  (∀ p : FsPath, rgPathToOwned p ⦃ (_ : FsPathBuf) => True ⦄) ∧
  PathDotSlashModel FsPath StripPrefixErr
    (fun p => rgPathStartsWithStr p (toStr "./"))
    (fun p => rgPathStripPrefixStr p (toStr "./")) ∧
  (∀ p : FsPath, rgPathIsDir p ⦃ (_ : Bool) => True ⦄) ∧
  (∀ p : FsPath, rgPathMetadata p ⦃ (_ : CoreResult FsMetadata IoError) => True ⦄) ∧
  (∀ p : FsPath, rgFileOpenPath p ⦃ (_ : CoreResult FsFile IoError) => True ⦄) ∧
  (∀ ft : FsFileType, rgFtIsDir ft ⦃ (_ : Bool) => True ⦄) ∧
  (∀ ft : FsFileType, rgFtIsFile ft ⦃ (_ : Bool) => True ⦄) ∧
  (∀ md : FsMetadata, rgMdModified md ⦃ (_ : CoreResult FsSystemTime IoError) => True ⦄) ∧
  (∀ md : FsMetadata, rgMdAccessed md ⦃ (_ : CoreResult FsSystemTime IoError) => True ⦄) ∧
  (∀ md : FsMetadata, rgMdCreated md ⦃ (_ : CoreResult FsSystemTime IoError) => True ⦄) ∧
  (∀ s : Str, rgVarOsStr s ⦃ (_ : Option OsStringTy) => True ⦄) ∧
  (rgCurrentExe ⦃ (_ : CoreResult FsPathBuf IoError) => True ⦄) ∧
  (rgStderr ⦃ (s : StderrTy) => rgStderrIsTerm s ⦃ (_ : Bool) => True ⦄ ⦄)

-- ============================================================================
-- Concrete Joint Returning Witnesses (0 sorry, inhabited domains)
-- ============================================================================

private theorem list_length_dropWhile_le {α : Type _} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold List.dropWhile
    split
    · exact Nat.le_succ_of_le (list_length_dropWhile_le p xs)
    · exact Nat.le_refl _

/-- Concrete joint returning witness simultaneously realizing `StringOpsModel`,
`VecPopModel`, `BstrRoundTripModel`, `UsizeTryFromModel`, `ParseIntModel`,
`HumanSizeModel`, `ReplaceControlsModel`, `StrContainsModel`, `TrimBytesModel`,
and `PathDotSlashModel` on concrete inhabited types. -/
theorem rg_joint_returning_witness :
    ∃ (sNew : Result String)
      (sDeref : String → Result Str)
      (sFrom : Str → Result String)
      (sPush : String → Char → Result String)
      (sPushStr : String → Str → Result String)
      (popFn : ∀ {T : Type}, alloc.vec.Vec T → Result (Option T × alloc.vec.Vec T))
      (bFromVec : alloc.vec.Vec U8 → Result (alloc.vec.Vec U8))
      (bFromStr : Str → Result (alloc.vec.Vec U8))
      (bToVec : alloc.vec.Vec U8 → Result (alloc.vec.Vec U8))
      (uTry : U64 → Result (CoreResult Usize Unit))
      (pU64 : Str → Result (CoreResult U64 Unit))
      (pHum : Str → Result (CoreResult U64 Unit))
      (repCtrl : Slice U8 → Result (BorrowCow (Slice U8) (alloc.vec.Vec U8)))
      (sCont : Str → Str → Result Bool)
      (trimFn : Slice U8 → Result (Slice U8))
      (startsDot : List U8 → Result Bool)
      (stripDot : List U8 → Result (CoreResult (List U8) Unit)),
      StringOpsModel sNew sDeref sFrom sPush sPushStr ∧
      VecPopModel popFn ∧
      BstrRoundTripModel (alloc.vec.Vec U8) bFromVec bFromStr bToVec ∧
      UsizeTryFromModel uTry ∧
      ParseIntModel U64.max (fun u => u.val) pU64 ∧
      HumanSizeModel pHum ∧
      ReplaceControlsModel repCtrl ∧
      StrContainsModel sCont ∧
      TrimBytesModel trimFn ∧
      PathDotSlashModel (List U8) Unit startsDot stripDot := by
  let sNew : Result String := ok ""
  let sDeref : String → Result Str := fun s =>
    if h : (stringBytes s).length ≤ Usize.max then
      let sl : Str := Slice.from (stringBytes s) h
      ok sl
    else fail .panic
  let sFrom : Str → Result String := fun t =>
    match utf8Decode t.val with
    | some cs => ok (String.ofList cs)
    | none => ok ""
  let sPush : String → Char → Result String := fun s c => ok (s.push c)
  let sPushStr : String → Str → Result String := fun s t =>
    match utf8Decode t.val with
    | some cs => ok (s ++ String.ofList cs)
    | none => ok s
  let popFn : ∀ {T : Type}, alloc.vec.Vec T → Result (Option T × alloc.vec.Vec T) :=
    fun v =>
      match h : v.val.reverse with
      | [] => ok (none, rgVecNew _)
      | x :: revRest =>
        have hle : revRest.reverse.length ≤ Usize.max := by
          have hv := v.slice.property
          have hlen : v.val.length = revRest.reverse.length + 1 := by
            have h1 := congrArg List.length h
            simp only [List.length_reverse, List.length_cons] at h1
            rw [h1, List.length_reverse]
          scalar_tac
        ok (some x, rgVecFrom revRest.reverse hle)
  let bFromVec : alloc.vec.Vec U8 → Result (alloc.vec.Vec U8) := fun v => ok v
  let bFromStr : Str → Result (alloc.vec.Vec U8) := fun s =>
    ok (rgVecFrom s.val s.property)
  let bToVec : alloc.vec.Vec U8 → Result (alloc.vec.Vec U8) := fun v => ok v
  let uTry : U64 → Result (CoreResult Usize Unit) := fun n =>
    if h : n.val ≤ Usize.max then ok (.Ok (UScalar.ofNatCore n.val (by scalar_tac)))
    else ok (.Err ())
  let pU64 : Str → Result (CoreResult U64 Unit) := fun s =>
    match parseDecimalBytes s.val with
    | some n =>
      if h : n ≤ U64.max then ok (.Ok (UScalar.ofNatCore n (by scalar_tac)))
      else ok (.Err ())
    | none => ok (.Err ())
  let pHum : Str → Result (CoreResult U64 Unit) := fun s =>
    match parseHumanSizePure s.val with
    | some n =>
      if hle : n ≤ U64.max then ok (.Ok (UScalar.ofNatCore n (by scalar_tac)))
      else ok (.Err ())
    | none => ok (.Err ())
  let repCtrl : Slice U8 → Result (BorrowCow (Slice U8) (alloc.vec.Vec U8)) := fun bs =>
    if bs.val.any isControlByte then
      let out := replaceControlBytes bs.val
      if h : out.length ≤ Usize.max then ok (.Owned (rgVecFrom out h))
      else fail .panic
    else ok (.Borrowed bs)
  let sCont : Str → Str → Result Bool := fun a b => ok (bytesContains a.val b.val)
  let trimFn : Slice U8 → Result (Slice U8) := fun bs =>
    have hle : (trimAsciiBytes bs.val).length ≤ Usize.max := by
      have hv := bs.property
      have h1 : (trimAsciiBytes bs.val).length ≤ bs.val.length := by
        unfold trimAsciiBytes
        rw [List.length_reverse]
        have ha := list_length_dropWhile_le
          isAsciiSpace (bs.val.dropWhile isAsciiSpace).reverse
        rw [List.length_reverse] at ha
        have hb := list_length_dropWhile_le isAsciiSpace bs.val
        scalar_tac
      scalar_tac
    ok (Slice.from (trimAsciiBytes bs.val) hle)
  let startsDot : List U8 → Result Bool := fun bs => ok ([46#u8, 47#u8].isPrefixOf bs)
  let stripDot : List U8 → Result (CoreResult (List U8) Unit) := fun bs =>
    if [46#u8, 47#u8].isPrefixOf bs then ok (.Ok (bs.drop 2)) else ok (.Err ())
  refine ⟨sNew, sDeref, sFrom, sPush, sPushStr, popFn, bFromVec, bFromStr, bToVec,
    uTry, pU64, pHum, repCtrl, sCont, trimFn, startsDot, stripDot,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- StringOpsModel
    refine ⟨by simp [sNew], ?_, ?_, ?_, ?_⟩
    · intro s hfit
      unfold StringFitsUsize at hfit
      dsimp only [sDeref]
      split
      · rename_i hle
        change ok (Slice.from (stringBytes s) hle)
          ⦃ (r : Slice U8) => r.val = stringBytes s ⦄
        simp
      · rename_i hne; exact absurd hfit hne
    · intro t str hv
      dsimp only [sFrom]
      rw [← hv, utf8Decode_stringBytes]
      simp [String.ofList_toList]
    · intro s c _
      simp [sPush]
    · intro s t str hv _
      dsimp only [sPushStr]
      rw [← hv, utf8Decode_stringBytes]
      simp [String.ofList_toList]
  · -- VecPopModel
    intro T v
    dsimp only [popFn]
    split
    · rename_i h; simp [h]
    · rename_i x revRest h; simp [h]
  · -- BstrRoundTripModel
    refine ⟨fun b => by simp [bToVec], fun v => by simp [bFromVec, bToVec],
      fun s => by simp [bFromStr, bToVec]⟩
  · -- UsizeTryFromModel
    intro n
    dsimp only [uTry]
    split
    · rename_i h; simp
    · rename_i h; simp
  · -- ParseIntModel
    intro s
    dsimp only [pU64]
    cases h : parseDecimalBytes s.val with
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
    dsimp only [pHum]
    cases h : parseHumanSizePure s.val with
    | none => simp
    | some n =>
      have hle : n ≤ U64.max := by
        unfold parseHumanSizePure at h
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · rename_i htot
                cases h
                exact htot
              · cases h
      simp [hle]
  · -- ReplaceControlsModel
    intro bs hfit
    dsimp only [repCtrl]
    split
    · have hle : (replaceControlBytes bs.val).length ≤ Usize.max := by
        unfold isizeMaxNat at hfit; scalar_tac
      simp [hle]
    · simp
  · -- StrContainsModel
    intro a b sa sb ha hb
    unfold ValidUtf8 at ha hb
    simp [sCont, strContainsPure, ha, hb]
  · -- TrimBytesModel
    intro bs
    simp [trimFn]
  · -- PathDotSlashModel
    intro bs
    simp only [startsDot, WP.spec_ok]
    intro h
    refine ⟨bs.drop 2, ?_⟩
    dsimp only [stripDot]
    simp only [h, ↓reduceIte, WP.spec_ok]

/-- Concrete vector checks for pure models (`parseDecimalBytes`,
`parseHumanSizePure`, `trimAsciiBytes`, `strContainsPure`, `replaceControlBytes`,
`errTreeLiveFrames`, `contextModeGet`, `colorChoiceToTermcolor`, `joinCommaModel`). -/
theorem rg_pure_model_vectors :
    parseDecimalBytes (stringBytes "42") = some 42 ∧
    parseDecimalBytes (stringBytes "12x") = none ∧
    parseHumanSizePure (stringBytes "1K") = some 1024 ∧
    parseHumanSizePure (stringBytes "2M") = some 2097152 ∧
    parseHumanSizePure (stringBytes "18446744073709551616") = none ∧
    trimAsciiBytes [32#u8, 45#u8, 45#u8, 10#u8] = [45#u8, 45#u8] ∧
    strContainsPure "the literal '\\n' is not allowed" "the literal" = true ∧
    strContainsPure "the literal '\\n' is not allowed" "not allowed" = true ∧
    strContainsPure "ordinary error" "the literal" = false ∧
    replaceControlBytes [97#u8, 27#u8, 98#u8] =
      [97#u8, 0xEF#u8, 0xBF#u8, 0xBD#u8, 98#u8] ∧
    errTreeLiveFrames (.WithDepth 0#usize .InvalidDefinition) = 2 ∧
    contextModeGet { before := none, after := some 5#usize, both := some 2#usize } =
      (2#usize, 5#usize) ∧
    colorChoiceToTermcolor .Ansi = .AlwaysAnsi ∧
    joinCommaModel ["+simd", "-pcre2"] = "+simd,-pcre2" := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by decide,
    by decide, by decide, by decide, by decide, ?_, by decide, rfl, by decide⟩
  · simp [parseHumanSizePure, parseDecimalBytes, stringBytes, charUtf8Bytes,
      isAsciiDigitByte, U64.max, U64.numBits]
  · simp [parseHumanSizePure, parseDecimalBytes, stringBytes, charUtf8Bytes,
      isAsciiDigitByte, U64.max, U64.numBits]
  · simp [parseHumanSizePure, parseDecimalBytes, stringBytes, charUtf8Bytes,
      isAsciiDigitByte, U64.max, U64.numBits]
  · simp [errTreeLiveFrames]

end Specs.Defs.RgCorePure
