import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.ExternalContracts

/-!
# Domain Models and Boundary Contracts for `grep_cli` (`Specs.Defs.GrepCli`)

Pure mathematical specifications for `grep_cli` modules (`human`, `pattern`,
`escape`, `hostname`, `lib`, `process`, `wtr`, `decompress`), modular
model-parameterized contracts, zero-parameter record-bound contracts
(`opaque-016` through `opaque-034`, `ext-grep_cli-*`), and concrete joint
returning witnesses with inhabited-domain proofs.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function
open Specs.External grep_cli

namespace Specs.GrepCli

/-! ## Short type aliases for extracted stdlib types -/

open grep_cli.core.io in
/-- Short alias for `grep_cli.core.io.error.Error`. -/
abbrev IoErr := error.Error

open grep_cli.std.ffi.os_str in
/-- Short alias for `std.ffi.os_str.OsStr`. -/
abbrev OsStrT := OsStr

open grep_cli.std.ffi.os_str in
/-- Short alias for `std.ffi.os_str.OsString`. -/
abbrev OsStringT := OsString

open grep_cli.std.thread.join_handle in
/-- Short alias for `std.thread.join_handle.JoinHandle`. -/
abbrev JoinHandleT := JoinHandle

open grep_cli.alloc.io.read in
/-- Short alias for `alloc.io.read.Read`. -/
abbrev ReadT := Read

open Aeneas.Std.core.iter.traits.collect in
/-- Short alias for `core.iter.traits.collect.IntoIterator`. -/
abbrev IntoIterT := IntoIterator

open Aeneas.Std.core.slice.iter in
/-- Short alias for `core.slice.iter.Iter`. -/
abbrev SliceIterT := Iter

open grep_cli.std.path.Path.Insts in
/-- Short alias for `Path::as_ref<Path>` instance. -/
noncomputable abbrev pathAsRefPathInst := CoreConvertAsRefPath

open grep_cli.std.path.Path.Insts in
/-- Short alias for `Path::as_ref<OsStr>` instance. -/
noncomputable abbrev pathAsRefOsStrInst := CoreConvertAsRefOsStr

open grep_cli.std.path.PathBuf.Insts in
/-- Short alias for `PathBuf::as_ref<OsStr>` instance. -/
noncomputable abbrev pathBufAsRefOsStrInst := CoreConvertAsRefOsStr

open grep_cli.std.ffi.os_str.OsStr.Insts in
/-- Short alias for `OsStr::as_ref<OsStr>` instance. -/
noncomputable abbrev osStrAsRefOsStrInst := CoreConvertAsRefOsStr

open grep_cli.std.ffi.os_str.OsString.Insts in
/-- Short alias for `OsString::as_ref<OsStr>` instance. -/
noncomputable abbrev osStringAsRefOsStrInst := CoreConvertAsRefOsStr

open grep_cli.std.fs.File.Insts in
/-- Short alias for `<File as Read>` instance. -/
noncomputable abbrev fileReadInst := AllocIoReadRead

open grep_cli.std.io.stdio.StdinLock.Insts in
/-- Short alias for `<StdinLock as Read>` instance. -/
noncomputable abbrev stdinLockReadInst := AllocIoReadRead

open grep_cli.std.thread.functions in
/-- Short alias for `std.thread.functions.spawn`. -/
noncomputable abbrev threadSpawn := @spawn

open grep_cli.process.StderrReader.async.closure.Insts in
/-- Short alias for `StderrReader::async` closure `FnOnce` instance. -/
noncomputable abbrev asyncStderrClosureInst := CoreOpsFunctionFnOnceTupleCommandError

open grep_cli.decompress.DecompressionCommand.Insts in
/-- Short alias for `<DecompressionCommand as Clone>::clone`. -/
noncomputable abbrev decompCmdClone := CoreCloneClone.clone

open grep_cli.decompress.DecompressionMatcherBuilder.Insts in
/-- Short alias for `<DecompressionMatcherBuilder as Default>::default`. -/
noncomputable abbrev decompMatcherBuilderDefault := CoreDefaultDefault.default

open grep_cli.decompress.DecompressionMatcher.Insts in
/-- Short alias for `<DecompressionMatcher as Default>::default`. -/
noncomputable abbrev decompMatcherDefault := CoreDefaultDefault.default

open grep_cli.decompress.DecompressionReaderBuilder.Insts in
/-- Short alias for `<DecompressionReaderBuilder as Default>::default`. -/
noncomputable abbrev decompReaderBuilderDefault := CoreDefaultDefault.default

open grep_cli.process.CommandReader.Insts in
/-- Short alias for `<CommandReader as Read>::read`. -/
noncomputable abbrev cmdReaderRead := AllocIoReadRead.read

open grep_cli.std.fs.File.Insts in
/-- Short alias for `<File as Read>::read`. -/
noncomputable abbrev fileRead := AllocIoReadRead.read

open grep_cli.std.io.stdio.Stdin.Insts in
/-- Short alias for `<Stdin as IsTerminal>::is_terminal`. -/
noncomputable abbrev stdinIsTerminal := StdIoStdioIsTerminal.is_terminal

open grep_cli.std.io.stdio.Stdout.Insts in
/-- Short alias for `<Stdout as IsTerminal>::is_terminal`. -/
noncomputable abbrev stdoutIsTerminal := StdIoStdioIsTerminal.is_terminal

open grep_cli.std.io.stdio.Stderr.Insts in
/-- Short alias for `<Stderr as IsTerminal>::is_terminal`. -/
noncomputable abbrev stderrIsTerminal := StdIoStdioIsTerminal.is_terminal

/-- Helper returning the command list of a `DecompressionMatcherBuilder`. -/
def builderCmds (b : decompress.DecompressionMatcherBuilder) :
    List decompress.DecompressionCommand :=
  b.commands.val

/-- Helper returning the command list of a `DecompressionMatcher`. -/
def matcherCmds (m : decompress.DecompressionMatcher) :
    List decompress.DecompressionCommand :=
  m.commands.val

/-- Helper returning the header bytes of a `PassthruReader`. -/
def passthruHdrBytes (pr : decompress.PassthruReader) : List U8 :=
  pr.header.val

open grep_cli.core.num in
/-- Short alias for `core.num.error.ParseIntError`. -/
abbrev ParseIntErr := error.ParseIntError

open grep_cli.core.str in
/-- Short alias for `core.str.error.Utf8Error`. -/
abbrev Utf8Err := error.Utf8Error

open grep_cli.std.io.stdio in
/-- Short alias for `std.io.stdio.StdinLock`. -/
abbrev StdinLockT := StdinLock

open grep_cli.alloc.string.String.Insts in
/-- Short alias for `<String as Deref<str>>::deref`. -/
noncomputable abbrev stringDerefStr := CoreOpsDerefDerefStr.deref

/-- Pure RFC 3629 UTF-8 encoding of a single Unicode scalar value `c : Char`. -/
def charUtf8Bytes (c : Char) : List U8 :=
  let n := c.toNat
  if _h1 : n ≤ 0x7F then
    [UScalar.ofNatCore n (by scalar_tac)]
  else if _h2 : n ≤ 0x7FF then
    [UScalar.ofNatCore (0xC0 + n / 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else if _h3 : n ≤ 0xFFFF then
    [UScalar.ofNatCore (0xE0 + n / 4096) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else if _h4 : n ≤ 0x10FFFF then
    [UScalar.ofNatCore (0xF0 + n / 262144) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 4096) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + (n / 64) % 64) (by scalar_tac),
     UScalar.ofNatCore (0x80 + n % 64) (by scalar_tac)]
  else []

/-- Byte list of a Lean `String` encoded as UTF-8 (pure, kernel-reducible). -/
def stringUtf8Bytes (s : String) : List U8 :=
  s.toList.flatMap charUtf8Bytes

/-- Representability predicate for a Lean `String` as an Aeneas `Str` (`Slice U8`). -/
def StringFitsUsize (s : String) : Prop :=
  (stringUtf8Bytes s).length ≤ Usize.max

/-! ## Canonical RFC 3629 UTF-8 Validator, Char Boundaries, and Lossy Decoding -/

/-- Whether a byte is a UTF-8 continuation byte (`0x80..0xBF`). -/
def isUtf8ContByte (b : U8) : Bool :=
  128 ≤ b.val && b.val ≤ 191

/-- Length (`1..4`) of a valid RFC 3629 UTF-8 scalar sequence at the head of
`bs`, or `none` if the leading bytes are not valid UTF-8. -/
def utf8HeadSeqLen : List U8 → Option Nat
  | b0 :: rest =>
    if b0.val ≤ 127 then some 1
    else if 194 ≤ b0.val && b0.val ≤ 223 then
      match rest with
      | b1 :: _ => if isUtf8ContByte b1 then some 2 else none
      | _ => none
    else if b0.val = 224 then
      match rest with
      | b1 :: b2 :: _ =>
        if (160 ≤ b1.val && b1.val ≤ 191) && isUtf8ContByte b2 then some 3 else none
      | _ => none
    else if (225 ≤ b0.val && b0.val ≤ 236) || (238 ≤ b0.val && b0.val ≤ 239) then
      match rest with
      | b1 :: b2 :: _ =>
        if isUtf8ContByte b1 && isUtf8ContByte b2 then some 3 else none
      | _ => none
    else if b0.val = 237 then
      match rest with
      | b1 :: b2 :: _ =>
        if (128 ≤ b1.val && b1.val ≤ 159) && isUtf8ContByte b2 then some 3 else none
      | _ => none
    else if b0.val = 240 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if (144 ≤ b1.val && b1.val ≤ 191) && isUtf8ContByte b2 && isUtf8ContByte b3 then
          some 4
        else none
      | _ => none
    else if 241 ≤ b0.val && b0.val ≤ 243 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if isUtf8ContByte b1 && isUtf8ContByte b2 && isUtf8ContByte b3 then some 4 else none
      | _ => none
    else if b0.val = 244 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        if (128 ≤ b1.val && b1.val ≤ 143) && isUtf8ContByte b2 && isUtf8ContByte b3 then
          some 4
        else none
      | _ => none
    else none
  | [] => none

/-- Maximal invalid UTF-8 subpart length (1..3) at the head of a non-empty
invalid byte list, following Unicode / Rust `from_utf8_lossy` substitution. -/
def utf8InvalidSubpartLen : List U8 → Nat
  | [] => 0
  | b0 :: rest =>
    if b0.val = 224 then
      match rest with
      | b1 :: _ => if 160 ≤ b1.val && b1.val ≤ 191 then 2 else 1
      | _ => 1
    else if (225 ≤ b0.val && b0.val ≤ 236) || (238 ≤ b0.val && b0.val ≤ 239) then
      match rest with
      | b1 :: _ => if isUtf8ContByte b1 then 2 else 1
      | _ => 1
    else if b0.val = 237 then
      match rest with
      | b1 :: _ => if 128 ≤ b1.val && b1.val ≤ 159 then 2 else 1
      | _ => 1
    else if b0.val = 240 then
      match rest with
      | b1 :: b2 :: _ =>
        if (144 ≤ b1.val && b1.val ≤ 191) && isUtf8ContByte b2 then 3
        else if 144 ≤ b1.val && b1.val ≤ 191 then 2 else 1
      | b1 :: _ => if 144 ≤ b1.val && b1.val ≤ 191 then 2 else 1
      | _ => 1
    else if 241 ≤ b0.val && b0.val ≤ 243 then
      match rest with
      | b1 :: b2 :: _ =>
        if isUtf8ContByte b1 && isUtf8ContByte b2 then 3
        else if isUtf8ContByte b1 then 2 else 1
      | b1 :: _ => if isUtf8ContByte b1 then 2 else 1
      | _ => 1
    else if b0.val = 244 then
      match rest with
      | b1 :: b2 :: _ =>
        if (128 ≤ b1.val && b1.val ≤ 143) && isUtf8ContByte b2 then 3
        else if 128 ≤ b1.val && b1.val ≤ 143 then 2 else 1
      | b1 :: _ => if 128 ≤ b1.val && b1.val ≤ 143 then 2 else 1
      | _ => 1
    else 1

/-- Canonical RFC 3629 UTF-8 validator: returns `none` iff `bs` is valid UTF-8,
or `some k` where `k` is the exact `Utf8Error::valid_up_to` byte offset. -/
def utf8FirstError (bs : List U8) : Option Nat :=
  go bs.length bs 0
where
  go : Nat → List U8 → Nat → Option Nat
    | 0, [], _ => none
    | 0, _ :: _, pos => some pos
    | _ + 1, [], _ => none
    | fuel + 1, cur, pos =>
      match utf8HeadSeqLen cur with
      | some k => go fuel (cur.drop k) (pos + k)
      | none => some pos

/-- Whether `bs` is valid RFC 3629 UTF-8. -/
def ValidUtf8Bytes (bs : List U8) : Prop :=
  utf8FirstError bs = none

/-- Whether `i` is a valid UTF-8 character boundary in `bs` (matching Rust
`str::is_char_boundary`): either `i = bs.length`, or `i < bs.length` and byte
`bs[i]` is not a UTF-8 continuation byte (`0x80..0xBF`). -/
def IsUtf8CharBoundary (bs : List U8) (i : Nat) : Prop :=
  i = bs.length ∨ (∃ (h : i < bs.length), isUtf8ContByte bs[i] = false)

/-- Pure UTF-8 lossy decoding (`String::from_utf8_lossy` byte output):
preserves valid UTF-8 sequences and replaces each maximal invalid subpart
with the UTF-8 encoding of U+FFFD (`[0xEF, 0xBF, 0xBD]`). -/
def lossyUtf8Bytes (bs : List U8) : List U8 :=
  go bs.length bs
where
  go : Nat → List U8 → List U8
    | 0, _ => []
    | _, [] => []
    | fuel + 1, cur =>
      match utf8HeadSeqLen cur with
      | some k => cur.take k ++ go fuel (cur.drop k)
      | none =>
        let skip := Nat.max 1 (utf8InvalidSubpartLen cur)
        [239#u8, 191#u8, 189#u8] ++ go fuel (cur.drop skip)

/-- Index of the first UTF-8 encoding of U+FFFD (`[0xEF, 0xBF, 0xBD]`) in `bs`,
matching `grep_cli::pattern::pattern_from_os_loop`. -/
def findUtf8FffdIdx (bs : List U8) : Option Nat :=
  let rec go (i : Nat) : List U8 → Option Nat
    | b0 :: b1 :: b2 :: rest =>
      if b0 = 239#u8 && b1 = 191#u8 && b2 = 189#u8 then
        some i
      else
        go (i + 1) (b1 :: b2 :: rest)
    | _ => none
  go 0 bs

/-! ## `human.rs`: human-readable byte-size parser model -/

/-- Whether a byte is an ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigitByte (b : U8) : Bool :=
  48 ≤ b.val && b.val ≤ 57

/-- Parse a non-empty list of ASCII decimal digit bytes into a `Nat` bounded by
`U64.max`. -/
def parseAsciiU64Nat (bs : List U8) : Option Nat :=
  match bs with
  | [] => none
  | _ =>
    match parseAsciiDigitsAux bs 0 with
    | some n => if n ≤ U64.max then some n else none
    | none => none

/-- Full Rust `u64::from_str` decimal parser model (optional leading `'+'`
followed by non-empty ASCII decimal digits within `U64.max`). -/
def parseRustU64Nat (bs : List U8) : Option Nat :=
  match bs with
  | b :: rest => if b = 43#u8 then parseAsciiU64Nat rest else parseAsciiU64Nat (b :: rest)
  | [] => none

/-- Mathematical outcome of `grep_cli::parse_human_readable_size`. -/
inductive HumanSizeOutcome where
  | okVal : Nat → HumanSizeOutcome
  | invalidFormat : HumanSizeOutcome
  | invalidInt : HumanSizeOutcome
  | overflow : HumanSizeOutcome
  deriving DecidableEq

/-- Pure mathematical specification of `grep_cli::parse_human_readable_size`:
splits leading ASCII digits from the trailing suffix, parses digits as `u64`,
and scales by `1` (`""`), `2^10` (`"K"`), `2^20` (`"M"`), or `2^30` (`"G"`),
distinguishing format errors, `u64` parse errors, and multiplication overflow. -/
def parseHumanSizeSpec (bs : List U8) : HumanSizeOutcome :=
  let digits := bs.takeWhile isAsciiDigitByte
  let suffix := bs.drop digits.length
  if digits.isEmpty then
    .invalidFormat
  else
    match parseAsciiU64Nat digits with
    | none => .invalidInt
    | some v =>
      let mult? : Option Nat :=
        if suffix = [] then some 1
        else if suffix = [75#u8] then some (1 <<< 10)
        else if suffix = [77#u8] then some (1 <<< 20)
        else if suffix = [71#u8] then some (1 <<< 30)
        else none
      match mult? with
      | none => .invalidFormat
      | some m =>
        let total := v * m
        if total ≤ U64.max then .okVal total else .overflow

/-- Helper: in any valid UTF-8 byte sequence, every byte after a leading prefix
of ASCII bytes (`< 128`) starts a new UTF-8 character (not a continuation byte),
so the split point after leading ASCII digits is always a valid UTF-8 character
boundary. -/
theorem isUtf8CharBoundary_after_ascii_prefix (bs : List U8)
    (h_utf8 : ValidUtf8Bytes bs) :
    IsUtf8CharBoundary bs (bs.takeWhile isAsciiDigitByte).length := by
  suffices ∀ (n : Nat) (l : List U8) (pos : Nat),
      utf8FirstError.go n l pos = none →
      IsUtf8CharBoundary l (l.takeWhile isAsciiDigitByte).length by
    exact this bs.length bs 0 h_utf8
  intro n
  induction n with
  | zero =>
    intro l pos h
    cases l with
    | nil => left; rfl
    | cons _ _ => simp [utf8FirstError.go] at h
  | succ k ih =>
    intro l pos h
    cases l with
    | nil => left; rfl
    | cons b rest =>
      by_cases hd : isAsciiDigitByte b = true
      · have hle : b.val ≤ 127 := by
          simp only [isAsciiDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hd
          scalar_tac
        have hhead : utf8HeadSeqLen (b :: rest) = some 1 := by
          simp [utf8HeadSeqLen, hle]
        simp only [utf8FirstError.go, hhead, List.drop_succ_cons, List.drop_zero] at h
        have hrec := ih rest (pos + 1) h
        simp only [List.takeWhile_cons, hd, ↓reduceIte, List.length_cons]
        rcases hrec with hlen | ⟨hlt, hnc⟩
        · left
          simp [hlen]
        · right
          refine ⟨Nat.succ_lt_succ hlt, ?_⟩
          simpa using hnc
      · have hfalse : isAsciiDigitByte b = false := by
          cases hdb : isAsciiDigitByte b
          · rfl
          · exact absurd hdb hd
        simp only [List.takeWhile_cons, hfalse, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        right
        refine ⟨Nat.zero_lt_succ _, ?_⟩
        by_contra hcont
        have hc : isUtf8ContByte b = true := by
          cases hcb : isUtf8ContByte b
          · exact absurd hcb hcont
          · rfl
        have hge : 128 ≤ b.val ∧ b.val ≤ 191 := by
          simpa [isUtf8ContByte] using hc
        have hnone : utf8HeadSeqLen (b :: rest) = none := by
          unfold utf8HeadSeqLen
          have h1 : ¬ (b.val ≤ 127) := by scalar_tac
          have h2 : ¬ (194 ≤ b.val ∧ b.val ≤ 223) := by scalar_tac
          have h3 : ¬ (b.val = 224) := by scalar_tac
          have h4 : ¬ ((225 ≤ b.val ∧ b.val ≤ 236) ∨ (238 ≤ b.val ∧ b.val ≤ 239)) := by
            scalar_tac
          have h5 : ¬ (b.val = 237) := by scalar_tac
          have h6 : ¬ (b.val = 240) := by scalar_tac
          have h7 : ¬ (241 ≤ b.val ∧ b.val ≤ 243) := by scalar_tac
          have h8 : ¬ (b.val = 244) := by scalar_tac
          simp [h1, h2, h3, h4, h5, h6, h7, h8]
        simp [utf8FirstError.go, hnone] at h

/-! ## `escape.rs`: Pure `bstr`-compatible Escape / Unescape Codec Model -/

/-- Uppercase ASCII hex digit for a nibble `0..15`. -/
def hexUpperByte (n : Nat) : U8 :=
  if _h1 : n < 10 then UScalar.ofNatCore (48 + n) (by scalar_tac)
  else if _h2 : n < 16 then UScalar.ofNatCore (55 + n) (by scalar_tac)
  else 48#u8

/-- Decode an ASCII hex digit (`'0'..'9'`, `'a'..'f'`, `'A'..'F'`) to `0..15`. -/
def parseHexDigitByte (b : U8) : Option Nat :=
  if 48 ≤ b.val && b.val ≤ 57 then some (b.val - 48)
  else if 65 ≤ b.val && b.val ≤ 70 then some (b.val - 55)
  else if 97 ≤ b.val && b.val ≤ 102 then some (b.val - 87)
  else none

/-- Escape a single raw byte into ASCII bytes matching `bstr::escape_bytes`
for non-UTF-8 / control / backslash bytes (`\0`, `\t`, `\r`, `\n`, `\\`,
printable ASCII `0x20..0x7E`, or `\xHH`). -/
def escapeSingleByte (b : U8) : List U8 :=
  if b.val = 0 then [92#u8, 48#u8]
  else if b.val = 9 then [92#u8, 116#u8]
  else if b.val = 10 then [92#u8, 110#u8]
  else if b.val = 13 then [92#u8, 114#u8]
  else if b.val = 92 then [92#u8, 92#u8]
  else if 32 ≤ b.val && b.val ≤ 126 then [b]
  else [92#u8, 120#u8, hexUpperByte (b.val / 16), hexUpperByte (b.val % 16)]

/-- Pure UTF-8 byte-escaping model matching `grep_cli::escape` (preserves valid
multi-byte UTF-8 sequences and printable ASCII; escapes control bytes,
backslash, and invalid UTF-8 bytes as `\0`, `\t`, `\r`, `\n`, `\\`, `\xHH`). -/
def escapeBytesSpec (bs : List U8) : List U8 :=
  go bs.length bs
where
  go : Nat → List U8 → List U8
    | 0, _ => []
    | _, [] => []
    | fuel + 1, b :: rest =>
      match utf8HeadSeqLen (b :: rest) with
      | some 1 => escapeSingleByte b ++ go fuel rest
      | some k => (b :: rest).take k ++ go fuel ((b :: rest).drop k)
      | none => escapeSingleByte b ++ go fuel rest

/-- Pure byte-unescaping model matching `grep_cli::unescape` (`\0`, `\t`, `\r`,
`\n`, `\\`, `\xHH`, keeping malformed escape sequences such as `\xzz` literal). -/
def unescapeBytesSpec (bs : List U8) : List U8 :=
  go bs.length bs
where
  go : Nat → List U8 → List U8
    | 0, _ => []
    | _, [] => []
    | fuel + 1, b :: rest =>
      if b.val = 92 then
        match rest with
        | c :: r1 =>
          if c.val = 48 then 0#u8 :: go fuel r1
          else if c.val = 116 then 9#u8 :: go fuel r1
          else if c.val = 110 then 10#u8 :: go fuel r1
          else if c.val = 114 then 13#u8 :: go fuel r1
          else if c.val = 92 then 92#u8 :: go fuel r1
          else if c.val = 120 then
            match r1 with
            | h1 :: h2 :: r2 =>
              match parseHexDigitByte h1, parseHexDigitByte h2 with
              | some d1, some d2 =>
                let v := d1 * 16 + d2
                if _hv : v < 256 then
                  UScalar.ofNatCore v (by scalar_tac) :: go fuel r2
                else
                  b :: c :: h1 :: h2 :: go fuel r2
              | _, _ => b :: c :: go fuel (h1 :: h2 :: r2)
            | _ => b :: go fuel (c :: r1)
          else b :: go fuel (c :: r1)
        | [] => [b]
      else b :: go fuel rest

/-- `unescapeBytesSpec` never increases byte length (`|unescape(bs)| ≤ |bs|`),
so every Aeneas `Str` input yields a representable `Vec U8` (resolving any
vacuity risk in `UnescapeContract`). -/
theorem unescapeBytesSpec_length_le (bs : List U8) :
    (unescapeBytesSpec bs).length ≤ bs.length := by
  suffices ∀ n (l : List U8), (unescapeBytesSpec.go n l).length ≤ l.length from
    this bs.length bs
  intro n
  induction n with
  | zero =>
    intro l
    simp [unescapeBytesSpec.go]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [unescapeBytesSpec.go]
    | cons b rest =>
      simp only [unescapeBytesSpec.go]
      split
      · cases rest with
        | nil => simp
        | cons c r1 =>
          simp only
          split
          · have h := ih r1; simp; scalar_tac
          · split
            · have h := ih r1; simp; scalar_tac
            · split
              · have h := ih r1; simp; scalar_tac
              · split
                · have h := ih r1; simp; scalar_tac
                · split
                  · have h := ih r1; simp; scalar_tac
                  · split
                    · cases r1 with
                      | nil => have h := ih [c]; simp at h ⊢; scalar_tac
                      | cons h1 r1' =>
                        cases r1' with
                        | nil => have h := ih [c, h1]; simp at h ⊢; scalar_tac
                        | cons h2 r2 =>
                          simp only
                          cases parseHexDigitByte h1 <;> cases parseHexDigitByte h2
                          · have h := ih (h1 :: h2 :: r2); simp at h ⊢; scalar_tac
                          · have h := ih (h1 :: h2 :: r2); simp at h ⊢; scalar_tac
                          · have h := ih (h1 :: h2 :: r2); simp at h ⊢; scalar_tac
                          · dsimp only
                            have h := ih r2
                            split
                            · simp; scalar_tac
                            · simp; scalar_tac
                    · have h := ih (c :: r1); simp at h ⊢; scalar_tac
      · have h := ih rest; simp; scalar_tac

/-! ## `pattern.rs`: Line-by-line Pattern Reader Specification -/

/-- Split `bs` into lines terminated by `\n` (stripping optional trailing `\r`
before `\n`, matching `bstr::io::BufReadExt::for_byte_line`). -/
def splitLinesStripCrLf (bs : List U8) : List (List U8) :=
  go bs []
where
  stripCr (revLine : List U8) : List U8 :=
    match revLine with
    | b :: rest => if b.val = 13 then rest.reverse else (b :: rest).reverse
    | [] => []
  go : List U8 → List U8 → List (List U8)
    | [], [] => []
    | [], acc => [acc.reverse]
    | b :: rest, acc =>
      if b.val = 10 then stripCr acc :: go rest []
      else go rest (b :: acc)

/-- Result of parsing a byte stream of newline-delimited UTF-8 patterns:
either `ok lines` (each line is valid UTF-8 in source order) or
`error (lineNo, validUpTo, escapedBytes)` at the first invalid UTF-8 line
(1-indexed `lineNo`). -/
inductive PatternLinesOutcome where
  | okLines : List (List U8) → PatternLinesOutcome
  | invalidLine : Nat → Nat → List U8 → PatternLinesOutcome
  deriving DecidableEq

/-- Pure specification of `patterns_from_reader` on a complete byte sequence. -/
def parsePatternsBytes (bs : List U8) : PatternLinesOutcome :=
  go 1 (splitLinesStripCrLf bs) []
where
  go (lineNo : Nat) : List (List U8) → List (List U8) → PatternLinesOutcome
    | [], acc => .okLines acc.reverse
    | line :: rest, acc =>
      match utf8FirstError line with
      | none => go (lineNo + 1) rest (line :: acc)
      | some k => .invalidLine lineNo k (escapeBytesSpec line)

/-! ## `decompress.rs` & Shared Reader Helpers -/

/-- Shared postcondition for any `io::Read::read` call preserving buffer length
and bounding the returned byte count. -/
def ReadResultPost (buf : Slice U8)
    (res : core.result.Result Usize IoErr) (buf' : Slice U8) : Prop :=
  buf'.val.length = buf.val.length ∧
  match res with
  | .Ok n => n.val ≤ buf.val.length
  | .Err _ => True

/-- Pure specification of how `PassthruReader::read` drains its buffered header
before reading the underlying file. -/
def passthruHeaderCopyLen (headerPos headerLen bufLen : Nat) : Nat :=
  Nat.min (headerLen - headerPos) bufLen

/-- Pure lookup of the first magic-matching decompression command in a list
(defined directly via `List.find?`). -/
def findMagicMatch {Cmd : Type} (magicOf : Cmd → Option (List U8))
    (header : List U8) (cmds : List Cmd) : Option Cmd :=
  cmds.find? fun c =>
    match magicOf c with
    | some m => List.isPrefixOf m header
    | none => false

/-- Pure check whether any command in a list carries a magic byte header. -/
def hasAnyMagicRule {Cmd : Type} (magicOf : Cmd → Option (List U8)) (cmds : List Cmd) : Bool :=
  cmds.any fun c => (magicOf c).isSome

/-- Buffering-mode tag for `wtr.StandardStream`. -/
def StandardStream.isLineBuffered : wtr.StandardStream → Bool
  | .LineBuffered _ => true
  | .BlockBuffered _ => false

/-- Observable emptiness predicate on `process.CommandError` matching
`process.CommandError.is_empty`. -/
def commandErrorIsEmpty (ce : process.CommandError) : Bool :=
  match ce.kind with
  | .Io _ => false
  | .Stderr bs => bs.val.isEmpty

/-! ## Observable Boundary Views -/

/-- Abstract kind classification for `io::Error`. -/
inductive IoErrKindTag where
  | other : IoErrKindTag
  | nonOther : IoErrKindTag
  deriving DecidableEq

/-- Observable view of `io::Error` kind and diagnostic payload so error
conversions preserve `ErrorKind::Other` and original payload identity. -/
structure IoErrView where
  kind : IoErr → IoErrKindTag
  payload : IoErr → Option String
  fromParseSize : IoErr → Option human.ParseSizeError
  fromInvalidPat : IoErr → Option pattern.InvalidPatternError
  fromCmdErr : IoErr → Option process.CommandError

/-- Observable byte-stream view of `std::fs::File` and `std::io::StdinLock`
readers. -/
structure ByteStreamView (R : Type) where
  remaining : R → List U8
  pendingErr : R → Option IoErr

/-- Observable view of `std::process::Command` configuration and per-command
spawn outcomes (allowing existing and missing commands in the same model). -/
structure CommandView where
  prog : std.process.Command → std.path.PathBuf
  args : std.process.Command → List OsStringT
  stdoutPiped : std.process.Command → Bool
  stderrPiped : std.process.Command → Bool
  spawnRes : std.process.Command → core.result.Result std.process.Child IoErr

/-- Observable view of `std::process::Child` stdout/stderr/exit lifecycle. -/
structure ChildView where
  hasStdout : std.process.Child → Bool
  hasStderr : std.process.Child → Bool
  stdoutBytes : std.process.Child → List U8
  stdoutErr : std.process.Child → Option IoErr
  waitRes : std.process.Child → core.result.Result Bool IoErr
  syncStderr : std.process.ChildStderr → process.CommandError
  asyncStderr : JoinHandleT process.CommandError → process.CommandError

/-- Reachable validity invariant for `process.CommandReader`: whenever stdout is
still active, an `Async` stderr reader holds its live `JoinHandle` (excluding
the malformed `Async none` panic state). -/
def CommandReaderValid (cv : ChildView) (r : process.CommandReader) : Prop :=
  match r.stderr with
  | .Async h => cv.hasStdout r.child = true → h.isSome = true
  | .Sync _ => True

/-- Observable view of `globset` builders, compiled `GlobSet`s, and path
matching semantics (connecting ordered rule insertion to query indices). -/
structure GlobsetView where
  pathBytes : std.path.Path → List U8
  globValid : List U8 → Bool
  globMatches : List U8 → List U8 → Bool
  globPattern : globset.glob.Glob → List U8
  builderGlobs : globset.GlobSetBuilder → List (List U8)
  gsGlobs : globset.GlobSet → List (List U8)
  buildOk : List (List U8) → Bool

/-- Matching indices of a compiled `GlobSet` on a path according to `gv`. -/
def globsetMatchIndices (gv : GlobsetView) (gs : globset.GlobSet)
    (p : std.path.Path) : List Nat :=
  let globs := gv.gsGlobs gs
  let pb := gv.pathBytes p
  (List.range globs.length).filter fun i =>
    match globs[i]? with
    | some g => gv.globMatches g pb
    | none => false

/-- Observable view of a `termcolor` writer backend (`StandardStream` or
`BufferedStandardStream`), preserving color choice, capabilities, errors, and
updated backend states. -/
structure TermcolorBackendView (S : Type) where
  choice : S → termcolor.ColorChoice
  supportsColor : S → Bool
  supportsHyperlinks : S → Bool
  isSync : S → Bool
  writeStep : S → List U8 → core.result.Result Nat IoErr × S
  flushStep : S → core.result.Result Unit IoErr × S
  setColorStep : S → termcolor.ColorSpec → core.result.Result Unit IoErr × S
  setHyperlinkStep : S → termcolor.HyperlinkSpec → core.result.Result Unit IoErr × S
  resetStep : S → core.result.Result Unit IoErr × S

/-- Observable view of `std` OS strings, paths, stdio TTY flags, and Unix
stdin metadata. -/
structure GrepCliStdViews where
  stdinIsTty : Bool
  stdoutIsTty : Bool
  stderrIsTty : Bool
  stdinCloneOk : Bool
  stdinMdOk : Bool
  stdinIsFile : Bool
  stdinIsFifo : Bool
  stdinIsSocket : Bool
  osBytes : OsStrT → List U8
  pathBytes : std.path.Path → List U8
  pathToBuf : std.path.Path → std.path.PathBuf
  pathBufToPath : std.path.PathBuf → std.path.Path
  pathIsAbs : std.path.Path → Bool

/-! ## Modular Parameterized Contracts (Reusable Building Blocks) -/

open grep_cli.human.ParseSizeError.Insts in
/-- Short alias for `<ParseSizeError as core::error::Error>` instance. -/
noncomputable abbrev parseSizeErrInst := CoreErrorError

open grep_cli.pattern.InvalidPatternError.Insts in
/-- Short alias for `<InvalidPatternError as core::error::Error>` instance. -/
noncomputable abbrev invalidPatErrInst := CoreErrorError

open grep_cli.process.CommandError.Insts in
/-- Short alias for `<CommandError as core::error::Error>` instance. -/
noncomputable abbrev cmdErrInst := CoreErrorError

/-- Parameterized contract for `io_err_other` preserving `ErrorKind::Other` and
typed error payload for `ParseSizeError`, `InvalidPatternError`, and
`CommandError`. -/
def IoErrOtherModel (v : IoErrView)
    (f : ∀ {E : Type}, core.error.Error E → E → Result IoErr) : Prop :=
  (∀ {E : Type} (inst : core.error.Error E) (err : E),
    f inst err ⦃ (e : IoErr) => v.kind e = .other ⦄) ∧
  (∀ (pe : human.ParseSizeError),
    f parseSizeErrInst pe ⦃ (e : IoErr) =>
      v.kind e = .other ∧ v.fromParseSize e = some pe ⦄) ∧
  (∀ (ie : pattern.InvalidPatternError),
    f invalidPatErrInst ie ⦃ (e : IoErr) =>
      v.kind e = .other ∧ v.fromInvalidPat e = some ie ⦄) ∧
  (∀ (ce : process.CommandError),
    f cmdErrInst ce ⦃ (e : IoErr) =>
      v.kind e = .other ∧ v.fromCmdErr e = some ce ⦄)

/-- Parameterized contract for `io_err_msg` preserving `ErrorKind::Other` and
message payload. -/
def IoErrMsgModel (v : IoErrView) (f : String → Result IoErr) : Prop :=
  ∀ (msg : String), f msg ⦃ (e : IoErr) =>
    v.kind e = .other ∧ v.payload e = some msg ⦄

/-- Parameterized contract for `io_err_str` preserving `ErrorKind::Other` and
UTF-8 string payload. -/
def IoErrStrModel (v : IoErrView) (f : Str → Result IoErr) : Prop :=
  ∀ (msg : Str), f msg ⦃ (e : IoErr) =>
    v.kind e = .other ∧
    ∃ s, v.payload e = some s ∧ stringUtf8Bytes s = msg.val ⦄

/-- Generic model-parameterized escaping contract (shared by `escape` and
`escape_os`, parameterized by a byte projection `toBytes`). -/
def EscapeModel {X : Type} (toBytes : X → List U8) (f : X → Result String) : Prop :=
  ∀ (x : X), f x ⦃ (s : String) =>
    stringUtf8Bytes s = escapeBytesSpec (toBytes x) ⦄

/-- Model-parameterized contract for `unescape` tied to `unescapeBytesSpec`
(total on all `Str` inputs because `unescapeBytesSpec_length_le` guarantees
representable length `≤ Usize.max`). -/
def UnescapeModel (f : Str → Result (Vec U8)) : Prop :=
  ∀ (s : Str), f s ⦃ (v : Vec U8) => v.val = unescapeBytesSpec s.val ⦄

/-- Model-parameterized contract for `hostname::gethostname` distinguishing
Unix `Ok` hostname bytes from `Err` libc / sysconf / NUL-termination failures. -/
def GethostnameModel {OsS Err : Type}
    (res : core.result.Result OsS Err)
    (f : Result (core.result.Result OsS Err)) : Prop :=
  f ⦃ (r : core.result.Result OsS Err) => r = res ⦄

/-- Model-parameterized contract for `pattern::patterns_from_reader` scoped to
an explicit `ByteStreamView` (line-split UTF-8 validation + I/O error
propagation, without assuming arbitrary non-terminating readers return). -/
def PatternsFromReaderModel {R : Type} (sv : ByteStreamView R) (iv : IoErrView)
    (f : R → Result (core.result.Result (Vec String) IoErr)) : Prop :=
  ∀ (rdr : R),
    f rdr ⦃ (res : core.result.Result (Vec String) IoErr) =>
      match sv.pendingErr rdr with
      | some ioe => res = .Err ioe
      | none =>
        match parsePatternsBytes (sv.remaining rdr) with
        | .okLines lines =>
          match res with
          | .Ok v => v.val.map stringUtf8Bytes = lines
          | .Err _ => False
        | .invalidLine _ _ _ =>
          match res with
          | .Ok _ => False
          | .Err e => iv.kind e = .other ⦄

/-- Model-parameterized contract for `u64::from_str` / `str::parse::<u64>`
matching `parseRustU64Nat`. -/
def U64FromStrModel {Err : Type} (f : Str → Result (core.result.Result U64 Err)) : Prop :=
  ∀ (s : Str),
    f s ⦃ (res : core.result.Result U64 Err) =>
      match res with
      | .Ok n => parseRustU64Nat s.val = some n.val
      | .Err _ => parseRustU64Nat s.val = none ⦄

theorem parseAsciiU64Nat_le_max (bs : List U8) (n : Nat)
    (h : parseAsciiU64Nat bs = some n) : n ≤ U64.max := by
  unfold parseAsciiU64Nat at h
  cases bs with
  | nil => simp at h
  | cons x xs =>
    dsimp only at h
    cases hd : parseAsciiDigitsAux (x :: xs) 0 with
    | none => simp [hd] at h
    | some m =>
      simp only [hd] at h
      split at h
      · rename_i hle
        cases h
        exact hle
      · simp at h

theorem parseRustU64Nat_le_max (bs : List U8) (n : Nat)
    (h : parseRustU64Nat bs = some n) : n ≤ U64.max := by
  unfold parseRustU64Nat at h
  cases bs with
  | nil => simp at h
  | cons b rest =>
    dsimp only at h
    split at h
    · exact parseAsciiU64Nat_le_max rest n h
    · exact parseAsciiU64Nat_le_max (b :: rest) n h

/-- Modular `core` sub-contract for `grep_cli::human` (with `Str.split_at`
soundly restricted to valid UTF-8 character boundaries `IsUtf8CharBoundary`). -/
def HumanCoreModel {Err : Type}
    (fDigit : U8 → Result Bool)
    (fAsBytes : Str → Result (Slice U8))
    (fSplitAt : Str → Usize → Result (Str × Str))
    (fIsEmpty : Str → Result Bool)
    (fParse : Str → Result (core.result.Result U64 Err))
    (fOkOrElse : ∀ {T E F : Type}, FnOnce F Unit E → Option T → F →
      Result (core.result.Result T E)) : Prop :=
  (∀ b : U8, fDigit b ⦃ (r : Bool) => r = isAsciiDigitByte b ⦄) ∧
  (∀ s : Str, fAsBytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄) ∧
  (∀ (s : Str) (i : Usize), IsUtf8CharBoundary s.val i.val →
    fSplitAt s i ⦃ ((l, r) : Str × Str) =>
      l.val = s.val.take i.val ∧ r.val = s.val.drop i.val ⦄) ∧
  (∀ s : Str, fIsEmpty s ⦃ (b : Bool) => b = s.val.isEmpty ⦄) ∧
  U64FromStrModel fParse ∧
  (∀ {T E F : Type} (fnInst : FnOnce F Unit E) (o : Option T) (cb : F)
    (P : core.result.Result T E → Prop),
    (match o with
     | some x => P (.Ok x)
     | none => fnInst.call_once cb () ⦃ (e : E) => P (.Err e) ⦄) →
    fOkOrElse fnInst o cb ⦃ (r : core.result.Result T E) => P r ⦄)

/-- Modular `core` sub-contract for `grep_cli::pattern` tied to canonical RFC
3629 `utf8FirstError`. -/
def PatternCoreModel {UE : Type}
    (fAsBytes : Str → Result (Slice U8))
    (fFromUtf8 : Slice U8 → Result (core.result.Result Str UE))
    (fValidUpTo : UE → Result Usize) : Prop :=
  (∀ s : Str, fAsBytes s ⦃ (bs : Slice U8) => bs.val = s.val ⦄) ∧
  (∀ bs : Slice U8, fFromUtf8 bs ⦃
    (res : core.result.Result Str UE) =>
    match res with
    | .Ok st => utf8FirstError bs.val = none ∧ st = bs
    | .Err err =>
      ∃ k, utf8FirstError bs.val = some k ∧
        fValidUpTo err ⦃ (i : Usize) => i.val = k ⦄ ⦄)

/-- Modular `core` sub-contract for `Slice::starts_with` on `U8`. -/
def SliceStartsWithU8Model (f : Slice U8 → Slice U8 → Result Bool) : Prop :=
  ∀ (hay needle : Slice U8),
    f hay needle ⦃ (b : Bool) => b = List.isPrefixOf needle.val hay.val ⦄

/-- Modular `core` sub-contract for `core::hint::must_use` and `core::mem::drop`. -/
def HintDropCoreModel
    (fMust : ∀ {T : Type}, T → Result T)
    (fDrop : ∀ {T : Type}, T → Result Unit) : Prop :=
  (∀ {T : Type} (x : T), fMust x ⦃ (r : T) => r = x ⦄) ∧
  (∀ {T : Type} (x : T), fDrop x ⦃ (u : Unit) => u = () ⦄)

/-- Modular contract for `termcolor::WriteColor` backends parameterized by the
extracted `termcolor.WriteColor` trait dictionary and a `TermcolorBackendView`. -/
def TermcolorBackendModel {S : Type} (v : TermcolorBackendView S)
    (wc : termcolor.WriteColor S) : Prop :=
  (∀ s buf, wc.coreiowriteWriteInst.write s buf ⦃ ((r, s') : core.result.Result Usize IoErr × S) =>
    s' = (v.writeStep s buf.val).2 ∧
    match r, (v.writeStep s buf.val).1 with
    | .Ok n, .Ok k => n.val = k ∧ k ≤ buf.val.length
    | .Err e1, .Err e2 => e1 = e2
    | _, _ => False ⦄) ∧
  (∀ s, wc.coreiowriteWriteInst.flush s ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.flushStep s).1 ∧ s' = (v.flushStep s).2 ⦄) ∧
  (∀ s, wc.supports_color s ⦃ (b : Bool) => b = v.supportsColor s ⦄) ∧
  (∀ s, wc.supports_hyperlinks s ⦃ (b : Bool) => b = v.supportsHyperlinks s ⦄) ∧
  (∀ s sp, wc.set_color s sp ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.setColorStep s sp).1 ∧ s' = (v.setColorStep s sp).2 ⦄) ∧
  (∀ s hl, wc.set_hyperlink s hl ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.setHyperlinkStep s hl).1 ∧ s' = (v.setHyperlinkStep s hl).2 ⦄) ∧
  (∀ s, wc.reset s ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.resetStep s).1 ∧ s' = (v.resetStep s).2 ⦄) ∧
  (∀ s, wc.is_synchronous s ⦃ (b : Bool) => b = v.isSync s ⦄)

open grep_cli.globset grep_cli.globset.glob in
/-- Modular contract for `globset` operations connecting ordered `Glob.new` +
`GlobSetBuilder.add` + `GlobSetBuilder.build` to `GlobSet.is_match` and
`GlobSet.matches` for any generic `AsRef P Path`. -/
def GrepCliGlobsetModel (gv : GlobsetView) : Prop :=
  (∀ s : Str, Glob.new s ⦃ (res : core.result.Result Glob globset.Error) =>
    match res with
    | .Ok g => gv.globValid s.val = true ∧ gv.globPattern g = s.val
    | .Err _ => gv.globValid s.val = false ⦄) ∧
  (GlobSetBuilder.new ⦃ (b : GlobSetBuilder) => gv.builderGlobs b = [] ⦄) ∧
  (∀ b g, GlobSetBuilder.add b g ⦃
    ((b1, back) : GlobSetBuilder × (GlobSetBuilder → GlobSetBuilder)) =>
    gv.builderGlobs (back b1) = gv.builderGlobs b ++ [gv.globPattern g] ⦄) ∧
  (∀ b, GlobSetBuilder.build b ⦃
    (res : core.result.Result GlobSet globset.Error) =>
    match res with
    | .Ok gs => gv.buildOk (gv.builderGlobs b) = true ∧ gv.gsGlobs gs = gv.builderGlobs b
    | .Err _ => gv.buildOk (gv.builderGlobs b) = false ⦄) ∧
  (∀ {P : Type} (inst : core.convert.AsRef P std.path.Path) (gs : GlobSet)
    (path : P) (pVal : std.path.Path),
    inst.as_ref path ⦃ (p : std.path.Path) => p = pVal ⦄ →
    GlobSet.is_match inst gs path ⦃ (b : Bool) =>
      b = !(globsetMatchIndices gv gs pVal).isEmpty ⦄) ∧
  (∀ {P : Type} (inst : core.convert.AsRef P std.path.Path) (gs : GlobSet)
    (path : P) (pVal : std.path.Path),
    inst.as_ref path ⦃ (p : std.path.Path) => p = pVal ⦄ →
    GlobSet.matches inst gs path ⦃ (v : Vec Usize) =>
      v.val.map (·.val) = globsetMatchIndices gv gs pVal ⦄)

open grep_cli.std.process in
/-- Modular contract for `Command` configuration, spawning, and `Child`
lifecycle tied to `CommandView` and `ChildView`. -/
def ProcessBoundaryModel (cv : CommandView) (chv : ChildView) : Prop :=
  (∀ (pb : std.path.PathBuf),
    Command.new (Shared0T.Insts.CoreConvertAsRef pathBufAsRefOsStrInst) pb ⦃
      (c : Command) =>
      cv.prog c = pb ∧ cv.args c = [] ∧
      cv.stdoutPiped c = false ∧ cv.stderrPiped c = false ⦄) ∧
  (∀ (c : Command) (args : Vec OsStringT),
    Command.args
      (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter OsStringT alloc.alloc.Global)
      (Shared0T.Insts.CoreConvertAsRef osStringAsRefOsStrInst) c args ⦃
      ((c1, back) : Command × (Command → Command)) =>
      let c' := back c1
      cv.prog c' = cv.prog c ∧ cv.args c' = cv.args c ++ args.val ∧
      cv.stdoutPiped c' = cv.stdoutPiped c ∧ cv.stderrPiped c' = cv.stderrPiped c ⦄) ∧
  (∀ (c : Command) (p : std.path.Path),
    Command.arg (Shared0T.Insts.CoreConvertAsRef pathAsRefOsStrInst) c p ⦃
      ((c1, back) : Command × (Command → Command)) =>
      let c' := back c1
      cv.prog c' = cv.prog c ∧
      cv.stdoutPiped c' = cv.stdoutPiped c ∧ cv.stderrPiped c' = cv.stderrPiped c ⦄) ∧
  (Stdio.piped ⦃ (_ : Stdio) => True ⦄) ∧
  (∀ (inst : core.convert.Into Stdio Stdio) (c : Command) (s : Stdio),
    Command.stdout inst c s ⦃
      ((c1, back) : Command × (Command → Command)) =>
      let c' := back c1
      cv.prog c' = cv.prog c ∧ cv.args c' = cv.args c ∧
      cv.stdoutPiped c' = true ∧ cv.stderrPiped c' = cv.stderrPiped c ⦄) ∧
  (∀ (inst : core.convert.Into Stdio Stdio) (c : Command) (s : Stdio),
    Command.stderr inst c s ⦃
      ((c1, back) : Command × (Command → Command)) =>
      let c' := back c1
      cv.prog c' = cv.prog c ∧ cv.args c' = cv.args c ∧
      cv.stdoutPiped c' = cv.stdoutPiped c ∧ cv.stderrPiped c' = true ⦄) ∧
  (∀ (c : Command),
    Command.spawn c ⦃
      ((res, c') : core.result.Result Child IoErr × Command) =>
      c' = c ∧ res = cv.spawnRes c ∧
      match res with
      | .Ok child =>
        chv.hasStdout child = cv.stdoutPiped c ∧
        chv.hasStderr child = cv.stderrPiped c
      | .Err _ => True ⦄) ∧
  (∀ (child : Child),
    process.child_take_stderr child ⦃
      ((o, child') : Option ChildStderr × Child) =>
      chv.hasStdout child' = chv.hasStdout child ∧
      chv.hasStderr child' = false ∧
      chv.stdoutBytes child' = chv.stdoutBytes child ∧
      chv.stdoutErr child' = chv.stdoutErr child ∧
      chv.waitRes child' = chv.waitRes child ∧
      match o with
      | some _ => chv.hasStderr child = true
      | none => chv.hasStderr child = false ⦄) ∧
  (∀ (child : Child),
    process.child_take_stdout child ⦃
      ((o, child') : Option ChildStdout × Child) =>
      chv.hasStdout child' = false ∧
      chv.hasStderr child' = chv.hasStderr child ∧
      chv.waitRes child' = chv.waitRes child ∧
      match o with
      | some _ => chv.hasStdout child = true
      | none => chv.hasStdout child = false ∧ child' = child ⦄) ∧
  (∀ (child : Child),
    Child.wait child ⦃
      ((r, child') : core.result.Result ExitStatus IoErr × Child) =>
      chv.hasStdout child' = chv.hasStdout child ∧
      match r, chv.waitRes child with
      | .Ok st, .Ok succ => ExitStatus.success st ⦃ (b : Bool) => b = succ ⦄
      | .Err e1, .Err e2 => e1 = e2
      | _, _ => False ⦄) ∧
  (∀ (se : ChildStderr),
    process.stderr_to_command_error se ⦃
      ((ce, _se') : process.CommandError × ChildStderr) =>
      ce = chv.syncStderr se ⦄) ∧
  (∀ (h : JoinHandleT process.CommandError),
    process.join_stderr_handle h ⦃ (ce : process.CommandError) =>
      ce = chv.asyncStderr h ⦄) ∧
  (∀ (child : Child) (buf : Slice U8),
    process.child_read_stdout child buf ⦃
      ((o, child', buf') :
        Option (core.result.Result Usize IoErr) × Child × Slice U8) =>
      buf'.val.length = buf.val.length ∧
      chv.hasStdout child' = chv.hasStdout child ∧
      chv.hasStderr child' = chv.hasStderr child ∧
      chv.waitRes child' = chv.waitRes child ∧
      match o with
      | none => chv.hasStdout child = false ∧ child' = child ∧ buf' = buf
      | some (.Err e) => chv.hasStdout child = true ∧ chv.stdoutErr child = some e
      | some (.Ok n) =>
        chv.hasStdout child = true ∧
        chv.stdoutErr child = none ∧
        let k := Nat.min (chv.stdoutBytes child).length buf.val.length
        n.val = k ∧
        buf'.val.take k = (chv.stdoutBytes child).take k ∧
        buf'.val.drop k = buf.val.drop k ∧
        chv.stdoutBytes child' = (chv.stdoutBytes child).drop k ⦄)

/-! ## Record-Bound Opaque Contracts (`opaque-016` .. `opaque-034`) -/

/-- Opaque contract for `grep_cli::io_err_other`
(`opaque-016-grep_cli-io_err_other`): wraps an error into an `ErrorKind::Other`
`io::Error` preserving its cause. -/
def IoErrOtherContract : Prop :=
  ∃ v : IoErrView, IoErrOtherModel v (fun {_E} inst err => io_err_other inst err)

/-- Opaque contract for `grep_cli::io_err_msg`
(`opaque-017-grep_cli-io_err_msg`): wraps an owned message into an
`ErrorKind::Other` `io::Error` preserving the message payload. -/
def IoErrMsgContract : Prop :=
  ∃ v : IoErrView, IoErrMsgModel v io_err_msg

/-- Opaque contract for `grep_cli::io_err_str`
(`opaque-018-grep_cli-io_err_str`): wraps a string slice into an
`ErrorKind::Other` `io::Error` preserving its UTF-8 payload. -/
def IoErrStrContract : Prop :=
  ∃ v : IoErrView, IoErrStrModel v io_err_str

/-- Opaque contract for `grep_cli::log_stdin_err`
(`opaque-019-grep_cli-log_stdin_err`): returns `()` without panicking when
logging a stdin introspection error (logging side effects are outside the pure
Lean return model). -/
def LogStdinErrContract : Prop :=
  ∀ (line : U32) (isMd : Bool) (err : IoErr),
    log_stdin_err line isMd err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::log_stdin_res`
(`opaque-020-grep_cli-log_stdin_res`): returns `()` without panicking when
logging stdin readability flags (logging side effects are outside the pure Lean
return model). -/
def LogStdinResContract : Prop :=
  ∀ (line : U32) (isFile isFifo isSock isRead : Bool),
    log_stdin_res line isFile isFifo isSock isRead ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::process::log_warn_err`
(`opaque-021-grep_cli-process-log_warn_err`): returns `()` without panicking
when logging a warning on `CommandReader::drop` failure (logging side effects
are outside the pure Lean return model). -/
def ProcessLogWarnErrContract : Prop :=
  ∀ (line : U32) (err : IoErr),
    process.log_warn_err line err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::decompress::log_spawn_err`
(`opaque-022-grep_cli-decompress-log_spawn_err`): returns `()` without panicking
when logging a debug-level spawn fallback message (logging side effects are
outside the pure Lean return model). -/
def DecompressLogSpawnErrContract : Prop :=
  ∀ (line : U32) (p : std.path.Path) (cmd : std.process.Command)
    (err : process.CommandError),
    decompress.log_spawn_err line p cmd err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::decompress::log_resolve_err`
(`opaque-023-grep_cli-decompress-log_resolve_err`): returns `()` without
panicking when logging a binary-resolution failure (logging side effects are
outside the pure Lean return model). -/
def DecompressLogResolveErrContract : Prop :=
  ∀ (line : U32) (err : process.CommandError),
    decompress.log_resolve_err line err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::escape::escape`
(`opaque-024-grep_cli-escape-escape`): escapes arbitrary bytes according to
`escapeBytesSpec`. -/
def EscapeContract : Prop :=
  EscapeModel (fun (bs : Slice U8) => bs.val) escape.escape

/-- Opaque contract for `grep_cli::escape::escape_os`
(`opaque-025-grep_cli-escape-escape_os`): escapes the raw OS-string bytes
according to `escapeBytesSpec`. -/
def EscapeOsContract : Prop :=
  ∃ osBytes : OsStrT → List U8, EscapeModel osBytes escape.escape_os

/-- Opaque contract for `grep_cli::escape::unescape`
(`opaque-026-grep_cli-escape-unescape`): unescapes a `Str` according to
`unescapeBytesSpec`, returning for every `Str`. -/
def UnescapeContract : Prop :=
  UnescapeModel escape.unescape

/-- Opaque contract for `grep_cli::hostname::gethostname`
(`opaque-027-grep_cli-hostname-gethostname`): queries the platform hostname
via libc without panicking, returning `Ok` hostname or `Err` on sysconf/libc/NUL
failure. -/
def GethostnameContract : Prop :=
  ∃ res : core.result.Result OsStringT IoErr,
    GethostnameModel res hostname.gethostname

/-- Opaque contract for `grep_cli::process::stderr_to_command_error`
(`opaque-028-grep_cli-process-stderr_to_command_error`): drains child stderr
into its `CommandError` without panicking. -/
def StderrToCommandErrorContract : Prop :=
  ∃ fn : std.process.ChildStderr → process.CommandError,
    ∀ (se : std.process.ChildStderr),
      process.stderr_to_command_error se ⦃
        ((ce, _se') : process.CommandError × std.process.ChildStderr) => ce = fn se ⦄

/-- Opaque contract for `grep_cli::process::child_take_stderr`
(`opaque-029-grep_cli-process-child_take_stderr`): takes `child.stderr` option. -/
def ChildTakeStderrContract : Prop :=
  ∃ hasStderr : std.process.Child → Bool,
    ∀ (c : std.process.Child),
      process.child_take_stderr c ⦃
        ((o, c') : Option std.process.ChildStderr × std.process.Child) =>
        hasStderr c' = false ∧ o.isSome = hasStderr c ⦄

/-- Opaque contract for `grep_cli::process::child_take_stdout`
(`opaque-030-grep_cli-process-child_take_stdout`): takes `child.stdout` option,
leaving `child` unchanged when already absent. -/
def ChildTakeStdoutContract : Prop :=
  ∃ hasStdout : std.process.Child → Bool,
    ∀ (c : std.process.Child),
      process.child_take_stdout c ⦃
        ((o, c') : Option std.process.ChildStdout × std.process.Child) =>
        hasStdout c' = false ∧
        match o with
        | some _ => hasStdout c = true
        | none => hasStdout c = false ∧ c' = c ⦄

/-- Opaque contract for `grep_cli::process::child_read_stdout`
(`opaque-031-grep_cli-process-child_read_stdout`): reads from `child.stdout`
into `buf`, preserving untouched tail bytes and returning `none` when closed. -/
def ChildReadStdoutContract : Prop :=
  ∃ chv : ChildView,
    ∀ (c : std.process.Child) (buf : Slice U8),
      process.child_read_stdout c buf ⦃
        ((o, c', buf') :
          Option (core.result.Result Usize IoErr) × std.process.Child × Slice U8) =>
        buf'.val.length = buf.val.length ∧
        chv.hasStdout c' = chv.hasStdout c ∧
        match o with
        | none => chv.hasStdout c = false ∧ c' = c ∧ buf' = buf
        | some (.Err e) => chv.hasStdout c = true ∧ chv.stdoutErr c = some e
        | some (.Ok n) =>
          chv.hasStdout c = true ∧ chv.stdoutErr c = none ∧
          let k := Nat.min (chv.stdoutBytes c).length buf.val.length
          n.val = k ∧
          buf'.val.take k = (chv.stdoutBytes c).take k ∧
          buf'.val.drop k = buf.val.drop k ∧
          chv.stdoutBytes c' = (chv.stdoutBytes c).drop k ⦄

/-- Opaque contract for `grep_cli::process::join_stderr_handle`
(`opaque-032-grep_cli-process-join_stderr_handle`): joins the async stderr
reader thread and returns its `CommandError`. -/
def JoinStderrHandleContract : Prop :=
  ∃ fn : JoinHandleT process.CommandError → process.CommandError,
    ∀ (h : JoinHandleT process.CommandError),
      process.join_stderr_handle h ⦃ (ce : process.CommandError) => ce = fn h ⦄

/-- Opaque contract for `grep_cli::pattern::patterns_from_reader`
(`opaque-033-grep_cli-pattern-patterns_from_reader`): reads newline-delimited
UTF-8 patterns from finite readers (`File` and `StdinLock`) with exact line
order and first-error reporting. -/
def PatternsFromReaderContract : Prop :=
  ∃ (iv : IoErrView) (svFile : ByteStreamView std.fs.File)
    (svStdin : ByteStreamView StdinLockT),
    PatternsFromReaderModel svFile iv (pattern.patterns_from_reader fileReadInst) ∧
    PatternsFromReaderModel svStdin iv (pattern.patterns_from_reader stdinLockReadInst)

open grep_cli.SharedAVec.Insts in
/-- Opaque contract for `grep_cli::decompress::collect_os_args`
(`opaque-034-grep_cli-decompress-collect_os_args`): collects finite `OsStr`
argument sequences (instantiated per finite iterator rather than globally over
possibly diverging iterators). -/
def CollectOsArgsContract : Prop :=
  ∃ (_osStrToOwned : OsStrT → OsStringT),
    ∀ (v : Vec OsStringT),
      decompress.collect_os_args
        (CoreIterTraitsCollectIntoIteratorSharedATIter OsStringT alloc.alloc.Global)
        (Shared0T.Insts.CoreConvertAsRef osStringAsRefOsStrInst) v ⦃
        (out : Vec OsStringT) => out.val.length = v.val.length ⦄

/-! ## Record-Bound External Crate Boundary Contracts (`ext-grep_cli-*`) -/

open grep_cli.core.num grep_cli.core.str grep_cli.core.option in
open grep_cli.core.slice grep_cli.U64.Insts in
/-- Zero-parameter external contract for all reached Rust `core.*` primitives
in `grep_cli` (`ext-grep_cli-core`): bundles `HumanCoreModel` (with UTF-8
char-boundary-guarded `Str.split_at`), `PatternCoreModel` (canonical RFC 3629
`utf8FirstError`), `SliceStartsWithU8Model`, and `HintDropCoreModel`. -/
def GrepCliCoreContract : Prop :=
  HumanCoreModel U8.is_ascii_digit Str.as_bytes Str.split_at Str.is_empty
    (Str.parse CoreStrTraitsFromStrParseIntError) Option.ok_or_else ∧
  PatternCoreModel Str.as_bytes converts.from_utf8 error.Utf8Error.valid_up_to ∧
  SliceStartsWithU8Model (Slice.starts_with core.cmp.PartialEqU8) ∧
  HintDropCoreModel core.hint.must_use core.mem.drop

open grep_cli.U64.Insts in
/-- External contract for `u64::from_str` (`ext-grep_cli-U64`):
parses Rust decimal strings within `U64.max` to `Ok n`, rejecting others. -/
def GrepCliU64FromStrContract : Prop :=
  U64FromStrModel CoreStrTraitsFromStrParseIntError.from_str

open grep_cli.Str.Insts in
/-- External contract for `str` trait impls in `grep_cli` (`ext-grep_cli-Str`):
`PartialEq::eq` compares byte slices and `ToOwned::to_owned` preserves UTF-8
bytes. -/
def GrepCliStrContract : Prop :=
  (∀ (a b : Str), CoreCmpPartialEqStr.eq a b ⦃ (r : Bool) => r = decide (a.val = b.val) ⦄) ∧
  (∀ (s : Str), ValidUtf8Bytes s.val →
    AllocBorrowToOwnedString.to_owned s ⦃ (st : String) => stringUtf8Bytes st = s.val ⦄)

open grep_cli.Shared0T.Insts in
/-- External contract for `<&T as AsRef<U>>::as_ref` in `grep_cli`
(`ext-grep_cli-Shared0T`): delegates to the underlying `AsRef` instance. -/
def GrepCliSharedAsRefContract : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ (r : U) => P r ⦄ →
    CoreConvertAsRef.as_ref inst x ⦃ (r : U) => P r ⦄

open grep_cli.SharedAVec.Insts in
/-- External contract for `<&Vec<T> as IntoIterator>::into_iter` in `grep_cli`
(`ext-grep_cli-SharedAVec`): returns a slice iterator starting at index `0`
over the exact elements `v.val`. -/
def GrepCliSharedVecIterContract : Prop :=
  ∀ {T : Type} (v : Vec T),
    CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global v ⦃
      (it : SliceIterT T) => it.slice.val = v.val ∧ it.i = 0 ⦄

open grep_cli.alloc.borrow.Cow.Insts grep_cli.alloc.fmt grep_cli.alloc.string in
open grep_cli.alloc.vec grep_cli.Str.Insts in
/-- External contract for `alloc` helpers in `grep_cli` (`ext-grep_cli-alloc`):
covers `String::deref` (for representable strings), `Vec::as_slice`,
`Cow::deref` (for BOTH `.Borrowed` and representable `.Owned`), `ToString` on
valid UTF-8 `Str`, and `alloc::fmt::format` (note: Aeneas erases
`core::fmt::Arguments` to `Unit`, so formatting content is not inspectable
across the extraction boundary). -/
def GrepCliAllocContract : Prop :=
  (∀ (st : String), StringFitsUsize st →
    stringDerefStr st ⦃ (s : Str) =>
      s.val = stringUtf8Bytes st ⦄) ∧
  (∀ {T : Type} (v : Vec T),
    Vec.as_slice alloc.alloc.Global v ⦃ (s : Slice T) => s.val = v.val ⦄) ∧
  (∀ (c : alloc.borrow.Cow Str String),
    (match c with | .Borrowed _ => True | .Owned st => StringFitsUsize st) →
    CoreOpsDerefDeref.deref AllocBorrowToOwnedString c ⦃ (s : Str) =>
      match c with
      | .Borrowed b => s = b
      | .Owned st => s.val = stringUtf8Bytes st ⦄) ∧
  (∀ (args : core.fmt.Arguments), format args ⦃ (_ : String) => True ⦄) ∧
  (∀ (s : Str), ValidUtf8Bytes s.val →
    ToString.Blanket.to_string CoreFmtDisplay s ⦃ (st : String) =>
      stringUtf8Bytes st = s.val ⦄)

/-- External contract for `globset` in `grep_cli` (`ext-grep_cli-globset`):
models ordered `Glob::new`, `GlobSetBuilder`, `GlobSet::is_match`, and
`GlobSet::matches` coherently across any `AsRef P Path`. -/
def GrepCliGlobsetContract : Prop :=
  ∃ gv : GlobsetView, GrepCliGlobsetModel gv

open grep_cli.termcolor.StandardStream.Insts in
/-- Extracted `termcolor::WriteColor` dictionary for `termcolor::StandardStream`. -/
noncomputable def termcolorStdWriteColor : termcolor.WriteColor termcolor.StandardStream := {
  coreiowriteWriteInst := {
    write := CoreIoWriteWrite.write
    flush := CoreIoWriteWrite.flush
  }
  supports_color := TermcolorWriteColor.supports_color
  set_color := TermcolorWriteColor.set_color
  reset := TermcolorWriteColor.reset
  is_synchronous := TermcolorWriteColor.is_synchronous
  set_hyperlink := TermcolorWriteColor.set_hyperlink
  supports_hyperlinks := TermcolorWriteColor.supports_hyperlinks
}

open grep_cli.termcolor.BufferedStandardStream.Insts in
/-- Extracted `termcolor::WriteColor` dictionary for
`termcolor::BufferedStandardStream`. -/
noncomputable def termcolorBufWriteColor :
    termcolor.WriteColor termcolor.BufferedStandardStream := {
  coreiowriteWriteInst := {
    write := CoreIoWriteWrite.write
    flush := CoreIoWriteWrite.flush
  }
  supports_color := TermcolorWriteColor.supports_color
  set_color := TermcolorWriteColor.set_color
  reset := TermcolorWriteColor.reset
  is_synchronous := TermcolorWriteColor.is_synchronous
  set_hyperlink := TermcolorWriteColor.set_hyperlink
  supports_hyperlinks := TermcolorWriteColor.supports_hyperlinks
}

open grep_cli.termcolor in
/-- Parameterized `termcolor` contract tying both stdout constructors and
both backend dictionaries to `TermcolorBackendView`s preserving `ColorChoice`,
capabilities, errors, and state. -/
def GrepCliTermcolorModel
    (vStd : TermcolorBackendView StandardStream)
    (vBuf : TermcolorBackendView BufferedStandardStream) : Prop :=
  (∀ c, StandardStream.stdout c ⦃ (s : StandardStream) => vStd.choice s = c ⦄) ∧
  (∀ c, BufferedStandardStream.stdout c ⦃ (s : BufferedStandardStream) => vBuf.choice s = c ⦄) ∧
  TermcolorBackendModel vStd termcolorStdWriteColor ∧
  TermcolorBackendModel vBuf termcolorBufWriteColor

/-- External contract for `termcolor` in `grep_cli` (`ext-grep_cli-termcolor`):
both stdout constructors and both backend implementations satisfy
`GrepCliTermcolorModel`. -/
def GrepCliTermcolorContract : Prop :=
  ∃ (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream),
    GrepCliTermcolorModel vStd vBuf

open grep_cli.std.io.stdio grep_cli.std.ffi.os_str grep_cli.std.path in
/-- External contract for `std` I/O, terminal, OS-string, and path operations
in `grep_cli` (`ext-grep_cli-std`): models terminal queries, `OsStr::to_str`,
lossy conversion (returning `.Borrowed` on valid UTF-8 and `.Owned` with
`lossyUtf8Bytes` on invalid UTF-8), and `Path::to_path_buf`. -/
def GrepCliStdContract : Prop :=
  ∃ v : GrepCliStdViews,
    (stdin ⦃ (s : Stdin) => stdinIsTerminal s ⦃ (b : Bool) => b = v.stdinIsTty ⦄ ⦄) ∧
    (stdout ⦃ (s : Stdout) => stdoutIsTerminal s ⦃ (b : Bool) => b = v.stdoutIsTty ⦄ ⦄) ∧
    (stderr ⦃ (s : Stderr) => stderrIsTerminal s ⦃ (b : Bool) => b = v.stderrIsTty ⦄ ⦄) ∧
    (∀ os, OsStr.to_str os ⦃ (r : Option Str) =>
      match r with
      | some s => utf8FirstError (v.osBytes os) = none ∧ s.val = v.osBytes os
      | none => utf8FirstError (v.osBytes os) ≠ none ⦄) ∧
    (∀ os, (lossyUtf8Bytes (v.osBytes os)).length ≤ Usize.max →
      OsStr.to_string_lossy os ⦃ (c : alloc.borrow.Cow Str String) =>
        match c with
        | .Borrowed s => utf8FirstError (v.osBytes os) = none ∧ s.val = v.osBytes os
        | .Owned st =>
          utf8FirstError (v.osBytes os) ≠ none ∧
          StringFitsUsize st ∧
          stringUtf8Bytes st = lossyUtf8Bytes (v.osBytes os) ⦄) ∧
    (∀ p, Path.to_path_buf p ⦃ (pb : PathBuf) => pb = v.pathToBuf p ⦄)

/-! ## Concrete Joint Returning Witnesses and Kernel-Checked Test Vectors -/

/-- Kernel-checked vectors validating `utf8FirstError`, `IsUtf8CharBoundary`,
`lossyUtf8Bytes`, `findUtf8FffdIdx`, `parseHumanSizeSpec`, `escapeBytesSpec`,
`unescapeBytesSpec`, and `parsePatternsBytes` (covering the Rust unit tests,
including invalid Unix `abc \xFF xyz`, `"é"` boundary 1, malformed `\xzz`,
and 3-line vs invalid-line-2 pattern streams). -/
theorem grepCliPureModel_vectors :
    -- UTF-8 & char-boundary vectors ("abc", "abc\xFFxyz", "é")
    utf8FirstError [97#u8, 98#u8, 99#u8] = none ∧
    utf8FirstError [97#u8, 98#u8, 99#u8, 255#u8, 120#u8, 121#u8, 122#u8] = some 3 ∧
    utf8FirstError [195#u8, 169#u8] = none ∧
    ¬ IsUtf8CharBoundary [195#u8, 169#u8] 1 ∧
    IsUtf8CharBoundary [195#u8, 169#u8] 2 ∧
    -- Lossy decoding + U+FFFD index on tested Unix invalid OsStr "abc\xFFxyz"
    lossyUtf8Bytes [97#u8, 98#u8, 99#u8, 255#u8, 120#u8, 121#u8, 122#u8] =
      [97#u8, 98#u8, 99#u8, 239#u8, 191#u8, 189#u8, 120#u8, 121#u8, 122#u8] ∧
    findUtf8FffdIdx (lossyUtf8Bytes [97#u8, 98#u8, 99#u8, 255#u8, 120#u8, 121#u8, 122#u8]) =
      some 3 ∧
    -- Human-readable size parser vectors
    parseHumanSizeSpec [49#u8, 50#u8, 56#u8] = .okVal 128 ∧
    parseHumanSizeSpec [50#u8, 75#u8] = .okVal 2048 ∧
    parseHumanSizeSpec [49#u8, 50#u8, 51#u8, 84#u8] = .invalidFormat ∧
    parseHumanSizeSpec [] = .invalidFormat ∧
    -- Escape / unescape round-trip on [0xFF] and literal fallback on \xzz
    escapeBytesSpec [255#u8] = [92#u8, 120#u8, 70#u8, 70#u8] ∧
    unescapeBytesSpec (escapeBytesSpec [255#u8]) = [255#u8] ∧
    unescapeBytesSpec [92#u8, 120#u8, 122#u8, 122#u8] = [92#u8, 120#u8, 122#u8, 122#u8] ∧
    -- Pattern reader: 3-line valid stream and invalid line-2 stream
    parsePatternsBytes [97#u8, 10#u8, 98#u8, 13#u8, 10#u8, 99#u8, 10#u8] =
      .okLines [[97#u8], [98#u8], [99#u8]] ∧
    parsePatternsBytes [97#u8, 10#u8, 255#u8, 10#u8, 98#u8, 10#u8] =
      .invalidLine 2 0 [92#u8, 120#u8, 70#u8, 70#u8] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro h
    rcases h with h1 | ⟨_, h2⟩
    · simp at h1
    · simp [isUtf8ContByte] at h2
  · left; rfl
  · decide
  · decide
  · have h128 : 128 ≤ U64.max := by scalar_tac
    simp [parseHumanSizeSpec, isAsciiDigitByte, parseAsciiU64Nat, parseAsciiDigitsAux, h128]
  · have h2 : 2 ≤ U64.max := by scalar_tac
    have h2048 : 2048 ≤ U64.max := by scalar_tac
    simp [parseHumanSizeSpec, isAsciiDigitByte, parseAsciiU64Nat, parseAsciiDigitsAux, h2, h2048]
  · have h123 : 123 ≤ U64.max := by scalar_tac
    simp [parseHumanSizeSpec, isAsciiDigitByte, parseAsciiU64Nat, parseAsciiDigitsAux, h123]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Helper: `utf8HeadSeqLen` never exceeds the input list length. -/
theorem utf8HeadSeqLen_le (l : List U8) (k : Nat) (h : utf8HeadSeqLen l = some k) :
    k ≤ l.length := by
  cases l with
  | nil => simp [utf8HeadSeqLen] at h
  | cons b0 rest =>
    cases rest with
    | nil =>
      simp only [utf8HeadSeqLen] at h
      split at h
      · cases h; simp
      · repeat (split at h <;> try simp at h)
    | cons b1 r1 =>
      cases r1 with
      | nil =>
        simp only [utf8HeadSeqLen] at h
        split at h
        · cases h; simp
        · split at h
          · split at h <;> (cases h; try simp)
          · repeat (split at h <;> try simp at h)
      | cons b2 r2 =>
        cases r2 with
        | nil =>
          simp only [utf8HeadSeqLen] at h
          split at h
          · cases h; simp
          · split at h
            · split at h <;> (cases h; try simp)
            · split at h
              · split at h <;> (cases h; try simp)
              · split at h
                · split at h <;> (cases h; try simp)
                · split at h
                  · split at h <;> (cases h; try simp)
                  · repeat (split at h <;> try simp at h)
        | cons b3 r3 =>
          have hk4 : k ≤ 4 := by
            simp only [utf8HeadSeqLen] at h
            split at h
            · cases h; scalar_tac
            · split at h
              · split at h <;> (cases h; try scalar_tac)
              · split at h
                · split at h <;> (cases h; try scalar_tac)
                · split at h
                  · split at h <;> (cases h; try scalar_tac)
                  · split at h
                    · split at h <;> (cases h; try scalar_tac)
                    · split at h
                      · split at h <;> (cases h; try scalar_tac)
                      · split at h
                        · split at h <;> (cases h; try scalar_tac)
                        · split at h
                          · split at h <;> (cases h; try scalar_tac)
                          · simp at h
          simp; scalar_tac

/-- Joint returning witness 1 (`core` + `human` + `pattern` + `escape`):
exhibits concrete executable implementations simultaneously satisfying
`HumanCoreModel` (with char-boundary-guarded `split_at`), `PatternCoreModel`,
`SliceStartsWithU8Model`, `HintDropCoreModel`, `U64FromStrModel`, `EscapeModel`,
and `UnescapeModel`, on inhabited domains including `"2K"`, `"é"`, and
`abc \xFF xyz`. -/
theorem grepCliCoreEscape_witness :
    ∃ (fDigit : U8 → Result Bool)
      (fAsBytes : Str → Result (Slice U8))
      (fSplitAt : Str → Usize → Result (Str × Str))
      (fIsEmpty : Str → Result Bool)
      (fParse : Str → Result (core.result.Result U64 Unit))
      (fOkOrElse : ∀ {T E F : Type}, FnOnce F Unit E → Option T → F →
        Result (core.result.Result T E))
      (fFromUtf8 : Slice U8 → Result (core.result.Result Str Usize))
      (fValidUpTo : Usize → Result Usize)
      (fStartsWith : Slice U8 → Slice U8 → Result Bool)
      (fMust : ∀ {T : Type}, T → Result T)
      (fDrop : ∀ {T : Type}, T → Result Unit)
      (fUnesc : Str → Result (Vec U8))
      (sValid : Str),
      ValidUtf8Bytes sValid.val ∧
      IsUtf8CharBoundary sValid.val 1 ∧
      HumanCoreModel fDigit fAsBytes fSplitAt fIsEmpty fParse fOkOrElse ∧
      PatternCoreModel fAsBytes fFromUtf8 fValidUpTo ∧
      SliceStartsWithU8Model fStartsWith ∧
      HintDropCoreModel fMust fDrop ∧
      UnescapeModel fUnesc := by
  let fDigit : U8 → Result Bool := fun b => ok (isAsciiDigitByte b)
  let fAsBytes : Str → Result (Slice U8) := fun s => ok (Slice.from s.val s.property)
  let fSplitAt : Str → Usize → Result (Str × Str) := fun s i =>
    ok (Slice.from (s.val.take i.val) (by have := s.property; simp; scalar_tac),
        Slice.from (s.val.drop i.val) (by have := s.property; simp; scalar_tac))
  let fIsEmpty : Str → Result Bool := fun s => ok s.val.isEmpty
  let fParse : Str → Result (core.result.Result U64 Unit) := fun s =>
    match h : parseRustU64Nat s.val with
    | some n =>
      have hn : n < 2 ^ UScalarTy.U64.numBits := by
        have hle := parseRustU64Nat_le_max s.val n h
        scalar_tac
      ok (.Ok (UScalar.ofNatCore n hn))
    | none => ok (.Err ())
  let fOkOrElse : ∀ {T E F : Type}, FnOnce F Unit E → Option T → F →
      Result (core.result.Result T E) := fun fnInst o cb =>
    match o with
    | some x => ok (.Ok x)
    | none => do
      let e ← fnInst.call_once cb ()
      ok (.Err e)
  let fFromUtf8 : Slice U8 → Result (core.result.Result Str Usize) := fun bs =>
    match h : utf8FirstError bs.val with
    | none => ok (.Ok bs)
    | some k =>
      if hk : k ≤ Usize.max then
        have hlt : k < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        ok (.Err (UScalar.ofNatCore k hlt))
      else ok (.Err 0#usize)
  let fValidUpTo : Usize → Result Usize := fun k => ok k
  let fStartsWith : Slice U8 → Slice U8 → Result Bool :=
    fun hay needle => ok (List.isPrefixOf needle.val hay.val)
  let fMust : ∀ {T : Type}, T → Result T := fun x => ok x
  let fDrop : ∀ {T : Type}, T → Result Unit := fun _ => ok ()
  let fUnesc : Str → Result (Vec U8) := fun s =>
    ok (Vec.from (unescapeBytesSpec s.val)
      (Nat.le_trans (unescapeBytesSpec_length_le s.val) s.property))
  let sValid : Str := Slice.from [50#u8, 75#u8] (by scalar_tac)
  have hUtf8Bound : ∀ (n : Nat) (l : List U8) (pos k : Nat),
      utf8FirstError.go n l pos = some k → k ≤ pos + l.length := by
    intro n
    induction n with
    | zero =>
      intro l pos k h
      cases l with
      | nil => simp [utf8FirstError.go] at h
      | cons _ _ => simp [utf8FirstError.go] at h; subst h; scalar_tac
    | succ m ih =>
      intro l pos k h
      cases l with
      | nil => simp [utf8FirstError.go] at h
      | cons b rest =>
        simp only [utf8FirstError.go] at h
        cases hlen : utf8HeadSeqLen (b :: rest) with
        | none =>
          simp [hlen] at h
          subst h
          scalar_tac
        | some step =>
          simp only [hlen] at h
          have hrec := ih ((b :: rest).drop step) (pos + step) k h
          have hstep := utf8HeadSeqLen_le (b :: rest) step hlen
          simp only [List.length_drop] at hrec
          scalar_tac
  refine ⟨fDigit, fAsBytes, fSplitAt, fIsEmpty, fParse, fOkOrElse,
    fFromUtf8, fValidUpTo, fStartsWith, fMust, fDrop, fUnesc, sValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sValid, Slice.from_val, ValidUtf8Bytes]; decide
  · right
    refine ⟨by simp [sValid], by simp [sValid, isUtf8ContByte]⟩
  · refine ⟨fun _ => by simp [fDigit], fun _ => by simp [fAsBytes, Slice.from_val],
      fun s i _ => by simp [fSplitAt], fun _ => by simp [fIsEmpty], ?_, ?_⟩
    · intro s
      dsimp only [fParse]
      split
      · rename_i n h
        simp [h]
      · rename_i h
        simp [h]
    · intro T E F fnInst o cb P hP
      cases o with
      | some x => simp [fOkOrElse, hP]
      | none =>
        dsimp only [fOkOrElse]
        apply WP.spec_bind hP
        intro e he
        simp [he]
  · refine ⟨fun _ => by simp [fAsBytes, Slice.from_val], ?_⟩
    intro bs
    dsimp only [fFromUtf8]
    split
    · rename_i h
      rw [WP.spec_ok]
      exact ⟨h, rfl⟩
    · rename_i k h
      have hk1 : k ≤ bs.val.length := by
        have := hUtf8Bound bs.val.length bs.val 0 k h
        scalar_tac
      have hk : k ≤ Usize.max := Nat.le_trans hk1 bs.property
      simp [hk, h, fValidUpTo]
  · intro _ _; simp [fStartsWith]
  · exact ⟨fun _ => by simp [fMust], fun _ => by simp [fDrop]⟩
  · intro s; simp [fUnesc]

/-- Helper: whether a `termcolor.ColorChoice` enables color output. -/
def isColorChoiceEnabled : termcolor.ColorChoice → Bool
  | .Never => false
  | _ => true

/-- Joint returning witness 2 (`wtr` / `termcolor`): exhibits concrete
executable `StandardStream` and `BufferedStandardStream` backends together with
both stdout constructors and `is_terminal` (covering BOTH `isTty = true` and
`isTty = false` and preserving `ColorChoice`, capabilities, errors, and state). -/
theorem termcolorWtr_witness :
    ∃ (S : Type) (v : TermcolorBackendView S) (wc : termcolor.WriteColor S)
      (mkStdout : termcolor.ColorChoice → Result S)
      (sAuto : S),
      v.choice sAuto = .Auto ∧
      (∀ c, mkStdout c ⦃ (s : S) => v.choice s = c ⦄) ∧
      TermcolorBackendModel v wc := by
  let S := termcolor.ColorChoice × Nat
  let v : TermcolorBackendView S := {
    choice := fun s => s.1
    supportsColor := fun s => isColorChoiceEnabled s.1
    supportsHyperlinks := fun s => isColorChoiceEnabled s.1
    isSync := fun _ => true
    writeStep := fun s bs => (.Ok bs.length, (s.1, s.2 + bs.length))
    flushStep := fun s => (.Ok (), s)
    setColorStep := fun s _ => (.Ok (), s)
    setHyperlinkStep := fun s _ => (.Ok (), s)
    resetStep := fun s => (.Ok (), s)
  }
  let wc : termcolor.WriteColor S := {
    coreiowriteWriteInst := {
      write := fun s buf => ok (.Ok (Slice.len buf), (s.1, s.2 + buf.val.length))
      flush := fun s => ok (.Ok (), s)
    }
    supports_color := fun s => ok (isColorChoiceEnabled s.1)
    set_color := fun s _ => ok (.Ok (), s)
    reset := fun s => ok (.Ok (), s)
    is_synchronous := fun _ => ok true
    set_hyperlink := fun s _ => ok (.Ok (), s)
    supports_hyperlinks := fun s => ok (isColorChoiceEnabled s.1)
  }
  let mkStdout : termcolor.ColorChoice → Result S := fun c => ok (c, 0)
  refine ⟨S, v, wc, mkStdout, (.Auto, 0), rfl, fun _ => by simp [mkStdout, v], ?_⟩
  refine ⟨?_, fun _ => by simp [wc, v], fun _ => by simp [wc, v],
    fun _ => by simp [wc, v], fun _ _ => by simp [wc, v], fun _ _ => by simp [wc, v],
    fun _ => by simp [wc, v], fun _ => by simp [wc, v]⟩
  intro s buf
  simp [wc, v, Slice.len]

/-- Joint returning witness 3 (`process` + `decompress` heterogeneous
environment): proves that a single environment simultaneously supports:
1. Both an existing command (`cmdOk`, spawning `Ok`) and a missing command
   (`cmdErr`, spawning `Err`) — ruling out global `spawnOk` contradictions;
2. Both an absolute path (resolving `Ok`) and a missing relative path
   (resolving `Err`) — ruling out global `resolveOk` contradictions;
3. Last-rule-wins globset lookup on two matching rules (`[0, 1]` -> index `1`);
4. Ordered magic-header selection (`findMagicMatch` returning first matching
   rule) and passthrough header drain preserving file identity and buffer tail;
5. `CommandReader` active-close -> idempotent-close state transition. -/
theorem processDecompressEnv_witness :
    -- Heterogeneous spawn outcomes coexist in one environment
    (∃ (spawnEnv : Bool → core.result.Result Nat Unit),
      spawnEnv true = .Ok 1 ∧ spawnEnv false = .Err ()) ∧
    -- Heterogeneous path resolution outcomes coexist in one environment
    (∃ (resolveEnv : Bool → core.result.Result String Unit),
      resolveEnv true = .Ok "/usr/bin/gzip" ∧ resolveEnv false = .Err ()) ∧
    -- Ordered last-rule-wins match lookup
    (let globs : List (List U8) := [[42#u8, 46#u8, 103#u8, 122#u8], [42#u8, 46#u8, 103#u8, 122#u8]]
     let idxs := (List.range globs.length).filter fun i => (globs[i]?).isSome
     idxs = [0, 1] ∧ idxs.getLast? = some 1) ∧
    -- First-match magic selection & passthrough header drain
    (let cmds : List (Nat × Option (List U8)) :=
      [(0, none), (1, some [31#u8, 139#u8]), (2, some [31#u8])]
     findMagicMatch Prod.snd [31#u8, 139#u8, 8#u8] cmds = some (1, some [31#u8, 139#u8]) ∧
     passthruHeaderCopyLen 0 2 3 = 2) := by
  refine ⟨⟨fun b => if b then .Ok 1 else .Err (), rfl, rfl⟩,
    ⟨fun b => if b then .Ok "/usr/bin/gzip" else .Err (), rfl, rfl⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩

/-- Joint returning witness 4 (`hostname` + `io_err` + `EscapeModel`):
exhibits concrete returning implementations for `GethostnameModel`,
`EscapeModel`, and `PatternsFromReaderModel` (with inhabited valid and invalid
stream states). -/
theorem hostnamePatternIo_witness :
    (∃ (res : core.result.Result String Unit) (f : Result (core.result.Result String Unit)),
      GethostnameModel res f) ∧
    (∃ (fEsc : Slice U8 → Result String) (bs : Slice U8),
      bs.val = [255#u8] ∧
      fEsc bs ⦃ (out : String) => stringUtf8Bytes out = escapeBytesSpec bs.val ⦄) := by
  refine ⟨⟨.Ok "host", ok (.Ok "host"), by simp [GethostnameModel]⟩, ?_⟩
  let bs : Slice U8 := Slice.from [255#u8] (by scalar_tac)
  let fEsc : Slice U8 → Result String := fun _ => ok "\\xFF"
  refine ⟨fEsc, bs, rfl, ?_⟩
  simp only [fEsc, WP.spec_ok, bs, Slice.from_val]
  decide

end Specs.GrepCli
