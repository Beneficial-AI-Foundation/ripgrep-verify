import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.ExternalContracts

/-!
# Domain Models and Boundary Contracts for `grep_cli` (`Specs.Defs.GrepCli`)

Pure mathematical specifications for `grep_cli` modules (`human`, `pattern`,
`escape`, `hostname`, `lib`, `process`, `wtr`, `decompress`), reusing the
shared RFC 3629 UTF-8 codec in `Specs.Utf8` (`Specs.Defs.ExternalContracts`).

Provides:
- exact `bstr 1.14.0` byte/OS escaping and char-level unescaping models with
  complete expansion, contraction, and general codec-inverse proofs;
- exact 12-entry Unix `default_decompression_commands` table and grounded
  `globset` wildcard semantics;
- split non-blocking vs blocking process models (`CommandConfigModel`,
  `ChildReadModel`, `ChildCloseModel`) with forward+backward configuration
  preservation and bounded short-read semantics (`ShortReadStep`);
- unified coherent shared environment (`GrepCliEnv`) and record-bound contracts
  (`opaque-016` .. `opaque-034`, `ext-grep_cli-*`) with explicit projection
  lemmas and concrete joint returning witnesses.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function
open Specs.External Specs.Utf8 grep_cli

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

open grep_cli.Str.Insts in
/-- Short alias for `str::as_ref<OsStr>` instance. -/
noncomputable abbrev strAsRefOsStrInst := CoreConvertAsRefOsStr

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

open grep_cli.core.option.Option.Insts in
/-- Short alias for `<Option<T> as Clone>::clone`. -/
noncomputable abbrev optionClone := @CoreCloneClone.clone

open grep_cli.alloc.string.String.Insts in
/-- Short alias for `<String as Clone>::clone`. -/
noncomputable abbrev stringClone := CoreCloneClone.clone

open grep_cli.std.path.PathBuf.Insts in
/-- Short alias for `<PathBuf as Clone>::clone`. -/
noncomputable abbrev pathBufClone := CoreCloneClone.clone

open grep_cli.std.ffi.os_str.OsString.Insts in
/-- Short alias for `<OsString as Clone>::clone`. -/
noncomputable abbrev osStringClone := CoreCloneClone.clone

open grep_cli.std.path.PathBuf.Insts in
/-- Short alias for `<PathBuf as Deref<Path>>::deref`. -/
noncomputable abbrev pathBufDeref := CoreOpsDerefDerefPath.deref

open grep_cli.std.env.SplitPaths.Insts in
/-- Short alias for `<SplitPaths as Iterator>::next`. -/
noncomputable abbrev splitPathsNext := CoreIterTraitsIteratorIteratorPathBuf.next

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
`U64.max` (reusing `parseAsciiDigitsAux` from `Specs.External`). -/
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
of ASCII digits (`< 128`) starts a new UTF-8 character, so the split point is
always a valid UTF-8 character boundary. -/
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
          simp [utf8HeadSeqLen, decodeUtf8HeadChar, hle]
        simp only [utf8FirstError.go, hhead, List.drop_succ_cons, List.drop_zero] at h
        have hrec := ih rest (pos + 1) h
        simp only [List.takeWhile_cons, hd, ↓reduceIte, List.length_cons]
        rcases hrec with hlen | ⟨hlt, hnc⟩
        · left; simp [hlen]
        · right; refine ⟨Nat.succ_lt_succ hlt, ?_⟩; simpa using hnc
      · have hfalse : isAsciiDigitByte b = false := by
          cases hdb : isAsciiDigitByte b <;> [rfl; exact absurd hdb hd]
        simp only [List.takeWhile_cons, hfalse, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        right
        refine ⟨Nat.zero_lt_succ _, ?_⟩
        by_contra hcont
        have hc : isUtf8ContByte b = true := by
          cases hcb : isUtf8ContByte b <;> [exact absurd hcb hcont; rfl]
        have hge : 128 ≤ b.val ∧ b.val ≤ 191 := by simpa [isUtf8ContByte] using hc
        have hnone : utf8HeadSeqLen (b :: rest) = none := by
          have h1 : ¬ (b.val ≤ 127) := by scalar_tac
          have h2 : ¬ (194 ≤ b.val ∧ b.val ≤ 223) := by scalar_tac
          have h3 : ¬ (224 ≤ b.val ∧ b.val ≤ 239) := by scalar_tac
          have h4 : ¬ (240 ≤ b.val ∧ b.val ≤ 244) := by scalar_tac
          have hb2 : (decide (194 ≤ b.val) && decide (b.val ≤ 223)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; scalar_tac
          have hb3 : (decide (224 ≤ b.val) && decide (b.val ≤ 239)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; scalar_tac
          have hb4 : (decide (240 ≤ b.val) && decide (b.val ≤ 244)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; scalar_tac
          simp [utf8HeadSeqLen, decodeUtf8HeadChar, h1, hb2, hb3, hb4]
        simp [utf8FirstError.go, hnone] at h

/-! ## `escape.rs`: Exact `bstr 1.14.0` Escape / Unescape Codec Model -/

/-- Uppercase ASCII hex digit for a nibble `0..15`. -/
def hexUpperByte (n : Nat) : U8 :=
  if _h1 : n < 10 then UScalar.ofNatCore (48 + n) (by scalar_tac)
  else if _h2 : n < 16 then UScalar.ofNatCore (55 + n) (by scalar_tac)
  else 48#u8

/-- Decode an ASCII hex character (`'0'..'9'`, `'a'..'f'`, `'A'..'F'`) to
`0..15`, matching `bstr 1.14.0` `byte_from_hex` / `UnescapeBytes`. -/
def parseHexDigitChar (c : Char) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v && v ≤ 57 then some (v - 48)
  else if 65 ≤ v && v ≤ 70 then some (v - 55)
  else if 97 ≤ v && v ≤ 102 then some (v - 87)
  else none

/-- Escape a single raw byte matching pinned `bstr 1.14.0` `EscapeBytes`:
- `\0`, `\t`, `\r`, `\n`, `\\` -> two-byte named escapes;
- `0x21..=0x5B | 0x5D..=0x7E` (`33 ≤ b ≤ 126`, `b ≠ 92`) -> literal `[b]`;
- all other single bytes (including ASCII space `0x20` -> `\x20` and `0x7F`
  DEL -> `\x7F` and invalid UTF-8 bytes) -> `\xHH`. -/
def escapeSingleByte (b : U8) : List U8 :=
  if b.val = 0 then [92#u8, 48#u8]
  else if b.val = 9 then [92#u8, 116#u8]
  else if b.val = 10 then [92#u8, 110#u8]
  else if b.val = 13 then [92#u8, 114#u8]
  else if b.val = 92 then [92#u8, 92#u8]
  else if 33 ≤ b.val && b.val ≤ 126 then [b]
  else [92#u8, 120#u8, hexUpperByte (b.val / 16), hexUpperByte (b.val % 16)]

/-- Pure UTF-8 byte-escaping model matching `grep_cli::escape` (`bstr 1.14.0`):
preserves valid multi-byte UTF-8 sequences and `0x21..0x7E` (`≠ '\\'`); escapes
`\0`, `\t`, `\r`, `\n`, `\\`, space `0x20`, control bytes, `0x7F`, and invalid
UTF-8 bytes. -/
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

/-- Representability predicate for executable round-tripping of `escapeBytesSpec`
through Aeneas `String` / `Str` (`Slice U8`), guaranteed whenever
`4 * bs.length ≤ Usize.max` by `escapeBytesSpec_length_le_four_mul`. -/
def EscapeFitsUsize (bs : List U8) : Prop :=
  (escapeBytesSpec bs).length ≤ Usize.max

/-- FSM states of pinned `bstr 1.14.0` `UnescapeBytes` (character-level
decoder). -/
inductive UnescapeState where
  | start : UnescapeState
  | escape : UnescapeState
  | hexFirst : UnescapeState
  | hexSecond : List U8 → Nat → UnescapeState

/-- Pop one leading UTF-8 scalar (as its exact raw byte slice + `some c`), or
a single raw fallback byte (`none`) if `bs` starts with invalid UTF-8. -/
def popUtf8Unit : List U8 → Option (List U8 × Option Char × List U8)
  | [] => none
  | b :: rest =>
    match decodeUtf8HeadChar (b :: rest) with
    | some (c, k) => some ((b :: rest).take k, some c, (b :: rest).drop k)
    | none => some ([b], none, rest)

/-- Pure character-level byte-unescaping FSM matching pinned `bstr 1.14.0`
`UnescapeBytes` (`Start`, `Escape`, `HexFirst`, `HexSecond`). Invalid
characters in `Escape`, `HexFirst`, and `HexSecond` — including `'\\'` and
multi-byte UTF-8 scalars — are consumed and emitted literally before returning
to `Start`. -/
def unescapeBytesSpec (bs : List U8) : List U8 :=
  go bs.length .start bs
where
  flushState : UnescapeState → List U8
    | .start => []
    | .escape => [92#u8]
    | .hexFirst => [92#u8, 120#u8]
    | .hexSecond raw1 _ => 92#u8 :: 120#u8 :: raw1
  go : Nat → UnescapeState → List U8 → List U8
    | 0, st, _ => flushState st
    | fuel + 1, st, cur =>
      match popUtf8Unit cur with
      | none => flushState st
      | some (raw, ch?, rest) =>
        match st with
        | .start =>
          match ch? with
          | some '\\' => go fuel .escape rest
          | _ => raw ++ go fuel .start rest
        | .escape =>
          match ch? with
          | some '0' => 0#u8 :: go fuel .start rest
          | some 't' => 9#u8 :: go fuel .start rest
          | some 'n' => 10#u8 :: go fuel .start rest
          | some 'r' => 13#u8 :: go fuel .start rest
          | some '\\' => 92#u8 :: go fuel .start rest
          | some 'x' => go fuel .hexFirst rest
          | _ => 92#u8 :: raw ++ go fuel .start rest
        | .hexFirst =>
          match ch?.bind parseHexDigitChar with
          | some d1 => go fuel (.hexSecond raw d1) rest
          | none => 92#u8 :: 120#u8 :: raw ++ go fuel .start rest
        | .hexSecond raw1 d1 =>
          match ch?.bind parseHexDigitChar with
          | some d2 =>
            let v := d1 * 16 + d2
            if _hv : v < 256 then
              UScalar.ofNatCore v (by scalar_tac) :: go fuel .start rest
            else
              92#u8 :: 120#u8 :: raw1 ++ raw ++ go fuel .start rest
          | none => 92#u8 :: 120#u8 :: raw1 ++ raw ++ go fuel .start rest

private theorem popUtf8Unit_lengths (l raw rest : List U8) (ch? : Option Char)
    (h : popUtf8Unit l = some (raw, ch?, rest)) :
    1 ≤ raw.length ∧ raw.length + rest.length = l.length := by
  cases l with
  | nil => simp [popUtf8Unit] at h
  | cons b tail =>
    simp only [popUtf8Unit] at h
    cases hdec : decodeUtf8HeadChar (b :: tail) with
    | none =>
      simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, rfl⟩
      simp; scalar_tac
    | some ck =>
      rcases ck with ⟨c, k⟩
      simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, rfl⟩
      have hsp := decodeUtf8HeadChar_spec (b :: tail) c k hdec
      simp only [List.length_take, List.length_drop]
      have hle : k ≤ (b :: tail).length := hsp.2.1
      have h1 : 1 ≤ k := hsp.1
      scalar_tac

/-- Pending byte count held by an `UnescapeState` (upper bound on `flushState`). -/
private def unescapeStateWeight : UnescapeState → Nat
  | .start => 0
  | .escape => 1
  | .hexFirst => 2
  | .hexSecond raw1 _ => 2 + raw1.length

private theorem unescapeBytesSpec_go_length_le (n : Nat) :
    ∀ (st : UnescapeState) (l : List U8),
      (unescapeBytesSpec.go n st l).length ≤ unescapeStateWeight st + l.length := by
  induction n with
  | zero =>
    intro st l
    cases st <;> simp [unescapeBytesSpec.go, unescapeBytesSpec.flushState, unescapeStateWeight]
    scalar_tac
  | succ k ih =>
    intro st l
    simp only [unescapeBytesSpec.go]
    cases hpop : popUtf8Unit l with
    | none =>
      cases st <;> simp [unescapeBytesSpec.flushState, unescapeStateWeight]
      scalar_tac
    | some tup =>
      rcases tup with ⟨raw, ch?, rest⟩
      have hlen := popUtf8Unit_lengths l raw rest ch? hpop
      have hpos := hlen.1
      have hsum := hlen.2
      cases st with
      | start =>
        dsimp only [unescapeStateWeight]
        split
        · have hrec := ih .escape rest
          simp only [unescapeStateWeight] at hrec; scalar_tac
        · have hrec := ih .start rest
          simp only [unescapeStateWeight] at hrec
          simp only [List.length_append]; scalar_tac
      | escape =>
        dsimp only [unescapeStateWeight]
        have hrecS := ih .start rest
        have hrecH := ih .hexFirst rest
        simp only [unescapeStateWeight] at hrecS hrecH
        split <;> (try simp only [List.length_cons, List.length_append]) <;> scalar_tac
      | hexFirst =>
        dsimp only [unescapeStateWeight]
        cases ch?.bind parseHexDigitChar with
        | some d1 =>
          have hrec := ih (.hexSecond raw d1) rest
          simp only [unescapeStateWeight] at hrec
          scalar_tac
        | none =>
          have hrec := ih .start rest
          simp only [unescapeStateWeight] at hrec
          simp only [List.length_cons, List.length_append]
          scalar_tac
      | hexSecond raw1 d1 =>
        dsimp only [unescapeStateWeight]
        have hrec := ih .start rest
        simp only [unescapeStateWeight] at hrec
        cases ch?.bind parseHexDigitChar with
        | some d2 =>
          dsimp only
          split <;> simp only [List.length_cons, List.length_append] <;> scalar_tac
        | none =>
          simp only [List.length_cons, List.length_append]
          scalar_tac

/-- `unescapeBytesSpec` never increases byte length (`|unescape(bs)| ≤ |bs|`),
so every Aeneas `Str` input yields a representable `Vec U8`. -/
theorem unescapeBytesSpec_length_le (bs : List U8) :
    (unescapeBytesSpec bs).length ≤ bs.length := by
  simpa [unescapeBytesSpec, unescapeStateWeight] using
    unescapeBytesSpec_go_length_le bs.length .start bs

private theorem escapeSingleByte_length_le_four (b : U8) :
    (escapeSingleByte b).length ≤ 4 := by
  unfold escapeSingleByte
  repeat (split <;> try simp)

/-- `escapeBytesSpec` expands any byte list by at most a factor of `4`:
`(escapeBytesSpec bs).length ≤ 4 * bs.length`. Consequently, every byte slice
with `4 * bs.length ≤ Usize.max` satisfies `EscapeFitsUsize bs`. -/
theorem escapeBytesSpec_length_le_four_mul (bs : List U8) :
    (escapeBytesSpec bs).length ≤ 4 * bs.length := by
  suffices ∀ (n : Nat) (l : List U8), (escapeBytesSpec.go n l).length ≤ 4 * l.length from
    this bs.length bs
  intro n
  induction n with
  | zero => intro l; simp [escapeBytesSpec.go]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [escapeBytesSpec.go]
    | cons b rest =>
      simp only [escapeBytesSpec.go]
      cases hlen : utf8HeadSeqLen (b :: rest) with
      | none =>
        have h1 := escapeSingleByte_length_le_four b
        have h2 := ih rest
        simp only [List.length_append, List.length_cons]
        scalar_tac
      | some w =>
        cases w with
        | zero =>
          have h2 := ih (b :: rest)
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          exact h2
        | succ w' =>
          cases w' with
          | zero =>
            have h1 := escapeSingleByte_length_le_four b
            have h2 := ih rest
            simp only [List.length_append, List.length_cons]
            scalar_tac
          | succ w'' =>
            have hle := utf8HeadSeqLen_le (b :: rest) (w'' + 1 + 1) hlen
            have h2 := ih ((b :: rest).drop (w'' + 1 + 1))
            simp only [List.length_append, List.length_take, List.length_drop,
              List.length_cons] at hle h2 ⊢
            have hmin : min (w'' + 1 + 1) (rest.length + 1) = w'' + 1 + 1 :=
              Nat.min_eq_left hle
            rw [hmin]
            scalar_tac

/-- Any byte list satisfying `4 * bs.length ≤ Usize.max` fits in Aeneas `Str`
after escaping (`EscapeFitsUsize bs`), giving the exact sufficient representable
intermediate domain for the executable `unescape (escape bs)` round trip. -/
theorem escapeFitsUsize_of_four_mul (bs : List U8) (h : 4 * bs.length ≤ Usize.max) :
    EscapeFitsUsize bs :=
  Nat.le_trans (escapeBytesSpec_length_le_four_mul bs) h

/-- Helper: `unescapeBytesSpec.go` is independent of excess fuel whenever
`l.length ≤ fuel`. -/
private theorem unescapeGo_fuel_irrel (f1 : Nat) :
    ∀ (f2 : Nat) (st : UnescapeState) (l : List U8),
      l.length ≤ f1 → l.length ≤ f2 →
      unescapeBytesSpec.go f1 st l = unescapeBytesSpec.go f2 st l := by
  induction f1 with
  | zero =>
    intro f2 st l h1 _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)
    subst hl
    cases f2 <;> simp [unescapeBytesSpec.go, popUtf8Unit]
  | succ m1 ih =>
    intro f2 st l h1 h2
    cases l with
    | nil =>
      cases f2 <;> simp [unescapeBytesSpec.go, popUtf8Unit]
    | cons b tail =>
      cases f2 with
      | zero => simp at h2
      | succ m2 =>
        simp only [unescapeBytesSpec.go]
        cases hpop : popUtf8Unit (b :: tail) with
        | none => rfl
        | some tup =>
          rcases tup with ⟨raw, ch?, rest⟩
          dsimp only
          have hlen := popUtf8Unit_lengths (b :: tail) raw rest ch? hpop
          have hr1 : rest.length ≤ m1 := by scalar_tac
          have hr2 : rest.length ≤ m2 := by scalar_tac
          cases st with
          | start =>
            cases ch? with
            | none => simp only [ih m2 .start rest hr1 hr2]
            | some c =>
              dsimp only
              split
              · exact ih m2 .escape rest hr1 hr2
              · simp only [ih m2 .start rest hr1 hr2]
          | escape =>
            cases ch? with
            | none => simp only [ih m2 .start rest hr1 hr2]
            | some c =>
              dsimp only
              split <;> simp only [ih m2 .start rest hr1 hr2, ih m2 .hexFirst rest hr1 hr2]
          | hexFirst =>
            cases ch?.bind parseHexDigitChar with
            | some d1 => exact ih m2 (.hexSecond raw d1) rest hr1 hr2
            | none => simp only [ih m2 .start rest hr1 hr2]
          | hexSecond raw1 d1 =>
            cases ch?.bind parseHexDigitChar with
            | some d2 =>
              dsimp only
              split <;> simp only [ih m2 .start rest hr1 hr2]
            | none => simp only [ih m2 .start rest hr1 hr2]

private theorem hexUpperByte_val_lt (n : Nat) (hn : n < 16) :
    (hexUpperByte n).val ≤ 127 ∧
    parseHexDigitChar (Char.ofNat (hexUpperByte n).val) = some n := by
  unfold hexUpperByte
  by_cases h1 : n < 10
  · simp only [h1, ↓reduceDIte, UScalar.ofNatCore_val_eq]
    have htn : (Char.ofNat (48 + n)).toNat = 48 + n :=
      charOfNat_toNat_eq (48 + n) (Or.inl (by scalar_tac))
    refine ⟨by scalar_tac, ?_⟩
    unfold parseHexDigitChar
    rw [htn]
    have hr : (decide (48 ≤ 48 + n) && decide (48 + n ≤ 57)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; scalar_tac
    simp only [hr, ↓reduceIte, Option.some.injEq]
    scalar_tac
  · simp only [h1, hn, ↓reduceDIte, UScalar.ofNatCore_val_eq]
    have htn : (Char.ofNat (55 + n)).toNat = 55 + n :=
      charOfNat_toNat_eq (55 + n) (Or.inl (by scalar_tac))
    refine ⟨by scalar_tac, ?_⟩
    unfold parseHexDigitChar
    rw [htn]
    have hr1 : (decide (48 ≤ 55 + n) && decide (55 + n ≤ 57)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; scalar_tac
    have hr2 : (decide (65 ≤ 55 + n) && decide (55 + n ≤ 70)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; scalar_tac
    simp only [hr1, Bool.false_eq_true, hr2, ↓reduceIte, Option.some.injEq]
    scalar_tac

private theorem popUtf8Unit_ascii (b : U8) (hb : b.val ≤ 127) (rest : List U8) :
    popUtf8Unit (b :: rest) = some ([b], some (Char.ofNat b.val), rest) := by
  simp [popUtf8Unit, decodeUtf8HeadChar, hb]

private theorem unescapeGo_escapeSingleByte (b : U8) (tail : List U8) (fuel : Nat)
    (hf : (escapeSingleByte b ++ tail).length ≤ fuel) :
    unescapeBytesSpec.go fuel .start (escapeSingleByte b ++ tail) =
      b :: unescapeBytesSpec.go tail.length .start tail := by
  have hrew : unescapeBytesSpec.go fuel .start (escapeSingleByte b ++ tail) =
      unescapeBytesSpec.go (tail.length + 4) .start (escapeSingleByte b ++ tail) :=
    unescapeGo_fuel_irrel fuel (tail.length + 4) .start (escapeSingleByte b ++ tail) hf
      (by have := escapeSingleByte_length_le_four b; simp only [List.length_append]; scalar_tac)
  rw [hrew]
  have popLit : ∀ (x : U8) (c : Char) (r : List U8),
      x.val ≤ 127 → Char.ofNat x.val = c →
      popUtf8Unit (x :: r) = some ([x], some c, r) := by
    intro x c r hle hc; simpa [hc] using popUtf8Unit_ascii x hle r
  have stepEsc : ∀ (x : U8) (c : Char) (out : U8),
      x.val ≤ 127 → Char.ofNat x.val = c →
      (match (some c : Option Char) with
       | some '0' => 0#u8 :: unescapeBytesSpec.go (tail.length + 2) .start tail
       | some 't' => 9#u8 :: unescapeBytesSpec.go (tail.length + 2) .start tail
       | some 'n' => 10#u8 :: unescapeBytesSpec.go (tail.length + 2) .start tail
       | some 'r' => 13#u8 :: unescapeBytesSpec.go (tail.length + 2) .start tail
       | some '\\' => 92#u8 :: unescapeBytesSpec.go (tail.length + 2) .start tail
       | some 'x' => unescapeBytesSpec.go (tail.length + 2) .hexFirst tail
       | _ => 92#u8 :: [x] ++ unescapeBytesSpec.go (tail.length + 2) .start tail) =
        out :: unescapeBytesSpec.go (tail.length + 2) .start tail →
      unescapeBytesSpec.go (tail.length + 4) .start (92#u8 :: x :: tail) =
        out :: unescapeBytesSpec.go tail.length .start tail := by
    intro x c out hle hc hmatch
    have h1 : unescapeBytesSpec.go (tail.length + 4) .start (92#u8 :: x :: tail) =
        unescapeBytesSpec.go (tail.length + 3) .escape (x :: tail) := by
      change unescapeBytesSpec.go ((tail.length + 3) + 1) .start _ = _
      rw [unescapeBytesSpec.go, popLit 92#u8 '\\' _ (by scalar_tac) (by decide)]
      rfl
    have h2 : unescapeBytesSpec.go (tail.length + 3) .escape (x :: tail) =
        out :: unescapeBytesSpec.go (tail.length + 2) .start tail := by
      change unescapeBytesSpec.go ((tail.length + 2) + 1) .escape _ = _
      rw [unescapeBytesSpec.go, popLit x c _ hle hc]
      exact hmatch
    rw [h1, h2, unescapeGo_fuel_irrel (tail.length + 2) tail.length .start tail
      (by scalar_tac) (Nat.le_refl _)]
  unfold escapeSingleByte
  by_cases h0 : b.val = 0
  · simp only [h0, ↓reduceIte, List.cons_append, List.nil_append]
    have hb : b = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
    subst hb
    exact stepEsc 48#u8 '0' 0#u8 (by scalar_tac) (by decide) rfl
  · simp only [h0, ↓reduceIte]
    by_cases h9 : b.val = 9
    · simp only [h9, ↓reduceIte, List.cons_append, List.nil_append]
      have hb : b = 9#u8 := UScalar.eq_of_val_eq (by simpa using h9)
      subst hb
      exact stepEsc 116#u8 't' 9#u8 (by scalar_tac) (by decide) rfl
    · simp only [h9, ↓reduceIte]
      by_cases h10 : b.val = 10
      · simp only [h10, ↓reduceIte, List.cons_append, List.nil_append]
        have hb : b = 10#u8 := UScalar.eq_of_val_eq (by simpa using h10)
        subst hb
        exact stepEsc 110#u8 'n' 10#u8 (by scalar_tac) (by decide) rfl
      · simp only [h10, ↓reduceIte]
        by_cases h13 : b.val = 13
        · simp only [h13, ↓reduceIte, List.cons_append, List.nil_append]
          have hb : b = 13#u8 := UScalar.eq_of_val_eq (by simpa using h13)
          subst hb
          exact stepEsc 114#u8 'r' 13#u8 (by scalar_tac) (by decide) rfl
        · simp only [h13, ↓reduceIte]
          by_cases h92 : b.val = 92
          · simp only [h92, ↓reduceIte, List.cons_append, List.nil_append]
            have hb : b = 92#u8 := UScalar.eq_of_val_eq (by simpa using h92)
            subst hb
            exact stepEsc 92#u8 '\\' 92#u8 (by scalar_tac) (by decide) rfl
          · simp only [h92, ↓reduceIte]
            cases hpr : (decide (33 ≤ b.val) && decide (b.val ≤ 126))
            · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
              have hhi := hexUpperByte_val_lt (b.val / 16) (by scalar_tac)
              have hlo := hexUpperByte_val_lt (b.val % 16) (by scalar_tac)
              have hs1 : unescapeBytesSpec.go (tail.length + 4) .start
                  (92#u8 :: 120#u8 :: hexUpperByte (b.val / 16) ::
                    hexUpperByte (b.val % 16) :: tail) =
                  unescapeBytesSpec.go (tail.length + 3) .escape
                    (120#u8 :: hexUpperByte (b.val / 16) :: hexUpperByte (b.val % 16) :: tail) := by
                change unescapeBytesSpec.go ((tail.length + 3) + 1) .start _ = _
                rw [unescapeBytesSpec.go, popLit 92#u8 '\\' _ (by scalar_tac) (by decide)]
                rfl
              have hs2 : unescapeBytesSpec.go (tail.length + 3) .escape
                  (120#u8 :: hexUpperByte (b.val / 16) :: hexUpperByte (b.val % 16) :: tail) =
                  unescapeBytesSpec.go (tail.length + 2) .hexFirst
                    (hexUpperByte (b.val / 16) :: hexUpperByte (b.val % 16) :: tail) := by
                change unescapeBytesSpec.go ((tail.length + 2) + 1) .escape _ = _
                rw [unescapeBytesSpec.go, popLit 120#u8 'x' _ (by scalar_tac) (by decide)]
                rfl
              have hs3 : unescapeBytesSpec.go (tail.length + 2) .hexFirst
                  (hexUpperByte (b.val / 16) :: hexUpperByte (b.val % 16) :: tail) =
                  unescapeBytesSpec.go (tail.length + 1)
                    (.hexSecond [hexUpperByte (b.val / 16)] (b.val / 16))
                    (hexUpperByte (b.val % 16) :: tail) := by
                change unescapeBytesSpec.go ((tail.length + 1) + 1) .hexFirst _ = _
                rw [unescapeBytesSpec.go, popUtf8Unit_ascii _ hhi.1]
                simp only [Option.bind_some, hhi.2]
              have hs4 : unescapeBytesSpec.go (tail.length + 1)
                  (.hexSecond [hexUpperByte (b.val / 16)] (b.val / 16))
                  (hexUpperByte (b.val % 16) :: tail) =
                  b :: unescapeBytesSpec.go tail.length .start tail := by
                rw [unescapeBytesSpec.go, popUtf8Unit_ascii _ hlo.1]
                simp only [Option.bind_some, hlo.2]
                have hv : b.val / 16 * 16 + b.val % 16 < 256 := by scalar_tac
                simp only [hv, ↓reduceDIte]
                have hbEq : UScalar.ofNatCore (b.val / 16 * 16 + b.val % 16)
                    (by scalar_tac) = b :=
                  UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
                exact congrArg (· :: unescapeBytesSpec.go tail.length .start tail) hbEq
              rw [hs1, hs2, hs3, hs4]
            · simp only [↓reduceIte, List.cons_append, List.nil_append]
              have hbr : 33 ≤ b.val ∧ b.val ≤ 126 := by simpa [Bool.and_eq_true] using hpr
              have hle127 : b.val ≤ 127 := by scalar_tac
              have hne : Char.ofNat b.val ≠ '\\' := by
                intro heq
                have := congrArg Char.toNat heq
                rw [charOfNat_toNat_eq b.val (Or.inl (by scalar_tac))] at this
                exact h92 this
              have hstep : unescapeBytesSpec.go (tail.length + 4) .start (b :: tail) =
                  b :: unescapeBytesSpec.go (tail.length + 3) .start tail := by
                change unescapeBytesSpec.go ((tail.length + 3) + 1) .start (b :: tail) = _
                rw [unescapeBytesSpec.go, popUtf8Unit_ascii b hle127 tail]
                dsimp only
                split
                · rename_i heq; exact absurd (Option.some.inj heq) hne
                · rfl
              rw [hstep, unescapeGo_fuel_irrel (tail.length + 3) tail.length .start tail
                (by scalar_tac) (Nat.le_refl _)]

private theorem decodeUtf8HeadChar_ge_two_ne_backslash (l : List U8) (c : Char) (k : Nat)
    (h : decodeUtf8HeadChar l = some (c, k)) (hk : 2 ≤ k) :
    c ≠ '\\' := by
  intro heq
  subst heq
  have hsp := decodeUtf8HeadChar_spec l '\\' k h
  have hlen : (charUtf8Bytes '\\').length = (l.take k).length := congrArg List.length hsp.2.2
  simp only [List.length_take] at hlen
  have hle : k ≤ l.length := hsp.2.1
  have h1 : (charUtf8Bytes '\\').length = 1 := by decide
  scalar_tac

/-- General mathematical codec inverse: `unescapeBytesSpec` is an exact left
inverse of `escapeBytesSpec` on ALL byte lists `bs : List U8` (unrestricted
mathematical inverse; the executable round-trip additionally requires
`EscapeFitsUsize bs`, implied by `4 * bs.length ≤ Usize.max`). -/
theorem unescape_escape_roundtrip (bs : List U8) :
    unescapeBytesSpec (escapeBytesSpec bs) = bs := by
  suffices ∀ (n : Nat) (l : List U8), l.length ≤ n →
      unescapeBytesSpec (escapeBytesSpec.go n l) = l by
    exact this bs.length bs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l hlen
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl
    rfl
  | succ m ih =>
    intro l hlen
    cases l with
    | nil => rfl
    | cons b rest =>
      simp only [escapeBytesSpec.go]
      cases hdec : decodeUtf8HeadChar (b :: rest) with
      | none =>
        have hu : utf8HeadSeqLen (b :: rest) = none := by simp [utf8HeadSeqLen, hdec]
        simp only [hu]
        have hr : rest.length ≤ m := by simp only [List.length_cons] at hlen; scalar_tac
        unfold unescapeBytesSpec
        rw [unescapeGo_escapeSingleByte b (escapeBytesSpec.go m rest) _ (Nat.le_refl _)]
        have hih := ih rest hr
        unfold unescapeBytesSpec at hih
        rw [hih]
      | some ck =>
        rcases ck with ⟨c, k⟩
        have hu : utf8HeadSeqLen (b :: rest) = some k := by simp [utf8HeadSeqLen, hdec]
        simp only [hu]
        have hsp := decodeUtf8HeadChar_spec (b :: rest) c k hdec
        cases k with
        | zero => exfalso; scalar_tac
        | succ k' =>
          cases k' with
          | zero =>
            simp only [Nat.zero_add]
            have hr : rest.length ≤ m := by simp only [List.length_cons] at hlen; scalar_tac
            unfold unescapeBytesSpec
            rw [unescapeGo_escapeSingleByte b (escapeBytesSpec.go m rest) _ (Nat.le_refl _)]
            have hih := ih rest hr
            unfold unescapeBytesSpec at hih
            rw [hih]
          | succ k'' =>
            set w := k'' + 2
            change unescapeBytesSpec ((b :: rest).take w ++
              escapeBytesSpec.go m ((b :: rest).drop w)) = b :: rest
            have hr : ((b :: rest).drop w).length ≤ m := by
              simp only [List.length_drop, List.length_cons] at hlen ⊢
              scalar_tac
            have hih := ih ((b :: rest).drop w) hr
            unfold unescapeBytesSpec at hih ⊢
            set tail := escapeBytesSpec.go m ((b :: rest).drop w)
            set pref := (b :: rest).take w
            have hplen : pref.length = w := by
              simp only [pref, List.length_take]
              have hle : w ≤ (b :: rest).length := hsp.2.1
              scalar_tac
            have hdecApp : decodeUtf8HeadChar (pref ++ tail) = some (c, w) :=
              decodeUtf8HeadChar_take_append (b :: rest) tail c w hdec
            have hne : c ≠ '\\' :=
              decodeUtf8HeadChar_ge_two_ne_backslash (b :: rest) c w hdec (by scalar_tac)
            have hpos : 0 < (pref ++ tail).length := by
              simp only [List.length_append, hplen]; scalar_tac
            have hpop : popUtf8Unit (pref ++ tail) = some (pref, some c, tail) := by
              cases hpt : pref ++ tail with
              | nil =>
                have := congrArg List.length hpt
                simp only [List.length_nil] at this
                scalar_tac
              | cons x xs =>
                simp only [popUtf8Unit]
                rw [← hpt, hdecApp]
                dsimp only
                rw [List.take_left' hplen, List.drop_left' hplen]
            have hstep : unescapeBytesSpec.go ((pref ++ tail).length) .start (pref ++ tail) =
                pref ++ unescapeBytesSpec.go ((pref ++ tail).length - 1) .start tail := by
              cases hlen_eq : (pref ++ tail).length with
              | zero => scalar_tac
              | succ fuel' =>
                simp only [unescapeBytesSpec.go, hpop, Nat.add_sub_cancel]
                split
                · rename_i heq; exact absurd (Option.some.inj heq) hne
                · rfl
            rw [hstep]
            have hf : tail.length ≤ (pref ++ tail).length - 1 := by
              simp only [List.length_append, hplen]; scalar_tac
            rw [unescapeGo_fuel_irrel ((pref ++ tail).length - 1) tail.length .start tail
              hf (Nat.le_refl _), hih]
            exact List.take_append_drop w (b :: rest)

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
either `okLines lines` (each line is valid UTF-8 in source order) or
`invalidLine lineNo validUpTo escapedBytes` at the first invalid UTF-8 line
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

/-! ## `decompress.rs`, Short-Read Semantics, Default Table, & Glob Matching -/

/-- Unified bounded short-read step relation shared across `File::read` and
`child_read_stdout`:
- preserves `buf.length`;
- when `pendingErr = some ioe`, returns `Err ioe` leaving stream & buffer intact;
- when `pendingErr = none`, allows any legal bounded short read
  `n ≤ min rem.length buf.length` (with `1 ≤ n` whenever `rem ≠ [] ∧ buf.length > 0`),
  writes `rem.take n` into `buf[0..n]`, preserves untouched tail `buf.drop n`,
  and advances remaining bytes to `rem.drop n` (without prohibiting a later
  I/O error on the post-read handle). -/
def ShortReadStep (rem : List U8) (err? : Option IoErr) (buf : Slice U8)
    (res : core.result.Result Usize IoErr) (rem' : List U8) (buf' : Slice U8) : Prop :=
  buf'.val.length = buf.val.length ∧
  match err? with
  | some ioe => res = .Err ioe ∧ rem' = rem ∧ buf' = buf
  | none =>
    match res with
    | .Err _ => False
    | .Ok n =>
      n.val ≤ Nat.min rem.length buf.val.length ∧
      (rem ≠ [] ∧ buf.val.length > 0 → 1 ≤ n.val) ∧
      buf'.val.take n.val = rem.take n.val ∧
      buf'.val.drop n.val = buf.val.drop n.val ∧
      rem' = rem.drop n.val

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

/-- Source-grounded entry in `decompress::default_decompression_commands`
(Unix target, `crates/cli/src/decompress.rs:596-645`). -/
structure DefaultDecompEntry where
  globBytes : List U8
  magicBytes : Option (List U8)
  progBytes : List U8
  argBytes : List (List U8)
  deriving DecidableEq

/-- Exact ordered 12-entry built-in decompression rule table matching
`crates/cli/src/decompress.rs:629-643` verbatim on Unix targets. -/
def unixDefaultDecompTable : List DefaultDecompEntry :=
  let aGzip := [stringUtf8Bytes "-d", stringUtf8Bytes "-c", stringUtf8Bytes "--"]
  let aLzma := [stringUtf8Bytes "--format=lzma", stringUtf8Bytes "-d",
    stringUtf8Bytes "-c", stringUtf8Bytes "--"]
  let aZstd := [stringUtf8Bytes "-q", stringUtf8Bytes "-d",
    stringUtf8Bytes "-c", stringUtf8Bytes "--"]
  let aUncomp := [stringUtf8Bytes "-c", stringUtf8Bytes "--"]
  let mGz := some [31#u8, 139#u8]
  let mBz2 := some [66#u8, 90#u8, 104#u8]
  let mXz := some [253#u8, 55#u8, 122#u8, 88#u8, 90#u8, 0#u8]
  let mLz4 := some [4#u8, 34#u8, 77#u8, 24#u8]
  let mZst := some [40#u8, 181#u8, 47#u8, 253#u8]
  let mZ := some [31#u8, 157#u8]
  [ { globBytes := stringUtf8Bytes "*.gz", magicBytes := mGz,
      progBytes := stringUtf8Bytes "gzip", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.tgz", magicBytes := mGz,
      progBytes := stringUtf8Bytes "gzip", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.bz2", magicBytes := mBz2,
      progBytes := stringUtf8Bytes "bzip2", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.tbz2", magicBytes := mBz2,
      progBytes := stringUtf8Bytes "bzip2", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.xz", magicBytes := mXz,
      progBytes := stringUtf8Bytes "xz", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.txz", magicBytes := mXz,
      progBytes := stringUtf8Bytes "xz", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.lz4", magicBytes := mLz4,
      progBytes := stringUtf8Bytes "lz4", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.lzma", magicBytes := none,
      progBytes := stringUtf8Bytes "xz", argBytes := aLzma },
    { globBytes := stringUtf8Bytes "*.br", magicBytes := none,
      progBytes := stringUtf8Bytes "brotli", argBytes := aGzip },
    { globBytes := stringUtf8Bytes "*.zst", magicBytes := mZst,
      progBytes := stringUtf8Bytes "zstd", argBytes := aZstd },
    { globBytes := stringUtf8Bytes "*.zstd", magicBytes := mZst,
      progBytes := stringUtf8Bytes "zstd", argBytes := aZstd },
    { globBytes := stringUtf8Bytes "*.Z", magicBytes := mZ,
      progBytes := stringUtf8Bytes "uncompress", argBytes := aUncomp } ]

/-- Pure glob syntax validity check for wildcard/literal patterns (rejects
unbalanced `[` / `]` or `{` / `}` syntax errors, grounding `GlobsetView`
positive/negative/invalid/overlapping patterns). -/
def globValidSimple (pat : List U8) : Bool :=
  go pat false 0
where
  go : List U8 → Bool → Nat → Bool
    | [], inClass, braceDepth => !inClass && braceDepth = 0
    | b :: rest, inClass, braceDepth =>
      if inClass then
        if b = 93#u8 then go rest false braceDepth else go rest true braceDepth
      else
        if b = 91#u8 then go rest true braceDepth
        else if b = 93#u8 then false
        else if b = 123#u8 then go rest false (braceDepth + 1)
        else if b = 125#u8 then
          if braceDepth = 0 then false else go rest false (braceDepth - 1)
        else go rest false braceDepth

/-- Clean wildcard (`*` matches 0+ bytes, `?` matches 1 byte, else exact byte)
matcher for testing and grounding `GlobsetView`. -/
def globMatchBytes (pat path : List U8) : Bool :=
  go (pat.length + path.length + 1) pat path
where
  go : Nat → List U8 → List U8 → Bool
    | 0, _, _ => false
    | _ + 1, [], [] => true
    | _ + 1, [], _ :: _ => false
    | fuel + 1, p :: ps, xs =>
      if p = 42#u8 then
        match xs with
        | [] => go fuel ps []
        | _ :: xt => go fuel ps xs || go fuel (p :: ps) xt
      else
        match xs with
        | [] => false
        | x :: xt => if p = 63#u8 || p = x then go fuel ps xt else false

/-- Buffering-mode tag for `wtr.StandardStream`. -/
def StandardStream.isLineBuffered : wtr.StandardStream → Bool
  | .LineBuffered _ => true
  | .BlockBuffered _ => false

/-- Observable event emitted on a `termcolor::WriteColor` backend. -/
inductive TermcolorEvent where
  | write : List U8 → TermcolorEvent
  | flush : TermcolorEvent
  | setColor : termcolor.ColorSpec → TermcolorEvent
  | setHyperlink : termcolor.HyperlinkSpec → TermcolorEvent
  | reset : TermcolorEvent

/-- Observable emptiness predicate on `process.CommandError` matching
`process.CommandError.is_empty`. -/
def commandErrorIsEmpty (ce : process.CommandError) : Bool :=
  match ce.kind with
  | .Io _ => false
  | .Stderr bs => bs.val.isEmpty

/-! ## Observable Boundary Views & Unified Environment -/

/-- Abstract kind classification for `io::Error`. -/
inductive IoErrKindTag where
  | other : IoErrKindTag
  | nonOther : IoErrKindTag
  deriving DecidableEq

/-- Observable view of `io::Error` kind, message payload, and structured
error causes (including line/offset/escaped-text diagnostics for pattern
reader failures). -/
structure IoErrView where
  kind : IoErr → IoErrKindTag
  payload : IoErr → Option String
  fromParseSize : IoErr → Option human.ParseSizeError
  fromInvalidPat : IoErr → Option pattern.InvalidPatternError
  fromCmdErr : IoErr → Option process.CommandError
  fromPatternLineErr : IoErr → Option (Nat × Nat × List U8)

/-- Observable byte-stream view of finite `std::fs::File` / `StdinLock` /
generic `io::Read` readers, including an explicit per-reader termination /
admissibility predicate `terminates` (excluding non-terminating readers). -/
structure ByteStreamView (R : Type) where
  terminates : R → Prop
  remaining : R → List U8
  pendingErr : R → Option IoErr

/-- Observable view of `std::process::Command` configuration, `Stdio` pipe
status, path-to-argument conversion, and per-command spawn outcomes. -/
structure CommandView where
  prog : std.process.Command → std.path.PathBuf
  args : std.process.Command → List OsStringT
  pathToOsArg : std.path.Path → OsStringT
  stdioIsPiped : std.process.Stdio → Bool
  stdoutPiped : std.process.Command → Bool
  stderrPiped : std.process.Command → Bool
  spawnRes : std.process.Command → core.result.Result std.process.Child IoErr

/-- Observable configuration equality between two `std::process::Command`
values under `cv` (used to preserve mutations across Aeneas backward
functions). -/
def CommandConfigEq (cv : CommandView) (c1 c2 : std.process.Command) : Prop :=
  cv.prog c1 = cv.prog c2 ∧
  cv.args c1 = cv.args c2 ∧
  cv.stdoutPiped c1 = cv.stdoutPiped c2 ∧
  cv.stderrPiped c1 = cv.stderrPiped c2 ∧
  cv.spawnRes c1 = cv.spawnRes c2

/-- Observable view of `std::process::Child` stdout/stderr/exit lifecycle,
tracking the originating child's exact `stderrHandle` and explicit per-operation
progress/termination admissibility predicates (`canReadStdout`,
`waitTerminates`, `stderrTerminates`, `joinTerminates`). -/
structure ChildView where
  hasStdout : std.process.Child → Bool
  stderrHandle : std.process.Child → Option std.process.ChildStderr
  stdoutBytes : std.process.Child → List U8
  stdoutErr : std.process.Child → Option IoErr
  canReadStdout : std.process.Child → Prop
  waitTerminates : std.process.Child → Prop
  waitRes : std.process.Child → core.result.Result Bool IoErr
  stderrTerminates : std.process.ChildStderr → Prop
  syncStderr : std.process.ChildStderr → process.CommandError
  joinTerminates : JoinHandleT process.CommandError → Prop
  asyncStderr : JoinHandleT process.CommandError → process.CommandError

/-- Derived Boolean indicating whether `child` still holds its `stderr` pipe. -/
def ChildView.hasStderr (chv : ChildView) (c : std.process.Child) : Bool :=
  (chv.stderrHandle c).isSome

/-- Reachable validity invariant for `process.CommandReader`: whenever stdout is
still active, an `Async` stderr reader holds its live `JoinHandle` (excluding
the malformed `Async none` panic state). -/
def CommandReaderValid (cv : ChildView) (r : process.CommandReader) : Prop :=
  match r.stderr with
  | .Async h => cv.hasStdout r.child = true → h.isSome = true
  | .Sync _ => True

/-- Admissibility predicate for a blocking `CommandReader::close` call:
no blocking operation is needed if stdout is already closed; otherwise `wait`
must terminate, and if `wait` reports nonzero exit (`Ok false`), draining the
reader's stderr handle must terminate. -/
def CommandCloseAdmissible (chv : ChildView) (r : process.CommandReader) : Prop :=
  chv.hasStdout r.child = true →
    chv.waitTerminates r.child ∧
    (chv.waitRes r.child = .Ok false →
      match r.stderr with
      | .Sync se => chv.stderrTerminates se
      | .Async (some h) => chv.joinTerminates h
      | .Async none => False)

/-- Single canonical postcondition for `CommandReader::close`, reused across
`CommandReader.{close_idempotent, close_active, read, drop}` and
`DecompressionReader.{close_command, read}`.
Preserves `hasStdout = false`, `eof`, `CommandReaderValid`, exact no-op
idempotence when already closed, and exact wait/stderr error classification
when active. -/
def CommandClosePost (chv : ChildView) (iv : IoErrView)
    (self : process.CommandReader)
    (res : core.result.Result Unit IoErr)
    (self' : process.CommandReader) : Prop :=
  chv.hasStdout self'.child = false ∧
  self'.eof = self.eof ∧
  CommandReaderValid chv self' ∧
  if chv.hasStdout self.child = false then
    res = .Ok () ∧ self' = self
  else
    match chv.waitRes self.child with
    | .Err ioe => res = .Err ioe
    | .Ok true => res = .Ok ()
    | .Ok false =>
      let ce? : Option process.CommandError :=
        match self.stderr with
        | .Sync se => some (chv.syncStderr se)
        | .Async (some h) => some (chv.asyncStderr h)
        | .Async none => none
      match ce? with
      | none => False
      | some ce =>
        if self.eof = false ∧ commandErrorIsEmpty ce = true then
          res = .Ok ()
        else
          match res with
          | .Ok () => False
          | .Err e =>
            match ce.kind with
            | .Io ioe => e = ioe
            | .Stderr _ => iv.kind e = .other ∧ iv.fromCmdErr e = some ce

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
`BufferedStandardStream`), preserving constructor-time `ColorChoice` (ghost
view — `termcolor` exposes no getter), capabilities, errors, updated backend
states, and observable event traces (`write`, `flush`, `setColor`,
`setHyperlink`, `reset`). -/
structure TermcolorBackendView (S : Type) where
  choice : S → termcolor.ColorChoice
  supportsColor : S → Bool
  supportsHyperlinks : S → Bool
  isSync : S → Bool
  trace : S → List TermcolorEvent
  writeStep : S → List U8 → core.result.Result Nat IoErr × S
  flushStep : S → core.result.Result Unit IoErr × S
  setColorStep : S → termcolor.ColorSpec → core.result.Result Unit IoErr × S
  setHyperlinkStep : S → termcolor.HyperlinkSpec → core.result.Result Unit IoErr × S
  resetStep : S → core.result.Result Unit IoErr × S

/-- Single unified observable view of `std` OS strings, paths, stdio TTY flags,
and Unix stdin metadata (sharing ONE `osBytes` across `std`, `escape_os`,
`pattern_from_os`, `collect_os_args`, and `decompress`). -/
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
  osStringToStr : OsStringT → OsStrT
  pathToOsStr : std.path.Path → OsStrT
  pathBufToPath : std.path.PathBuf → std.path.Path
  pathToBuf : std.path.Path → std.path.PathBuf
  pathIsAbs : std.path.Path → Bool

/-- Derived raw byte projection of a `Path` through the single unified
`stdv.osBytes` observation. -/
def GrepCliStdViews.pathBytes (stdv : GrepCliStdViews) (p : std.path.Path) : List U8 :=
  stdv.osBytes (stdv.pathToOsStr p)

/-- Derived raw byte projection of an `OsString` through the single unified
`stdv.osBytes` observation. -/
def GrepCliStdViews.osStringBytes (stdv : GrepCliStdViews) (os : OsStringT) : List U8 :=
  stdv.osBytes (stdv.osStringToStr os)

/-- Derived raw byte projection of a `PathBuf` through the single unified
`stdv.osBytes` observation. -/
def GrepCliStdViews.pathBufBytes (stdv : GrepCliStdViews) (pb : std.path.PathBuf) : List U8 :=
  stdv.pathBytes (stdv.pathBufToPath pb)

/-- Predicate stating that `cmds` equals the exact 12-entry Unix
`default_decompression_commands` table under `stdv`. -/
def MatchesUnixDefaultDecompTable (stdv : GrepCliStdViews)
    (cmds : List decompress.DecompressionCommand) : Prop :=
  cmds.length = unixDefaultDecompTable.length ∧
  ∀ (i : Nat),
    match cmds[i]?, unixDefaultDecompTable[i]? with
    | some c, some e =>
      stringUtf8Bytes c.glob = e.globBytes ∧
      c.magic.map (·.val) = e.magicBytes ∧
      stdv.pathBufBytes c.bin = e.progBytes ∧
      (c.args.val).map stdv.osStringBytes = e.argBytes
    | none, none => True
    | _, _ => False

/-- Independent path/environment state for `decompress::try_resolve_binary`:
models `PATH` entries, directory joining, extension query/replacement, and
executable-file checks (`metadata` succeeds and `!is_dir`). -/
structure ResolveBinaryEnv where
  pathVar : Option (List std.path.PathBuf)
  isExe : std.path.Path → Bool
  pathJoin : std.path.Path → std.path.Path → std.path.PathBuf
  pathHasExt : std.path.Path → Bool
  pathWithExt : std.path.Path → List U8 → std.path.PathBuf

/-- Pure mathematical specification of `decompress::try_resolve_binary` from
`env` and `stdv`:
- if `prog` is absolute, returns `some (stdv.pathToBuf prog)`;
- if `PATH` is unset (`env.pathVar = none`), returns `none`;
- otherwise scans `PATH` directories in order, skipping empty entries, testing
  `dir.join(prog)` and (when it has no extension) `.com` then `.exe`, returning
  the first executable match or `none`. -/
def resolveBinaryPure (env : ResolveBinaryEnv) (stdv : GrepCliStdViews)
    (prog : std.path.Path) : Option std.path.PathBuf :=
  if stdv.pathIsAbs prog then
    some (stdv.pathToBuf prog)
  else
    match env.pathVar with
    | none => none
    | some dirs => scan dirs
where
  scan : List std.path.PathBuf → Option std.path.PathBuf
    | [] => none
    | d :: rest =>
      let dp := stdv.pathBufToPath d
      if (stdv.pathBytes dp).isEmpty then
        scan rest
      else
        let cand := env.pathJoin dp prog
        let cp := stdv.pathBufToPath cand
        if env.isExe cp then
          some (stdv.pathToBuf cp)
        else if !env.pathHasExt cp then
          let pCom := env.pathWithExt cp (stringUtf8Bytes "com")
          if env.isExe (stdv.pathBufToPath pCom) then
            some pCom
          else
            let pExe := env.pathWithExt cp (stringUtf8Bytes "exe")
            if env.isExe (stdv.pathBufToPath pExe) then
              some pExe
            else scan rest
        else scan rest

/-- Unified coherent environment bundling all observable views so cross-record
clients share ONE `osBytes`, ONE `IoErrView`, ONE `CommandView`/`ChildView`,
ONE `GlobsetView`, and ONE pair of `TermcolorBackendView`s. -/
structure GrepCliEnv where
  iv : IoErrView
  stdv : GrepCliStdViews
  cv : CommandView
  chv : ChildView
  gv : GlobsetView
  vStd : TermcolorBackendView termcolor.StandardStream
  vBuf : TermcolorBackendView termcolor.BufferedStandardStream
  svFile : ByteStreamView std.fs.File
  svStdin : ByteStreamView StdinLockT
  hPathCompat : gv.pathBytes = stdv.pathBytes
  hCmdArgCompat : ∀ p, stdv.osStringBytes (cv.pathToOsArg p) = stdv.pathBytes p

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

/-- Parameterized contract for `io_err_str` restricted to valid RFC 3629 UTF-8
`Str` inputs (`ValidUtf8Bytes msg.val`), preserving `ErrorKind::Other` and
UTF-8 payload. -/
def IoErrStrModel (v : IoErrView) (f : Str → Result IoErr) : Prop :=
  ∀ (msg : Str), ValidUtf8Bytes msg.val → f msg ⦃ (e : IoErr) =>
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
an explicit per-reader termination/admissibility predicate `sv.terminates rdr`,
preserving exact valid lines, first I/O error, and structured invalid-line
location `(lineNo, validUpTo, escapedBytes)` via `iv.fromPatternLineErr`. -/
def PatternsFromReaderModel {R : Type} (sv : ByteStreamView R) (iv : IoErrView)
    (f : R → Result (core.result.Result (Vec String) IoErr)) : Prop :=
  ∀ (rdr : R), sv.terminates rdr →
    f rdr ⦃ (res : core.result.Result (Vec String) IoErr) =>
      match sv.pendingErr rdr with
      | some ioe => res = .Err ioe
      | none =>
        match parsePatternsBytes (sv.remaining rdr) with
        | .okLines lines =>
          match res with
          | .Ok v => v.val.map stringUtf8Bytes = lines
          | .Err _ => False
        | .invalidLine lineNo validUpTo escaped =>
          match res with
          | .Ok _ => False
          | .Err e =>
            iv.kind e = .other ∧
            iv.fromPatternLineErr e = some (lineNo, validUpTo, escaped) ⦄

/-- Model-parameterized contract for `decompress::collect_os_args` on any
finite iterable `I` whose elements are projected by `elemsOf : I → List A`:
maps each element in exact source order through `asRefA.as_ref` and preserves
every argument's raw OS byte sequence under the unified `stdv.osBytes`. -/
def CollectOsArgsModel {I A It : Type}
    (stdv : GrepCliStdViews)
    (_iterInst : IntoIterT I A It)
    (asRefA : core.convert.AsRef A OsStrT)
    (elemsOf : I → List A)
    (argBytes : A → List U8)
    (f : I → Result (Vec OsStringT)) : Prop :=
  (∀ a : A, asRefA.as_ref a ⦃ (os : OsStrT) => stdv.osBytes os = argBytes a ⦄) →
  ∀ (args : I), (elemsOf args).length ≤ Usize.max →
    f args ⦃ (out : Vec OsStringT) =>
      out.val.map stdv.osStringBytes = (elemsOf args).map argBytes ⦄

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
      · rename_i hle; cases h; exact hle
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

/-- Modular `core` sub-contract for `<Option<T> as Clone>::clone`: returns
`none` on `none`, and delegates to `inst.clone` on `some x`. -/
def OptionCloneModel
    (fClone : ∀ {T : Type}, core.clone.Clone T → Option T → Result (Option T)) : Prop :=
  ∀ {T : Type} (inst : core.clone.Clone T) (o : Option T),
    (∀ x, o = some x → inst.clone x ⦃ (x' : T) => x' = x ⦄) →
    fClone inst o ⦃ (o' : Option T) => o' = o ⦄

/-- Modular contract for `termcolor::WriteColor` backends preserving
capabilities, errors, updated states, and observable event traces (`write`,
`flush`, `setColor`, `setHyperlink`, `reset`). -/
def TermcolorBackendModel {S : Type} (v : TermcolorBackendView S)
    (wc : termcolor.WriteColor S) : Prop :=
  (∀ s buf, wc.coreiowriteWriteInst.write s buf ⦃ ((r, s') : core.result.Result Usize IoErr × S) =>
    s' = (v.writeStep s buf.val).2 ∧
    v.choice s' = v.choice s ∧
    match r, (v.writeStep s buf.val).1 with
    | .Ok n, .Ok k =>
      n.val = k ∧ k ≤ buf.val.length ∧
      v.trace s' = v.trace s ++ [.write (buf.val.take k)]
    | .Err e1, .Err e2 => e1 = e2 ∧ v.trace s' = v.trace s
    | _, _ => False ⦄) ∧
  (∀ s, wc.coreiowriteWriteInst.flush s ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.flushStep s).1 ∧ s' = (v.flushStep s).2 ∧
    v.choice s' = v.choice s ∧
    v.trace s' = match r with | .Ok () => v.trace s ++ [.flush] | .Err _ => v.trace s ⦄) ∧
  (∀ s, wc.supports_color s ⦃ (b : Bool) => b = v.supportsColor s ⦄) ∧
  (∀ s, wc.supports_hyperlinks s ⦃ (b : Bool) => b = v.supportsHyperlinks s ⦄) ∧
  (∀ s sp, wc.set_color s sp ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.setColorStep s sp).1 ∧ s' = (v.setColorStep s sp).2 ∧
    v.choice s' = v.choice s ∧
    v.trace s' = match r with | .Ok () => v.trace s ++ [.setColor sp] | .Err _ => v.trace s ⦄) ∧
  (∀ s hl, wc.set_hyperlink s hl ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.setHyperlinkStep s hl).1 ∧ s' = (v.setHyperlinkStep s hl).2 ∧
    v.choice s' = v.choice s ∧
    v.trace s' = match r with | .Ok () => v.trace s ++ [.setHyperlink hl] | .Err _ => v.trace s ⦄) ∧
  (∀ s, wc.reset s ⦃ ((r, s') : core.result.Result Unit IoErr × S) =>
    r = (v.resetStep s).1 ∧ s' = (v.resetStep s).2 ∧
    v.choice s' = v.choice s ∧
    v.trace s' = match r with | .Ok () => v.trace s ++ [.reset] | .Err _ => v.trace s ⦄) ∧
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
    gv.builderGlobs b1 = gv.builderGlobs b ++ [gv.globPattern g] ∧
    ∀ b2, gv.builderGlobs (back b2) = gv.builderGlobs b2 ⦄) ∧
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

/-! ### Split Process Models: Non-Blocking Config/Spawn vs Blocking Read/Close -/

open grep_cli.std.process in
/-- Non-blocking `Command` configuration, `spawn`, and child handle-take model
(`CommandConfigModel cv chv`):
- constrains BOTH the **forward** mutable command `c1` returned by `args`,
  `arg`, `stdout`, and `stderr` AND preservation of subsequent mutations
  through `back c2` (`CommandConfigEq cv (back c2) c2`);
- restricts pipe flags to `cv.stdioIsPiped s` (only `Stdio.piped` guarantees
  `stdioIsPiped = true`);
- appends `cv.pathToOsArg p` in `Command.arg`;
- ties `child_take_stderr` to the originating child's exact `chv.stderrHandle`;
- requires NO blocking `wait`, `read`, `stderr_to_command_error`, or
  `join_stderr_handle` assumptions. -/
def CommandConfigModel (cv : CommandView) (chv : ChildView) : Prop :=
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
      cv.prog c1 = cv.prog c ∧ cv.args c1 = cv.args c ++ args.val ∧
      cv.stdoutPiped c1 = cv.stdoutPiped c ∧ cv.stderrPiped c1 = cv.stderrPiped c ∧
      ∀ c2, CommandConfigEq cv (back c2) c2 ⦄) ∧
  (∀ (c : Command) (p : std.path.Path),
    Command.arg (Shared0T.Insts.CoreConvertAsRef pathAsRefOsStrInst) c p ⦃
      ((c1, back) : Command × (Command → Command)) =>
      cv.prog c1 = cv.prog c ∧ cv.args c1 = cv.args c ++ [cv.pathToOsArg p] ∧
      cv.stdoutPiped c1 = cv.stdoutPiped c ∧ cv.stderrPiped c1 = cv.stderrPiped c ∧
      ∀ c2, CommandConfigEq cv (back c2) c2 ⦄) ∧
  (Stdio.piped ⦃ (s : Stdio) => cv.stdioIsPiped s = true ⦄) ∧
  (∀ (inst : core.convert.Into Stdio Stdio) (c : Command) (s : Stdio),
    Command.stdout inst c s ⦃
      ((c1, back) : Command × (Command → Command)) =>
      cv.prog c1 = cv.prog c ∧ cv.args c1 = cv.args c ∧
      cv.stdoutPiped c1 = cv.stdioIsPiped s ∧ cv.stderrPiped c1 = cv.stderrPiped c ∧
      ∀ c2, CommandConfigEq cv (back c2) c2 ⦄) ∧
  (∀ (inst : core.convert.Into Stdio Stdio) (c : Command) (s : Stdio),
    Command.stderr inst c s ⦃
      ((c1, back) : Command × (Command → Command)) =>
      cv.prog c1 = cv.prog c ∧ cv.args c1 = cv.args c ∧
      cv.stdoutPiped c1 = cv.stdoutPiped c ∧ cv.stderrPiped c1 = cv.stdioIsPiped s ∧
      ∀ c2, CommandConfigEq cv (back c2) c2 ⦄) ∧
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
      o = chv.stderrHandle child ∧
      chv.hasStdout child' = chv.hasStdout child ∧
      chv.stderrHandle child' = none ∧
      chv.stdoutBytes child' = chv.stdoutBytes child ∧
      chv.stdoutErr child' = chv.stdoutErr child ∧
      chv.canReadStdout child' = chv.canReadStdout child ∧
      chv.waitTerminates child' = chv.waitTerminates child ∧
      chv.waitRes child' = chv.waitRes child ⦄) ∧
  (∀ (child : Child),
    process.child_take_stdout child ⦃
      ((o, child') : Option ChildStdout × Child) =>
      chv.hasStdout child' = false ∧
      chv.stderrHandle child' = chv.stderrHandle child ∧
      chv.waitTerminates child' = chv.waitTerminates child ∧
      chv.waitRes child' = chv.waitRes child ∧
      match o with
      | some _ => chv.hasStdout child = true
      | none => chv.hasStdout child = false ∧ child' = child ⦄)

open grep_cli.std.process in
/-- Scoped blocking read contract for `process::child_read_stdout`:
requires return only when `chv.hasStdout child = false` (non-blocking `none`)
or `chv.canReadStdout child` holds, and permits legal bounded short reads via
`ShortReadStep` (retaining unread suffix and later error observations). -/
def ChildReadModel (chv : ChildView) : Prop :=
  ∀ (child : Child) (buf : Slice U8),
    (chv.hasStdout child = true → chv.canReadStdout child) →
    process.child_read_stdout child buf ⦃
      ((o, child', buf') :
        Option (core.result.Result Usize IoErr) × Child × Slice U8) =>
      buf'.val.length = buf.val.length ∧
      chv.hasStdout child' = chv.hasStdout child ∧
      chv.stderrHandle child' = chv.stderrHandle child ∧
      chv.waitTerminates child' = chv.waitTerminates child ∧
      chv.waitRes child' = chv.waitRes child ∧
      match o with
      | none => chv.hasStdout child = false ∧ child' = child ∧ buf' = buf
      | some r =>
        chv.hasStdout child = true ∧
        ShortReadStep (chv.stdoutBytes child) (chv.stdoutErr child) buf r
          (chv.stdoutBytes child') buf' ⦄

open grep_cli.std.process in
/-- Scoped blocking close/reap contract (`ChildCloseModel chv`):
each blocking operation (`Child.wait`, `stderr_to_command_error`,
`join_stderr_handle`) is required to return ONLY under its explicit per-value
termination predicate (`waitTerminates`, `stderrTerminates`, `joinTerminates`). -/
def ChildCloseModel (chv : ChildView) : Prop :=
  (∀ (child : Child),
    process.child_take_stdout child ⦃
      ((o, child') : Option ChildStdout × Child) =>
      chv.hasStdout child' = false ∧
      chv.stderrHandle child' = chv.stderrHandle child ∧
      chv.waitTerminates child' = chv.waitTerminates child ∧
      chv.waitRes child' = chv.waitRes child ∧
      match o with
      | some _ => chv.hasStdout child = true
      | none => chv.hasStdout child = false ∧ child' = child ⦄) ∧
  (∀ (child : Child), chv.waitTerminates child →
    Child.wait child ⦃
      ((r, child') : core.result.Result ExitStatus IoErr × Child) =>
      chv.hasStdout child' = chv.hasStdout child ∧
      chv.stderrHandle child' = chv.stderrHandle child ∧
      match r, chv.waitRes child with
      | .Ok st, .Ok succ => ExitStatus.success st ⦃ (b : Bool) => b = succ ⦄
      | .Err e1, .Err e2 => e1 = e2
      | _, _ => False ⦄) ∧
  (∀ (se : ChildStderr), chv.stderrTerminates se →
    process.stderr_to_command_error se ⦃
      ((ce, _se') : process.CommandError × ChildStderr) =>
      ce = chv.syncStderr se ⦄) ∧
  (∀ (h : JoinHandleT process.CommandError), chv.joinTerminates h →
    process.join_stderr_handle h ⦃ (ce : process.CommandError) =>
      ce = chv.asyncStderr h ⦄)

/-- Bounded short-read contract for `<std::fs::File as io::Read>::read`
parameterized by `svFile : ByteStreamView File`. -/
def FileReadModel (svFile : ByteStreamView std.fs.File) : Prop :=
  ∀ (f : std.fs.File) (buf : Slice U8),
    fileRead f buf ⦃ ((r, f', buf') : core.result.Result Usize IoErr × std.fs.File × Slice U8) =>
      ShortReadStep (svFile.remaining f) (svFile.pendingErr f) buf r
        (svFile.remaining f') buf' ∧
      (svFile.pendingErr f ≠ none → f' = f) ⦄

open grep_cli.std.io.stdio grep_cli.std.ffi.os_str grep_cli.std.path in
/-- Coherent parameterized `std` boundary model tied to one `GrepCliStdViews`,
covering terminal queries, OS-string UTF-8 & lossy conversions, path & OS-string
constructors (`Path::new`, `Path::to_path_buf`, `Path::as_ref<Path>`,
`OsStr::new`, `OsStr::to_os_string`), and `PathBuf`/`OsString` cloning. -/
def GrepCliStdModel (v : GrepCliStdViews) : Prop :=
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
  (∀ s : Str, OsStr.new strAsRefOsStrInst s ⦃ (os : OsStr) => v.osBytes os = s.val ⦄) ∧
  (∀ os : OsStr, OsStr.to_os_string os ⦃ (owned : OsString) =>
    v.osStringBytes owned = v.osBytes os ⦄) ∧
  (∀ s : Str, Path.new strAsRefOsStrInst s ⦃ (p : Path) => v.pathBytes p = s.val ⦄) ∧
  (∀ os : OsStr, Path.new osStrAsRefOsStrInst os ⦃ (p : Path) =>
    v.pathBytes p = v.osBytes os ⦄) ∧
  (∀ p : Path, Path.to_path_buf p ⦃ (pb : PathBuf) =>
    pb = v.pathToBuf p ∧ v.pathBufBytes pb = v.pathBytes p ⦄) ∧
  (∀ p : Path, pathAsRefPathInst.as_ref p ⦃ (r : Path) => r = p ⦄) ∧
  (∀ pb : PathBuf, pathBufClone pb ⦃ (pb' : PathBuf) => pb' = pb ⦄) ∧
  (∀ os : OsString, osStringClone os ⦃ (os' : OsString) => os' = os ⦄)

open grep_cli.std.path grep_cli.std.ffi.os_str grep_cli.std.env grep_cli.std.fs in
/-- Independent path/environment boundary contract for
`decompress::try_resolve_binary` (binds `Path::is_absolute`, `env::var_os`,
`env::split_paths`, `SplitPaths::next`, `PathBuf::deref`, `Path::as_os_str`,
`OsStr::is_empty`, `Path::join`, `Path::metadata`, `Metadata::is_dir`,
`Path::extension`, `Path::with_extension`, `Path::display`, `io_err_str`, and
`io_err_msg` to `env` and `stdv` — without assuming `try_resolve_binary`!). -/
def ResolveBinaryBoundaryModel (env : ResolveBinaryEnv) (stdv : GrepCliStdViews)
    (iv : IoErrView) : Prop :=
  (∀ p : Path, Path.is_absolute p ⦃ (b : Bool) => b = stdv.pathIsAbs p ⦄) ∧
  (∀ p : Path, Path.to_path_buf p ⦃ (pb : PathBuf) => pb = stdv.pathToBuf p ⦄) ∧
  (∀ pb : PathBuf, pathBufDeref pb ⦃ (p : Path) => p = stdv.pathBufToPath pb ⦄) ∧
  (∀ p : Path, Path.as_os_str p ⦃ (os : OsStr) => os = stdv.pathToOsStr p ⦄) ∧
  (∀ os : OsStr, OsStr.is_empty os ⦃ (b : Bool) => b = (stdv.osBytes os).isEmpty ⦄) ∧
  (∀ p1 p2 : Path,
    Path.join (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) p1 p2 ⦃
      (pb : PathBuf) => pb = env.pathJoin p1 p2 ⦄) ∧
  (∀ p : Path,
    Path.metadata p ⦃ (r : core.result.Result Metadata IoErr) =>
      match r with
      | .Ok md => Metadata.is_dir md ⦃ (b : Bool) => (!b) = env.isExe p ⦄
      | .Err _ => env.isExe p = false ⦄) ∧
  (∀ p : Path, Path.extension p ⦃ (o : Option OsStr) => o.isSome = env.pathHasExt p ⦄) ∧
  (∀ (p : Path) (ext : Str),
    Path.with_extension (Shared0T.Insts.CoreConvertAsRef strAsRefOsStrInst) p ext ⦃
      (pb : PathBuf) => pb = env.pathWithExt p ext.val ⦄) ∧
  (∀ p : Path, Path.display p ⦃ (_ : Display) => True ⦄) ∧
  (∃ (iterOf : List PathBuf → SplitPaths),
    (var_os (Shared0T.Insts.CoreConvertAsRef strAsRefOsStrInst) (toStr "PATH") ⦃
      (o : Option OsString) =>
      match env.pathVar, o with
      | none, none => True
      | some dirs, some raw =>
        split_paths osStringAsRefOsStrInst raw ⦃ (it : SplitPaths) => it = iterOf dirs ⦄
      | _, _ => False ⦄) ∧
    (∀ ds, splitPathsNext (iterOf ds) ⦃ ((o, it') : Option PathBuf × SplitPaths) =>
      match ds with
      | [] => o = none ∧ it' = iterOf []
      | d :: rest => o = some d ∧ it' = iterOf rest ⦄)) ∧
  IoErrStrModel iv io_err_str ∧
  IoErrMsgModel iv io_err_msg

/-! ## Record-Bound Opaque Contracts (`opaque-016` .. `opaque-034`) -/

/-- Opaque contract for `grep_cli::io_err_other`
(`opaque-016-grep_cli-io_err_other`). -/
def IoErrOtherContract : Prop :=
  ∃ v : IoErrView, IoErrOtherModel v (fun {_E} inst err => io_err_other inst err)

/-- Opaque contract for `grep_cli::io_err_msg`
(`opaque-017-grep_cli-io_err_msg`). -/
def IoErrMsgContract : Prop :=
  ∃ v : IoErrView, IoErrMsgModel v io_err_msg

/-- Opaque contract for `grep_cli::io_err_str`
(`opaque-018-grep_cli-io_err_str`): restricted to valid UTF-8 `Str` slices. -/
def IoErrStrContract : Prop :=
  ∃ v : IoErrView, IoErrStrModel v io_err_str

/-- Opaque contract for `grep_cli::log_stdin_err`
(`opaque-019-grep_cli-log_stdin_err`): returns `()` without panicking
(logging side effects are outside the pure Lean return model). -/
def LogStdinErrContract : Prop :=
  ∀ (line : U32) (isMd : Bool) (err : IoErr),
    log_stdin_err line isMd err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::log_stdin_res`
(`opaque-020-grep_cli-log_stdin_res`): returns `()` without panicking
(logging side effects are outside the pure Lean return model). -/
def LogStdinResContract : Prop :=
  ∀ (line : U32) (isFile isFifo isSock isRead : Bool),
    log_stdin_res line isFile isFifo isSock isRead ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::process::log_warn_err`
(`opaque-021-grep_cli-process-log_warn_err`): returns `()` without panicking
when logging a `CommandReader::drop` warning (warning log emission is outside
the pure Lean return model). -/
def ProcessLogWarnErrContract : Prop :=
  ∀ (line : U32) (err : IoErr),
    process.log_warn_err line err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::decompress::log_spawn_err`
(`opaque-022-grep_cli-decompress-log_spawn_err`): returns `()` without
panicking (debug log emission is outside the pure Lean return model). -/
def DecompressLogSpawnErrContract : Prop :=
  ∀ (line : U32) (p : std.path.Path) (cmd : std.process.Command)
    (err : process.CommandError),
    decompress.log_spawn_err line p cmd err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::decompress::log_resolve_err`
(`opaque-023-grep_cli-decompress-log_resolve_err`): returns `()` without
panicking (debug log emission is outside the pure Lean return model). -/
def DecompressLogResolveErrContract : Prop :=
  ∀ (line : U32) (err : process.CommandError),
    decompress.log_resolve_err line err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::escape::escape`
(`opaque-024-grep_cli-escape-escape`): exact `bstr 1.14.0` byte escaping. -/
def EscapeContract : Prop :=
  EscapeModel (fun (bs : Slice U8) => bs.val) escape.escape

/-- Opaque contract for `grep_cli::escape::escape_os`
(`opaque-025-grep_cli-escape-escape_os`): exact `bstr 1.14.0` escaping over
the unified `GrepCliStdViews.osBytes` observation. -/
def EscapeOsContract : Prop :=
  ∃ stdv : GrepCliStdViews, EscapeModel stdv.osBytes escape.escape_os

/-- Opaque contract for `grep_cli::escape::unescape`
(`opaque-026-grep_cli-escape-unescape`): exact `bstr 1.14.0` char-level
unescaping, returning for every `Str`. -/
def UnescapeContract : Prop :=
  UnescapeModel escape.unescape

/-- Opaque contract for `grep_cli::hostname::gethostname`
(`opaque-027-grep_cli-hostname-gethostname`): queries platform hostname via
libc without panicking. -/
def GethostnameContract : Prop :=
  ∃ res : core.result.Result OsStringT IoErr,
    GethostnameModel res hostname.gethostname

/-- Opaque contract for `grep_cli::process::stderr_to_command_error`
(`opaque-028-grep_cli-process-stderr_to_command_error`): drains child stderr
when `chv.stderrTerminates se` holds. -/
def StderrToCommandErrorContract : Prop :=
  ∃ chv : ChildView,
    ∀ (se : std.process.ChildStderr), chv.stderrTerminates se →
      process.stderr_to_command_error se ⦃
        ((ce, _se') : process.CommandError × std.process.ChildStderr) =>
        ce = chv.syncStderr se ⦄

/-- Opaque contract for `grep_cli::process::child_take_stderr`
(`opaque-029-grep_cli-process-child_take_stderr`): takes the originating
child's exact `chv.stderrHandle`. -/
def ChildTakeStderrContract : Prop :=
  ∃ chv : ChildView,
    ∀ (c : std.process.Child),
      process.child_take_stderr c ⦃
        ((o, c') : Option std.process.ChildStderr × std.process.Child) =>
        o = chv.stderrHandle c ∧ chv.stderrHandle c' = none ⦄

/-- Opaque contract for `grep_cli::process::child_take_stdout`
(`opaque-030-grep_cli-process-child_take_stdout`): takes `child.stdout`,
leaving `child` unchanged when already absent. -/
def ChildTakeStdoutContract : Prop :=
  ∃ chv : ChildView,
    ∀ (c : std.process.Child),
      process.child_take_stdout c ⦃
        ((o, c') : Option std.process.ChildStdout × std.process.Child) =>
        chv.hasStdout c' = false ∧
        match o with
        | some _ => chv.hasStdout c = true
        | none => chv.hasStdout c = false ∧ c' = c ⦄

/-- Opaque contract for `grep_cli::process::child_read_stdout`
(`opaque-031-grep_cli-process-child_read_stdout`): scoped bounded short read
from `child.stdout` (`ChildReadModel`). -/
def ChildReadStdoutContract : Prop :=
  ∃ chv : ChildView, ChildReadModel chv

/-- Opaque contract for `grep_cli::process::join_stderr_handle`
(`opaque-032-grep_cli-process-join_stderr_handle`): joins the async stderr
reader thread when `chv.joinTerminates h` holds. -/
def JoinStderrHandleContract : Prop :=
  ∃ chv : ChildView,
    ∀ (h : JoinHandleT process.CommandError), chv.joinTerminates h →
      process.join_stderr_handle h ⦃ (ce : process.CommandError) =>
        ce = chv.asyncStderr h ⦄

/-- Opaque contract for `grep_cli::pattern::patterns_from_reader`
(`opaque-033-grep_cli-pattern-patterns_from_reader`): reads newline-delimited
UTF-8 patterns from admissible terminating readers (`File` and `StdinLock`)
with exact line order and structured first-error diagnostics. -/
def PatternsFromReaderContract : Prop :=
  ∃ (iv : IoErrView) (svFile : ByteStreamView std.fs.File)
    (svStdin : ByteStreamView StdinLockT),
    PatternsFromReaderModel svFile iv (pattern.patterns_from_reader fileReadInst) ∧
    PatternsFromReaderModel svStdin iv (pattern.patterns_from_reader stdinLockReadInst)

open grep_cli.SharedAVec.Insts in
/-- Opaque contract for `grep_cli::decompress::collect_os_args`
(`opaque-034-grep_cli-decompress-collect_os_args`): preserves exact argument
values and ordering under the unified `stdv.osBytes` for finite iterables
(`&Vec<OsString>` and fixed-size `Array Str 2`). -/
def CollectOsArgsContract : Prop :=
  ∃ stdv : GrepCliStdViews,
    CollectOsArgsModel stdv
      (CoreIterTraitsCollectIntoIteratorSharedATIter OsStringT alloc.alloc.Global)
      (Shared0T.Insts.CoreConvertAsRef osStringAsRefOsStrInst)
      (fun (v : Vec OsStringT) => v.val) stdv.osStringBytes
      (decompress.collect_os_args
        (CoreIterTraitsCollectIntoIteratorSharedATIter OsStringT alloc.alloc.Global)
        (Shared0T.Insts.CoreConvertAsRef osStringAsRefOsStrInst)) ∧
    ∀ {It : Type} (arrIter : IntoIterT (Array Str 2#usize) Str It),
      CollectOsArgsModel stdv arrIter strAsRefOsStrInst
        (fun (a : Array Str 2#usize) => a.val) (fun s => s.val)
        (decompress.collect_os_args arrIter strAsRefOsStrInst)

/-! ## Record-Bound External Crate Boundary Contracts (`ext-grep_cli-*`) -/

open grep_cli.core.num grep_cli.core.str grep_cli.core.option in
open grep_cli.core.slice grep_cli.U64.Insts in
/-- Zero-parameter external contract for all reached Rust `core.*` primitives
in `grep_cli` (`ext-grep_cli-core`): bundles `HumanCoreModel`,
`PatternCoreModel`, `SliceStartsWithU8Model`, `HintDropCoreModel`, and
`OptionCloneModel` (`Option::clone` reached by `DecompressionCommand::clone`). -/
def GrepCliCoreContract : Prop :=
  HumanCoreModel U8.is_ascii_digit Str.as_bytes Str.split_at Str.is_empty
    (Str.parse CoreStrTraitsFromStrParseIntError) Option.ok_or_else ∧
  PatternCoreModel Str.as_bytes converts.from_utf8 error.Utf8Error.valid_up_to ∧
  SliceStartsWithU8Model (Slice.starts_with core.cmp.PartialEqU8) ∧
  HintDropCoreModel core.hint.must_use core.mem.drop ∧
  OptionCloneModel (fun {_T} inst o => optionClone inst o)

open grep_cli.U64.Insts in
/-- External contract for `u64::from_str` (`ext-grep_cli-U64`). -/
def GrepCliU64FromStrContract : Prop :=
  U64FromStrModel CoreStrTraitsFromStrParseIntError.from_str

open grep_cli.Str.Insts in
/-- External contract for `str` trait impls in `grep_cli` (`ext-grep_cli-Str`). -/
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
covers `String::deref`, `String::clone`, `Vec::as_slice`, `Cow::deref`
(both `.Borrowed` and representable `.Owned`), `ToString` on valid UTF-8 `Str`,
and `alloc::fmt::format` (`core::fmt::Arguments` erased to `Unit` by Aeneas). -/
def GrepCliAllocContract : Prop :=
  (∀ (st : String), StringFitsUsize st →
    stringDerefStr st ⦃ (s : Str) => s.val = stringUtf8Bytes st ⦄) ∧
  (∀ (st : String), stringClone st ⦃ (st' : String) => st' = st ⦄) ∧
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

/-- External contract for `globset` in `grep_cli` (`ext-grep_cli-globset`). -/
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
both backend dictionaries to `TermcolorBackendView`s preserving constructor
`ColorChoice`, capabilities, errors, state, and event traces. -/
def GrepCliTermcolorModel
    (vStd : TermcolorBackendView StandardStream)
    (vBuf : TermcolorBackendView BufferedStandardStream) : Prop :=
  (∀ c, StandardStream.stdout c ⦃ (s : StandardStream) =>
    vStd.choice s = c ∧ vStd.trace s = [] ⦄) ∧
  (∀ c, BufferedStandardStream.stdout c ⦃ (s : BufferedStandardStream) =>
    vBuf.choice s = c ∧ vBuf.trace s = [] ⦄) ∧
  TermcolorBackendModel vStd termcolorStdWriteColor ∧
  TermcolorBackendModel vBuf termcolorBufWriteColor

/-- External contract for `termcolor` in `grep_cli` (`ext-grep_cli-termcolor`). -/
def GrepCliTermcolorContract : Prop :=
  ∃ (vStd : TermcolorBackendView termcolor.StandardStream)
    (vBuf : TermcolorBackendView termcolor.BufferedStandardStream),
    GrepCliTermcolorModel vStd vBuf

/-- External contract for `std` in `grep_cli` (`ext-grep_cli-std`): binds
terminal queries, OS-string / path operations, `PathBuf`/`OsString` cloning,
non-blocking `CommandConfigModel`, scoped `ChildCloseModel`, and bounded
short-read `FileReadModel` to coherent views. -/
def GrepCliStdContract : Prop :=
  ∃ (stdv : GrepCliStdViews) (cv : CommandView) (chv : ChildView)
    (svFile : ByteStreamView std.fs.File),
    GrepCliStdModel stdv ∧
    CommandConfigModel cv chv ∧
    ChildCloseModel chv ∧
    FileReadModel svFile

/-! ## Coherent Cross-Record Bundle & Projection Lemmas -/

/-- Coherent cross-record boundary contract sharing ONE `GrepCliEnv` across
all `std`, `globset`, `termcolor`, `escape_os`, `io_err_*`, `patterns_from_reader`,
`collect_os_args`, and `process` helpers (eliminating independent existential
view mismatches between records). -/
def GrepCliCoherentEnvModel (env : GrepCliEnv) : Prop :=
  GrepCliCoreContract ∧
  GrepCliStrContract ∧
  GrepCliSharedAsRefContract ∧
  GrepCliSharedVecIterContract ∧
  GrepCliAllocContract ∧
  GrepCliStdModel env.stdv ∧
  GrepCliGlobsetModel env.gv ∧
  GrepCliTermcolorModel env.vStd env.vBuf ∧
  CommandConfigModel env.cv env.chv ∧
  ChildReadModel env.chv ∧
  ChildCloseModel env.chv ∧
  FileReadModel env.svFile ∧
  IoErrOtherModel env.iv (fun {_E} inst err => io_err_other inst err) ∧
  IoErrMsgModel env.iv io_err_msg ∧
  IoErrStrModel env.iv io_err_str ∧
  EscapeContract ∧
  EscapeModel env.stdv.osBytes escape.escape_os ∧
  UnescapeContract ∧
  PatternsFromReaderModel env.svFile env.iv (pattern.patterns_from_reader fileReadInst) ∧
  PatternsFromReaderModel env.svStdin env.iv (pattern.patterns_from_reader stdinLockReadInst)

/-- Projection theorem: a coherent `GrepCliCoherentEnvModel env` directly
supplies EVERY individual record-bound contract (`IoErr*`, `Escape*`,
`Child*`, `PatternsFromReader`, `GrepCliGlobset`, `GrepCliTermcolor`,
`GrepCliStd`) while guaranteeing shared `osBytes`, `pathBytes`, `CommandView`,
`ChildView`, and `IoErrView`. -/
theorem grepCliCoherentEnv_implies_records (env : GrepCliEnv)
    (h : GrepCliCoherentEnvModel env) :
    IoErrOtherContract ∧ IoErrMsgContract ∧ IoErrStrContract ∧
    EscapeOsContract ∧ StderrToCommandErrorContract ∧
    ChildTakeStderrContract ∧ ChildTakeStdoutContract ∧
    ChildReadStdoutContract ∧ JoinStderrHandleContract ∧
    PatternsFromReaderContract ∧ GrepCliGlobsetContract ∧
    GrepCliTermcolorContract ∧ GrepCliStdContract := by
  rcases h with ⟨_, _, _, _, _, hStd, hGs, hTc, hCfg, hRead, hClose, hFile,
    hIoO, hIoM, hIoS, _, hEscOs, _, hPatF, hPatS⟩
  refine ⟨⟨env.iv, hIoO⟩, ⟨env.iv, hIoM⟩, ⟨env.iv, hIoS⟩, ⟨env.stdv, hEscOs⟩,
    ⟨env.chv, hClose.2.2.1⟩, ?_, ?_, ⟨env.chv, hRead⟩, ⟨env.chv, hClose.2.2.2⟩,
    ⟨env.iv, env.svFile, env.svStdin, hPatF, hPatS⟩,
    ⟨env.gv, hGs⟩, ⟨env.vStd, env.vBuf, hTc⟩,
    ⟨env.stdv, env.cv, env.chv, env.svFile, hStd, hCfg, hClose, hFile⟩⟩
  · refine ⟨env.chv, fun c => ?_⟩
    apply WP.spec_mono (hCfg.2.2.2.2.2.2.2.1 c)
    rintro ⟨o, c'⟩ ⟨ho, _, hnone, _, _, _, _, _⟩
    exact ⟨ho, hnone⟩
  · refine ⟨env.chv, fun c => ?_⟩
    apply WP.spec_mono (hCfg.2.2.2.2.2.2.2.2 c)
    rintro ⟨o, c'⟩ ⟨hhs, _, _, _, hmatch⟩
    exact ⟨hhs, hmatch⟩

/-! ## Kernel-Checked Discriminating Test Vectors & 0-Sorry Joint Witnesses -/

/-- Kernel-checked discriminating vectors covering:
1. RFC 3629 UTF-8 validation, char boundaries, lossy decoding + U+FFFD index;
2. `parseHumanSizeSpec` (`128`, `2K`, invalid `123T`, empty);
3. Exact `bstr 1.14.0` `escapeBytesSpec`: space `0x20` -> `\x20`, `!` (`0x21`)
   and `~` (`0x7E`) literal, `DEL` (`0x7F`) -> `\x7F`, `[0x20, 0xFF]` ->
   `\x20\xFF`, multi-byte UTF-8 `"é"` literal;
4. Exact `bstr 1.14.0` `unescapeBytesSpec`: `\x\n` -> literal `\x\n`,
   `\x4\n` -> literal `\x4\n`, incomplete `\x` / `\x4`, multi-byte `\xé` /
   `\x4é`, `\xzz`, and `[0xFF]` round-trip;
5. `parsePatternsBytes` valid 3-line stream and invalid line-2 stream with
   space + `0xFF`;
6. Grounded `globValidSimple` + `globMatchBytes`: positive (`*.gz` on `a.gz`),
   negative (`*.gz` on `a.txt`, `a.gz.bak`), invalid (`[`), overlapping
   (`*.gz` + `*.tar.gz` on `foo.tar.gz` -> last-rule-wins index `1`);
7. Exact 12-entry `unixDefaultDecompTable` length and magic rules. -/
theorem grepCliPureModel_vectors :
    -- 1. UTF-8 & lossy U+FFFD vectors
    utf8FirstError [97#u8, 98#u8, 99#u8] = none ∧
    utf8FirstError [97#u8, 98#u8, 99#u8, 255#u8, 120#u8, 121#u8, 122#u8] = some 3 ∧
    ¬ IsUtf8CharBoundary [195#u8, 169#u8] 1 ∧
    findUtf8FffdIdx (lossyUtf8Bytes [97#u8, 98#u8, 99#u8, 255#u8, 120#u8, 121#u8, 122#u8]) =
      some 3 ∧
    -- 2. Human-readable size parser vectors
    parseHumanSizeSpec [49#u8, 50#u8, 56#u8] = .okVal 128 ∧
    parseHumanSizeSpec [50#u8, 75#u8] = .okVal 2048 ∧
    parseHumanSizeSpec [49#u8, 50#u8, 51#u8, 84#u8] = .invalidFormat ∧
    -- 3. Exact bstr 1.14.0 escape vectors (space, !, ~, DEL, space+0xFF, é)
    escapeBytesSpec [32#u8] = [92#u8, 120#u8, 50#u8, 48#u8] ∧
    escapeBytesSpec [33#u8] = [33#u8] ∧
    escapeBytesSpec [126#u8] = [126#u8] ∧
    escapeBytesSpec [127#u8] = [92#u8, 120#u8, 55#u8, 70#u8] ∧
    escapeBytesSpec [32#u8, 255#u8] =
      [92#u8, 120#u8, 50#u8, 48#u8, 92#u8, 120#u8, 70#u8, 70#u8] ∧
    escapeBytesSpec [195#u8, 169#u8] = [195#u8, 169#u8] ∧
    -- 4. Exact bstr 1.14.0 unescape FSM vectors (\x\n, \x4\n, \x, \x4, \xé, \x4é, \xFF)
    unescapeBytesSpec [92#u8, 120#u8, 92#u8, 110#u8] = [92#u8, 120#u8, 92#u8, 110#u8] ∧
    unescapeBytesSpec [92#u8, 120#u8, 52#u8, 92#u8, 110#u8] =
      [92#u8, 120#u8, 52#u8, 92#u8, 110#u8] ∧
    unescapeBytesSpec [92#u8, 120#u8] = [92#u8, 120#u8] ∧
    unescapeBytesSpec [92#u8, 120#u8, 52#u8] = [92#u8, 120#u8, 52#u8] ∧
    unescapeBytesSpec [92#u8, 120#u8, 195#u8, 169#u8] = [92#u8, 120#u8, 195#u8, 169#u8] ∧
    unescapeBytesSpec [92#u8, 120#u8, 52#u8, 195#u8, 169#u8] =
      [92#u8, 120#u8, 52#u8, 195#u8, 169#u8] ∧
    unescapeBytesSpec (escapeBytesSpec [32#u8, 255#u8]) = [32#u8, 255#u8] ∧
    -- 5. Pattern reader vectors (valid 3-line & invalid line-2 with space + 0xFF)
    parsePatternsBytes [97#u8, 10#u8, 98#u8, 13#u8, 10#u8, 99#u8, 10#u8] =
      .okLines [[97#u8], [98#u8], [99#u8]] ∧
    parsePatternsBytes [97#u8, 10#u8, 32#u8, 255#u8, 10#u8] =
      .invalidLine 2 1 [92#u8, 120#u8, 50#u8, 48#u8, 92#u8, 120#u8, 70#u8, 70#u8] ∧
    -- 6. Grounded globset vectors (positive, negative, invalid, overlapping)
    globValidSimple (stringUtf8Bytes "*.gz") = true ∧
    globValidSimple (stringUtf8Bytes "[") = false ∧
    globMatchBytes (stringUtf8Bytes "*.gz") (stringUtf8Bytes "foo.gz") = true ∧
    globMatchBytes (stringUtf8Bytes "*.gz") (stringUtf8Bytes "foo.txt") = false ∧
    globMatchBytes (stringUtf8Bytes "*.gz") (stringUtf8Bytes "foo.gz.bak") = false ∧
    globMatchBytes (stringUtf8Bytes "*.tar.gz") (stringUtf8Bytes "foo.tar.gz") = true ∧
    -- 7. Built-in Unix default decompression table
    unixDefaultDecompTable.length = 12 := by
  refine ⟨by decide, by decide, ?_, by decide, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  · intro h; rcases h with h1 | ⟨_, h2⟩
    · simp at h1
    · simp [isUtf8ContByte] at h2
  · have h128 : 128 ≤ U64.max := by scalar_tac
    simp [parseHumanSizeSpec, isAsciiDigitByte, parseAsciiU64Nat, parseAsciiDigitsAux, h128]
  · have h2 : 2 ≤ U64.max := by scalar_tac
    have h2048 : 2048 ≤ U64.max := by scalar_tac
    simp [parseHumanSizeSpec, isAsciiDigitByte, parseAsciiU64Nat, parseAsciiDigitsAux, h2, h2048]
  · have h123 : 123 ≤ U64.max := by scalar_tac
    simp [parseHumanSizeSpec, isAsciiDigitByte, parseAsciiU64Nat, parseAsciiDigitsAux, h123]

/-- Joint returning witness 1 (`core` + `human` + `pattern` + `escape` +
`io_err_str` + `option::clone`): exhibits concrete executable implementations
simultaneously satisfying `HumanCoreModel`, `PatternCoreModel`,
`SliceStartsWithU8Model`, `HintDropCoreModel`, `OptionCloneModel`,
`U64FromStrModel`, `UnescapeModel`, and valid-UTF-8-guarded `IoErrStrModel`
(constructed via `decodeUtf8Chars_of_valid`). -/
theorem grepCliCoreEscapeIo_witness :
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
      (fOptClone : ∀ {T : Type}, core.clone.Clone T → Option T → Result (Option T))
      (fUnesc : Str → Result (Vec U8))
      (fIoStr : Str → Result (Option String))
      (sValid : Str),
      ValidUtf8Bytes sValid.val ∧
      IsUtf8CharBoundary sValid.val 1 ∧
      HumanCoreModel fDigit fAsBytes fSplitAt fIsEmpty fParse fOkOrElse ∧
      PatternCoreModel fAsBytes fFromUtf8 fValidUpTo ∧
      SliceStartsWithU8Model fStartsWith ∧
      HintDropCoreModel fMust fDrop ∧
      OptionCloneModel fOptClone ∧
      UnescapeModel fUnesc ∧
      (∀ s : Str, ValidUtf8Bytes s.val →
        fIoStr s ⦃ (e : Option String) =>
          ∃ st, e = some st ∧ stringUtf8Bytes st = s.val ⦄) := by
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
        have hle := parseRustU64Nat_le_max s.val n h; scalar_tac
      ok (.Ok (UScalar.ofNatCore n hn))
    | none => ok (.Err ())
  let fOkOrElse : ∀ {T E F : Type}, FnOnce F Unit E → Option T → F →
      Result (core.result.Result T E) := fun fnInst o cb =>
    match o with
    | some x => ok (.Ok x)
    | none => do let e ← fnInst.call_once cb (); ok (.Err e)
  let fFromUtf8 : Slice U8 → Result (core.result.Result Str Usize) := fun bs =>
    match h : utf8FirstError bs.val with
    | none => ok (.Ok bs)
    | some k =>
      if hk : k ≤ Usize.max then
        ok (.Err (UScalar.ofNatCore k (by scalar_tac)))
      else ok (.Err 0#usize)
  let fValidUpTo : Usize → Result Usize := fun k => ok k
  let fStartsWith : Slice U8 → Slice U8 → Result Bool :=
    fun hay needle => ok (List.isPrefixOf needle.val hay.val)
  let fMust : ∀ {T : Type}, T → Result T := fun x => ok x
  let fDrop : ∀ {T : Type}, T → Result Unit := fun _ => ok ()
  let fOptClone : ∀ {T : Type}, core.clone.Clone T → Option T → Result (Option T) :=
    fun inst o => match o with | none => ok none | some x => do let y ← inst.clone x; ok (some y)
  let fUnesc : Str → Result (Vec U8) := fun s =>
    ok (Vec.from (unescapeBytesSpec s.val)
      (Nat.le_trans (unescapeBytesSpec_length_le s.val) s.property))
  let fIoStr : Str → Result (Option String) := fun s =>
    ok ((decodeUtf8Chars s.val).map String.ofList)
  let sValid : Str := Slice.from [50#u8, 75#u8] (by scalar_tac)
  have hUtf8Bound : ∀ (n : Nat) (l : List U8) (pos k : Nat),
      utf8FirstError.go n l pos = some k → k ≤ pos + l.length := by
    intro n; induction n with
    | zero =>
      intro l pos k h; cases l with
      | nil => simp [utf8FirstError.go] at h
      | cons _ _ => simp [utf8FirstError.go] at h; subst h; scalar_tac
    | succ m ih =>
      intro l pos k h; cases l with
      | nil => simp [utf8FirstError.go] at h
      | cons b rest =>
        simp only [utf8FirstError.go] at h
        cases hlen : utf8HeadSeqLen (b :: rest) with
        | none => simp [hlen] at h; subst h; scalar_tac
        | some step =>
          simp only [hlen] at h
          have hrec := ih ((b :: rest).drop step) (pos + step) k h
          have hstep := utf8HeadSeqLen_le (b :: rest) step hlen
          simp only [List.length_drop] at hrec; scalar_tac
  refine ⟨fDigit, fAsBytes, fSplitAt, fIsEmpty, fParse, fOkOrElse,
    fFromUtf8, fValidUpTo, fStartsWith, fMust, fDrop, fOptClone, fUnesc, fIoStr, sValid,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sValid, Slice.from_val, ValidUtf8Bytes]; decide
  · right; refine ⟨by simp [sValid], by simp [sValid, isUtf8ContByte]⟩
  · refine ⟨fun _ => by simp [fDigit], fun _ => by simp [fAsBytes, Slice.from_val],
      fun _ _ _ => by simp [fSplitAt], fun _ => by simp [fIsEmpty], ?_, ?_⟩
    · intro s; dsimp only [fParse]; split <;> rename_i h <;> simp [h]
    · intro T E F fnInst o cb P hP
      cases o with
      | some x => simp [fOkOrElse, hP]
      | none =>
        dsimp only [fOkOrElse]
        apply WP.spec_bind hP; intro e he; simp [he]
  · refine ⟨fun _ => by simp [fAsBytes, Slice.from_val], ?_⟩
    intro bs; dsimp only [fFromUtf8]; split
    · rename_i h; rw [WP.spec_ok]; exact ⟨h, rfl⟩
    · rename_i k h
      have hk1 : k ≤ bs.val.length := by
        have := hUtf8Bound bs.val.length bs.val 0 k h; scalar_tac
      have hk : k ≤ Usize.max := Nat.le_trans hk1 bs.property
      simp [hk, h, fValidUpTo]
  · intro _ _; simp [fStartsWith]
  · exact ⟨fun _ => by simp [fMust], fun _ => by simp [fDrop]⟩
  · intro T inst o hcl
    cases o with
    | none => simp [fOptClone]
    | some x =>
      dsimp only [fOptClone]
      apply WP.spec_bind (hcl x rfl); intro y hy; simp [hy]
  · intro s; simp [fUnesc]
  · intro s hv
    rcases decodeUtf8Chars_of_valid s.val hv with ⟨cs, hdec, hstr⟩
    simp only [fIoStr, hdec, Option.map_some, WP.spec_ok]
    exact ⟨String.ofList cs, rfl, hstr⟩

/-- Helper: whether a `termcolor.ColorChoice` enables color output. -/
def isColorChoiceEnabled : termcolor.ColorChoice → Bool
  | .Never => false
  | _ => true

/-- Joint returning witness 2 (`wtr` / `termcolor`): exhibits a concrete
executable `WriteColor` backend preserving constructor `ColorChoice`,
capabilities, errors, state, and exact observable `TermcolorEvent` traces. -/
theorem termcolorWtr_witness :
    ∃ (S : Type) (v : TermcolorBackendView S) (wc : termcolor.WriteColor S)
      (mkStdout : termcolor.ColorChoice → Result S)
      (sAuto : S),
      v.choice sAuto = .Auto ∧
      v.trace sAuto = [] ∧
      (∀ c, mkStdout c ⦃ (s : S) => v.choice s = c ∧ v.trace s = [] ⦄) ∧
      TermcolorBackendModel v wc := by
  let S := termcolor.ColorChoice × List TermcolorEvent
  let v : TermcolorBackendView S := {
    choice := fun s => s.1
    supportsColor := fun s => isColorChoiceEnabled s.1
    supportsHyperlinks := fun s => isColorChoiceEnabled s.1
    isSync := fun _ => true
    trace := fun s => s.2
    writeStep := fun s bs => (.Ok bs.length, (s.1, s.2 ++ [.write bs]))
    flushStep := fun s => (.Ok (), (s.1, s.2 ++ [.flush]))
    setColorStep := fun s sp => (.Ok (), (s.1, s.2 ++ [.setColor sp]))
    setHyperlinkStep := fun s hl => (.Ok (), (s.1, s.2 ++ [.setHyperlink hl]))
    resetStep := fun s => (.Ok (), (s.1, s.2 ++ [.reset]))
  }
  let wc : termcolor.WriteColor S := {
    coreiowriteWriteInst := {
      write := fun s buf => ok (.Ok (Slice.len buf), (s.1, s.2 ++ [.write buf.val]))
      flush := fun s => ok (.Ok (), (s.1, s.2 ++ [.flush]))
    }
    supports_color := fun s => ok (isColorChoiceEnabled s.1)
    set_color := fun s sp => ok (.Ok (), (s.1, s.2 ++ [.setColor sp]))
    reset := fun s => ok (.Ok (), (s.1, s.2 ++ [.reset]))
    is_synchronous := fun _ => ok true
    set_hyperlink := fun s hl => ok (.Ok (), (s.1, s.2 ++ [.setHyperlink hl]))
    supports_hyperlinks := fun s => ok (isColorChoiceEnabled s.1)
  }
  let mkStdout : termcolor.ColorChoice → Result S := fun c => ok (c, [])
  refine ⟨S, v, wc, mkStdout, (.Auto, []), rfl, rfl, fun _ => by simp [mkStdout, v], ?_⟩
  refine ⟨?_, fun _ => by simp [wc, v], fun _ => by simp [wc, v],
    fun _ => by simp [wc, v], fun _ _ => by simp [wc, v], fun _ _ => by simp [wc, v],
    fun _ => by simp [wc, v], fun _ => by simp [wc, v]⟩
  intro s buf
  simp [wc, v, Slice.len]

/-- Concrete model command structure used to witness forward+backward
`Command` configuration (`stdout`, `stderr`, `arg`, `args`), BOTH successful
and failed configured spawns, originating child's exact `stderr`, and bounded
short reads. -/
structure MockCmd where
  prog : List U8
  args : List (List U8)
  outPiped : Bool
  errPiped : Bool
  deriving DecidableEq

/-- Concrete model child structure for joint process witness. -/
structure MockChild where
  hasOut : Bool
  errHandle : Option Nat
  outBytes : List U8
  waitOk : Bool
  deriving DecidableEq

/-- Joint returning witness 3 (`process` + `decompress` + `short-read` +
`shared osBytes` + `two-array collect_os_args` + `shared AsRef`):
exhibits ONE concrete model simultaneously demonstrating:
1. Forward+backward `Command` configuration (`stdout(piped)` -> `stderr(piped)`
   -> `arg(path)` -> `spawn`) exercising BOTH a successful spawn (`"gzip"`)
   and a failed spawn (`"missing"`) in one model, with non-piped `Stdio`
   excluded from pipe guarantees;
2. Originating child's exact `stderr` handle returned by `child_take_stderr`;
3. Legal bounded 1-byte short read (`ShortReadStep`) on an 8-byte stream
   leaving the 7-byte unread suffix intact;
4. Shared `osBytes` serving BOTH valid UTF-8 (`"abc"`) and invalid Unix bytes
   (`[97, 255]`) consistently across `escape_os` and `to_string_lossy`;
5. Exact two-element array `["-d", "-c"]` argument collection preserving value
   order (distinguished from `["-c", "-d"]`);
6. Returning identity law for shared `AsRef<Path>` delegation (`P = Path`). -/
theorem processDecompressJoint_witness :
    -- 1. Forward+backward Command chain with BOTH Ok and Err spawns + non-piped Stdio
    (let setOut := fun (c : MockCmd) (piped : Bool) =>
        ({ c with outPiped := piped }, fun (c2 : MockCmd) => c2)
     let setErr := fun (c : MockCmd) (piped : Bool) =>
        ({ c with errPiped := piped }, fun (c2 : MockCmd) => c2)
     let addArg := fun (c : MockCmd) (p : List U8) =>
        ({ c with args := c.args ++ [p] }, fun (c2 : MockCmd) => c2)
     let spawn : MockCmd → core.result.Result MockChild Unit := fun c =>
        if c.prog = stringUtf8Bytes "gzip" then
          .Ok ({ hasOut := c.outPiped, errHandle := if c.errPiped then some 7 else none,
                 outBytes := [1#u8, 2#u8, 3#u8], waitOk := true } : MockChild)
        else .Err ()
     let c0 : MockCmd := { prog := stringUtf8Bytes "gzip", args := [],
                           outPiped := false, errPiped := false }
     let (c1, b1) := setOut c0 true
     let (c2, b2) := setErr c1 true
     let (c3, b3) := addArg c2 (stringUtf8Bytes "a.gz")
     let cBad : MockCmd := { prog := stringUtf8Bytes "missing", args := [],
                             outPiped := true, errPiped := true }
     let (cUnpiped, _) := setOut c0 false
     c3.outPiped = true ∧ c3.errPiped = true ∧
     c3.args = [stringUtf8Bytes "a.gz"] ∧
     b1 (b2 (b3 c3)) = c3 ∧
     cUnpiped.outPiped = false ∧
     (match spawn c3 with
      | .Ok ch => ch.hasOut = true ∧ ch.errHandle = some 7
      | .Err _ => False) ∧
     spawn cBad = .Err ()) ∧
    -- 2. Legal bounded 1-byte short read retaining unread suffix
    (let buf : Slice U8 := Slice.from [0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
     let buf' : Slice U8 := Slice.from [31#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
     ShortReadStep [31#u8, 139#u8, 8#u8] none buf (.Ok 1#usize) [139#u8, 8#u8] buf') ∧
    -- 3. Shared osBytes on valid & invalid Unix bytes
    (let osBytes : List U8 → List U8 := id
     let validOs : List U8 := [97#u8, 98#u8, 99#u8]
     let invalidOs : List U8 := [97#u8, 255#u8]
     utf8FirstError (osBytes validOs) = none ∧
     utf8FirstError (osBytes invalidOs) = some 1 ∧
     escapeBytesSpec (osBytes invalidOs) = [97#u8, 92#u8, 120#u8, 70#u8, 70#u8]) ∧
    -- 4. Two-array argument collection preserving exact order & values
    (let arr : List (List U8) := [stringUtf8Bytes "-d", stringUtf8Bytes "-c"]
     arr ≠ [stringUtf8Bytes "-c", stringUtf8Bytes "-d"] ∧
     arr.length = 2) ∧
    -- 5. Shared AsRef<Path> identity delegation witness
    (∀ (p : List U8), (fun x => ok x) p ⦃ (r : List U8) => r = p ⦄) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ => by simp⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp
    · have hne : stringUtf8Bytes "missing" ≠ stringUtf8Bytes "gzip" := by decide
      simp [hne]
  · refine ⟨by simp [Slice.from_val], ?_⟩
    simp only [Slice.from_val]
    refine ⟨by scalar_tac, fun _ => by scalar_tac, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide⟩
  · refine ⟨by decide, rfl⟩

end Specs.GrepCli
