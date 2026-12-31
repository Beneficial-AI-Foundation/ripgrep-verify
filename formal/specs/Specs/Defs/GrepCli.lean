import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.ExternalContracts

/-!
# Domain Models and Boundary Contracts for `grep_cli` (`Specs.Defs.GrepCli`)

Pure mathematical specifications for `grep_cli` modules (`human`, `pattern`,
`escape`, `hostname`, `lib`, `process`, `wtr`, `decompress`), together with
opaque contracts (`opaque-016` through `opaque-034`), external boundary
contracts (`ext-grep_cli-*`), and concrete returning witnesses.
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

/-! ## `human.rs`: human-readable byte-size parser model -/

/-- Whether a byte is an ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigitByte (b : U8) : Bool :=
  48 ≤ b.val && b.val ≤ 57

/-- Parse a non-empty list of ASCII decimal digit bytes into a `Nat` bounded by `U64.max`. -/
def parseAsciiU64Nat (bs : List U8) : Option Nat :=
  match bs with
  | [] => none
  | _ =>
    match parseAsciiDigitsAux bs 0 with
    | some n => if n ≤ U64.max then some n else none
    | none => none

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

/-! ## `pattern.rs`: UTF-8 replacement character scan model -/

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

/-! ## `decompress.rs`: PassthruReader header-then-file streaming model -/

/-- Pure specification of how `PassthruReader::read` drains its buffered header
before reading the underlying file. -/
def passthruHeaderCopyLen (headerPos headerLen bufLen : Nat) : Nat :=
  Nat.min (headerLen - headerPos) bufLen

/-- Pure lookup of the first magic-matching decompression command in a list. -/
def findMagicMatch {Cmd : Type} (magicOf : Cmd → Option (List U8))
    (header : List U8) : List Cmd → Option Cmd
  | [] => none
  | c :: rest =>
    match magicOf c with
    | some m => if List.isPrefixOf m header then some c else findMagicMatch magicOf header rest
    | none => findMagicMatch magicOf header rest

/-- Pure check whether any command in a list carries a magic byte header. -/
def hasAnyMagicRule {Cmd : Type} (magicOf : Cmd → Option (List U8)) (cmds : List Cmd) : Bool :=
  cmds.any fun c => (magicOf c).isSome

/-! ## Opaque Contracts (`opaque-016` .. `opaque-034`) -/

/-- Opaque contract for `grep_cli::io_err_other`
(`opaque-016-grep_cli-io_err_other`): wraps any `Error` into an `io::Error`. -/
def IoErrOtherContract : Prop :=
  ∀ {E : Type} (inst : core.error.Error E) (err : E),
    io_err_other inst err ⦃ (_ : IoErr) => True ⦄

/-- Opaque contract for `grep_cli::io_err_msg`
(`opaque-017-grep_cli-io_err_msg`): wraps an owned message into an `io::Error`. -/
def IoErrMsgContract : Prop :=
  ∀ (msg : String), io_err_msg msg ⦃ (_ : IoErr) => True ⦄

/-- Opaque contract for `grep_cli::io_err_str`
(`opaque-018-grep_cli-io_err_str`): wraps a string slice into an `io::Error`. -/
def IoErrStrContract : Prop :=
  ∀ (msg : Str), io_err_str msg ⦃ (_ : IoErr) => True ⦄

/-- Opaque contract for `grep_cli::log_stdin_err`
(`opaque-019-grep_cli-log_stdin_err`): logs a stdin introspection error. -/
def LogStdinErrContract : Prop :=
  ∀ (line : U32) (isMd : Bool) (err : IoErr),
    log_stdin_err line isMd err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::log_stdin_res`
(`opaque-020-grep_cli-log_stdin_res`): logs stdin readability flags. -/
def LogStdinResContract : Prop :=
  ∀ (line : U32) (isFile isFifo isSock isRead : Bool),
    log_stdin_res line isFile isFifo isSock isRead ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::process::log_warn_err`
(`opaque-021-grep_cli-process-log_warn_err`): logs a warning on drop failure. -/
def ProcessLogWarnErrContract : Prop :=
  ∀ (line : U32) (err : IoErr),
    process.log_warn_err line err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::decompress::log_spawn_err`
(`opaque-022-grep_cli-decompress-log_spawn_err`): logs a spawn fallback warning. -/
def DecompressLogSpawnErrContract : Prop :=
  ∀ (line : U32) (p : std.path.Path) (cmd : std.process.Command)
    (err : process.CommandError),
    decompress.log_spawn_err line p cmd err ⦃ (u : Unit) => u = () ⦄

/-- Opaque contract for `grep_cli::decompress::log_resolve_err`
(`opaque-023-grep_cli-decompress-log_resolve_err`): logs a binary resolution failure. -/
def DecompressLogResolveErrContract : Prop :=
  ∀ (line : U32) (err : process.CommandError),
    decompress.log_resolve_err line err ⦃ (u : Unit) => u = () ⦄

/-- Model-parameterized contract for byte escaping (`escape`). -/
def EscapeBytesModel (escFn : List U8 → String) (f : Slice U8 → Result String) : Prop :=
  ∀ (bs : Slice U8), f bs ⦃ (s : String) => s = escFn bs.val ⦄

/-- Concrete returning witness for `EscapeBytesModel`. -/
theorem escapeBytesModel_witness : ∃ escFn f, EscapeBytesModel escFn f :=
  ⟨fun _ => "", fun _ => ok "", fun _ => by simp⟩

/-- Opaque contract for `grep_cli::escape::escape`
(`opaque-024-grep_cli-escape-escape`): escapes arbitrary bytes into a `String`. -/
def EscapeContract : Prop :=
  ∃ escFn : List U8 → String, EscapeBytesModel escFn escape.escape

/-- Model-parameterized contract for OS-string escaping (`escape_os`). -/
def EscapeOsModel {Os : Type} (escOsFn : Os → String) (f : Os → Result String) : Prop :=
  ∀ (os : Os), f os ⦃ (s : String) => s = escOsFn os ⦄

/-- Concrete returning witness for `EscapeOsModel`. -/
theorem escapeOsModel_witness : ∃ (escOsFn : Unit → String), ∃ f, EscapeOsModel escOsFn f :=
  ⟨fun _ => "", fun _ => ok "", fun _ => by simp⟩

/-- Opaque contract for `grep_cli::escape::escape_os`
(`opaque-025-grep_cli-escape-escape_os`): escapes an `OsStr` into a `String`. -/
def EscapeOsContract : Prop :=
  ∃ escOsFn : OsStrT → String, EscapeOsModel escOsFn escape.escape_os

/-- Model-parameterized contract for string unescaping (`unescape`). -/
def UnescapeModel (unescFn : List U8 → List U8) (f : Str → Result (Vec U8)) : Prop :=
  ∀ (s : Str),
    (unescFn s.val).length ≤ Usize.max →
    f s ⦃ (v : Vec U8) => v.val = unescFn s.val ⦄

/-- Concrete returning witness for `UnescapeModel` (inhabited domain + returns). -/
theorem unescapeModel_witness :
    ∃ unescFn f, UnescapeModel unescFn f ∧ ∃ (s : Str), (unescFn s.val).length ≤ Usize.max := by
  refine ⟨fun _ => [], fun _ => ok (Vec.from [] (Nat.zero_le _)), ?_,
    ⟨toStr "", Nat.zero_le _⟩⟩
  intro s _
  simp

/-- Opaque contract for `grep_cli::escape::unescape`
(`opaque-026-grep_cli-escape-unescape`): unescapes a `Str` into a byte vector. -/
def UnescapeContract : Prop :=
  ∃ unescFn : List U8 → List U8, UnescapeModel unescFn escape.unescape

/-- Model-parameterized contract for `hostname::gethostname`. -/
def GethostnameModel {OsS Err : Type}
    (res : core.result.Result OsS Err)
    (f : Result (core.result.Result OsS Err)) : Prop :=
  f ⦃ (r : core.result.Result OsS Err) => r = res ⦄

/-- Concrete returning witness for `GethostnameModel`. -/
theorem gethostnameModel_witness :
    ∃ (res : core.result.Result Unit Unit), ∃ f, GethostnameModel res f :=
  ⟨.Ok (), ok (.Ok ()), by simp [GethostnameModel]⟩

/-- Opaque contract for `grep_cli::hostname::gethostname`
(`opaque-027-grep_cli-hostname-gethostname`): queries the platform hostname
via libc without panicking. -/
def GethostnameContract : Prop :=
  ∃ res : core.result.Result OsStringT IoErr,
    GethostnameModel res hostname.gethostname

/-- Opaque contract for `grep_cli::process::stderr_to_command_error`
(`opaque-028-grep_cli-process-stderr_to_command_error`): drains child stderr
into a `CommandError` without panicking. -/
def StderrToCommandErrorContract : Prop :=
  ∀ (se : std.process.ChildStderr),
    process.stderr_to_command_error se ⦃ (_ : process.CommandError × std.process.ChildStderr) =>
      True ⦄

/-- Opaque contract for `grep_cli::process::child_take_stderr`
(`opaque-029-grep_cli-process-child_take_stderr`): takes `child.stderr` option. -/
def ChildTakeStderrContract : Prop :=
  ∀ (c : std.process.Child),
    process.child_take_stderr c ⦃ (_ : Option std.process.ChildStderr × std.process.Child) =>
      True ⦄

/-- Opaque contract for `grep_cli::process::child_take_stdout`
(`opaque-030-grep_cli-process-child_take_stdout`): takes `child.stdout` option. -/
def ChildTakeStdoutContract : Prop :=
  ∀ (c : std.process.Child),
    process.child_take_stdout c ⦃ (_ : Option std.process.ChildStdout × std.process.Child) =>
      True ⦄

/-- Opaque contract for `grep_cli::process::child_read_stdout`
(`opaque-031-grep_cli-process-child_read_stdout`): reads from `child.stdout`
into `buf`, returning `none` if stdout was already closed. -/
def ChildReadStdoutContract : Prop :=
  ∀ (c : std.process.Child) (buf : Slice U8),
    process.child_read_stdout c buf ⦃
      (res : Option (core.result.Result Usize IoErr) × std.process.Child × Slice U8) =>
      res.2.2.val.length = buf.val.length ∧
      match res.1 with
      | none => True
      | some (.Ok n) => n.val ≤ buf.val.length
      | some (.Err _) => True ⦄

/-- Opaque contract for `grep_cli::process::join_stderr_handle`
(`opaque-032-grep_cli-process-join_stderr_handle`): joins the async stderr
reader thread and returns its `CommandError`. -/
def JoinStderrHandleContract : Prop :=
  ∀ (h : JoinHandleT process.CommandError),
    process.join_stderr_handle h ⦃ (_ : process.CommandError) => True ⦄

/-- Model-parameterized contract for `pattern::patterns_from_reader`. -/
def PatternsFromReaderModel {R Err : Type}
    (readPats : R → core.result.Result (List String) Err)
    (f : R → Result (core.result.Result (Vec String) Err)) : Prop :=
  ∀ (rdr : R),
    f rdr ⦃ (res : core.result.Result (Vec String) Err) =>
      match res with
      | .Ok v => readPats rdr = .Ok v.val
      | .Err e => readPats rdr = .Err e ⦄

/-- Concrete returning witness for `PatternsFromReaderModel`. -/
theorem patternsFromReaderModel_witness :
    ∃ (readPats : Unit → core.result.Result (List String) Unit), ∃ f,
      PatternsFromReaderModel readPats f :=
  ⟨fun _ => .Ok [], fun _ => ok (.Ok (Vec.from [] (Nat.zero_le _))), fun _ => by simp⟩

/-- Opaque contract for `grep_cli::pattern::patterns_from_reader`
(`opaque-033-grep_cli-pattern-patterns_from_reader`): reads UTF-8 patterns
line-by-line from any `Read` implementation. -/
def PatternsFromReaderContract : Prop :=
  ∀ {R : Type} (inst : ReadT R),
    ∃ readPats : R → core.result.Result (List String) IoErr,
      PatternsFromReaderModel readPats (pattern.patterns_from_reader inst)

/-- Opaque contract for `grep_cli::decompress::collect_os_args`
(`opaque-034-grep_cli-decompress-collect_os_args`): collects an iterator of
`AsRef<OsStr>` arguments into `Vec<OsString>`. -/
def CollectOsArgsContract : Prop :=
  ∀ {I A It : Type}
    (iterInst : IntoIterT I A It)
    (asRefInst : core.convert.AsRef A OsStrT) (args : I),
    decompress.collect_os_args iterInst asRefInst args ⦃ (_ : Vec OsStringT) => True ⦄

/-! ## External Crate Boundary Contracts (`ext-grep_cli-*`) -/

/-- Model-parameterized contract for `u64::from_str` / `str::parse::<u64>`. -/
def U64FromStrModel {Err : Type} (f : Str → Result (core.result.Result U64 Err)) : Prop :=
  ∀ (s : Str),
    f s ⦃ (res : core.result.Result U64 Err) =>
      match res with
      | .Ok n => parseAsciiU64Nat s.val = some n.val
      | .Err _ => parseAsciiU64Nat s.val = none ⦄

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

/-- Concrete returning witness for `U64FromStrModel`. -/
theorem u64FromStrModel_witness :
    ∃ (f : Str → Result (core.result.Result U64 Unit)), U64FromStrModel f := by
  refine ⟨fun s =>
    match h : parseAsciiU64Nat s.val with
    | some n =>
      have hn : n < 2 ^ UScalarTy.U64.numBits := by
        have hle := parseAsciiU64Nat_le_max s.val n h
        scalar_tac
      ok (.Ok (UScalar.ofNatCore n hn))
    | none => ok (.Err ()), ?_⟩
  intro s
  dsimp only
  split
  · rename_i n h
    simp [h]
  · rename_i h
    simp [h]

open grep_cli.U64.Insts in
/-- External contract for `u64::from_str` (`ext-grep_cli-U64`):
parses ASCII decimal digits within `U64.max` to `Ok n`, rejecting others. -/
def GrepCliU64FromStrContract : Prop :=
  U64FromStrModel CoreStrTraitsFromStrParseIntError.from_str

open grep_cli.Str.Insts in
/-- External contract for `str` trait impls in `grep_cli` (`ext-grep_cli-Str`):
`PartialEq::eq` compares byte slices and `ToOwned::to_owned` returns a string. -/
def GrepCliStrContract : Prop :=
  (∀ (a b : Str), CoreCmpPartialEqStr.eq a b ⦃ (r : Bool) => r = decide (a.val = b.val) ⦄) ∧
  (∀ (s : Str), AllocBorrowToOwnedString.to_owned s ⦃ (_ : String) => True ⦄)

open grep_cli.Shared0T.Insts in
/-- External contract for `<&T as AsRef<U>>::as_ref` in `grep_cli`
(`ext-grep_cli-Shared0T`): delegates to the underlying `AsRef` instance. -/
def GrepCliSharedAsRefContract : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ r => P r ⦄ →
    CoreConvertAsRef.as_ref inst x ⦃ r => P r ⦄

open grep_cli.SharedAVec.Insts in
/-- External contract for `<&Vec<T> as IntoIterator>::into_iter` in `grep_cli`
(`ext-grep_cli-SharedAVec`): iterates elements of the vector without panicking. -/
def GrepCliSharedVecIterContract : Prop :=
  ∀ {T : Type} (v : Vec T),
    CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global v ⦃
      (_ : SliceIterT T) => True ⦄

open grep_cli.alloc.borrow.Cow.Insts grep_cli.alloc.fmt grep_cli.alloc.string in
open grep_cli.Str.Insts in
/-- External contract for `alloc` helpers in `grep_cli` (`ext-grep_cli-alloc`):
`Cow::deref` returns the borrowed `Str` when `Borrowed` and a `Str` when
`Owned`; `ToString::to_string` and `format` return without panicking. -/
def GrepCliAllocContract : Prop :=
  (∀ (c : alloc.borrow.Cow Str String),
    CoreOpsDerefDeref.deref AllocBorrowToOwnedString c ⦃ (s : Str) =>
      match c with
      | .Borrowed b => s = b
      | .Owned _ => True ⦄) ∧
  (∀ (args : core.fmt.Arguments), format args ⦃ (_ : String) => True ⦄) ∧
  (∀ (s : Str), ToString.Blanket.to_string CoreFmtDisplay s ⦃ (_ : String) => True ⦄)

/-- Model-parameterized contract for `globset` operations used by `grep_cli`. -/
def GrepCliGlobsetModel {G GSB GS P Err : Type}
    (globValid : Str → Bool)
    (gsMatches : GS → P → List Usize)
    (fGlobNew : Str → Result (core.result.Result G Err))
    (fGsbNew : Result GSB)
    (fGsbAdd : GSB → G → Result (GSB × (GSB → GSB)))
    (fGsbBuild : GSB → Result (core.result.Result GS Err))
    (fGsIsMatch : GS → P → Result Bool)
    (fGsMatches : GS → P → Result (Vec Usize)) : Prop :=
  (∀ s, fGlobNew s ⦃ res =>
    match res with
    | .Ok _ => globValid s = true
    | .Err _ => globValid s = false ⦄) ∧
  (fGsbNew ⦃ _ => True ⦄) ∧
  (∀ b g, fGsbAdd b g ⦃ _ => True ⦄) ∧
  (∀ b, fGsbBuild b ⦃ _ => True ⦄) ∧
  (∀ gs p, fGsIsMatch gs p ⦃ b => b = !(gsMatches gs p).isEmpty ⦄) ∧
  (∀ gs p, fGsMatches gs p ⦃ v => v.val = gsMatches gs p ⦄)

/-- Concrete returning witness for `GrepCliGlobsetModel`. -/
theorem grepCliGlobsetModel_witness :
    ∃ (globValid : Str → Bool) (gsMatches : Unit → Unit → List Usize),
      ∃ fGlobNew fGsbNew fGsbAdd fGsbBuild fGsIsMatch fGsMatches,
        GrepCliGlobsetModel (G := Unit) (GSB := Unit) (GS := Unit) (P := Unit) (Err := Unit)
          globValid gsMatches fGlobNew fGsbNew fGsbAdd fGsbBuild fGsIsMatch fGsMatches := by
  refine ⟨fun _ => true, fun _ _ => [],
    fun _ => ok (.Ok ()), ok (), fun _ _ => ok ((), id), fun _ => ok (.Ok ()),
    fun _ _ => ok false, fun _ _ => ok (Vec.from [] (Nat.zero_le _)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp
  · simp
  · intro _ _; simp
  · intro _; simp
  · intro _ _; simp
  · intro _ _; simp

open grep_cli.globset grep_cli.globset.glob in
/-- External contract for `globset` in `grep_cli` (`ext-grep_cli-globset`):
models `Glob::new`, `GlobSetBuilder`, `GlobSet::is_match`, and `GlobSet::matches`. -/
def GrepCliGlobsetContract : Prop :=
  ∃ (globValid : Str → Bool) (gsMatches : GlobSet → std.path.Path → List Usize),
    GrepCliGlobsetModel globValid gsMatches
      Glob.new GlobSetBuilder.new GlobSetBuilder.add GlobSetBuilder.build
      (GlobSet.is_match pathAsRefPathInst)
      (GlobSet.matches pathAsRefPathInst)

/-- Structured model for `termcolor::StandardStream` and
`termcolor::BufferedStandardStream` operations in `grep_cli::wtr`. -/
structure TermcolorStreamOps (S : Type) where
  write : S → Slice U8 → Result (core.result.Result Usize IoErr × S)
  flush : S → Result (core.result.Result Unit IoErr × S)
  supports_color : S → Result Bool
  supports_hyperlinks : S → Result Bool
  set_color : S → termcolor.ColorSpec → Result (core.result.Result Unit IoErr × S)
  set_hyperlink : S → termcolor.HyperlinkSpec → Result (core.result.Result Unit IoErr × S)
  reset : S → Result (core.result.Result Unit IoErr × S)
  is_synchronous : S → Result Bool

/-- Behavioral contract for a `termcolor` writer backend. -/
def TermcolorBackendModel {S : Type} (ops : TermcolorStreamOps S) : Prop :=
  (∀ s buf, ops.write s buf ⦃ r =>
    match r.1 with | .Ok n => n.val ≤ buf.val.length | .Err _ => True ⦄) ∧
  (∀ s, ops.flush s ⦃ _ => True ⦄) ∧
  (∀ s, ops.supports_color s ⦃ _ => True ⦄) ∧
  (∀ s, ops.supports_hyperlinks s ⦃ _ => True ⦄) ∧
  (∀ s sp, ops.set_color s sp ⦃ _ => True ⦄) ∧
  (∀ s hl, ops.set_hyperlink s hl ⦃ _ => True ⦄) ∧
  (∀ s, ops.reset s ⦃ _ => True ⦄) ∧
  (∀ s, ops.is_synchronous s ⦃ _ => True ⦄)

/-- Concrete returning witness for `TermcolorBackendModel`. -/
theorem termcolorBackendModel_witness :
    ∃ (ops : TermcolorStreamOps Unit), TermcolorBackendModel ops := by
  let ops : TermcolorStreamOps Unit := {
    write := fun _ _ => ok (.Ok 0#usize, ())
    flush := fun _ => ok (.Ok (), ())
    supports_color := fun _ => ok false
    supports_hyperlinks := fun _ => ok false
    set_color := fun _ _ => ok (.Ok (), ())
    set_hyperlink := fun _ _ => ok (.Ok (), ())
    reset := fun _ => ok (.Ok (), ())
    is_synchronous := fun _ => ok true
  }
  refine ⟨ops, fun _ _ => by simp [ops], fun _ => by simp [ops], fun _ => by simp [ops],
    fun _ => by simp [ops], fun _ _ => by simp [ops], fun _ _ => by simp [ops],
    fun _ => by simp [ops], fun _ => by simp [ops]⟩

open grep_cli.termcolor.StandardStream.Insts in
/-- Extracted `termcolor::StandardStream` operations record. -/
noncomputable def termcolorStdOps : TermcolorStreamOps termcolor.StandardStream := {
  write := CoreIoWriteWrite.write
  flush := CoreIoWriteWrite.flush
  supports_color := TermcolorWriteColor.supports_color
  supports_hyperlinks := TermcolorWriteColor.supports_hyperlinks
  set_color := TermcolorWriteColor.set_color
  set_hyperlink := TermcolorWriteColor.set_hyperlink
  reset := TermcolorWriteColor.reset
  is_synchronous := TermcolorWriteColor.is_synchronous
}

open grep_cli.termcolor.BufferedStandardStream.Insts in
/-- Extracted `termcolor::BufferedStandardStream` operations record. -/
noncomputable def termcolorBufOps : TermcolorStreamOps termcolor.BufferedStandardStream := {
  write := CoreIoWriteWrite.write
  flush := CoreIoWriteWrite.flush
  supports_color := TermcolorWriteColor.supports_color
  supports_hyperlinks := TermcolorWriteColor.supports_hyperlinks
  set_color := TermcolorWriteColor.set_color
  set_hyperlink := TermcolorWriteColor.set_hyperlink
  reset := TermcolorWriteColor.reset
  is_synchronous := TermcolorWriteColor.is_synchronous
}

open grep_cli.termcolor in
/-- External contract for `termcolor` in `grep_cli` (`ext-grep_cli-termcolor`):
both `StandardStream::stdout` and `BufferedStandardStream::stdout` construct
writers satisfying `TermcolorBackendModel`. -/
def GrepCliTermcolorContract : Prop :=
  (∀ c, StandardStream.stdout c ⦃ _ => True ⦄) ∧
  (∀ c, BufferedStandardStream.stdout c ⦃ _ => True ⦄) ∧
  TermcolorBackendModel termcolorStdOps ∧
  TermcolorBackendModel termcolorBufOps

/-- Summary view of Unix stdio / terminal / process / filesystem boundary state
for `grep_cli` (`std` external axioms). -/
structure GrepCliStdViews where
  stdinIsTty : Bool
  stdoutIsTty : Bool
  stderrIsTty : Bool
  stdinCloneOk : Bool
  stdinMdOk : Bool
  stdinIsFile : Bool
  stdinIsFifo : Bool
  stdinIsSocket : Bool
  osToStr : OsStrT → Option Str
  osLossy : OsStrT → Str
  pathToBuf : std.path.Path → std.path.PathBuf
  childWaitSuccess : std.process.Child → core.result.Result Bool IoErr

open grep_cli.std.io.stdio.Stdin.Insts in
/-- Short alias for `<Stdin as IsTerminal>::is_terminal`. -/
noncomputable abbrev stdinIsTerminal := StdIoStdioIsTerminal.is_terminal

open grep_cli.std.io.stdio.Stdout.Insts in
/-- Short alias for `<Stdout as IsTerminal>::is_terminal`. -/
noncomputable abbrev stdoutIsTerminal := StdIoStdioIsTerminal.is_terminal

open grep_cli.std.io.stdio.Stderr.Insts in
/-- Short alias for `<Stderr as IsTerminal>::is_terminal`. -/
noncomputable abbrev stderrIsTerminal := StdIoStdioIsTerminal.is_terminal

open grep_cli.std.io.stdio grep_cli.std.ffi.os_str grep_cli.std.path in
/-- External contract for `std` I/O, terminal, OS-string, path, and process
operations in `grep_cli` (`ext-grep_cli-std`): models terminal queries, Unix
stdin introspection, `OsStr` conversions, `Path::to_path_buf`, and child wait. -/
def GrepCliStdContract : Prop :=
  ∃ v : GrepCliStdViews,
    (stdin ⦃ s => stdinIsTerminal s ⦃ b => b = v.stdinIsTty ⦄ ⦄) ∧
    (stdout ⦃ s => stdoutIsTerminal s ⦃ b => b = v.stdoutIsTty ⦄ ⦄) ∧
    (stderr ⦃ s => stderrIsTerminal s ⦃ b => b = v.stderrIsTty ⦄ ⦄) ∧
    (∀ os, OsStr.to_str os ⦃ r => r = v.osToStr os ⦄) ∧
    (∀ os, OsStr.to_string_lossy os ⦃ c =>
      match c with | .Borrowed s => s = v.osLossy os | .Owned _ => True ⦄) ∧
    (∀ p, Path.to_path_buf p ⦃ pb => pb = v.pathToBuf p ⦄)

/-! ## Rust `core` stdlib contracts for `grep_cli` (no external record IDs) -/

open grep_cli.core.num grep_cli.core.str grep_cli.core.option in
open grep_cli.U64.Insts in
/-- Contracts for unrecorded Rust `core` primitives used in `grep_cli::human`
(`u8::is_ascii_digit`, `str::as_bytes`, `str::split_at`, `str::is_empty`,
`str::parse::<u64>`, `Option::ok_or_else`). -/
def GrepCliHumanCoreContract : Prop :=
  (∀ b : U8, U8.is_ascii_digit b ⦃ r => r = isAsciiDigitByte b ⦄) ∧
  (∀ s : Str, Str.as_bytes s ⦃ bs => bs.val = s.val ⦄) ∧
  (∀ (s : Str) (i : Usize), i.val ≤ s.val.length →
    Str.split_at s i ⦃ p => p.1.val = s.val.take i.val ∧ p.2.val = s.val.drop i.val ⦄) ∧
  (∀ s : Str, Str.is_empty s ⦃ b => b = s.val.isEmpty ⦄) ∧
  U64FromStrModel (Str.parse CoreStrTraitsFromStrParseIntError) ∧
  (∀ {T E F : Type} (fnInst : FnOnce F Unit E) (o : Option T) (cb : F)
    (P : core.result.Result T E → Prop),
    (match o with
     | some x => P (.Ok x)
     | none => fnInst.call_once cb () ⦃ e => P (.Err e) ⦄) →
    Option.ok_or_else fnInst o cb ⦃ r => P r ⦄)

open grep_cli.core.str in
/-- Contracts for unrecorded Rust `core` UTF-8 primitives used in
`grep_cli::pattern` (`str::from_utf8`, `Utf8Error::valid_up_to`, `str::as_bytes`). -/
def GrepCliPatternCoreContract (utf8Check : List U8 → Option Nat) : Prop :=
  (∀ s : Str, Str.as_bytes s ⦃ bs => bs.val = s.val ⦄) ∧
  (∀ bs : Slice U8, converts.from_utf8 bs ⦃
    (res : core.result.Result Str error.Utf8Error) =>
    match res with
    | .Ok st => utf8Check bs.val = none ∧ st = bs
    | .Err err =>
      ∃ k, utf8Check bs.val = some k ∧
        error.Utf8Error.valid_up_to err ⦃ i => i.val = k ⦄ ⦄)

end Specs.GrepCli
