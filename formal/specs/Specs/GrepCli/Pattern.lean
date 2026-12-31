import Proofs.GrepCli.Pattern

/-!
# Public API Specification Restatements for `grep_cli::pattern` (`Specs.GrepCli.Pattern`)

Restates every theorem declared in `Proofs.GrepCli.Pattern` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.GrepCli

namespace grep_cli

open pattern.InvalidPatternError core.io.error.Error.Insts
open std.ffi.os_str std.path std.fs std.io.stdio

recall pattern.InvalidPatternError.valid_up_to_spec (self : pattern.InvalidPatternError) :
  impl.valid_up_to self ⦃ (n : Usize) => n = self.valid_up_to ⦄

recall pattern.InvalidPatternError.from_io_error_spec
  (paterr : pattern.InvalidPatternError)
  (h_io : IoErrOtherContract) :
  CoreConvertFromInvalidPatternError.from paterr ⦃
    (_ : IoErr) => True ⦄

recall pattern.pattern_from_bytes_spec (utf8Check : List U8 → Option Nat)
  (escFn : List U8 → String) (pat : Slice U8)
  (h_utf8 : GrepCliPatternCoreContract utf8Check)
  (h_esc : EscapeBytesModel escFn escape.escape) :
  pattern.pattern_from_bytes pat ⦃
    (res : core.result.Result Str pattern.InvalidPatternError) =>
    match res with
    | .Ok s => utf8Check pat.val = none ∧ s = pat
    | .Err err =>
      utf8Check pat.val = some err.valid_up_to.val ∧
      err.original = escFn pat.val ⦄

recall pattern.pattern_from_os_spec (utf8Check : List U8 → Option Nat)
  (escOsFn : OsStr → String) (pat : OsStr)
  (toStrRes : Option Str) (lossyStr : Str)
  (h_to_str : OsStr.to_str pat ⦃ r => r = toStrRes ⦄)
  (h_lossy : OsStr.to_string_lossy pat ⦃ c => c = .Borrowed lossyStr ⦄)
  (h_fffd : toStrRes = none → ∃ k, findUtf8FffdIdx lossyStr.val = some k)
  (h_alloc : GrepCliAllocContract)
  (h_core : GrepCliPatternCoreContract utf8Check)
  (h_esc : EscapeOsModel escOsFn escape.escape_os) :
  pattern.pattern_from_os pat ⦃
    (res : core.result.Result Str pattern.InvalidPatternError) =>
    match res with
    | .Ok s => toStrRes = some s
    | .Err err =>
      toStrRes = none ∧
      findUtf8FffdIdx lossyStr.val = some err.valid_up_to.val ∧
      err.original = escOsFn pat ⦄

recall pattern.pattern_from_os_missing_fffd_panic (utf8Check : List U8 → Option Nat)
  (pat : OsStr) (lossyStr : Str)
  (h_none : OsStr.to_str pat = ok none)
  (h_lossy : OsStr.to_string_lossy pat = ok (.Borrowed lossyStr))
  (h_no_fffd : findUtf8FffdIdx lossyStr.val = none)
  (h_alloc : GrepCliAllocContract)
  (h_core : GrepCliPatternCoreContract utf8Check) :
  pattern.pattern_from_os pat = fail .panic

recall pattern.patterns_from_reader_spec {R : Type} (inst : ReadT R)
  (readPats : R → core.result.Result (List String) IoErr)
  (rdr : R)
  (h_read : PatternsFromReaderModel readPats (pattern.patterns_from_reader inst)) :
  pattern.patterns_from_reader inst rdr ⦃
    (res : core.result.Result (Vec String) IoErr) =>
    match res with
    | .Ok v => readPats rdr = .Ok v.val
    | .Err e => readPats rdr = .Err e ⦄

recall pattern.patterns_from_path_spec {P : Type}
  (asRefInst : core.convert.AsRef P Path)
  (readPats : File → core.result.Result (List String) IoErr)
  (path : P) (pVal : Path)
  (openRes : core.result.Result File IoErr)
  (h_as_ref : asRefInst.as_ref path ⦃ p => p = pVal ⦄)
  (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
    r => r = openRes ⦄)
  (h_disp : Path.display pVal ⦃ _ => True ⦄)
  (h_read : PatternsFromReaderModel readPats
    (pattern.patterns_from_reader fileReadInst))
  (h_alloc : GrepCliAllocContract)
  (h_io_msg : IoErrMsgContract)
  (h_must : ∀ s : String, core.hint.must_use s ⦃ r => r = s ⦄) :
  pattern.patterns_from_path asRefInst path ⦃
    (res : core.result.Result (Vec String) IoErr) =>
    match res with
    | .Ok v => ∃ f, openRes = .Ok f ∧ readPats f = .Ok v.val
    | .Err _ =>
      (∃ e, openRes = .Err e) ∨ (∃ f e, openRes = .Ok f ∧ readPats f = .Err e) ⦄

recall pattern.patterns_from_stdin_spec
  (readPats : StdinLock → core.result.Result (List String) IoErr)
  (lockedVal : StdinLock)
  (h_stdin : stdin ⦃ s => Stdin.lock s ⦃ l => l = lockedVal ⦄ ⦄)
  (h_read : PatternsFromReaderModel readPats
    (pattern.patterns_from_reader stdinLockReadInst))
  (h_alloc : GrepCliAllocContract)
  (h_io_msg : IoErrMsgContract)
  (h_must : ∀ s : String, core.hint.must_use s ⦃ r => r = s ⦄) :
  pattern.patterns_from_stdin ⦃
    (res : core.result.Result (Vec String) IoErr) =>
    match res with
    | .Ok v => readPats lockedVal = .Ok v.val
    | .Err _ => ∃ e, readPats lockedVal = .Err e ⦄

end grep_cli
