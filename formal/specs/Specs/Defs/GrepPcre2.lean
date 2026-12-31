import Aeneas
import Ripgrep.Extraction.GrepPcre2.GrepPcre2
import Specs.Defs.ExternalContracts

/-!
# Domain Models and Boundary Contracts for `grep_pcre2` (`Specs.Defs.GrepPcre2`)

Pure mathematical models for `RegexMatcherBuilder` configuration (including
mutually exclusive `JitChoice` policy, `Pcre2MatchOpts`, and `ucp`→`utf`
effective UTF mode), exact versioned Unicode 18.0.0 smart-case scanning
(matching `rustc 1.101.0` `char::is_uppercase` over all Unicode scalar values),
exact `pcre2::escape` metacharacter escaping and source-grounded compilation
expansion ceilings, unified PCRE2 match-selection semantics (`find_at`,
`captures_read_at`, `find_iter`, and `clone` derived from one search model),
complete deterministic PCRE2 custom JIT stack rejection bounds
(`m = 0 ∨ m > Usize.max - 8192`), separated capture storage compatibility vs
populated state (with fresh unpopulated storage on `new_captures` and `clone`),
single-step operational loop-body and trace-refinement models, factored
operation-level boundary contracts, zero-parameter record-bound contracts, and
concrete joint returning witnesses at the exact specializations used by public
theorems.

Shared UTF-8 codec: reuses the canonical RFC 3629 UTF-8 encoder/decoder and
`ByteArray`/`toStr` agreement lemmas from `Specs.Utf8` in
`Specs.Defs.ExternalContracts`.

Disclosures:
- Unstitched provider boundary: `grep_pcre2` is extracted independently of
  `grep_matcher` (`ext-grep_pcre2-grep_matcher`), so consumer types
  `grep_pcre2.grep_matcher.Match` and the six-method consumer `Matcher`
  dictionary are standalone and do not instantiate provider default methods
  (`is_match`, `shortest_match_at`, `find_candidate_line`, `line_terminator`,
  `non_matching_bytes`).
- Formatting erasure: Aeneas erases `core.fmt.Arguments` to `Unit` and stubs
  `core.fmt.Formatter` helpers (`write_fmt`, `debug_*_finish`) to constant
  `ok (.Ok (), f)`, so `format!`-assembled pattern templates in `build_many`
  and `Debug`/`Display` formatter outputs and sink failures are narrowed
  honestly where erased, while non-erased builder configuration, empty-pattern
  sentinel compilation, Unicode `has_uppercase_literal`, `pcre2::escape`,
  source expansion bounds, and PCRE2 search/capture delegation retain exact or
  conditional specifications.
- External re-export disposition: `pub use pcre2::{is_jit_available, version}`
  in `crates/pcre2/src/lib.rs` are direct re-exports from `pcre2 0.2.11` with
  no extracted Lean bodies (`version` returns `(PCRE2_MAJOR, PCRE2_MINOR)`;
  `is_jit_available` queries `pcre2_config_8(PCRE2_CONFIG_JIT)`).
- Imported Aeneas primitive: `core.str.iter.IteratorChars.next` is an opaque
  primitive imported from `Aeneas.Std.StringIter` (not a crate-local `core.*`
  axiom in `GrepPcre2.lean`) and is modeled separately from
  `GrepPcre2CoreContract` via `AeneasStrCharsNextContract`.
- Host OS allocation assumption: deterministic PCRE2 JIT stack rejection
  (`m = 0 ∨ m > Usize.max - 8192`) is modeled explicitly by
  `JitStackAllocValid`; general host out-of-memory failures in `malloc` /
  `pcre2_match_context_create` / `pcre2_match_data_create_from_pattern` remain
  an environmental non-OOM assumption on allocating Rust/PCRE2 operations.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.ops.function
open Specs.External Specs.Utf8 grep_pcre2

namespace Specs.GrepPcre2

/-! ## Short aliases for extracted stdlib/pcre2 types and operations -/

open Aeneas.Std.core.str.iter in
/-- Short alias for `core.str.iter.Chars`. -/
abbrev StrChars := Chars

open Aeneas.Std.core.str.iter in
/-- Short alias for `Aeneas.Std.StringIter`'s opaque `core.str.iter.IteratorChars.next`. -/
noncomputable abbrev strCharsNext := IteratorChars.next

open grep_pcre2.grep_matcher in
/-- Short alias for unstitched consumer-local `grep_pcre2.grep_matcher.Match`. -/
abbrev ConsumerMatch := Match

open grep_pcre2.grep_matcher in
/-- Short alias for unstitched consumer-local `grep_pcre2.grep_matcher.Match.new`. -/
noncomputable abbrev consumerMatchNew := Match.new

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.RegexBuilder`. -/
abbrev Pcre2RB := RegexBuilder

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.Regex`. -/
abbrev Pcre2Regex := Regex

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.Match`. -/
abbrev Pcre2Match := Match

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.CaptureLocations`. -/
abbrev Pcre2Locs := CaptureLocations

open grep_pcre2.pcre2.bytes in
/-- Short alias for `pcre2.bytes.Matches`. -/
abbrev Pcre2Matches := Matches

/-- Short alias for `pcre2.error.Error`. -/
abbrev Pcre2Err := pcre2.error.Error

open grep_pcre2.std.collections.hash.map grep_pcre2.std.hash.random in
/-- Short alias for `HashMap<String, usize, RandomState, Global>`. -/
abbrev CaptureNameMap := HashMap String Usize RandomState alloc.alloc.Global

open grep_pcre2.pcre2.error.Error.Insts in
/-- Extracted `Display` instance for `pcre2::error::Error`. -/
noncomputable def pcre2ErrDisplay : core.fmt.Display Pcre2Err :=
  CoreFmtDisplay

open grep_pcre2.alloc.string in
/-- Extracted `ToString::to_string` on `pcre2::error::Error`. -/
noncomputable def pcre2ErrToString : Pcre2Err → Result String :=
  ToString.Blanket.to_string pcre2ErrDisplay

open grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<String as Deref<str>>::deref`. -/
noncomputable def pcre2StrDeref : String → Result Str :=
  CoreOpsDerefDerefStr.deref

open grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<String as Clone>::clone`. -/
noncomputable def pcre2StrClone : String → Result String :=
  CoreCloneClone.clone

open grep_pcre2.alloc.string grep_pcre2.Str.Insts in
/-- Extracted `<str as ToString>::to_string`. -/
noncomputable def pcre2ToStrFromStr : Str → Result String :=
  ToString.Blanket.to_string CoreFmtDisplay

open grep_pcre2.alloc.string grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<String as ToString>::to_string`. -/
noncomputable def pcre2ToStrFromString : String → Result String :=
  ToString.Blanket.to_string CoreFmtDisplay

open grep_pcre2.alloc.slice grep_pcre2.Slice.Insts grep_pcre2.alloc.string.String.Insts in
/-- Extracted `alloc::slice::Slice::join` for `&[String]` with `&str`. -/
noncomputable def pcre2SliceJoin : Slice String → Str → Result String :=
  Slice.join (AllocSliceJoinShared0StrString CoreBorrowBorrowStr)

open grep_pcre2.Slice.Insts grep_pcre2.alloc.string.String.Insts in
/-- Extracted `<[String] as Join<&str>>::join`. -/
noncomputable def pcre2JoinTrait : Slice String → Str → Result String :=
  AllocSliceJoinShared0StrString.join CoreBorrowBorrowStr

open grep_pcre2.std.collections.hash.map in
/-- Extracted `HashMap::<String, usize>::new`. -/
noncomputable def pcre2HashMapNew : Result CaptureNameMap :=
  HashMapKVRandomStateGlobal.new String Usize

open grep_pcre2.std.collections.hash.map grep_pcre2.std.hash.random in
open grep_pcre2.alloc.string.String.Insts in
/-- Extracted `HashMap::<String, usize>::insert`. -/
noncomputable def pcre2HashMapInsert :
    CaptureNameMap → String → Usize → Result (Option Usize × CaptureNameMap) :=
  HashMap.insert CoreCmpEq CoreHashHash RandomState.Insts.CoreHashBuildHasherDefaultHasher

open grep_pcre2.std.collections.hash.map grep_pcre2.std.hash.random in
open grep_pcre2.alloc.string.String.Insts grep_pcre2.Str.Insts in
/-- Extracted `HashMap::<String, usize>::get` with `&str`. -/
noncomputable def pcre2HashMapGet : CaptureNameMap → Str → Result (Option Usize) :=
  HashMap.get CoreCmpEq CoreHashHash RandomState.Insts.CoreHashBuildHasherDefaultHasher
    CoreBorrowBorrowStr CoreHashHash CoreCmpEq

open grep_pcre2.std.collections.hash.map.HashMap.Insts in
open grep_pcre2.alloc.string grep_pcre2.std.hash.random in
/-- Extracted `HashMap::<String, usize>::clone`. -/
noncomputable def pcre2HashMapClone : CaptureNameMap → Result CaptureNameMap :=
  CoreCloneClone.clone String.Insts.CoreCloneClone core.clone.CloneUsize
    RandomState.Insts.CoreCloneClone core.clone.CloneGlobal

open grep_pcre2.pcre2.bytes.RegexBuilder.Insts in
/-- Extracted `pcre2::bytes::RegexBuilder::clone`. -/
noncomputable def pcre2RBClone : Pcre2RB → Result Pcre2RB :=
  CoreCloneClone.clone

open grep_pcre2.pcre2.bytes.Regex.Insts in
/-- Extracted `pcre2::bytes::Regex::clone`. -/
noncomputable def pcre2RegexClone : Pcre2Regex → Result Pcre2Regex :=
  CoreCloneClone.clone

open grep_pcre2.pcre2.bytes.CaptureLocations.Insts in
/-- Extracted `pcre2::bytes::CaptureLocations::clone`. -/
noncomputable def pcre2LocsClone : Pcre2Locs → Result Pcre2Locs :=
  CoreCloneClone.clone

open grep_pcre2.pcre2.bytes.Matches.Insts in
/-- Extracted `<pcre2::bytes::Matches as Iterator>::next`. -/
noncomputable def pcre2MatchesNext :
    Pcre2Matches → Result (Option (core.result.Result Pcre2Match Pcre2Err) × Pcre2Matches) :=
  CoreIterTraitsIteratorIteratorResultMatchError.next

/-! ## Representable-string domain, `pcre2::escape`, and source expansion bounds -/

/-- Representability domain for Rust `String` / `&str` values within Rust's
`isize::MAX` byte allocation ceiling (`Isize.max.toNat ≤ Usize.max`). -/
def StringRepresentable (s : String) : Prop :=
  (stringUtf8Bytes s).length ≤ Isize.max.toNat

/-- Valid UTF-8 `Str` whose byte length also fits within Rust's `isize::MAX`
allocation ceiling, exposing its unique decoded `String` via shared `Specs.Utf8`. -/
def StrRepresentable (s : Str) (str : String) : Prop :=
  s.val = stringUtf8Bytes str ∧ StringRepresentable str

/-- Exact PCRE2 regex metacharacter predicate matching `pcre2 0.2.11`
`pcre2::ffi::escape::is_meta_character`. -/
def isPcre2MetaChar (c : Char) : Bool :=
  c == '\\' || c == '.' || c == '+' || c == '*' || c == '?' ||
  c == '(' || c == ')' || c == '|' || c == '[' || c == ']' ||
  c == '{' || c == '}' || c == '^' || c == '$' || c == '#' || c == '-'

/-- Exact character-level transformation of `pcre2::ffi::escape`. -/
def pcre2EscapeChars : List Char → List Char
  | [] => []
  | c :: rest =>
    if isPcre2MetaChar c then '\\' :: c :: pcre2EscapeChars rest
    else c :: pcre2EscapeChars rest

/-- Exact mathematical model of `pcre2::ffi::escape`: prepends `'\\'` to every
PCRE2 regex metacharacter in `s`. -/
def pcre2Escape (s : String) : String :=
  String.ofList (pcre2EscapeChars s.toList)

/-- Exact per-pattern grouped string constructed in Rust `build_many`. -/
def rustGroupedPattern (fixedStrings : Bool) (pat : String) : String :=
  "(?:" ++ (if fixedStrings then pcre2Escape pat else pat) ++ ")"

/-- Exact base pattern string constructed in Rust `build_many` before
`whole_line`/`word` wrapping. -/
def rustBasePattern (fixedStrings : Bool) (pats : List String) : String :=
  if pats.isEmpty then "[^\\S\\s]"
  else String.intercalate "|" (pats.map (rustGroupedPattern fixedStrings))

/-- Exact final pattern string constructed in Rust `build_many` after
`whole_line`/`word` wrapping. -/
def rustFinalPattern (fixedStrings wholeLine word : Bool) (pats : List String) : String :=
  let base := rustBasePattern fixedStrings pats
  if wholeLine then "(?m:^)(?:" ++ base ++ ")(?m:$)"
  else if word then "(?<!\\w)(?:" ++ base ++ ")(?!\\w)"
  else base

/-- `Vec<String>::with_capacity(patterns.len())` allocation-capacity domain
(`sizeof(String) = 3 * wordBytes`). -/
def BuildManyCapacityValid (patternsLen : Nat) : Prop :=
  patternsLen * (3 * (System.Platform.numBits / 8)) ≤ Isize.max.toNat

/-- Source-grounded Rust allocation-expansion guard for `build_many`:
bounds the `Vec<String>` reservation, every escaped component, every grouped
`(?:...)` element (+4 bytes), the `|`-joined base pattern, and the final
`whole_line` (+16 bytes) or `word` (+17 bytes) wrapped pattern against Rust's
`isize::MAX` allocation ceiling (independent of Aeneas `fmt::Arguments` erasure). -/
def BuildManySourceExpansionValid (fixedStrings wholeLine word : Bool)
    (pats : List String) : Prop :=
  BuildManyCapacityValid pats.length ∧
  (fixedStrings = true → ∀ p ∈ pats, StringRepresentable (pcre2Escape p)) ∧
  (∀ p ∈ pats, StringRepresentable (rustGroupedPattern fixedStrings p)) ∧
  StringRepresentable (rustBasePattern fixedStrings pats) ∧
  StringRepresentable (rustFinalPattern fixedStrings wholeLine word pats)

/-- Source-grounded Rust allocation-expansion guard for singleton `build` and
`RegexMatcher::new`, derived directly from `BuildManySourceExpansionValid`. -/
def BuildSourceExpansionValid (fixedStrings wholeLine word : Bool) (pat : String) : Prop :=
  BuildManySourceExpansionValid fixedStrings wholeLine word [pat]

/-- Kernel-verified literal identities for `toStr` constants used in `grep_pcre2`. -/
theorem toStr_pipe_eq : (toStr "|").val = stringUtf8Bytes "|" := by decide +kernel
theorem toStr_empty_sentinel_eq : (toStr "[^\\S\\s]").val = stringUtf8Bytes "[^\\S\\s]" := by
  decide +kernel
theorem toStr_regex_error_eq : (toStr "regex error").val = stringUtf8Bytes "regex error" := by
  decide +kernel
theorem strToString_pipe : strToString (toStr "|") = some "|" :=
  strToString_of_utf8Bytes (toStr "|") "|" toStr_pipe_eq
theorem strToString_empty_sentinel : strToString (toStr "[^\\S\\s]") = some "[^\\S\\s]" :=
  strToString_of_utf8Bytes (toStr "[^\\S\\s]") "[^\\S\\s]" toStr_empty_sentinel_eq

/-! ## Pure `Error` semantic payload vs `description` models and formatter stub helper -/

/-- Exact Rust `<Error as Display>::fmt` payload text (the inner `String` of
`ErrorKind::Regex(s)`), distinct from static `Error::description`. -/
def errorDisplayPayload (e : error.Error) : String :=
  match e.kind with
  | .Regex s => s

/-- Exact Rust `<Error as std::error::Error>::description` static string. -/
def errorDescriptionText : String := "regex error"

/-- Shared postcondition for Aeneas's simplified `core.fmt.Formatter` stub
(`write_fmt` and `debug_*_finish` unconditionally return `(.Ok (), f)`). -/
def AeneasFmtStubPost (f : core.fmt.Formatter)
    (res : core.result.Result Unit core.fmt.Error) (f' : core.fmt.Formatter) : Prop :=
  f' = f ∧
  match res with
  | .Ok u => u = ()
  | .Err _ => False

theorem errorDisplayPayload_distinguishes :
    errorDisplayPayload { kind := .Regex "first" } ≠
      errorDisplayPayload { kind := .Regex "second" } ∧
    errorDisplayPayload { kind := .Regex "syntax error" } ≠ errorDescriptionText := by
  decide

/-! ## Pure PCRE2 options, JIT policy, complete JIT stack bounds, and Unicode 18.0.0 -/

/-- Mutually exclusive PCRE2 JIT mode matching `pcre2::bytes::JITChoice`
(`Never`, `Always`, `Attempt`) with last-call-wins setter semantics. -/
inductive JitChoice where
  | never
  | always
  | attempt
  deriving DecidableEq, Repr

/-- Non-JIT PCRE2 compilation and matching options. -/
structure Pcre2MatchOpts where
  caseless : Bool := false
  dotall : Bool := false
  extended : Bool := false
  multi_line : Bool := false
  crlf : Bool := false
  ucp : Bool := false
  utf : Bool := false
  deriving DecidableEq

/-- Effective UTF matching mode: enabling `ucp` implies UTF mode in PCRE2. -/
def Pcre2MatchOpts.effectiveUtf (opts : Pcre2MatchOpts) : Bool :=
  opts.utf || opts.ucp

/-- Pure configuration view of a `pcre2::bytes::RegexBuilder`. -/
structure Pcre2BuilderConfig where
  caseless : Bool := false
  dotall : Bool := false
  extended : Bool := false
  multi_line : Bool := false
  crlf : Bool := false
  ucp : Bool := false
  utf : Bool := false
  jit : JitChoice := .never
  max_jit_stack_size : Option Usize := none
  deriving DecidableEq

/-- Project the non-JIT compilation/matching options of a `Pcre2BuilderConfig`. -/
def Pcre2BuilderConfig.matchOpts (cfg : Pcre2BuilderConfig) : Pcre2MatchOpts := {
  caseless := cfg.caseless
  dotall := cfg.dotall
  extended := cfg.extended
  multi_line := cfg.multi_line
  crlf := cfg.crlf
  ucp := cfg.ucp
  utf := cfg.utf
}

/-- Effective UTF matching mode of a `Pcre2BuilderConfig` (`utf || ucp`). -/
def Pcre2BuilderConfig.effectiveUtf (cfg : Pcre2BuilderConfig) : Bool :=
  cfg.matchOpts.effectiveUtf

/-- Bundled PCRE2 `STACK_GROWTH_RATE` constant (`8192` bytes in
`pcre2-sys 0.2.10`, `pcre2_jit_compile.c:106`). -/
def pcre2JitStackGrowthRate : Nat := 8192

/-- Complete deterministic non-rejection domain for PCRE2 custom JIT stack
creation (`pcre2_jit_stack_create` in `pcre2-sys 0.2.10`, `pcre2_jit_misc.c:140`):
when `jitActive = true` and `maxStack = some m`, PCRE2 deterministically returns
`NULL` (causing `MatchData::new` to panic) iff `m = 0` or
`m > Usize.max - 8192`. Host OS out-of-memory failures remain a separate
environmental non-OOM assumption. -/
def JitStackAllocValid (jitActive : Bool) (maxStack : Option Usize) : Prop :=
  jitActive = true →
  match maxStack with
  | none => True
  | some m => 1 ≤ m.val ∧ m.val ≤ Usize.max - pcre2JitStackGrowthRate

/-- Exact sorted `(lo, hi, step)` table for the Unicode 18.0.0 `Uppercase`
property (`Lu ∪ Other_Uppercase`), verified against `rustc 1.101.0`
`char::is_uppercase` over every Unicode scalar value `U+0000..=U+10FFFF`. -/
def rustUnicodeUppercaseTable : List (Nat × Nat × Nat) := [
  (0x41, 0x5A, 1), (0xC0, 0xD6, 1), (0xD8, 0xDE, 1), (0x100, 0x136, 2),
  (0x139, 0x147, 2), (0x14A, 0x178, 2), (0x179, 0x17D, 2), (0x181, 0x182, 1),
  (0x184, 0x186, 2), (0x187, 0x189, 2), (0x18A, 0x18B, 1), (0x18E, 0x191, 1),
  (0x193, 0x194, 1), (0x196, 0x198, 1), (0x19C, 0x19D, 1), (0x19F, 0x1A0, 1),
  (0x1A2, 0x1A6, 2), (0x1A7, 0x1A9, 2), (0x1AC, 0x1AE, 2), (0x1AF, 0x1B1, 2),
  (0x1B2, 0x1B3, 1), (0x1B5, 0x1B7, 2), (0x1B8, 0x1B8, 1), (0x1BC, 0x1BC, 1),
  (0x1C4, 0x1C4, 1), (0x1C7, 0x1C7, 1), (0x1CA, 0x1CA, 1), (0x1CD, 0x1DB, 2),
  (0x1DE, 0x1EE, 2), (0x1F1, 0x1F1, 1), (0x1F4, 0x1F6, 2), (0x1F7, 0x1F8, 1),
  (0x1FA, 0x232, 2), (0x23A, 0x23B, 1), (0x23D, 0x23E, 1), (0x241, 0x243, 2),
  (0x244, 0x246, 1), (0x248, 0x24E, 2), (0x370, 0x372, 2), (0x376, 0x376, 1),
  (0x37F, 0x37F, 1), (0x386, 0x388, 2), (0x389, 0x38A, 1), (0x38C, 0x38E, 2),
  (0x38F, 0x391, 2), (0x392, 0x3A1, 1), (0x3A3, 0x3AB, 1), (0x3CF, 0x3CF, 1),
  (0x3D2, 0x3D4, 1), (0x3D8, 0x3EE, 2), (0x3F4, 0x3F4, 1), (0x3F7, 0x3F9, 2),
  (0x3FA, 0x3FA, 1), (0x3FD, 0x42F, 1), (0x460, 0x480, 2), (0x48A, 0x4C0, 2),
  (0x4C1, 0x4CD, 2), (0x4D0, 0x52E, 2), (0x531, 0x556, 1), (0x10A0, 0x10C5, 1),
  (0x10C7, 0x10C7, 1), (0x10CD, 0x10CD, 1), (0x13A0, 0x13F5, 1), (0x1C89, 0x1C89, 1),
  (0x1C90, 0x1CBA, 1), (0x1CBD, 0x1CBF, 1), (0x1E00, 0x1E94, 2), (0x1E9E, 0x1EFE, 2),
  (0x1F08, 0x1F0F, 1), (0x1F18, 0x1F1D, 1), (0x1F28, 0x1F2F, 1), (0x1F38, 0x1F3F, 1),
  (0x1F48, 0x1F4D, 1), (0x1F59, 0x1F5F, 2), (0x1F68, 0x1F6F, 1), (0x1FB8, 0x1FBB, 1),
  (0x1FC8, 0x1FCB, 1), (0x1FD8, 0x1FDB, 1), (0x1FE8, 0x1FEC, 1), (0x1FF8, 0x1FFB, 1),
  (0x2102, 0x2102, 1), (0x2107, 0x2107, 1), (0x210B, 0x210D, 1), (0x2110, 0x2112, 1),
  (0x2115, 0x2115, 1), (0x2119, 0x211D, 1), (0x2124, 0x212A, 2), (0x212B, 0x212D, 1),
  (0x2130, 0x2133, 1), (0x213E, 0x213F, 1), (0x2145, 0x2145, 1), (0x2160, 0x216F, 1),
  (0x2183, 0x2183, 1), (0x24B6, 0x24CF, 1), (0x2C00, 0x2C2F, 1), (0x2C60, 0x2C62, 2),
  (0x2C63, 0x2C64, 1), (0x2C67, 0x2C6D, 2), (0x2C6E, 0x2C70, 1), (0x2C72, 0x2C72, 1),
  (0x2C75, 0x2C75, 1), (0x2C7E, 0x2C80, 1), (0x2C82, 0x2CE2, 2), (0x2CEB, 0x2CED, 2),
  (0x2CF2, 0x2CF2, 1), (0xA640, 0xA66C, 2), (0xA680, 0xA69A, 2), (0xA722, 0xA72E, 2),
  (0xA732, 0xA76E, 2), (0xA779, 0xA77D, 2), (0xA77E, 0xA786, 2), (0xA78B, 0xA78D, 2),
  (0xA790, 0xA792, 2), (0xA796, 0xA7AA, 2), (0xA7AB, 0xA7AE, 1), (0xA7B0, 0xA7B4, 1),
  (0xA7B6, 0xA7C4, 2), (0xA7C5, 0xA7C7, 1), (0xA7C9, 0xA7CB, 2), (0xA7CC, 0xA7DC, 2),
  (0xA7DD, 0xA7DD, 1), (0xA7E2, 0xA7E2, 1), (0xA7F5, 0xA7F5, 1), (0xAB6C, 0xAB6D, 1),
  (0xFF21, 0xFF3A, 1), (0x10400, 0x10427, 1), (0x104B0, 0x104D3, 1), (0x10570, 0x1057A, 1),
  (0x1057C, 0x1058A, 1), (0x1058C, 0x10592, 1), (0x10594, 0x10595, 1), (0x10C80, 0x10CB2, 1),
  (0x10D50, 0x10D65, 1), (0x118A0, 0x118BF, 1), (0x16E40, 0x16E5F, 1), (0x16EA0, 0x16EB8, 1),
  (0x1D400, 0x1D419, 1), (0x1D434, 0x1D44D, 1), (0x1D468, 0x1D481, 1), (0x1D49C, 0x1D49E, 2),
  (0x1D49F, 0x1D49F, 1), (0x1D4A2, 0x1D4A2, 1), (0x1D4A5, 0x1D4A6, 1), (0x1D4A9, 0x1D4AC, 1),
  (0x1D4AE, 0x1D4B5, 1), (0x1D4D0, 0x1D4E9, 1), (0x1D504, 0x1D505, 1), (0x1D507, 0x1D50A, 1),
  (0x1D50D, 0x1D514, 1), (0x1D516, 0x1D51C, 1), (0x1D538, 0x1D539, 1), (0x1D53B, 0x1D53E, 1),
  (0x1D540, 0x1D544, 1), (0x1D546, 0x1D546, 1), (0x1D54A, 0x1D550, 1), (0x1D56C, 0x1D585, 1),
  (0x1D5A0, 0x1D5B9, 1), (0x1D5D4, 0x1D5ED, 1), (0x1D608, 0x1D621, 1), (0x1D63C, 0x1D655, 1),
  (0x1D670, 0x1D689, 1), (0x1D6A8, 0x1D6C0, 1), (0x1D6E2, 0x1D6FA, 1), (0x1D71C, 0x1D734, 1),
  (0x1D756, 0x1D76E, 1), (0x1D790, 0x1D7A8, 1), (0x1D7CA, 0x1D7CA, 1), (0x1DF40, 0x1DF40, 1),
  (0x1DF48, 0x1DF4A, 2), (0x1DF4D, 0x1DF4D, 1), (0x1DF51, 0x1DF51, 1), (0x1DF68, 0x1DF6E, 2),
  (0x1DF72, 0x1DF7E, 2), (0x1E900, 0x1E921, 1), (0x1F130, 0x1F149, 1), (0x1F150, 0x1F169, 1),
  (0x1F170, 0x1F189, 1)
]

/-- Complete executable model of Rust `char::is_uppercase` (Unicode 18.0.0)
over every Unicode scalar value. -/
def rustUnicodeUppercase (c : Char) : Bool :=
  let n := c.val.toNat
  rustUnicodeUppercaseTable.any fun (lo, hi, step) =>
    lo ≤ n && n ≤ hi && (n - lo) % step == 0

/-- Complete Unicode `Uppercase` specification: exact extensional agreement
with `rustUnicodeUppercase` across all Unicode scalar values. -/
def RustUnicodeUppercaseSpec (isUpper : Char → Bool) : Prop :=
  ∀ c : Char, isUpper c = rustUnicodeUppercase c

/-- Lean's ASCII-only `Char.isUpper` provably fails `RustUnicodeUppercaseSpec`
(witnessed by `'É'`). -/
theorem char_isUpper_not_rust_unicode : ¬ RustUnicodeUppercaseSpec Char.isUpper := by
  intro h
  have hE := h 'É'
  have hL : Char.isUpper 'É' = false := by decide
  have hR : rustUnicodeUppercase 'É' = true := by decide
  rw [hL, hR] at hE
  cases hE

/-- Pure model of `grep_pcre2::matcher::has_uppercase_literal`:
scans characters left-to-right, skipping any character immediately following
`'\\'`, and returns `true` iff any unescaped character satisfies `isUpper`. -/
def hasUppercaseLiteralChars (isUpper : Char → Bool) : List Char → Bool
  | [] => false
  | '\\' :: [] => false
  | '\\' :: _ :: rest => hasUppercaseLiteralChars isUpper rest
  | c :: rest => if isUpper c then true else hasUppercaseLiteralChars isUpper rest

/-- Effective builder config after applying `case_smart` to `basePat`:
enables `caseless := true` iff `caseSmart` is `true` and `basePat` contains no
unescaped Unicode uppercase literal. -/
def applySmartCaseConfig (baseCfg : Pcre2BuilderConfig) (isUpper : Char → Bool)
    (caseSmart : Bool) (basePat : String) : Pcre2BuilderConfig :=
  if caseSmart && !hasUppercaseLiteralChars isUpper basePat.toList then
    { baseCfg with caseless := true }
  else
    baseCfg

/-- Pure capture-name map built from `regex.capture_names()` by inserting
`(name, i)` for each `some name` at index `i` (last occurrence wins), reusing
Aeneas's checked `UScalar.tryMkOpt .Usize`. -/
def buildCaptureNamesSpec (names : List (Option String)) : String → Option Usize :=
  let rec go (idx : Nat) :
      List (Option String) → (String → Option Usize) → (String → Option Usize)
    | [], acc => acc
    | none :: rest, acc => go (idx + 1) rest acc
    | some n :: rest, acc =>
      let acc' := fun k =>
        if k = n then UScalar.tryMkOpt .Usize idx else acc k
      go (idx + 1) rest acc'
  go 0 names (fun _ => none)

/-! ## Unified PCRE2 iterator stream, empty-match advance, and trace refinement -/

/-- Observed prefix of `pcre2::bytes::Matches`:
- `done`: iterator exhausted (`next` returns `none`);
- `err msg`: iterator yields `some (.Err e)` with `errStr e = msg` (successor
  state after an engine error is unconstrained, matching `pcre2 0.2.11`);
- `matchCons (s, e) rest`: iterator yields `some (.Ok pm)` with span `(s, e)`
  and strictly smaller remaining stream `rest`. -/
inductive Pcre2IterStream where
  | done : Pcre2IterStream
  | err : String → Pcre2IterStream
  | matchCons : (Usize × Usize) → Pcre2IterStream → Pcre2IterStream
  deriving DecidableEq

/-- Exact well-formedness of a `Pcre2IterStream` relative to a haystack of length
`hayLen`, matching `pcre2 0.2.11`'s `Matches::next` empty-match suppression:
every yielded span is in-bounds (`s ≤ e ≤ hayLen`), consecutive spans are
non-overlapping (`pe ≤ s`), and any empty match immediately after a prior match
(whether empty or nonempty) is suppressed (`s = e → pe < s`, and `ps = pe → pe < s`). -/
def Pcre2IterStreamValid (hayLen : Nat) : Pcre2IterStream → Option (Usize × Usize) → Prop
  | .done, _ => True
  | .err _, _ => True
  | .matchCons (s, e) rest, prev =>
    s.val ≤ e.val ∧ e.val ≤ hayLen ∧
    (match prev with
     | none => True
     | some (ps, pe) =>
       if ps.val = pe.val || s.val = e.val then pe.val < s.val else pe.val ≤ s.val) ∧
    Pcre2IterStreamValid hayLen rest (some (s, e))

/-- Exact pure model of `pcre2 0.2.11`'s `Matches::next` iterator loop derived
directly from the unified leftmost-first search function `search`:
advances `lastEnd := e + 1` on empty matches (skipping any empty match with
`some e = lastMatch`) and `lastEnd := e` on non-empty matches, terminating in at
most `hay.length + 1` steps. -/
def pcre2IterStreamFromSearch
    (search : List U8 → Nat → core.result.Result (Option (Usize × Usize)) String)
    (hay : List U8) : Pcre2IterStream :=
  go (hay.length + 1) 0 none
where
  go : Nat → Nat → Option Nat → Pcre2IterStream
    | 0, _, _ => .done
    | fuel + 1, lastEnd, lastMatch =>
      if lastEnd > hay.length then .done
      else
        match search hay lastEnd with
        | .Err msg => .err msg
        | .Ok none => .done
        | .Ok (some (s, e)) =>
          if s.val = e.val then
            if lastMatch = some e.val then
              go fuel (e.val + 1) lastMatch
            else
              .matchCons (s, e) (go fuel (e.val + 1) (some e.val))
          else
            .matchCons (s, e) (go fuel e.val (some e.val))

/-- A never-matching search function always produces the empty `.done` stream. -/
theorem pcre2IterStreamFromSearch_never_matches
    (search : List U8 → Nat → core.result.Result (Option (Usize × Usize)) String)
    (hay : List U8) (hnone : ∀ pos, pos ≤ hay.length → search hay pos = .Ok none) :
    pcre2IterStreamFromSearch search hay = .done := by
  unfold pcre2IterStreamFromSearch pcre2IterStreamFromSearch.go
  have h0 : ¬ (0 > hay.length) := Nat.not_lt_zero _
  simp [h0, hnone 0 (Nat.zero_le _)]

/-- Any in-bounds ordered search function produces a `Pcre2IterStreamValid` stream
(enforcing `pcre2 0.2.11`'s empty-match suppression after both empty and
non-empty prior matches). -/
theorem pcre2IterStreamFromSearch_valid
    (search : List U8 → Nat → core.result.Result (Option (Usize × Usize)) String)
    (hay : List U8)
    (hbounds : ∀ pos s e, pos ≤ hay.length → search hay pos = .Ok (some (s, e)) →
      pos ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ hay.length) :
    Pcre2IterStreamValid hay.length (pcre2IterStreamFromSearch search hay) none := by
  suffices ∀ fuel lastEnd prev,
      (match prev with
       | none => True
       | some (ps, pe) =>
         if ps.val = pe.val then pe.val < lastEnd else pe.val ≤ lastEnd) →
      Pcre2IterStreamValid hay.length
        (pcre2IterStreamFromSearch.go search hay fuel lastEnd (prev.map (fun p => p.2.val)))
        prev by
    exact this (hay.length + 1) 0 none trivial
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _
    simp [pcre2IterStreamFromSearch.go, Pcre2IterStreamValid]
  | succ k ih =>
    intro lastEnd prev hprev
    unfold pcre2IterStreamFromSearch.go
    split
    · simp [Pcre2IterStreamValid]
    · rename_i hnotgt
      have hpos : lastEnd ≤ hay.length := by scalar_tac
      cases hs : search hay lastEnd with
      | Err msg => simp [Pcre2IterStreamValid]
      | Ok opt =>
        cases opt with
        | none => simp [Pcre2IterStreamValid]
        | some sp =>
          rcases sp with ⟨s, e⟩
          have ⟨hge, hle, hlen⟩ := hbounds lastEnd s e hpos hs
          dsimp only
          by_cases hemp : s.val = e.val
          · simp only [hemp, ↓reduceIte]
            by_cases hskip : prev.map (fun p => p.2.val) = some e.val
            · simp only [hskip, ↓reduceIte]
              rw [← hskip]
              apply ih (e.val + 1) prev
              cases prev with
              | none => trivial
              | some p =>
                rcases p with ⟨ps, pe⟩
                simp only [Option.map_some, Option.some.injEq] at hskip
                dsimp only
                split <;> scalar_tac
            · simp only [hskip, ↓reduceIte]
              refine ⟨hle, hlen, ?_, ?_⟩
              · cases prev with
                | none => trivial
                | some p =>
                  rcases p with ⟨ps, pe⟩
                  simp only [Option.map_some, Option.some.injEq] at hskip
                  dsimp only at hprev ⊢
                  simp only [hemp, decide_true, Bool.or_true, ↓reduceIte]
                  split at hprev <;> scalar_tac
              · exact ih (e.val + 1) (some (s, e)) (by simp [hemp])
          · simp only [hemp, ↓reduceIte]
            refine ⟨hle, hlen, ?_, ?_⟩
            · cases prev with
              | none => trivial
              | some p =>
                rcases p with ⟨ps, pe⟩
                dsimp only at hprev ⊢
                simp only [hemp, decide_false, Bool.or_false]
                split at hprev
                · rename_i hpeq; simp only [hpeq, decide_true, ↓reduceIte]; scalar_tac
                · rename_i hpne; simp only [hpne, decide_false, Bool.false_eq_true, ↓reduceIte]
                  scalar_tac
            · exact ih e.val (some (s, e)) (by simp [hemp])

/-- Single unified observable trace of `RegexMatcher::try_find_iter`:
records the exact sequence of `(stateBefore, span)` steps actually executed
(stopping immediately at the first `Ok false`, `Err e`, engine error, or
exhaustion), the final callback state, and the final nested `Result`. -/
structure Pcre2IterTrace (F E : Type) where
  steps : List (F × (Usize × Usize))
  finalState : F
  status : core.result.Result (core.result.Result Unit E) error.Error

/-- Exact list of spans delivered to the callback along a trace. -/
def Pcre2IterTrace.delivered {F E : Type} (t : Pcre2IterTrace F E) : List (Usize × Usize) :=
  t.steps.map Prod.snd

/-- Single pure trace + status specification of `RegexMatcher::try_find_iter`. -/
def pcre2TryFindIterTrace {M F E : Type} (mkMatch : Usize → Usize → M)
    (cbFn : F → M → core.result.Result Bool E × F) :
    Pcre2IterStream → F → Pcre2IterTrace F E
  | .done, f => { steps := [], finalState := f, status := .Ok (.Ok ()) }
  | .err msg, f => { steps := [], finalState := f, status := .Err { kind := .Regex msg } }
  | .matchCons (s, e) rest, f =>
    let (r, f') := cbFn f (mkMatch s e)
    match r with
    | .Ok true =>
      let tail := pcre2TryFindIterTrace mkMatch cbFn rest f'
      { steps := (f, (s, e)) :: tail.steps, finalState := tail.finalState, status := tail.status }
    | .Ok false => { steps := [(f, (s, e))], finalState := f', status := .Ok (.Ok ()) }
    | .Err err => { steps := [(f, (s, e))], finalState := f', status := .Ok (.Err err) }

/-- Exact list of `(stateBefore, matchArg)` pairs invoked along a
`try_find_iter` execution, projected directly from `pcre2TryFindIterTrace`. -/
def pcre2ReachableCalls {M F E : Type} (mkMatch : Usize → Usize → M)
    (cbFn : F → M → core.result.Result Bool E × F)
    (stream : Pcre2IterStream) (initState : F) : List (F × M) :=
  (pcre2TryFindIterTrace mkMatch cbFn stream initState).steps.map
    fun (st, (s, e)) => (st, mkMatch s e)

/-- Reachability-guarded callback contract for `RegexMatcher::try_find_iter`. -/
def Pcre2CallbackModel {M F E : Type}
    (fnInst : FnMut F M (core.result.Result Bool E))
    (mkMatch : Usize → Usize → M)
    (cbFn : F → M → core.result.Result Bool E × F)
    (stream : Pcre2IterStream) (initState : F) : Prop :=
  ∀ (st : F) (m : M),
    (st, m) ∈ pcre2ReachableCalls mkMatch cbFn stream initState →
    fnInst.call_mut st m ⦃ ((r, st') : core.result.Result Bool E × F) =>
      (r, st') = cbFn st m ⦄

/-- Instrumented trace-refinement callback state: tracks the underlying state
`st`, the exact count of invocations so far, and the reversed/ordered list of
delivered spans, panicking immediately on any out-of-bounds or post-stop call
and encoding the exact observed `(delivered, finalState)` in its stop error. -/
structure Pcre2TraceObserver (F : Type) where
  state : F
  idx : Nat
  log : List (Usize × Usize)

/-- Budget-checked instrumented `FnMut` wrapper for `try_find_iter` that
verifies every delivered match against the reference trace, panics if called
past `expected.length` or after a stop, and returns the exact observed
`(delivered, finalState)` on `Ok false` or `Err e`. -/
def pcre2TraceObserverFnMut {F E : Type}
    (matchRange : ConsumerMatch → Usize × Usize)
    (cbFn : F → ConsumerMatch → core.result.Result Bool E × F)
    (budget : Nat) :
    FnMut (Pcre2TraceObserver F) ConsumerMatch
      (core.result.Result Bool (Option E × List (Usize × Usize) × F)) := {
  FnOnceInst := {
    call_once := fun obs m =>
      if obs.idx ≥ budget then fail .panic
      else
        let (r, st') := cbFn obs.state m
        let log' := obs.log ++ [matchRange m]
        match r with
        | .Ok true => ok (.Ok true)
        | .Ok false => ok (.Err (none, log', st'))
        | .Err e => ok (.Err (some e, log', st'))
  }
  call_mut := fun obs m =>
    if obs.idx ≥ budget then fail .panic
    else
      let (r, st') := cbFn obs.state m
      let log' := obs.log ++ [matchRange m]
      let obs' : Pcre2TraceObserver F := { state := st', idx := obs.idx + 1, log := log' }
      match r with
      | .Ok true => ok (.Ok true, obs')
      | .Ok false => ok (.Err (none, log', st'), obs')
      | .Err e => ok (.Err (some e, log', st'), obs')
}

/-! ## Shared postcondition helpers for setter and compilation families -/

/-- Shared postcondition for pure local `RegexMatcherBuilder` setters. -/
def LocalSetterPost (expected : matcher.RegexMatcherBuilder)
    (b' : matcher.RegexMatcherBuilder)
    (back : matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder) : Prop :=
  b' = expected ∧ ∀ b, back b = b

/-- Shared postcondition for `pcre2`-delegating `RegexMatcherBuilder` setters. -/
def DelegatedSetterPost (builderCfg : Pcre2RB → Pcre2BuilderConfig)
    (self : matcher.RegexMatcherBuilder)
    (expectedCfg : Pcre2BuilderConfig)
    (b' : matcher.RegexMatcherBuilder)
    (back : matcher.RegexMatcherBuilder → matcher.RegexMatcherBuilder) : Prop :=
  builderCfg b'.builder = expectedCfg ∧
  b'.case_smart = self.case_smart ∧
  b'.word = self.word ∧
  b'.fixed_strings = self.fixed_strings ∧
  b'.whole_line = self.whole_line ∧
  ∀ b, back b = b

/-! ## Factored operation-level boundary contracts -/

/-- Model for `matcher::trace_final_regex` (`opaque-035-grep_pcre2-matcher-trace_final_regex`):
invoked on the final compiled pattern slice immediately prior to
`RegexBuilder::build` (both on compilation success and error; see
`build_many_empty_traces_before_build_spec` and
`build_many_traces_before_build_spec`). Runtime `log::Log` sink state
(enabled/disabled level and record fields) is an unmodeled global side effect
audited externally by the translation patch equivalence gate. -/
def TraceFinalRegexModel (f : Str → Result Unit) : Prop :=
  ∀ (s : Str) (pat : String),
    StrRepresentable s pat →
    f s ⦃ (u : Unit) => u = () ⦄

/-- Zero-parameter opaque contract (`opaque-035-grep_pcre2-matcher-trace_final_regex`). -/
def TraceFinalRegexContract : Prop :=
  TraceFinalRegexModel matcher.trace_final_regex

/-- Model for `Char::from<u8>`. -/
def CharFromU8Model (f : U8 → Result Char) : Prop :=
  ∀ (b : U8), f b ⦃ (c : Char) => c = Char.ofNat b.val ⦄

open grep_pcre2.Char.Insts in
/-- Zero-parameter external contract (`ext-grep_pcre2-Char`). -/
def GrepPcre2CharFromU8Contract : Prop :=
  CharFromU8Model CoreConvertFromU8.from

/-- Model for `<str as AsRef<str>>::as_ref`. -/
def StrAsRefModel (f : Str → Result Str) : Prop :=
  ∀ (s : Str), f s ⦃ (r : Str) => r = s ⦄

open grep_pcre2.Str.Insts in
/-- Zero-parameter external contract (`ext-grep_pcre2-Str`). -/
def GrepPcre2StrAsRefContract : Prop :=
  StrAsRefModel CoreConvertAsRefStr.as_ref

/-- Model for `<&T as AsRef<U>>::as_ref`. -/
def SharedAsRefModel
    (f : ∀ {T U : Type}, core.convert.AsRef T U → T → Result U) : Prop :=
  ∀ {T U : Type} (inst : core.convert.AsRef T U) (x : T) (P : U → Prop),
    inst.as_ref x ⦃ (r : U) => P r ⦄ →
    f inst x ⦃ (r : U) => P r ⦄

open grep_pcre2.Shared0T.Insts in
/-- Zero-parameter external contract (`ext-grep_pcre2-Shared0T`). -/
def GrepPcre2SharedAsRefContract : Prop :=
  SharedAsRefModel (fun inst => CoreConvertAsRef.as_ref inst)

/-- Model for `core::char::methods::Char::is_uppercase` constrained by complete
Unicode 18.0.0 `RustUnicodeUppercaseSpec`. -/
def CharIsUppercaseModel (isUpper : Char → Bool) (fUpper : Char → Result Bool) : Prop :=
  RustUnicodeUppercaseSpec isUpper ∧
  ∀ (c : Char), fUpper c ⦃ (b : Bool) => b = isUpper c ⦄

/-- Model for `core::hint::must_use`. -/
def HintMustUseModel (fMustUse : ∀ {T : Type}, T → Result T) : Prop :=
  ∀ {T : Type} (x : T), fMustUse x ⦃ (r : T) => r = x ⦄

/-- Model for `core::option::Option<&T>::copied`. -/
def OptionCopiedModel
    (fCopied : ∀ {T : Type}, core.marker.Copy T → Option T → Result (Option T)) : Prop :=
  ∀ {T : Type} (inst : core.marker.Copy T) (o : Option T),
    fCopied inst o ⦃ (r : Option T) => r = o ⦄

/-- Remaining byte slice of a `StrChars` iterator. -/
def charsRemainingBytes (it : StrChars) : List U8 :=
  let sl := it.iter.slice
  sl.val.drop it.iter.i

/-- Model for imported `Aeneas.Std.StringIter` opaque primitive
`core.str.iter.IteratorChars.next`: decodes valid RFC 3629 UTF-8 characters
strictly left-to-right, decreasing the remaining byte slice on each `some c`
step and terminating with `none` once exhausted. -/
def StrCharsNextModel
    (fNext : StrChars → Result (Option Char × StrChars)) : Prop :=
  ∀ (it : StrChars) (cs : List Char),
    decodeUtf8Chars (charsRemainingBytes it) = some cs →
    fNext it ⦃ ((o, it') : Option Char × StrChars) =>
      match cs with
      | [] => o = none ∧ charsRemainingBytes it' = []
      | c :: rest =>
        o = some c ∧
        decodeUtf8Chars (charsRemainingBytes it') = some rest ∧
        (charsRemainingBytes it').length < (charsRemainingBytes it).length ⦄

/-- Standalone contract for the imported `Aeneas.Std.StringIter` opaque
character iterator primitive `core.str.iter.IteratorChars.next` (distinct from
the crate-local `core.*` axioms under `ext-grep_pcre2-core`). -/
def AeneasStrCharsNextContract : Prop :=
  StrCharsNextModel strCharsNext

/-- Combined parameterized model for the reached crate-local `core.*` axioms
in `GrepPcre2.lean` (`Char::is_uppercase`, `hint::must_use`, `Option::copied`). -/
def GrepPcre2CoreModel (isUpper : Char → Bool)
    (fUpper : Char → Result Bool)
    (fMustUse : ∀ {T : Type}, T → Result T)
    (fCopied : ∀ {T : Type}, core.marker.Copy T → Option T → Result (Option T)) : Prop :=
  CharIsUppercaseModel isUpper fUpper ∧
  HintMustUseModel fMustUse ∧
  OptionCopiedModel fCopied

open grep_pcre2.core.char.methods grep_pcre2.core.hint grep_pcre2.core.option in
/-- Zero-parameter external contract (`ext-grep_pcre2-core`): bundles ONLY the
reached crate-local `core.*` axioms in `GrepPcre2.lean` (`Char::is_uppercase`,
`hint::must_use`, `Option::copied`; imported `IteratorChars.next` is accounted
for separately in `AeneasStrCharsNextContract`). -/
def GrepPcre2CoreContract : Prop :=
  ∃ isUpper : Char → Bool,
    GrepPcre2CoreModel isUpper Char.is_uppercase must_use OptionShared0T.copied

/-- Factored model for `<String as Deref<str>>::deref` on `StringRepresentable`. -/
def StringDerefModel (fDeref : String → Result Str) : Prop :=
  ∀ (s : String), StringRepresentable s →
    fDeref s ⦃ (r : Str) => r.val = stringUtf8Bytes s ⦄

/-- Shared guarded identity model on `StringRepresentable`, used by both
`<String as Clone>::clone` and `<String as ToString>::to_string`. -/
def StringIdModel (fId : String → Result String) : Prop :=
  ∀ (s : String), StringRepresentable s →
    fId s ⦃ (r : String) => r = s ⦄

/-- Factored model for `<String as Clone>::clone` on `StringRepresentable`. -/
abbrev StringCloneModel := StringIdModel

/-- Factored model for `<String as ToString>::to_string` on `StringRepresentable`. -/
abbrev ToStrFromStringModel := StringIdModel

/-- Shared model for `[String]::join(&str)` with content-preserving UTF-8
separator decoding and representable joined output. -/
def SliceJoinStringModel (fJoin : Slice String → Str → Result String) : Prop :=
  ∀ (xs : Slice String) (sep : Str) (sepStr : String),
    StrRepresentable sep sepStr →
    StringRepresentable (String.intercalate sepStr xs.val) →
    fJoin xs sep ⦃ (r : String) => r = String.intercalate sepStr xs.val ⦄

/-- Zero-parameter external contract (`ext-grep_pcre2-Slice`): shares
`SliceJoinStringModel` directly. -/
def GrepPcre2SliceJoinContract : Prop :=
  SliceJoinStringModel pcre2JoinTrait

/-- Factored model for `<str as ToString>::to_string`. -/
def ToStrFromStrModel (fToStrStr : Str → Result String) : Prop :=
  ∀ (s : Str) (str : String), StrRepresentable s str →
    fToStrStr s ⦃ (r : String) => r = str ⦄

/-- Factored model for `alloc::fmt::format` under Aeneas `Arguments → Unit`
erasure: returns a fixed representable formatted `String` (`fmtOut`). -/
def FormatOutputModel (fmtOut : String) (fFormat : core.fmt.Arguments → Result String) : Prop :=
  StringRepresentable fmtOut ∧
  ∀ (args : core.fmt.Arguments), fFormat args ⦃ (r : String) => r = fmtOut ⦄

/-- Combined `alloc` string/slice model at the actual `String` specialization. -/
def GrepPcre2AllocOpsModel (fmtOut : String)
    (fDeref : String → Result Str)
    (fClone : String → Result String)
    (fJoin : Slice String → Str → Result String)
    (fToStrStr : Str → Result String)
    (fToStrS : String → Result String)
    (fFormat : core.fmt.Arguments → Result String) : Prop :=
  StringDerefModel fDeref ∧
  StringCloneModel fClone ∧
  SliceJoinStringModel fJoin ∧
  ToStrFromStrModel fToStrStr ∧
  ToStrFromStringModel fToStrS ∧
  FormatOutputModel fmtOut fFormat

open grep_pcre2.alloc.fmt in
/-- Zero-parameter external contract (`ext-grep_pcre2-alloc`). -/
def GrepPcre2AllocContract : Prop :=
  ∃ fmtOut : String,
    GrepPcre2AllocOpsModel fmtOut
      pcre2StrDeref pcre2StrClone pcre2SliceJoin
      pcre2ToStrFromStr pcre2ToStrFromString format

/-- Factored `HashMap` models with content-preserving UTF-8 lookup. -/
def HashMapNewModel {HM : Type} (mapView : HM → String → Option Usize)
    (fNew : Result HM) : Prop :=
  fNew ⦃ (hm : HM) => ∀ k, mapView hm k = none ⦄

def HashMapInsertModel {HM : Type} (mapView : HM → String → Option Usize)
    (fInsert : HM → String → Usize → Result (Option Usize × HM)) : Prop :=
  ∀ (hm : HM) (k : String) (v : Usize),
    StringRepresentable k →
    fInsert hm k v ⦃ ((prev, hm') : Option Usize × HM) =>
      prev = mapView hm k ∧
      ∀ k', mapView hm' k' = if k' = k then some v else mapView hm k' ⦄

def HashMapGetModel {HM : Type} (mapView : HM → String → Option Usize)
    (fGet : HM → Str → Result (Option Usize)) : Prop :=
  ∀ (hm : HM) (q : Str) (key : String),
    StrRepresentable q key →
    fGet hm q ⦃ (res : Option Usize) => res = mapView hm key ⦄

def HashMapCloneModel {HM : Type} (mapView : HM → String → Option Usize)
    (fClone : HM → Result HM) : Prop :=
  ∀ (hm : HM), fClone hm ⦃ (hm' : HM) => ∀ k, mapView hm' k = mapView hm k ⦄

/-- Combined `HashMap<String, usize>` model. -/
def HashMapModel {HM : Type} (mapView : HM → String → Option Usize)
    (fNew : Result HM)
    (fInsert : HM → String → Usize → Result (Option Usize × HM))
    (fGet : HM → Str → Result (Option Usize))
    (fClone : HM → Result HM) : Prop :=
  HashMapNewModel mapView fNew ∧
  HashMapInsertModel mapView fInsert ∧
  HashMapGetModel mapView fGet ∧
  HashMapCloneModel mapView fClone

/-- Zero-parameter external contract (`ext-grep_pcre2-std`). -/
def GrepPcre2HashMapContract : Prop :=
  ∃ mapView : CaptureNameMap → String → Option Usize,
    HashMapModel mapView
      pcre2HashMapNew pcre2HashMapInsert pcre2HashMapGet pcre2HashMapClone

/-- Minimal constructor model for `grep_matcher::Match::new`. -/
def MatchNewModel {M : Type} (mkMatch : Usize → Usize → M)
    (fNew : Usize → Usize → Result M) : Prop :=
  ∀ (s e : Usize), s.val ≤ e.val → fNew s e ⦃ (m : M) => m = mkMatch s e ⦄

/-- Model for consumer-local `grep_matcher::Match::new` (`ext-grep_pcre2-grep_matcher`). -/
def GrepPcre2MatchModel {M : Type} (mkMatch : Usize → Usize → M)
    (matchRange : M → Usize × Usize)
    (fNew : Usize → Usize → Result M) : Prop :=
  (∀ (s e : Usize), s.val ≤ e.val → matchRange (mkMatch s e) = (s, e)) ∧
  MatchNewModel mkMatch fNew

/-- Zero-parameter external contract (`ext-grep_pcre2-grep_matcher`):
consumer-local `Match::new` constructor (unstitched from provider crate). -/
def GrepPcre2MatcherMatchContract : Prop :=
  ∃ (mkMatch : Usize → Usize → ConsumerMatch) (matchRange : ConsumerMatch → Usize × Usize),
    GrepPcre2MatchModel mkMatch matchRange consumerMatchNew

/-! ## Unified PCRE2 external crate views, option semantics, and operation models -/

/-- Mathematical views for the external `pcre2` crate API used by `grep_pcre2`,
factoring compilation into `compileBase` (ordinary PCRE2 compile) + `jitCompile`
+ `finalizeRegex`, unifying all search/capture/iterator observations through
`regexSearchAt` + `regexSearchGroupsAt`, and separating capture storage
compatibility (`locsCompat`) from populated capture state (`locsPopulated`). -/
structure Pcre2ApiViews (RB RBase R PM CL Iter Err : Type) where
  builderCfg : RB → Pcre2BuilderConfig
  compileBase : Pcre2MatchOpts → String → core.result.Result RBase Err
  jitCompile : RBase → core.result.Result Unit Err
  finalizeRegex : RBase → Bool → Option Usize → R
  regexBuild : Pcre2BuilderConfig → String → core.result.Result R Err
  regexJitActive : R → Bool
  regexMaxJitStack : R → Option Usize
  regexSearchAt : R → List U8 → Nat → core.result.Result (Option (Usize × Usize)) String
  regexSearchGroupsAt : R → List U8 → Nat → Usize → Option (Usize × Usize)
  errStr : Err → String
  matchSpan : PM → Usize × Usize
  regexFindAt : R → Slice U8 → Usize → core.result.Result (Option PM) Err
  regexFindIter : R → Slice U8 → Pcre2IterStream
  regexCapturesReadAt : R → CL → Slice U8 → Usize →
    core.result.Result (Option PM) Err × CL
  regexCaptureNames : R → List (Option String)
  regexCapturesLen : R → Usize
  regexNewLocs : R → CL
  locsCompat : R → CL → Prop
  locsPopulated : CL → Prop
  locsLen : CL → Usize
  locsGet : CL → Usize → Option (Usize × Usize)
  iterStream : Iter → Pcre2IterStream

/-- Exact factored PCRE2 build law connecting `regexBuild` to `compileBase`,
`jitCompile`, and `finalizeRegex`:
- Ordinary compilation failure surfaces identically under all `JitChoice` modes;
- `.never` succeeds with `jitActive := false`;
- `.always` runs `jitCompile` and surfaces JIT failure as `Err` or sets
  `jitActive := true`;
- `.attempt` runs `jitCompile` and sets `jitActive := true` on success or falls
  back to `Ok` with `jitActive := false` on JIT failure. -/
def pcre2BuildFromParts {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (cfg : Pcre2BuilderConfig) (pat : String) : core.result.Result R Err :=
  match v.compileBase cfg.matchOpts pat with
  | .Err e => .Err e
  | .Ok base =>
    match cfg.jit with
    | .never => .Ok (v.finalizeRegex base false cfg.max_jit_stack_size)
    | .always =>
      match v.jitCompile base with
      | .Ok () => .Ok (v.finalizeRegex base true cfg.max_jit_stack_size)
      | .Err je => .Err je
    | .attempt =>
      match v.jitCompile base with
      | .Ok () => .Ok (v.finalizeRegex base true cfg.max_jit_stack_size)
      | .Err _ => .Ok (v.finalizeRegex base false cfg.max_jit_stack_size)

/-- Shared search-outcome agreement linking `Regex::find_at` to `regexSearchAt`. -/
def Pcre2FindAtPost {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (r : R) (h : Slice U8) (pos : Usize) (res : core.result.Result (Option PM) Err) : Prop :=
  match res with
  | .Ok none => v.regexSearchAt r h.val pos.val = .Ok none
  | .Ok (some pm) =>
    let (s, e) := v.matchSpan pm
    v.regexSearchAt r h.val pos.val = .Ok (some (s, e)) ∧
    pos.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ h.val.length
  | .Err pe =>
    v.regexSearchAt r h.val pos.val = .Err (v.errStr pe) ∧
    StringRepresentable (v.errStr pe)

/-- Shared capture-read agreement linking `Regex::captures_read_at` to
`regexSearchAt` and `regexSearchGroupsAt`, establishing `locsPopulated` on
match success and preserving `locsCompat` across all outcomes. -/
def Pcre2CapturesReadAtPost {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (r : R) (h : Slice U8) (pos : Usize)
    (res : core.result.Result (Option PM) Err) (cl' : CL) : Prop :=
  v.locsCompat r cl' ∧
  match res with
  | .Ok none => v.regexSearchAt r h.val pos.val = .Ok none
  | .Ok (some pm) =>
    let (s, e) := v.matchSpan pm
    v.regexSearchAt r h.val pos.val = .Ok (some (s, e)) ∧
    pos.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ h.val.length ∧
    v.locsPopulated cl' ∧
    v.locsGet cl' 0#usize = some (s, e) ∧
    (∀ i, v.locsGet cl' i = v.regexSearchGroupsAt r h.val pos.val i) ∧
    (∀ i gs ge, v.locsGet cl' i = some (gs, ge) → gs.val ≤ ge.val ∧ ge.val ≤ h.val.length)
  | .Err pe =>
    v.regexSearchAt r h.val pos.val = .Err (v.errStr pe) ∧
    StringRepresentable (v.errStr pe)

/-- Option-sensitive PCRE2 compilation laws connecting `caseless`, `dotall`,
`extended`, `multi_line`, `crlf`, `ucp`, `utf` (`effectiveUtf`), and the
never-match sentinel `"[^\\S\\s]"` to `regexSearchAt` and `regexCaptureNames`. -/
def Pcre2OptionSemantics {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err) : Prop :=
  -- 1. Empty-pattern sentinel always compiles, has 1 unnamed group, never matches
  (∀ opts, ∃ base, v.compileBase opts "[^\\S\\s]" = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexCaptureNames r = [none] ∧
    ∀ hay pos, pos ≤ hay.length → v.regexSearchAt r hay pos = .Ok none) ∧
  -- 2. Caseless sensitivity on "a" vs "A"
  (∀ opts, ∃ base, v.compileBase opts "a" = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexSearchAt r [65#u8] 0 =
      if opts.caseless then .Ok (some (0#usize, 1#usize)) else .Ok none) ∧
  -- 3. Dotall & effectiveUtf sensitivity on "."
  (∀ opts, ∃ base, v.compileBase opts "." = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexSearchAt r [10#u8] 0 =
      (if opts.dotall then .Ok (some (0#usize, 1#usize)) else .Ok none) ∧
    v.regexSearchAt r [0xCE#u8, 0xB2#u8] 0 =
      if opts.effectiveUtf then .Ok (some (0#usize, 2#usize))
      else .Ok (some (0#usize, 1#usize))) ∧
  -- 4. Extended mode sensitivity on "a b"
  (∀ opts, ∃ base, v.compileBase opts "a b" = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexSearchAt r [97#u8, 98#u8] 0 =
      if opts.extended then .Ok (some (0#usize, 2#usize)) else .Ok none) ∧
  -- 5. Multi-line sensitivity on "^abc$"
  (∀ opts, ∃ base, v.compileBase opts "^abc$" = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexSearchAt r [120#u8, 10#u8, 97#u8, 98#u8, 99#u8, 10#u8, 121#u8] 0 =
      if opts.multi_line then .Ok (some (2#usize, 5#usize)) else .Ok none) ∧
  -- 6. CRLF sensitivity on "a$" with multi_line = true
  (∀ opts, opts.multi_line = true → ∃ base, v.compileBase opts "a$" = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexSearchAt r [97#u8, 13#u8, 10#u8] 0 =
      if opts.crlf then .Ok (some (0#usize, 1#usize)) else .Ok none) ∧
  -- 7. UCP sensitivity on "\w" over UTF-8 "β"
  (∀ opts, ∃ base, v.compileBase opts "\\w" = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexSearchAt r [0xCE#u8, 0xB2#u8] 0 =
      if opts.ucp then .Ok (some (0#usize, 2#usize)) else .Ok none) ∧
  -- 8. Escaped literal "\\." matches '.' only, not 'a'
  (∀ opts, ∃ base, v.compileBase opts (pcre2Escape ".") = .Ok base ∧
    let r := v.finalizeRegex base false none
    v.regexSearchAt r [46#u8] 0 = .Ok (some (0#usize, 1#usize)) ∧
    v.regexSearchAt r [97#u8] 0 = .Ok none)

/-- Single authoritative semantic consistency invariants of a `Pcre2ApiViews`
engine interpretation:
1. Factored compilation (`regexBuild = pcre2BuildFromParts`), with `finalizeRegex`
   setting `jitActive`/`maxJitStack` without altering search or capture views;
2. Complete option-sensitive semantics (`Pcre2OptionSemantics`);
3. Representable error messages (`StringRepresentable (v.errStr pe)`);
4. In-bounds ordered `regexSearchAt` and consistent `regexSearchGroupsAt`
   (group 0 = overall match, all participating groups in-bounds and ordered,
   out-of-range groups `none`);
5. Unified `find_at`, `captures_read_at`, and `find_iter = pcre2IterStreamFromSearch`;
6. Positive capture counts (`≥ 1`), `capture_names` length and group-0 `none`,
   all stored names representable, fresh unpopulated `regexNewLocs` with
   `locsCompat`, and `locsPopulated` guaranteeing ordered in-bounds `locsGet`. -/
def Pcre2EngineInvariants {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err) : Prop :=
  (∀ cfg pat, v.regexBuild cfg pat = pcre2BuildFromParts v cfg pat) ∧
  (∀ base jit maxStack,
    let r := v.finalizeRegex base jit maxStack
    v.regexJitActive r = jit ∧
    v.regexMaxJitStack r = maxStack ∧
    v.regexCaptureNames r = v.regexCaptureNames (v.finalizeRegex base false none) ∧
    v.regexCapturesLen r = v.regexCapturesLen (v.finalizeRegex base false none) ∧
    (∀ hay pos, v.regexSearchAt r hay pos =
      v.regexSearchAt (v.finalizeRegex base false none) hay pos) ∧
    (∀ hay pos i, v.regexSearchGroupsAt r hay pos i =
      v.regexSearchGroupsAt (v.finalizeRegex base false none) hay pos i)) ∧
  Pcre2OptionSemantics v ∧
  (∀ pe, StringRepresentable (v.errStr pe)) ∧
  (∀ m, (v.matchSpan m).1.val ≤ (v.matchSpan m).2.val) ∧
  (∀ r hay pos s e, pos ≤ hay.length → v.regexSearchAt r hay pos = .Ok (some (s, e)) →
    pos ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ hay.length ∧
    v.regexSearchGroupsAt r hay pos 0#usize = some (s, e) ∧
    (∀ i gs ge, v.regexSearchGroupsAt r hay pos i = some (gs, ge) →
      i.val < (v.regexCapturesLen r).val ∧ gs.val ≤ ge.val ∧ ge.val ≤ hay.length)) ∧
  (∀ r, 1 ≤ (v.regexCapturesLen r).val ∧
    (v.regexCaptureNames r).length = (v.regexCapturesLen r).val ∧
    (v.regexCaptureNames r).head? = some none ∧
    (∀ nm, some nm ∈ v.regexCaptureNames r → StringRepresentable nm) ∧
    v.locsCompat r (v.regexNewLocs r) ∧
    ¬ v.locsPopulated (v.regexNewLocs r)) ∧
  (∀ r cl, v.locsCompat r cl → v.locsLen cl = v.regexCapturesLen r) ∧
  (∀ cl i, i.val ≥ (v.locsLen cl).val → v.locsGet cl i = none) ∧
  (∀ cl, v.locsPopulated cl → ∀ i s e, v.locsGet cl i = some (s, e) → s.val ≤ e.val) ∧
  (∀ r h pos, pos.val ≤ h.val.length → Pcre2FindAtPost v r h pos (v.regexFindAt r h pos)) ∧
  (∀ r h, v.regexFindIter r h = pcre2IterStreamFromSearch (v.regexSearchAt r) h.val) ∧
  (∀ r cl h pos, pos.val ≤ h.val.length → v.locsCompat r cl →
    let (res, cl') := v.regexCapturesReadAt r cl h pos
    Pcre2CapturesReadAtPost v r h pos res cl')

/-- Derived lemma: under `Pcre2EngineInvariants`, any regex compiled from the
sentinel `"[^\\S\\s]"` never matches and yields the empty `.done` iterator stream. -/
theorem pcre2EngineInvariants_sentinel_done {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err) (h_inv : Pcre2EngineInvariants v)
    (cfg : Pcre2BuilderConfig) (r : R) (hbuild : v.regexBuild cfg "[^\\S\\s]" = .Ok r) :
    (∀ hay pos, pos ≤ hay.length → v.regexSearchAt r hay pos = .Ok none) ∧
    (∀ h : Slice U8, v.regexFindIter r h = .done) := by
  rcases h_inv with ⟨hparts, hfin, hopt, _, _, _, _, _, _, _, _, hiter, _⟩
  rcases hopt.1 cfg.matchOpts with ⟨base0, hcb0, _, hnone0⟩
  rw [hparts] at hbuild
  unfold pcre2BuildFromParts at hbuild
  rw [hcb0] at hbuild
  have hsearch : ∀ hay pos, pos ≤ hay.length → v.regexSearchAt r hay pos = .Ok none := by
    intro hay pos hpos
    cases h_jit : cfg.jit with
    | never =>
      simp only [h_jit] at hbuild
      injection hbuild with hr; subst hr
      rw [(hfin base0 false cfg.max_jit_stack_size).2.2.2.2.1 hay pos]
      exact hnone0 hay pos hpos
    | always =>
      simp only [h_jit] at hbuild
      cases hj : v.jitCompile base0 with
      | Err _ => simp [hj] at hbuild
      | Ok u =>
        cases u
        simp only [hj] at hbuild
        injection hbuild with hr; subst hr
        rw [(hfin base0 true cfg.max_jit_stack_size).2.2.2.2.1 hay pos]
        exact hnone0 hay pos hpos
    | attempt =>
      simp only [h_jit] at hbuild
      cases hj : v.jitCompile base0 with
      | Err _ =>
        simp only [hj] at hbuild
        injection hbuild with hr; subst hr
        rw [(hfin base0 false cfg.max_jit_stack_size).2.2.2.2.1 hay pos]
        exact hnone0 hay pos hpos
      | Ok u =>
        cases u
        simp only [hj] at hbuild
        injection hbuild with hr; subst hr
        rw [(hfin base0 true cfg.max_jit_stack_size).2.2.2.2.1 hay pos]
        exact hnone0 hay pos hpos
  refine ⟨hsearch, fun h => ?_⟩
  rw [hiter r h]
  exact pcre2IterStreamFromSearch_never_matches (v.regexSearchAt r) h.val (hsearch h.val)

/-- Operation-level model for `RegexBuilder::new`. -/
def Pcre2BuilderNewModel {RB : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (fNew : Result RB) : Prop :=
  fNew ⦃ (rb : RB) => builderCfg rb = {} ⦄

/-- Operation-level model for `RegexBuilder::clone`. -/
def Pcre2BuilderCloneModel {RB : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (fClone : RB → Result RB) : Prop :=
  ∀ (rb : RB), fClone rb ⦃ (rb' : RB) => builderCfg rb' = builderCfg rb ⦄

/-- Operation-level model for a single `RegexBuilder` setter mutating config by `upd`. -/
def Pcre2BuilderSetterModel {RB A : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (upd : Pcre2BuilderConfig → A → Pcre2BuilderConfig)
    (fSet : RB → A → Result (RB × (RB → RB))) : Prop :=
  ∀ (rb : RB) (arg : A),
    fSet rb arg ⦃ ((rb', back) : RB × (RB → RB)) =>
      builderCfg (back rb') = upd (builderCfg rb) arg ⦄

/-- Exact operation-level model for `pcre2::ffi::escape` using `pcre2Escape`
(no arbitrary identity-permitting function parameter). -/
def Pcre2EscapeModel (fEscape : Str → Result String) : Prop :=
  ∀ (s : Str) (str : String),
    StrRepresentable s str →
    StringRepresentable (pcre2Escape str) →
    fEscape s ⦃ (r : String) => r = pcre2Escape str ⦄

/-- Operation-level model for `RegexBuilder::build`. -/
def Pcre2BuildModel {RB R Err : Type} (builderCfg : RB → Pcre2BuilderConfig)
    (regexBuild : Pcre2BuilderConfig → String → core.result.Result R Err)
    (fBuild : RB → Str → Result (core.result.Result R Err)) : Prop :=
  ∀ (rb : RB) (pat : Str) (patStr : String),
    StrRepresentable pat patStr →
    fBuild rb pat ⦃ (res : core.result.Result R Err) =>
      res = regexBuild (builderCfg rb) patStr ⦄

/-- Operation-level model for `ToString::to_string` on `pcre2::error::Error`
(guaranteeing `StringRepresentable (errStr e)` for downstream `Error::clone`). -/
def Pcre2ErrToStringModel {Err : Type} (errStr : Err → String)
    (fErrToStr : Err → Result String) : Prop :=
  (∀ e, StringRepresentable (errStr e)) ∧
  ∀ (e : Err), fErrToStr e ⦃ (s : String) => s = errStr e ⦄

/-- Operation-level model for `Regex::capture_names`. -/
def Pcre2CaptureNamesModel {R : Type} (regexCaptureNames : R → List (Option String))
    (fCapNames : R → Result (Slice (Option String))) : Prop :=
  ∀ (r : R), fCapNames r ⦃ (s : Slice (Option String)) => s.val = regexCaptureNames r ⦄

/-- Operation-level model for `Regex::captures_len`. -/
def Pcre2CapturesLenModel {R : Type} (regexCapturesLen : R → Usize)
    (fCapLen : R → Result Usize) : Prop :=
  (∀ r, 1 ≤ (regexCapturesLen r).val) ∧
  (∀ (r : R), fCapLen r ⦃ (n : Usize) => n = regexCapturesLen r ⦄)

/-- Operation-level model for `Regex::capture_locations`:
allocates fresh unpopulated compatible locations when `JitStackAllocValid` holds
(assuming non-OOM host memory), and panics deterministically whenever
`¬ JitStackAllocValid` (both `Some(0)` and `Some(m)` with `m > Usize.max - 8192`
on active JIT). -/
def Pcre2CaptureLocsModel {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (fCapLocs : R → Result CL) : Prop :=
  (∀ (r : R), JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fCapLocs r ⦃ (cl : CL) => cl = v.regexNewLocs r ⦄) ∧
  (∀ (r : R), ¬ JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fCapLocs r = fail .panic)

/-- Operation-level model for `pcre2::bytes::Match::{start, end}`. -/
def Pcre2MatchSpanModel {PM : Type} (matchSpan : PM → Usize × Usize)
    (fStart fEnd : PM → Result Usize) : Prop :=
  (∀ m, (matchSpan m).1.val ≤ (matchSpan m).2.val) ∧
  (∀ (m : PM), fStart m ⦃ (s : Usize) => s = (matchSpan m).1 ⦄) ∧
  (∀ (m : PM), fEnd m ⦃ (e : Usize) => e = (matchSpan m).2 ⦄)

/-- Operation-level model for `Regex::find_at`:
returns `regexFindAt` on valid offset `pos ≤ haystack.length` and valid JIT
stack allocation `JitStackAllocValid`; panics deterministically on out-of-bounds
`pos > haystack.length` OR invalid active-JIT stack (`¬ JitStackAllocValid`,
since `find_at` acquires `MatchData` from the pool). -/
def Pcre2FindAtModel {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (fFindAt : R → Slice U8 → Usize → Result (core.result.Result (Option PM) Err)) : Prop :=
  (∀ (r : R) (h : Slice U8) (pos : Usize),
    pos.val ≤ h.val.length →
    JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fFindAt r h pos ⦃ (res : core.result.Result (Option PM) Err) =>
      res = v.regexFindAt r h pos ⦄) ∧
  (∀ (r : R) (h : Slice U8) (pos : Usize),
    pos.val > h.val.length → fFindAt r h pos = fail .panic) ∧
  (∀ (r : R) (h : Slice U8) (pos : Usize),
    ¬ JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fFindAt r h pos = fail .panic)

/-- Operation-level model for `Regex::find_iter` + `Matches::next`:
panics deterministically on `¬ JitStackAllocValid` (since `find_iter` acquires
`MatchData` from the pool); no post-error progress required on `Pcre2IterStream.err`. -/
def Pcre2FindIterModel {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (fFindIter : R → Slice U8 → Result Iter)
    (fIterNext : Iter → Result (Option (core.result.Result PM Err) × Iter)) : Prop :=
  (∀ (r : R) (h : Slice U8),
    JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fFindIter r h ⦃ (it : Iter) => v.iterStream it = v.regexFindIter r h ⦄) ∧
  (∀ (r : R) (h : Slice U8),
    ¬ JitStackAllocValid (v.regexJitActive r) (v.regexMaxJitStack r) →
    fFindIter r h = fail .panic) ∧
  (∀ (it : Iter),
    fIterNext it ⦃ ((o, it') : Option (core.result.Result PM Err) × Iter) =>
      match v.iterStream it with
      | .done => o = none ∧ v.iterStream it' = .done
      | .err msg => ∃ pe, o = some (.Err pe) ∧ v.errStr pe = msg
      | .matchCons sp rest =>
        ∃ pm, o = some (.Ok pm) ∧ v.matchSpan pm = sp ∧ v.iterStream it' = rest ⦄)

/-- Operation-level model for `Regex::captures_read_at`:
reuses existing caller-owned compatible `CaptureLocations` (`locsCompat r cl`)
without allocating new `MatchData` (hence requires NO fresh JIT stack
allocation); panics on out-of-bounds `pos > haystack.length`. -/
def Pcre2CapturesReadAtModel {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (fCapReadAt : R → CL → Slice U8 → Usize →
      Result (core.result.Result (Option PM) Err × CL)) : Prop :=
  (∀ (r : R) (cl : CL) (h : Slice U8) (pos : Usize),
    pos.val ≤ h.val.length →
    v.locsCompat r cl →
    fCapReadAt r cl h pos ⦃ ((res, cl') : core.result.Result (Option PM) Err × CL) =>
      (res, cl') = v.regexCapturesReadAt r cl h pos ⦄) ∧
  (∀ (r : R) (cl : CL) (h : Slice U8) (pos : Usize),
    pos.val > h.val.length → fCapReadAt r cl h pos = fail .panic)

/-- Operation-level model for `Regex::clone`:
preserves JIT/stack settings, capture metadata, unified search & group views
(hence `find_at`, `captures_read_at`, and `find_iter`), and `locsCompat`. -/
def Pcre2RegexCloneModel {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (fCloneR : R → Result R) : Prop :=
  ∀ (r : R), fCloneR r ⦃ (r' : R) =>
    v.regexJitActive r' = v.regexJitActive r ∧
    v.regexMaxJitStack r' = v.regexMaxJitStack r ∧
    v.regexCapturesLen r' = v.regexCapturesLen r ∧
    v.regexCaptureNames r' = v.regexCaptureNames r ∧
    (∀ hay pos, v.regexSearchAt r' hay pos = v.regexSearchAt r hay pos) ∧
    (∀ hay pos i, v.regexSearchGroupsAt r' hay pos i = v.regexSearchGroupsAt r hay pos i) ∧
    (∀ cl, v.locsCompat r' cl ↔ v.locsCompat r cl) ⦄

/-- Operation-level model for `CaptureLocations::len`. -/
def Pcre2LocsLenModel {CL : Type} (locsLen : CL → Usize)
    (fLocsLen : CL → Result Usize) : Prop :=
  ∀ (cl : CL), fLocsLen cl ⦃ (n : Usize) => n = locsLen cl ⦄

/-- Operation-level model for `CaptureLocations::get`:
- Out-of-bounds (`i ≥ locsLen cl`) ALWAYS returns `none` (even on unpopulated
  storage, matching `pcre2 0.2.11`'s checked indexing);
- On populated storage (`locsPopulated cl`), returns `locsGet cl i` where every
  present pair `(s, e)` satisfies `s ≤ e`. -/
def Pcre2LocsGetModel {CL : Type} (locsLen : CL → Usize)
    (locsPopulated : CL → Prop)
    (locsGet : CL → Usize → Option (Usize × Usize))
    (fLocsGet : CL → Usize → Result (Option (Usize × Usize))) : Prop :=
  (∀ cl i, i.val ≥ (locsLen cl).val → locsGet cl i = none) ∧
  (∀ cl, locsPopulated cl → ∀ i s e, locsGet cl i = some (s, e) → s.val ≤ e.val) ∧
  (∀ (cl : CL) (i : Usize),
    i.val ≥ (locsLen cl).val ∨ locsPopulated cl →
    fLocsGet cl i ⦃ (res : Option (Usize × Usize)) =>
      res = locsGet cl i ∧
      (i.val ≥ (locsLen cl).val → res = none) ∧
      match res with
      | none => True
      | some (s, e) => s.val ≤ e.val ⦄)

/-- Operation-level model for `CaptureLocations::clone` matching `pcre2 0.2.11`:
clones the compiled `Code` handle and allocates FRESH unpopulated `MatchData`
(preserving `locsLen` and `locsCompat`, establishing `¬ locsPopulated cl'`, and
NEVER promising preservation of prior ovector offsets). -/
def Pcre2LocsCloneModel {R CL : Type}
    (locsCompat : R → CL → Prop) (locsPopulated : CL → Prop) (locsLen : CL → Usize)
    (fCloneCL : CL → Result CL) : Prop :=
  ∀ (cl : CL), fCloneCL cl ⦃ (cl' : CL) =>
    locsLen cl' = locsLen cl ∧
    ¬ locsPopulated cl' ∧
    (∀ r, locsCompat r cl' ↔ locsCompat r cl) ⦄

/-- Shared compilation postcondition across `build_many`, `build`, and
`RegexMatcher::new`, exposing factored compilation, JIT outcome, representable
error messages, and capture-name lookup. -/
def CompilationResultSpec {RB RBase PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase Pcre2Regex PM CL Iter Err)
    (mapView : CaptureNameMap → String → Option Usize)
    (effCfg : Pcre2BuilderConfig) (finalPat : String)
    (res : core.result.Result matcher.RegexMatcher error.Error) : Prop :=
  match res with
  | .Ok rm =>
    v.regexBuild effCfg finalPat = .Ok rm.regex ∧
    (effCfg.jit = .never → v.regexJitActive rm.regex = false) ∧
    (effCfg.jit = .always → v.regexJitActive rm.regex = true) ∧
    v.regexMaxJitStack rm.regex = effCfg.max_jit_stack_size ∧
    ∀ k, mapView rm.names k = buildCaptureNamesSpec (v.regexCaptureNames rm.regex) k
  | .Err err =>
    ∃ pe, v.regexBuild effCfg finalPat = .Err pe ∧
      err = { kind := .Regex (v.errStr pe) } ∧
      StringRepresentable (v.errStr pe)

/-- Full bundled `pcre2` external model assembling all factored operation-level
models and `Pcre2EngineInvariants`. -/
def Pcre2ExternalModel {RB RBase R PM CL Iter Err : Type}
    (v : Pcre2ApiViews RB RBase R PM CL Iter Err)
    (fNew : Result RB)
    (fCloneRB : RB → Result RB)
    (fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf fJit fJitAvail :
      RB → Bool → Result (RB × (RB → RB)))
    (fMaxJit : RB → Option Usize → Result (RB × (RB → RB)))
    (fBuild : RB → Str → Result (core.result.Result R Err))
    (fErrToStr : Err → Result String)
    (fEscape : Str → Result String)
    (fCloneR : R → Result R)
    (fMatchStart fMatchEnd : PM → Result Usize)
    (fFindAt : R → Slice U8 → Usize → Result (core.result.Result (Option PM) Err))
    (fFindIter : R → Slice U8 → Result Iter)
    (fIterNext : Iter → Result (Option (core.result.Result PM Err) × Iter))
    (fCapReadAt : R → CL → Slice U8 → Usize →
      Result (core.result.Result (Option PM) Err × CL))
    (fCapNames : R → Result (Slice (Option String)))
    (fCapLen : R → Result Usize)
    (fCapLocs : R → Result CL)
    (fLocsLen : CL → Result Usize)
    (fLocsGet : CL → Usize → Result (Option (Usize × Usize)))
    (fCloneCL : CL → Result CL) : Prop :=
  Pcre2EngineInvariants v ∧
  Pcre2BuilderNewModel v.builderCfg fNew ∧
  Pcre2BuilderCloneModel v.builderCfg fCloneRB ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with caseless := y }) fCaseless ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with dotall := y }) fDotall ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with extended := y }) fExtended ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with multi_line := y }) fMultiLine ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with crlf := y }) fCrlf ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with ucp := y }) fUcp ∧
  Pcre2BuilderSetterModel v.builderCfg (fun c y => { c with utf := y }) fUtf ∧
  Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with jit := if y then .always else .never }) fJit ∧
  Pcre2BuilderSetterModel v.builderCfg
    (fun c y => { c with jit := if y then .attempt else .never }) fJitAvail ∧
  Pcre2BuilderSetterModel v.builderCfg
    (fun c b => { c with max_jit_stack_size := b }) fMaxJit ∧
  Pcre2BuildModel v.builderCfg v.regexBuild fBuild ∧
  Pcre2ErrToStringModel v.errStr fErrToStr ∧
  Pcre2EscapeModel fEscape ∧
  Pcre2RegexCloneModel v fCloneR ∧
  Pcre2MatchSpanModel v.matchSpan fMatchStart fMatchEnd ∧
  Pcre2FindAtModel v fFindAt ∧
  Pcre2FindIterModel v fFindIter fIterNext ∧
  Pcre2CapturesReadAtModel v fCapReadAt ∧
  Pcre2CaptureNamesModel v.regexCaptureNames fCapNames ∧
  Pcre2CapturesLenModel v.regexCapturesLen fCapLen ∧
  Pcre2CaptureLocsModel v fCapLocs ∧
  Pcre2LocsLenModel v.locsLen fLocsLen ∧
  Pcre2LocsGetModel v.locsLen v.locsPopulated v.locsGet fLocsGet ∧
  Pcre2LocsCloneModel v.locsCompat v.locsPopulated v.locsLen fCloneCL

open grep_pcre2.pcre2.bytes grep_pcre2.pcre2.ffi in
/-- Zero-parameter external contract (`ext-grep_pcre2-pcre2`): bundles all
`pcre2` builder, compilation, error-rendering, escaping, search, iterator,
capture, and clone contracts under shared `Specs.Utf8` semantics. -/
def GrepPcre2ExternalContract : Prop :=
  ∃ (RBase : Type)
    (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err),
    Pcre2ExternalModel v
      RegexBuilder.new pcre2RBClone
      RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
      RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
      RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
      RegexBuilder.max_jit_stack_size RegexBuilder.build
      pcre2ErrToString escape pcre2RegexClone Match.start Match.end
      Regex.find_at Regex.find_iter pcre2MatchesNext
      Regex.captures_read_at Regex.capture_names Regex.captures_len
      Regex.capture_locations CaptureLocations.len CaptureLocations.get pcre2LocsClone

/-! ## Complete Boundary Projection Lemma (retaining ALL caller premises) -/

open grep_pcre2.pcre2.bytes grep_pcre2.pcre2.ffi grep_pcre2.core.char.methods in
open grep_pcre2.core.hint grep_pcre2.core.option in
/-- Unpacking all zero-parameter boundary contracts yields the COMPLETE shared
premise bundle for every `grep_pcre2` theorem without discarding any operation
model or view. -/
theorem grepPcre2Contracts_project_all
    (h_pcre2 : GrepPcre2ExternalContract)
    (h_hm : GrepPcre2HashMapContract)
    (h_alloc : GrepPcre2AllocContract)
    (h_core : GrepPcre2CoreContract)
    (h_chars : AeneasStrCharsNextContract)
    (h_match : GrepPcre2MatcherMatchContract) :
    ∃ (RBase : Type)
      (v : Pcre2ApiViews Pcre2RB RBase Pcre2Regex Pcre2Match Pcre2Locs Pcre2Matches Pcre2Err)
      (mapView : CaptureNameMap → String → Option Usize)
      (fmtOut : String)
      (isUpper : Char → Bool)
      (mkMatch : Usize → Usize → ConsumerMatch)
      (matchRange : ConsumerMatch → Usize × Usize),
      Pcre2ExternalModel v
        RegexBuilder.new pcre2RBClone
        RegexBuilder.caseless RegexBuilder.dotall RegexBuilder.extended
        RegexBuilder.multi_line RegexBuilder.crlf RegexBuilder.ucp
        RegexBuilder.utf RegexBuilder.jit RegexBuilder.jit_if_available
        RegexBuilder.max_jit_stack_size RegexBuilder.build
        pcre2ErrToString escape pcre2RegexClone Match.start Match.end
        Regex.find_at Regex.find_iter pcre2MatchesNext
        Regex.captures_read_at Regex.capture_names Regex.captures_len
        Regex.capture_locations CaptureLocations.len CaptureLocations.get pcre2LocsClone ∧
      HashMapModel mapView pcre2HashMapNew pcre2HashMapInsert pcre2HashMapGet pcre2HashMapClone ∧
      GrepPcre2AllocOpsModel fmtOut pcre2StrDeref pcre2StrClone pcre2SliceJoin
        pcre2ToStrFromStr pcre2ToStrFromString alloc.fmt.format ∧
      GrepPcre2CoreModel isUpper Char.is_uppercase must_use OptionShared0T.copied ∧
      StrCharsNextModel strCharsNext ∧
      GrepPcre2MatchModel mkMatch matchRange consumerMatchNew := by
  rcases h_pcre2 with ⟨RBase, v, hp⟩
  rcases h_hm with ⟨mapView, hhm⟩
  rcases h_alloc with ⟨fmtOut, halloc⟩
  rcases h_core with ⟨isUpper, hcore⟩
  rcases h_match with ⟨mkMatch, matchRange, hmat⟩
  exact ⟨RBase, v, mapView, fmtOut, isUpper, mkMatch, matchRange,
    hp, hhm, halloc, hcore, h_chars, hmat⟩

/-! ## Concrete Option-Sensitive Joint Returning Witnesses & Checkpoints -/

/-- Compiled base regex in the concrete option-sensitive toy engine:
stores the pattern string and its effective `Pcre2MatchOpts`. -/
structure ToyBase where
  pat : String
  opts : Pcre2MatchOpts
  deriving DecidableEq

/-- Concrete compiled regex in the option-sensitive toy engine. -/
structure ToyRegex where
  base : ToyBase
  jitActive : Bool
  maxJitStack : Option Usize
  deriving DecidableEq

/-- Concrete `CaptureLocations` storing `numGroups` slots, explicit `populated`
flag (false on `new_captures` and `clone`, true only after a successful
`captures_read_at`), and optional matched span. -/
structure ToyLocs where
  numGroups : Usize
  populated : Bool
  span : Option (Usize × Usize)
  deriving DecidableEq

/-- Helper: safely construct an ordered `(Usize, Usize)` pair `(s, e)` when
`s ≤ e ≤ hay.length ≤ Usize.max`. -/
private def mkUsizeSpan (s e : Nat) (h : e ≤ Usize.max) (hle : s ≤ e) : Usize × Usize :=
  have hs : s < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  have he : e < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  (UScalar.ofNatCore s hs, UScalar.ofNatCore e he)

/-- Helper: find earliest single byte satisfying predicate `p` starting at `idx`. -/
def findPredByteGo (p : U8 → Bool) (idx : Nat) : List U8 → Option Nat
  | [] => none
  | b :: rest => if p b then some idx else findPredByteGo p (idx + 1) rest

/-- Helper: find earliest single byte satisfying predicate `p` at or after `pos`. -/
def findPredByte (p : U8 → Bool) (hay : List U8) (pos : Nat) : Option Nat :=
  findPredByteGo p pos (hay.drop pos)

private theorem findPredByteGo_bounds (p : U8 → Bool) :
    ∀ idx xs k, findPredByteGo p idx xs = some k → idx ≤ k ∧ k < idx + xs.length := by
  intro idx xs
  induction xs generalizing idx with
  | nil => intro k h; simp [findPredByteGo] at h
  | cons b rest ih =>
    intro k h
    simp only [findPredByteGo] at h
    split at h
    · injection h with hk; subst hk; simp
    · have ⟨h1, h2⟩ := ih (idx + 1) k h
      simp only [List.length_cons]
      exact ⟨by scalar_tac, by scalar_tac⟩

private theorem findPredByte_bounds (p : U8 → Bool) (hay : List U8) (pos k : Nat)
    (hpos : pos ≤ hay.length) (h : findPredByte p hay pos = some k) :
    pos ≤ k ∧ k < hay.length := by
  have ⟨h1, h2⟩ := findPredByteGo_bounds p pos (hay.drop pos) k h
  rw [List.length_drop] at h2
  exact ⟨h1, by scalar_tac⟩

/-- Concrete option-sensitive match-finder for `ToyBase`:
accurately models `"[^\\S\\s]"` (never matches), `"a"` / `"(?P<g>a)"` (caseless
aware), `"."` (dotall & effectiveUtf aware), `"a b"` (extended aware),
`"^abc$"` (multi_line aware), `"a$"` (crlf aware), `"\\w"` (ucp aware), and
`"\\."` (literal dot only). -/
def toyBaseFindOpt (base : ToyBase) (hay : List U8) (pos : Nat) : Option (Usize × Usize) :=
  if pos > hay.length then none
  else if hay.length ≤ Usize.max then
    if base.pat = "[^\\S\\s]" then none
    else if base.pat = "a" || base.pat = "(?P<g>a)" then
      let pred := fun b : U8 => b == 97#u8 || (base.opts.caseless && b == 65#u8)
      match findPredByte pred hay pos with
      | none => none
      | some k =>
        if hk : k + 1 ≤ Usize.max then some (mkUsizeSpan k (k + 1) hk (by scalar_tac))
        else none
    else if base.pat = "." then
      if base.opts.effectiveUtf && pos = 0 && hay = [0xCE#u8, 0xB2#u8] then
        some (mkUsizeSpan 0 2 (by scalar_tac) (by scalar_tac))
      else
        let pred := fun b : U8 => base.opts.dotall || b != 10#u8
        match findPredByte pred hay pos with
        | none => none
        | some k =>
          if hk : k + 1 ≤ Usize.max then some (mkUsizeSpan k (k + 1) hk (by scalar_tac))
          else none
    else if base.pat = "a b" then
      if base.opts.extended && pos = 0 && hay = [97#u8, 98#u8] then
        some (mkUsizeSpan 0 2 (by scalar_tac) (by scalar_tac))
      else none
    else if base.pat = "^abc$" then
      if base.opts.multi_line && pos ≤ 2 &&
          hay = [120#u8, 10#u8, 97#u8, 98#u8, 99#u8, 10#u8, 121#u8] then
        some (mkUsizeSpan 2 5 (by scalar_tac) (by scalar_tac))
      else none
    else if base.pat = "a$" then
      if base.opts.multi_line && base.opts.crlf && pos = 0 && hay = [97#u8, 13#u8, 10#u8] then
        some (mkUsizeSpan 0 1 (by scalar_tac) (by scalar_tac))
      else none
    else if base.pat = "\\w" then
      if base.opts.ucp && pos = 0 && hay = [0xCE#u8, 0xB2#u8] then
        some (mkUsizeSpan 0 2 (by scalar_tac) (by scalar_tac))
      else none
    else if base.pat = "\\." then
      match findPredByte (fun b => b == 46#u8) hay pos with
      | none => none
      | some k =>
        if hk : k + 1 ≤ Usize.max then some (mkUsizeSpan k (k + 1) hk (by scalar_tac))
        else none
    else none
  else none

/-- Concrete option-sensitive search function for `ToyBase` (always `.Ok`). -/
def toyBaseSearchAt (base : ToyBase) (hay : List U8) (pos : Nat) :
    core.result.Result (Option (Usize × Usize)) String :=
  .Ok (toyBaseFindOpt base hay pos)

private theorem toyBaseFindOpt_bounds (base : ToyBase) (hay : List U8) (pos : Nat) (s e : Usize)
    (hpos : pos ≤ hay.length) (h : toyBaseFindOpt base hay pos = some (s, e)) :
    pos ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ hay.length := by
  unfold toyBaseFindOpt at h
  have hng : ¬ (pos > hay.length) := by scalar_tac
  simp only [hng, ↓reduceIte] at h
  split at h
  · by_cases hp1 : base.pat = "[^\\S\\s]"
    · simp [hp1] at h
    · simp only [hp1, ↓reduceIte] at h
      by_cases hp2 : (base.pat = "a" || base.pat = "(?P<g>a)") = true
      · simp only [hp2, ↓reduceIte] at h
        cases hk : findPredByte
            (fun b : U8 => b == 97#u8 || (base.opts.caseless && b == 65#u8)) hay pos with
        | none => simp [hk] at h
        | some k =>
          simp only [hk] at h
          split at h
          · have ⟨h1, h2⟩ := findPredByte_bounds _ hay pos k hpos hk
            injection h with hp; injection hp with hs he
            subst hs; subst he
            simp only [UScalar.ofNatCore_val_eq]
            exact ⟨h1, by scalar_tac, by scalar_tac⟩
          · simp at h
      · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hp3 : base.pat = "."
        · simp only [hp3, ↓reduceIte] at h
          by_cases hutf : (base.opts.effectiveUtf && decide (pos = 0) &&
              decide (hay = [0xCE#u8, 0xB2#u8])) = true
          · simp only [hutf, ↓reduceIte, Option.some.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [UScalar.ofNatCore_val_eq]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hutf
            rcases hutf with ⟨⟨_, hpos0⟩, hhay⟩
            subst hpos0; subst hhay
            exact ⟨by scalar_tac, by scalar_tac, by simp⟩
          · simp only [hutf, Bool.false_eq_true, ↓reduceIte] at h
            cases hk : findPredByte (fun b : U8 => base.opts.dotall || b != 10#u8) hay pos with
            | none => simp [hk] at h
            | some k =>
              simp only [hk] at h
              split at h
              · have ⟨h1, h2⟩ := findPredByte_bounds _ hay pos k hpos hk
                injection h with hp; injection hp with hs he
                subst hs; subst he
                simp only [UScalar.ofNatCore_val_eq]
                exact ⟨h1, by scalar_tac, by scalar_tac⟩
              · simp at h
        · simp only [hp3, ↓reduceIte] at h
          by_cases hp4 : base.pat = "a b"
          · simp only [hp4, ↓reduceIte] at h
            by_cases hext : (base.opts.extended && decide (pos = 0) &&
                decide (hay = [97#u8, 98#u8])) = true
            · simp only [hext, ↓reduceIte, Option.some.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [UScalar.ofNatCore_val_eq]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hext
              rcases hext with ⟨⟨_, hpos0⟩, hhay⟩
              subst hpos0; subst hhay
              exact ⟨by scalar_tac, by scalar_tac, by simp⟩
            · simp [hext] at h
          · simp only [hp4, ↓reduceIte] at h
            by_cases hp5 : base.pat = "^abc$"
            · simp only [hp5, ↓reduceIte] at h
              by_cases hml : (base.opts.multi_line && decide (pos ≤ 2) &&
                  decide (hay = [120#u8, 10#u8, 97#u8, 98#u8, 99#u8, 10#u8, 121#u8])) = true
              · simp only [hml, ↓reduceIte, Option.some.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                simp only [UScalar.ofNatCore_val_eq]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hml
                rcases hml with ⟨⟨_, hpos2⟩, hhay⟩
                subst hhay
                exact ⟨hpos2, by scalar_tac, by simp⟩
              · simp [hml] at h
            · simp only [hp5, ↓reduceIte] at h
              by_cases hp6 : base.pat = "a$"
              · simp only [hp6, ↓reduceIte] at h
                by_cases hcrlf : (base.opts.multi_line && base.opts.crlf && decide (pos = 0) &&
                    decide (hay = [97#u8, 13#u8, 10#u8])) = true
                · simp only [hcrlf, ↓reduceIte, Option.some.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  simp only [UScalar.ofNatCore_val_eq]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcrlf
                  rcases hcrlf with ⟨⟨⟨_, _⟩, hpos0⟩, hhay⟩
                  subst hpos0; subst hhay
                  exact ⟨by scalar_tac, by scalar_tac, by simp⟩
                · simp [hcrlf] at h
              · simp only [hp6, ↓reduceIte] at h
                by_cases hp7 : base.pat = "\\w"
                · simp only [hp7, ↓reduceIte] at h
                  by_cases hucp : (base.opts.ucp && decide (pos = 0) &&
                      decide (hay = [0xCE#u8, 0xB2#u8])) = true
                  · simp only [hucp, ↓reduceIte, Option.some.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp only [UScalar.ofNatCore_val_eq]
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hucp
                    rcases hucp with ⟨⟨_, hpos0⟩, hhay⟩
                    subst hpos0; subst hhay
                    exact ⟨by scalar_tac, by scalar_tac, by simp⟩
                  · simp [hucp] at h
                · simp only [hp7, ↓reduceIte] at h
                  by_cases hp8 : base.pat = "\\."
                  · simp only [hp8, ↓reduceIte] at h
                    cases hk : findPredByte (fun b => b == 46#u8) hay pos with
                    | none => simp [hk] at h
                    | some k =>
                      simp only [hk] at h
                      split at h
                      · have ⟨h1, h2⟩ := findPredByte_bounds _ hay pos k hpos hk
                        injection h with hp; injection hp with hs he
                        subst hs; subst he
                        simp only [UScalar.ofNatCore_val_eq]
                        exact ⟨h1, by scalar_tac, by scalar_tac⟩
                      · simp at h
                  · simp [hp8] at h
  · simp at h

private theorem toyBaseSearchAt_bounds (base : ToyBase) (hay : List U8) (pos : Nat) (s e : Usize)
    (hpos : pos ≤ hay.length) (h : toyBaseSearchAt base hay pos = .Ok (some (s, e))) :
    pos ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ hay.length := by
  unfold toyBaseSearchAt at h
  injection h with hopt
  exact toyBaseFindOpt_bounds base hay pos s e hpos hopt

/-- Capture group count in `ToyBase`: `2` for `"(?P<g>a)"`, `1` otherwise. -/
def toyCapturesLen (base : ToyBase) : Usize :=
  if base.pat = "(?P<g>a)" then 2#usize else 1#usize

/-- Capture names list in `ToyBase`: `[none, some "g"]` for `"(?P<g>a)"`, `[none]` otherwise. -/
def toyCaptureNames (base : ToyBase) : List (Option String) :=
  if base.pat = "(?P<g>a)" then [none, some "g"] else [none]

/-- Unified capture-group map for `ToyBase`: populates group 0 (and group 1 for
`"(?P<g>a)"`) whenever `toyBaseSearchAt` returns `.Ok (some sp)`. -/
def toySearchGroupsAt (base : ToyBase) (hay : List U8) (pos : Nat) (i : Usize) :
    Option (Usize × Usize) :=
  if i.val < (toyCapturesLen base).val then
    match toyBaseSearchAt base hay pos with
    | .Ok (some sp) => some sp
    | _ => none
  else none

/-- Ordered span type for the concrete `ToyRegex` PCRE2 match witness. -/
abbrev ToyMatch := { sp : Usize × Usize // sp.1.val ≤ sp.2.val }

/-- Ordered iterator stream predicate for the concrete `ToyRegex` witness,
requiring every match span to be ordered and every `.err` payload to be
`StringRepresentable`. -/
def Pcre2IterStreamToyValid : Pcre2IterStream → Prop
  | .done => True
  | .err msg => StringRepresentable msg
  | .matchCons (s, e) rest => s.val ≤ e.val ∧ Pcre2IterStreamToyValid rest

theorem pcre2IterStreamFromSearch_toyValid
    (search : List U8 → Nat → core.result.Result (Option (Usize × Usize)) String)
    (hay : List U8)
    (hbounds : ∀ pos s e, pos ≤ hay.length → search hay pos = .Ok (some (s, e)) →
      pos ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ hay.length)
    (herr : ∀ pos msg, pos ≤ hay.length → search hay pos = .Err msg →
      StringRepresentable msg) :
    Pcre2IterStreamToyValid (pcre2IterStreamFromSearch search hay) := by
  suffices ∀ fuel lastEnd lastMatch,
      Pcre2IterStreamToyValid (pcre2IterStreamFromSearch.go search hay fuel lastEnd lastMatch) by
    exact this (hay.length + 1) 0 none
  intro fuel
  induction fuel with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro lastEnd lastMatch
    unfold pcre2IterStreamFromSearch.go
    split
    · trivial
    · rename_i hng
      have hpos : lastEnd ≤ hay.length := by scalar_tac
      cases hs : search hay lastEnd with
      | Err msg => exact herr lastEnd msg hpos hs
      | Ok opt =>
        cases opt with
        | none => trivial
        | some sp =>
          rcases sp with ⟨s, e⟩
          have hb := hbounds lastEnd s e hpos hs
          dsimp only
          by_cases hemp : s.val = e.val
          · simp only [hemp, ↓reduceIte]
            by_cases hskip : lastMatch = some e.val
            · simp only [hskip, ↓reduceIte]; rw [← hskip]; exact ih (e.val + 1) lastMatch
            · simp only [hskip, ↓reduceIte]; exact ⟨hb.2.1, ih (e.val + 1) (some e.val)⟩
          · simp only [hemp, ↓reduceIte]; exact ⟨hb.2.1, ih e.val (some e.val)⟩

/-- Ordered iterator stream type for the concrete `ToyRegex` witness. -/
abbrev ToyIter := { st : Pcre2IterStream // Pcre2IterStreamToyValid st }

/-- Helper: concrete returning `StrCharsNextModel` witness using shared
`Specs.Utf8.decodeUtf8HeadChar`. -/
def toyCharsNext (it : StrChars) : Result (Option Char × StrChars) :=
  let sl := it.iter.slice
  match decodeUtf8HeadChar (charsRemainingBytes it) with
  | none => ok (none, { iter := { slice := sl, i := sl.val.length } })
  | some (c, k) => ok (some c, { iter := { slice := sl, i := it.iter.i + k } })

theorem toyCharsNext_spec : StrCharsNextModel toyCharsNext := by
  intro it cs hdec
  unfold toyCharsNext
  cases hcur : charsRemainingBytes it with
  | nil =>
    rw [hcur] at hdec
    unfold decodeUtf8Chars at hdec
    simp only [List.length_nil, decodeUtf8Chars.go, Option.some.injEq] at hdec
    subst hdec
    simp [decodeUtf8HeadChar, charsRemainingBytes]
  | cons b rest =>
    rw [hcur] at hdec
    unfold decodeUtf8Chars at hdec
    simp only [List.length_cons, decodeUtf8Chars.go] at hdec
    cases hd : decodeUtf8HeadChar (b :: rest) with
    | none => simp [hd] at hdec
    | some p =>
      rcases p with ⟨c, k⟩
      simp only [hd, Option.map_eq_some_iff] at hdec
      rcases hdec with ⟨tail, htail, rfl⟩
      have hspec := decodeUtf8HeadChar_spec (b :: rest) c k hd
      simp only [WP.spec_ok, true_and]
      have hdrop : charsRemainingBytes { iter := { slice := it.iter.slice, i := it.iter.i + k } } =
          (b :: rest).drop k := by
        unfold charsRemainingBytes at hcur ⊢
        rw [← List.drop_drop, hcur]
      rw [hdrop]
      refine ⟨?_, ?_⟩
      · unfold decodeUtf8Chars
        have hlen_le : ((b :: rest).drop k).length ≤ rest.length := by
          simp only [List.length_drop, List.length_cons]
          have := hspec.1
          scalar_tac
        exact decodeUtf8Chars_go_fuel_down ((b :: rest).drop k).length rest.length
          ((b :: rest).drop k) tail hlen_le (Nat.le_refl _) htail
      · rw [List.length_drop, List.length_cons]
        have := hspec.1
        scalar_tac

/-- Concrete `ToyRegex` `find_at` returning `ToyMatch` directly from `toyBaseFindOpt`. -/
def toyFindAtOpt (r : ToyRegex) (h : Slice U8) (pos : Usize) : Option ToyMatch :=
  if pos.val ≤ h.val.length then
    match toyBaseFindOpt r.base h.val pos.val with
    | none => none
    | some (s, e) =>
      if hle : s.val ≤ e.val then some ⟨(s, e), hle⟩ else none
  else none

/-- Concrete `ToyRegex` `find_at` result (always `.Ok`). -/
def toyFindAtRes (r : ToyRegex) (h : Slice U8) (pos : Usize) :
    core.result.Result (Option ToyMatch) String :=
  .Ok (toyFindAtOpt r h pos)

private theorem toyFindAtOpt_map_val (r : ToyRegex) (h : Slice U8) (pos : Usize)
    (hpos : pos.val ≤ h.val.length) :
    (toyFindAtOpt r h pos).map Subtype.val = toyBaseFindOpt r.base h.val pos.val := by
  unfold toyFindAtOpt
  simp only [hpos, ↓reduceIte]
  cases hs : toyBaseFindOpt r.base h.val pos.val with
  | none => rfl
  | some sp =>
    rcases sp with ⟨s, e⟩
    have hle := (toyBaseFindOpt_bounds r.base h.val pos.val s e hpos hs).2.1
    simp [hle]

/-- Helper: decidable version of `JitStackAllocValid` for the concrete witness. -/
def jitStackAllocOkBool (jitActive : Bool) (maxStack : Option Usize) : Bool :=
  if jitActive then
    match maxStack with
    | none => true
    | some m => decide (1 ≤ m.val ∧ m.val ≤ Usize.max - pcre2JitStackGrowthRate)
  else true

theorem jitStackAllocOkBool_eq_true (jitActive : Bool) (maxStack : Option Usize) :
    jitStackAllocOkBool jitActive maxStack = true ↔ JitStackAllocValid jitActive maxStack := by
  unfold jitStackAllocOkBool JitStackAllocValid
  cases jitActive
  · simp
  · cases maxStack <;> simp

/-- Concrete master joint returning witness at the EXACT specializations used
across ALL `grep_pcre2` public theorems, simultaneously proving:
1. All `core`, `AeneasStrCharsNextContract`, `alloc`, `Slice.join`, `Char`,
   `Str`, `Shared0T`, `TraceFinalRegex`, `HashMap`, `Match`, and
   `Pcre2ExternalModel` contracts (with complete Unicode 18.0.0 uppercase,
   exact `pcre2Escape`, factored `compileBase`/`jitCompile`, option-sensitive
   matching, unified `find_iter = pcre2IterStreamFromSearch`, and complete
   `JitStackAllocValid` bounds);
2. Concrete qualifying fixed-string escape on `"."` returning `ok "\\."`
   (`≠ "."`) and concrete `BuildManySourceExpansionValid` witness;
3. Concrete `HashMap` insert + encoded-key `fHmGet` lookup on `toStr "g"`
   returning `ok (some 1#usize)`;
4. Concrete `JitChoice` contrast (`.always` compile error vs `.attempt`
   fallback success with `jitActive = false`);
5. Concrete active-JIT stack allocation panics for BOTH `Some(0)` AND
   `Some(Usize.max)` across `fCapLocs`, valid-offset `fFindAt`, and `fFindIter`,
   while `fCapReadAt` on existing compatible `ToyLocs` succeeds without allocating;
6. Concrete successful `fCapReadAt` on `"aa"` setting `locsPopulated clPop`,
   group 0 = `some (0, 1)`, group 1 = `some (0, 1)`, OOB group 2 = `none`,
   followed by **`fCloneCL clPop`** producing a fresh unpopulated clone
   `clClone` with `locsLen clClone = 2#usize`, `locsCompat r clClone`,
   `¬ locsPopulated clClone`, and `locsGet clClone 0#usize = none ≠ locsGet clPop 0#usize`;
7. Concrete `try_find_iter` stopping callback on `"aa"` panicking on any second
   call, and sentinel `"[^\\S\\s]"` producing `regexFindIter = .done`. -/
theorem grepPcre2JointModels_witness :
    ∃ (v : Pcre2ApiViews Pcre2BuilderConfig ToyBase ToyRegex ToyMatch ToyLocs ToyIter String)
      (mapView : (String → Option Usize) → String → Option Usize)
      (fTrace : Str → Result Unit)
      (fChar : U8 → Result Char)
      (fStrRef : Str → Result Str)
      (fSharedRef : ∀ {T U : Type}, core.convert.AsRef T U → T → Result U)
      (fUpper : Char → Result Bool)
      (fMustUse : ∀ {T : Type}, T → Result T)
      (fCopied : ∀ {T : Type}, core.marker.Copy T → Option T → Result (Option T))
      (fCharsNext : StrChars → Result (Option Char × StrChars))
      (fDeref : String → Result Str)
      (fCloneS : String → Result String)
      (fJoin : Slice String → Str → Result String)
      (fToStrStr : Str → Result String)
      (fToStrS : String → Result String)
      (fFormat : core.fmt.Arguments → Result String)
      (fHmNew : Result (String → Option Usize))
      (fHmIns : (String → Option Usize) → String → Usize →
        Result (Option Usize × (String → Option Usize)))
      (fHmGet : (String → Option Usize) → Str → Result (Option Usize))
      (fHmClone : (String → Option Usize) → Result (String → Option Usize))
      (fMatchNew : Usize → Usize → Result (Usize × Usize))
      (fNew : Result Pcre2BuilderConfig)
      (fCloneRB : Pcre2BuilderConfig → Result Pcre2BuilderConfig)
      (fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf fJit fJitAvail :
        Pcre2BuilderConfig → Bool →
        Result (Pcre2BuilderConfig × (Pcre2BuilderConfig → Pcre2BuilderConfig)))
      (fMaxJit : Pcre2BuilderConfig → Option Usize →
        Result (Pcre2BuilderConfig × (Pcre2BuilderConfig → Pcre2BuilderConfig)))
      (fBuild : Pcre2BuilderConfig → Str → Result (core.result.Result ToyRegex String))
      (fErrToStr : String → Result String)
      (fEscape : Str → Result String)
      (fCloneR : ToyRegex → Result ToyRegex)
      (fMatchStart fMatchEnd : ToyMatch → Result Usize)
      (fFindAt : ToyRegex → Slice U8 → Usize →
        Result (core.result.Result (Option ToyMatch) String))
      (fFindIter : ToyRegex → Slice U8 → Result ToyIter)
      (fIterNext : ToyIter →
        Result (Option (core.result.Result ToyMatch String) × ToyIter))
      (fCapReadAt : ToyRegex → ToyLocs → Slice U8 → Usize →
        Result (core.result.Result (Option ToyMatch) String × ToyLocs))
      (fCapNames : ToyRegex → Result (Slice (Option String)))
      (fCapLen : ToyRegex → Result Usize)
      (fCapLocs : ToyRegex → Result ToyLocs)
      (fLocsLen : ToyLocs → Result Usize)
      (fLocsGet : ToyLocs → Usize → Result (Option (Usize × Usize)))
      (fCloneCL : ToyLocs → Result ToyLocs),
      TraceFinalRegexModel fTrace ∧
      CharFromU8Model fChar ∧
      StrAsRefModel fStrRef ∧
      SharedAsRefModel fSharedRef ∧
      GrepPcre2CoreModel rustUnicodeUppercase fUpper fMustUse fCopied ∧
      StrCharsNextModel fCharsNext ∧
      GrepPcre2AllocOpsModel "" fDeref fCloneS fJoin fToStrStr fToStrS fFormat ∧
      SliceJoinStringModel fJoin ∧
      HashMapModel mapView fHmNew fHmIns fHmGet fHmClone ∧
      GrepPcre2MatchModel (fun s e => (s, e)) id fMatchNew ∧
      Pcre2ExternalModel v fNew fCloneRB fCaseless fDotall fExtended fMultiLine fCrlf fUcp fUtf
        fJit fJitAvail fMaxJit fBuild fErrToStr fEscape fCloneR fMatchStart fMatchEnd fFindAt
        fFindIter fIterNext fCapReadAt fCapNames fCapLen fCapLocs fLocsLen fLocsGet fCloneCL ∧
      (∃ (asRefInst : core.convert.AsRef Str Str) (sDot sG hayAA : Slice U8)
         (cbStop : FnMut Bool (Usize × Usize) (core.result.Result Bool Unit))
         (rG rZero rMax : ToyRegex) (clFresh clPop clClone : ToyLocs)
         (hm0 hm1 : String → Option Usize),
        StrRepresentable sDot "." ∧
        StrRepresentable sG "g" ∧
        BuildManySourceExpansionValid true false false ["."] ∧
        fSharedRef asRefInst sDot = ok sDot ∧
        fEscape sDot = ok "\\." ∧
        fHmNew = ok hm0 ∧
        fHmIns hm0 "g" 1#usize = ok (none, hm1) ∧
        fHmGet hm1 sG = ok (some 1#usize) ∧
        v.regexBuild { jit := .always } "(?P<g>a)" = .Err "JIT unavailable" ∧
        v.regexBuild { jit := .attempt } "(?P<g>a)" = .Ok rG ∧
        v.regexJitActive rG = false ∧
        v.regexFindIter
          { base := { pat := "[^\\S\\s]", opts := {} }, jitActive := false, maxJitStack := none }
          hayAA = .done ∧
        -- Active JIT stack panics on BOTH Some(0) and Some(Usize.max) across all allocating ops
        fCapLocs rZero = fail .panic ∧
        fFindAt rZero hayAA 0#usize = fail .panic ∧
        fFindIter rZero hayAA = fail .panic ∧
        fCapLocs rMax = fail .panic ∧
        fFindAt rMax hayAA 0#usize = fail .panic ∧
        fFindIter rMax hayAA = fail .panic ∧
        -- Existing compatible storage succeeds in captures_read_at without allocating
        v.locsCompat rZero clFresh ∧
        (∃ pm, fCapReadAt rZero clFresh hayAA 0#usize = ok (.Ok (some pm), clPop)) ∧
        -- Successful capture read + discriminating fresh unpopulated clone
        v.locsPopulated clPop ∧
        v.locsGet clPop 0#usize = some (0#usize, 1#usize) ∧
        v.locsGet clPop 1#usize = some (0#usize, 1#usize) ∧
        v.locsGet clPop 2#usize = none ∧
        fCloneCL clPop = ok clClone ∧
        v.locsLen clClone = v.locsLen clPop ∧
        v.locsCompat rZero clClone ∧
        ¬ v.locsPopulated clClone ∧
        v.locsGet clClone 0#usize = none ∧
        -- OOB panics and immediate callback stopping
        fFindAt rG hayAA 3#usize = fail .panic ∧
        fCapReadAt rG clFresh hayAA 3#usize = fail .panic ∧
        Pcre2CallbackModel cbStop (fun s e => (s, e))
          (fun _ _ => (.Ok false, true)) (v.regexFindIter rG hayAA) false ∧
        cbStop.call_mut true (1#usize, 2#usize) = fail .panic ∧
        (pcre2TryFindIterTrace (E := Unit) (fun s e => (s, e)) (fun _ _ => (.Ok false, true))
          (v.regexFindIter rG hayAA) false).delivered = [(0#usize, 1#usize)]) := by
  let v : Pcre2ApiViews Pcre2BuilderConfig ToyBase ToyRegex ToyMatch ToyLocs ToyIter String := {
    builderCfg := id
    compileBase := fun opts pat => .Ok { pat := pat, opts := opts }
    jitCompile := fun _ => .Err "JIT unavailable"
    finalizeRegex := fun base jit maxStack =>
      { base := base, jitActive := jit, maxJitStack := maxStack }
    regexBuild := fun cfg pat =>
      match cfg.jit with
      | .never => .Ok { base := { pat := pat, opts := cfg.matchOpts },
                        jitActive := false, maxJitStack := cfg.max_jit_stack_size }
      | .always => .Err "JIT unavailable"
      | .attempt => .Ok { base := { pat := pat, opts := cfg.matchOpts },
                          jitActive := false, maxJitStack := cfg.max_jit_stack_size }
    regexJitActive := fun r => r.jitActive
    regexMaxJitStack := fun r => r.maxJitStack
    regexSearchAt := fun r hay pos => toyBaseSearchAt r.base hay pos
    regexSearchGroupsAt := fun r hay pos i => toySearchGroupsAt r.base hay pos i
    errStr := fun s => if (stringUtf8Bytes s).length ≤ Isize.max.toNat then s else ""
    matchSpan := Subtype.val
    regexFindAt := toyFindAtRes
    regexFindIter := fun r h => pcre2IterStreamFromSearch (toyBaseSearchAt r.base) h.val
    regexCapturesReadAt := fun r cl h pos =>
      match toyFindAtRes r h pos with
      | .Ok (some pm) =>
        (.Ok (some pm), { cl with populated := true, span := some pm.val })
      | .Ok none => (.Ok none, { cl with populated := false, span := none })
      | .Err msg => (.Err msg, { cl with populated := false, span := none })
    regexCaptureNames := fun r => toyCaptureNames r.base
    regexCapturesLen := fun r => toyCapturesLen r.base
    regexNewLocs := fun r =>
      { numGroups := toyCapturesLen r.base, populated := false, span := none }
    locsCompat := fun r cl => cl.numGroups = toyCapturesLen r.base
    locsPopulated := fun cl =>
      cl.populated = true ∧
      match cl.span with
      | some (s, e) => s.val ≤ e.val
      | none => True
    locsLen := fun cl => cl.numGroups
    locsGet := fun cl i =>
      if i.val < cl.numGroups.val then
        if cl.populated then cl.span else none
      else none
    iterStream := Subtype.val
  }
  have h1leIsize : (1 : Nat) ≤ Isize.max.toNat := by
    have h1 : (1 : Int) ≤ Isize.max := by scalar_tac
    simpa using Int.toNat_le_toNat h1
  have h2leIsize : (2 : Nat) ≤ Isize.max.toNat := by
    have h2 : (2 : Int) ≤ Isize.max := by scalar_tac
    simpa using Int.toNat_le_toNat h2
  have h24leIsize : (24 : Nat) ≤ Isize.max.toNat := by
    have h24 : (24 : Int) ≤ Isize.max := by scalar_tac
    simpa using Int.toNat_le_toNat h24
  have hgRepr : StringRepresentable "g" := by
    simp only [StringRepresentable, stringUtf8Bytes]
    have hlen : ("g".toList.flatMap charUtf8Bytes).length = 1 := by decide
    rw [hlen]; exact h1leIsize
  have hErrStrRepr : ∀ e : String, StringRepresentable (v.errStr e) := by
    intro e
    dsimp only [v, StringRepresentable]
    split
    · assumption
    · have h0 : (stringUtf8Bytes "").length = 0 := by decide
      rw [h0]; exact Nat.zero_le _
  let fDeref : String → Result Str := fun s =>
    if h : (stringUtf8Bytes s).length ≤ Isize.max.toNat then
      ok (Slice.from (stringUtf8Bytes s) (Nat.le_trans h isize_max_toNat_le_usize_max))
    else fail .panic
  let fJoin : Slice String → Str → Result String := fun xs sep =>
    match strToString sep with
    | some sepStr => ok (String.intercalate sepStr xs.val)
    | none => fail .panic
  let fToStrStr : Str → Result String := fun s =>
    match strToString s with
    | some str => ok str
    | none => fail .panic
  let fHmGet : (String → Option Usize) → Str → Result (Option Usize) := fun hm q =>
    match strToString q with
    | some k => ok (hm k)
    | none => fail .panic
  let fBuild : Pcre2BuilderConfig → Str → Result (core.result.Result ToyRegex String) :=
    fun rb pat =>
      match strToString pat with
      | some patStr => ok (v.regexBuild rb patStr)
      | none => fail .panic
  let fEscape : Str → Result String := fun s =>
    match strToString s with
    | some str => ok (pcre2Escape str)
    | none => fail .panic
  let fFindAt : ToyRegex → Slice U8 → Usize →
      Result (core.result.Result (Option ToyMatch) String) := fun r h pos =>
    if pos.val > h.val.length then fail .panic
    else if !jitStackAllocOkBool r.jitActive r.maxJitStack then fail .panic
    else ok (v.regexFindAt r h pos)
  let fFindIter : ToyRegex → Slice U8 → Result ToyIter := fun r h =>
    if !jitStackAllocOkBool r.jitActive r.maxJitStack then fail .panic
    else
      have htoy := pcre2IterStreamFromSearch_toyValid (toyBaseSearchAt r.base) h.val
        (toyBaseSearchAt_bounds r.base h.val) (fun _ _ _ hs => by cases hs)
      ok ⟨pcre2IterStreamFromSearch (toyBaseSearchAt r.base) h.val, htoy⟩
  let fIterNext : ToyIter →
      Result (Option (core.result.Result ToyMatch String) × ToyIter) := fun ⟨st, hord⟩ =>
    match st, hord with
    | .done, _ => ok (none, ⟨.done, trivial⟩)
    | .err msg, hrepr => ok (some (.Err msg), ⟨.err msg, hrepr⟩)
    | .matchCons sp rest, ⟨hle, hrest⟩ => ok (some (.Ok ⟨sp, hle⟩), ⟨rest, hrest⟩)
  let fCapReadAt : ToyRegex → ToyLocs → Slice U8 → Usize →
      Result (core.result.Result (Option ToyMatch) String × ToyLocs) := fun r cl h pos =>
    if pos.val > h.val.length then fail .panic
    else ok (v.regexCapturesReadAt r cl h pos)
  let fCapNames : ToyRegex → Result (Slice (Option String)) := fun r =>
    if r.base.pat = "(?P<g>a)" then
      ok (Slice.from [none, some "g"]
        (by simp only [List.length_cons, List.length_nil]; scalar_tac))
    else
      ok (Slice.from [none] (by simp only [List.length_singleton]; scalar_tac))
  let fCapLocs : ToyRegex → Result ToyLocs := fun r =>
    if !jitStackAllocOkBool r.jitActive r.maxJitStack then fail .panic
    else ok (v.regexNewLocs r)
  let fLocsGet : ToyLocs → Usize → Result (Option (Usize × Usize)) := fun cl i =>
    ok (v.locsGet cl i)
  let fCloneCL : ToyLocs → Result ToyLocs := fun cl =>
    ok { numGroups := cl.numGroups, populated := false, span := none }
  have hFindInv : ∀ (r : ToyRegex) (h : Slice U8) (pos : Usize), pos.val ≤ h.val.length →
      Pcre2FindAtPost v r h pos (v.regexFindAt r h pos) := by
    intro r h pos hpos
    unfold Pcre2FindAtPost
    dsimp only [v, toyFindAtRes]
    have hmap := toyFindAtOpt_map_val r h pos hpos
    cases hfo : toyFindAtOpt r h pos with
    | none =>
      rw [hfo] at hmap
      unfold toyBaseSearchAt
      rw [← hmap]; rfl
    | some pm =>
      rw [hfo] at hmap
      rcases pm with ⟨⟨s, e⟩, hle⟩
      simp only [Option.map_some] at hmap
      have hb := toyBaseFindOpt_bounds r.base h.val pos.val s e hpos hmap.symm
      exact ⟨by unfold toyBaseSearchAt; rw [← hmap], hb.1, hb.2.1, hb.2.2⟩
  have hCapInv : ∀ (r : ToyRegex) (cl : ToyLocs) (h : Slice U8) (pos : Usize),
      pos.val ≤ h.val.length → v.locsCompat r cl →
      let (res, cl') := v.regexCapturesReadAt r cl h pos
      Pcre2CapturesReadAtPost v r h pos res cl' := by
    intro r cl h pos hpos hcompat
    unfold Pcre2CapturesReadAtPost
    dsimp only [v, toyFindAtRes] at hcompat ⊢
    have hmap := toyFindAtOpt_map_val r h pos hpos
    cases hfo : toyFindAtOpt r h pos with
    | none =>
      rw [hfo] at hmap
      refine ⟨hcompat, ?_⟩
      unfold toyBaseSearchAt
      rw [← hmap]; rfl
    | some pm =>
      rw [hfo] at hmap
      rcases pm with ⟨⟨s, e⟩, hle⟩
      simp only [Option.map_some] at hmap
      have hs : toyBaseSearchAt r.base h.val pos.val = .Ok (some (s, e)) := by
        unfold toyBaseSearchAt; rw [← hmap]
      have hb := toyBaseFindOpt_bounds r.base h.val pos.val s e hpos hmap.symm
      have h0lt : 0 < cl.numGroups.val := by
        rw [hcompat]; unfold toyCapturesLen; split <;> decide
      refine ⟨hcompat, hs, hb.1, hb.2.1, hb.2.2, ⟨rfl, hb.2.1⟩, ?_, ?_, ?_⟩
      · simp [h0lt]
      · intro i
        rw [hcompat]
        unfold toySearchGroupsAt
        rw [hs]
        simp
      · intro i gs ge hget
        by_cases hlt : i.val < cl.numGroups.val
        · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl⟩
          exact ⟨hb.2.1, hb.2.2⟩
        · simp [hlt] at hget
  refine ⟨v, id,
    fun _ => ok (),
    fun b => ok (Char.ofNat b.val),
    fun s => ok s,
    fun inst x => inst.as_ref x,
    fun c => ok (rustUnicodeUppercase c),
    fun x => ok x,
    fun _ o => ok o,
    toyCharsNext,
    fDeref,
    fun s => ok s,
    fJoin,
    fToStrStr,
    fun s => ok s,
    fun _ => ok "",
    ok (fun _ => none),
    fun hm k val => ok (hm k, fun k' => if k' = k then some val else hm k'),
    fHmGet,
    fun hm => ok hm,
    fun s e => if s.val ≤ e.val then ok (s, e) else fail .panic,
    ok {},
    fun rb => ok rb,
    fun rb y => ok ({ rb with caseless := y }, id),
    fun rb y => ok ({ rb with dotall := y }, id),
    fun rb y => ok ({ rb with extended := y }, id),
    fun rb y => ok ({ rb with multi_line := y }, id),
    fun rb y => ok ({ rb with crlf := y }, id),
    fun rb y => ok ({ rb with ucp := y }, id),
    fun rb y => ok ({ rb with utf := y }, id),
    fun rb y => ok ({ rb with jit := if y then .always else .never }, id),
    fun rb y => ok ({ rb with jit := if y then .attempt else .never }, id),
    fun rb b => ok ({ rb with max_jit_stack_size := b }, id),
    fBuild,
    fun e => ok (v.errStr e),
    fEscape,
    fun r => ok r,
    fun m => ok m.val.1,
    fun m => ok m.val.2,
    fFindAt,
    fFindIter,
    fIterNext,
    fCapReadAt,
    fCapNames,
    fun r => ok (v.regexCapturesLen r),
    fCapLocs,
    fun cl => ok cl.numGroups,
    fLocsGet,
    fCloneCL,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; simp
  · intro _; simp
  · intro _; simp
  · intro _ _ _ _ _ h; exact h
  · exact ⟨⟨fun _ => rfl, fun _ => by simp⟩, fun _ => by simp, fun _ _ => by simp⟩
  · exact toyCharsNext_spec
  · refine ⟨?_, fun _ _ => by simp, ?_, ?_, fun _ _ => by simp, ?_⟩
    · intro s hs
      dsimp only [fDeref]
      split
      · unfold Str; simp only [WP.spec_ok, Slice.from_val]
      · exact absurd hs ‹_›
    · intro xs sep sepStr hsep _
      simp [fJoin, strToString_of_utf8Bytes sep sepStr hsep.1]
    · intro s str hstr
      simp [fToStrStr, strToString_of_utf8Bytes s str hstr.1]
    · refine ⟨?_, fun _ => by simp⟩
      simp only [StringRepresentable, stringUtf8Bytes]
      have h0 : ("".toList.flatMap charUtf8Bytes).length = 0 := by decide
      rw [h0]; exact Nat.zero_le _
  · intro xs sep sepStr hsep _
    simp [fJoin, strToString_of_utf8Bytes sep sepStr hsep.1]
  · refine ⟨by simp [HashMapNewModel], fun _ _ _ _ => by simp, ?_, fun _ => by simp⟩
    intro hm q key hq
    simp [fHmGet, strToString_of_utf8Bytes q key hq.1]
  · exact ⟨fun _ _ _ => rfl, fun s e h => by simp [h]⟩
  · -- Pcre2ExternalModel
    refine ⟨?_, by simp [Pcre2BuilderNewModel, v], fun _ => by simp [v], fun _ _ => by simp [v],
      fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
      fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
      fun _ _ => by simp [v], fun _ _ => by simp [v], fun _ _ => by simp [v],
      ?_, ⟨hErrStrRepr, fun _ => by simp [v]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ => by simp [v], ?_, ?_⟩
    · -- Pcre2EngineInvariants
      refine ⟨?_, ?_, ?_, hErrStrRepr, fun m => m.property, ?_, ?_,
        fun r cl hc => hc, ?_, ?_, hFindInv, fun _ _ => rfl, hCapInv⟩
      · intro cfg pat
        cases cfg.jit <;> rfl
      · intro base jit maxStack
        exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      · -- Pcre2OptionSemantics
        have h1u : 1 ≤ Usize.max := by scalar_tac
        have h2u : 2 ≤ Usize.max := by scalar_tac
        have h3u : 3 ≤ Usize.max := by scalar_tac
        have h7u : 7 ≤ Usize.max := by scalar_tac
        have hmk01 : mkUsizeSpan 0 1 (by scalar_tac) (by scalar_tac) = (0#usize, 1#usize) := by
          apply Prod.ext <;> apply UScalar.eq_of_val_eq <;> simp [mkUsizeSpan]
        have hmk02 : mkUsizeSpan 0 2 (by scalar_tac) (by scalar_tac) = (0#usize, 2#usize) := by
          apply Prod.ext <;> apply UScalar.eq_of_val_eq <;> simp [mkUsizeSpan]
        have hmk25 : mkUsizeSpan 2 5 (by scalar_tac) (by scalar_tac) = (2#usize, 5#usize) := by
          apply Prod.ext <;> apply UScalar.eq_of_val_eq <;> simp [mkUsizeSpan]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro opts
          refine ⟨{ pat := "[^\\S\\s]", opts := opts }, rfl, by simp [v, toyCaptureNames], ?_⟩
          intro hay pos hpos
          dsimp only [v]
          unfold toyBaseSearchAt toyBaseFindOpt
          have hng : ¬ (pos > hay.length) := by scalar_tac
          simp only [hng, ↓reduceIte]
          split <;> simp
        · intro opts
          refine ⟨{ pat := "a", opts := opts }, rfl, ?_⟩
          dsimp only [v]
          cases hcl : opts.caseless <;>
            simp [toyBaseSearchAt, toyBaseFindOpt, findPredByte, findPredByteGo, h1u, hcl, hmk01]
        · intro opts
          refine ⟨{ pat := ".", opts := opts }, rfl, ?_, ?_⟩
          · dsimp only [v]
            cases hd : opts.dotall <;>
              simp [toyBaseSearchAt, toyBaseFindOpt, findPredByte, findPredByteGo, h1u, hd, hmk01]
          · dsimp only [v]
            cases hu : opts.effectiveUtf <;>
              simp [toyBaseSearchAt, toyBaseFindOpt, findPredByte, findPredByteGo, h1u, h2u, hu,
                hmk01, hmk02]
        · intro opts
          refine ⟨{ pat := "a b", opts := opts }, rfl, ?_⟩
          dsimp only [v]
          cases he : opts.extended <;> simp [toyBaseSearchAt, toyBaseFindOpt, h2u, he, hmk02]
        · intro opts
          refine ⟨{ pat := "^abc$", opts := opts }, rfl, ?_⟩
          dsimp only [v]
          cases hm : opts.multi_line <;> simp [toyBaseSearchAt, toyBaseFindOpt, h7u, hm, hmk25]
        · intro opts hml
          refine ⟨{ pat := "a$", opts := opts }, rfl, ?_⟩
          dsimp only [v]
          cases hc : opts.crlf <;> simp [toyBaseSearchAt, toyBaseFindOpt, h3u, hml, hc, hmk01]
        · intro opts
          refine ⟨{ pat := "\\w", opts := opts }, rfl, ?_⟩
          dsimp only [v]
          cases hu : opts.ucp <;> simp [toyBaseSearchAt, toyBaseFindOpt, h2u, hu, hmk02]
        · intro opts
          refine ⟨{ pat := "\\.", opts := opts }, rfl, ?_, ?_⟩
          · dsimp only [v]
            simp [toyBaseSearchAt, toyBaseFindOpt, findPredByte, findPredByteGo, h1u, hmk01]
          · dsimp only [v]
            simp [toyBaseSearchAt, toyBaseFindOpt, findPredByte, findPredByteGo, h1u]
      · -- regexSearchAt & regexSearchGroupsAt consistency
        intro r hay pos s e hpos hs
        dsimp only [v] at hs
        have hb := toyBaseSearchAt_bounds r.base hay pos s e hpos hs
        have h0lt : 0 < (toyCapturesLen r.base).val := by
          unfold toyCapturesLen; split <;> decide
        refine ⟨hb.1, hb.2.1, hb.2.2, ?_, ?_⟩
        · dsimp only [v]; unfold toySearchGroupsAt; rw [hs]; simp [h0lt]
        · intro i gs ge hget
          dsimp only [v] at hget
          unfold toySearchGroupsAt at hget
          rw [hs] at hget
          by_cases hlt : i.val < (toyCapturesLen r.base).val
          · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hget with ⟨rfl, rfl⟩
            exact ⟨hlt, hb.2.1, hb.2.2⟩
          · simp [hlt] at hget
      · -- capture metadata & fresh unpopulated regexNewLocs
        intro r
        dsimp only [v]
        unfold toyCapturesLen toyCaptureNames
        split
        · refine ⟨by decide, by decide, rfl, ?_, rfl, ?_⟩
          · intro nm hmem; simp at hmem; subst hmem; exact hgRepr
          · intro hpop; exact Bool.noConfusion hpop.1
        · refine ⟨by decide, by decide, rfl, ?_, rfl, ?_⟩
          · intro nm hmem; simp at hmem
          · intro hpop; exact Bool.noConfusion hpop.1
      · intro cl i hge
        have hnotlt : ¬ (i.val < cl.numGroups.val) := by scalar_tac
        simp [v, hnotlt]
      · intro cl hpop i s e hget
        dsimp only [v] at hpop hget
        by_cases hlt : i.val < cl.numGroups.val
        · simp only [hlt, hpop.1, ↓reduceIte] at hget
          rw [hget] at hpop
          exact hpop.2
        · simp [hlt] at hget
    · -- Pcre2BuildModel
      intro rb pat patStr hpat
      simp [fBuild, v, strToString_of_utf8Bytes pat patStr hpat.1]
    · -- Pcre2EscapeModel
      intro s str hstr _
      simp [fEscape, strToString_of_utf8Bytes s str hstr.1]
    · -- Pcre2RegexCloneModel
      intro r
      simp [v]
    · -- Pcre2MatchSpanModel
      exact ⟨fun m => m.property, fun _ => by simp [v], fun _ => by simp [v]⟩
    · -- Pcre2FindAtModel
      refine ⟨?_, ?_, ?_⟩
      · intro r h pos hpos hjit
        have hnotgt : ¬ (pos.val > h.val.length) := by scalar_tac
        have hok : jitStackAllocOkBool r.jitActive r.maxJitStack = true :=
          (jitStackAllocOkBool_eq_true _ _).mpr hjit
        simp [fFindAt, hnotgt, hok]
      · intro r h pos hgt
        simp [fFindAt, hgt]
      · intro r h pos hnotjit
        have hfalse : jitStackAllocOkBool r.jitActive r.maxJitStack = false := by
          cases hb : jitStackAllocOkBool r.jitActive r.maxJitStack
          · rfl
          · exact absurd ((jitStackAllocOkBool_eq_true _ _).mp hb) hnotjit
        dsimp only [fFindAt]
        split
        · rfl
        · simp [hfalse]
    · -- Pcre2FindIterModel
      refine ⟨?_, ?_, ?_⟩
      · intro r h hjit
        have hok : jitStackAllocOkBool r.jitActive r.maxJitStack = true :=
          (jitStackAllocOkBool_eq_true _ _).mpr hjit
        simp [fFindIter, hok, v]
      · intro r h hnotjit
        have hfalse : jitStackAllocOkBool r.jitActive r.maxJitStack = false := by
          cases hb : jitStackAllocOkBool r.jitActive r.maxJitStack
          · rfl
          · exact absurd ((jitStackAllocOkBool_eq_true _ _).mp hb) hnotjit
        simp [fFindIter, hfalse]
      · intro it
        rcases it with ⟨st, hord⟩
        cases st with
        | done => simp [fIterNext, v]
        | err msg =>
          dsimp only [fIterNext, v]
          simp only [WP.spec_ok]
          have hlen : (stringUtf8Bytes msg).length ≤ Isize.max.toNat := hord
          exact ⟨msg, rfl, by simp [hlen]⟩
        | matchCons sp rest =>
          rcases hord with ⟨hle, hrest⟩
          simp only [fIterNext, v, WP.spec_ok]
          exact ⟨⟨sp, hle⟩, rfl, rfl, trivial⟩
    · -- Pcre2CapturesReadAtModel
      refine ⟨?_, ?_⟩
      · intro r cl h pos hpos _
        have hnotgt : ¬ (pos.val > h.val.length) := by scalar_tac
        simp [fCapReadAt, hnotgt]
      · intro r cl h pos hgt
        simp [fCapReadAt, hgt]
    · -- Pcre2CaptureNamesModel
      intro r
      dsimp only [fCapNames, v, toyCaptureNames]
      split <;> simp
    · -- Pcre2CapturesLenModel
      refine ⟨?_, fun _ => by simp [v]⟩
      intro r; dsimp only [v, toyCapturesLen]; split <;> decide
    · -- Pcre2CaptureLocsModel
      refine ⟨?_, ?_⟩
      · intro r hjit
        have hok : jitStackAllocOkBool r.jitActive r.maxJitStack = true :=
          (jitStackAllocOkBool_eq_true _ _).mpr hjit
        simp [fCapLocs, hok]
      · intro r hnotjit
        have hfalse : jitStackAllocOkBool r.jitActive r.maxJitStack = false := by
          cases hb : jitStackAllocOkBool r.jitActive r.maxJitStack
          · rfl
          · exact absurd ((jitStackAllocOkBool_eq_true _ _).mp hb) hnotjit
        simp [fCapLocs, hfalse]
    · -- Pcre2LocsGetModel
      refine ⟨?_, ?_, ?_⟩
      · intro cl i hge
        have hnotlt : ¬ (i.val < cl.numGroups.val) := by scalar_tac
        simp [v, hnotlt]
      · intro cl hpop i s e hget
        dsimp only [v] at hpop hget
        by_cases hlt : i.val < cl.numGroups.val
        · simp only [hlt, hpop.1, ↓reduceIte] at hget
          rw [hget] at hpop; exact hpop.2
        · simp [hlt] at hget
      · intro cl i hvalid
        simp only [fLocsGet, WP.spec_ok, true_and]
        refine ⟨?_, ?_⟩
        · intro hge
          have hnotlt : ¬ (i.val < cl.numGroups.val) := by scalar_tac
          simp [v, hnotlt]
        · dsimp only [v]
          by_cases hlt : i.val < cl.numGroups.val
          · simp only [hlt, ↓reduceIte]
            rcases hvalid with hge | hpop
            · scalar_tac
            · dsimp only [v] at hpop
              simp only [hpop.1, ↓reduceIte]
              cases hs : cl.span with
              | none => trivial
              | some sp => rw [hs] at hpop; exact hpop.2
          · simp only [hlt, ↓reduceIte]
    · -- Pcre2LocsCloneModel
      intro cl
      dsimp only [fCloneCL, v]
      simp only [WP.spec_ok]
      exact ⟨trivial, fun hpop => Bool.noConfusion hpop.1, fun _ => trivial⟩
  · -- Inhabited concrete behavioral obligations
    let asRefInst : core.convert.AsRef Str Str := { as_ref := fun s => ok s }
    let sDot : Slice U8 := Slice.from [46#u8] (by scalar_tac)
    let sG : Slice U8 := Slice.from [103#u8] (by scalar_tac)
    let hayAA : Slice U8 := Slice.from [97#u8, 97#u8] (by scalar_tac)
    let cbStop : FnMut Bool (Usize × Usize) (core.result.Result Bool Unit) := {
      FnOnceInst := { call_once := fun called _ => if called then fail .panic else ok (.Ok false) }
      call_mut := fun called _ => if called then fail .panic else ok (.Ok false, true)
    }
    let rG : ToyRegex := { base := { pat := "(?P<g>a)", opts := {} },
                           jitActive := false, maxJitStack := none }
    let rZero : ToyRegex := { base := { pat := "(?P<g>a)", opts := {} },
                              jitActive := true, maxJitStack := some 0#usize }
    let maxU : Usize := UScalar.ofNatCore Usize.max (by scalar_tac)
    let rMax : ToyRegex := { base := { pat := "(?P<g>a)", opts := {} },
                             jitActive := true, maxJitStack := some maxU }
    let clFresh : ToyLocs := { numGroups := 2#usize, populated := false, span := none }
    let clPop : ToyLocs := { numGroups := 2#usize, populated := true,
                             span := some (0#usize, 1#usize) }
    let clClone : ToyLocs := { numGroups := 2#usize, populated := false, span := none }
    let hm0 : String → Option Usize := fun _ => none
    let hm1 : String → Option Usize := fun k => if k = "g" then some 1#usize else none
    have h1u : 1 ≤ Usize.max := by scalar_tac
    have h2u : 2 ≤ Usize.max := by scalar_tac
    have hmk01 : mkUsizeSpan 0 1 (by scalar_tac) (by scalar_tac) = (0#usize, 1#usize) := by
      apply Prod.ext <;> apply UScalar.eq_of_val_eq <;> simp [mkUsizeSpan]
    have hmk12 : mkUsizeSpan 1 2 (by scalar_tac) (by scalar_tac) = (1#usize, 2#usize) := by
      apply Prod.ext <;> apply UScalar.eq_of_val_eq <;> simp [mkUsizeSpan]
    have hNotMax : ¬ (maxU.val ≤ Usize.max - pcre2JitStackGrowthRate) := by
      simp only [maxU, UScalar.ofNatCore_val_eq, pcre2JitStackGrowthRate]
      have hbig : 8192 ≤ Usize.max := by scalar_tac
      scalar_tac
    have hStreamAA : v.regexFindIter rG hayAA =
        .matchCons (0#usize, 1#usize) (.matchCons (1#usize, 2#usize) .done) := by
      simp [v, rG, hayAA, pcre2IterStreamFromSearch, pcre2IterStreamFromSearch.go,
        toyBaseSearchAt, toyBaseFindOpt, findPredByte, findPredByteGo, h1u, h2u, hmk01, hmk12]
    refine ⟨asRefInst, sDot, sG, hayAA, cbStop, rG, rZero, rMax, clFresh, clPop, clClone,
      hm0, hm1, ?_, ?_, ?_, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, by decide, by decide, by decide,
      rfl, rfl, rfl, ?_, by decide, ?_, ?_, ?_, rfl, ?_⟩
    · refine ⟨by decide, ?_⟩
      simp only [StringRepresentable, stringUtf8Bytes]
      have hlen : (".".toList.flatMap charUtf8Bytes).length = 1 := by decide
      rw [hlen]; exact h1leIsize
    · exact ⟨by decide, hgRepr⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold BuildManyCapacityValid
        have hbits : 3 * (System.Platform.numBits / 8) ≤ 24 := by
          cases System.Platform.numBits_eq <;> simp_all
        scalar_tac
      · intro _ p hp
        simp only [List.mem_singleton] at hp; subst hp
        simp only [StringRepresentable, stringUtf8Bytes]
        have hlen : ((pcre2Escape ".").toList.flatMap charUtf8Bytes).length = 2 := by decide
        rw [hlen]; exact h2leIsize
      · intro p hp
        simp only [List.mem_singleton] at hp; subst hp
        simp only [StringRepresentable, stringUtf8Bytes]
        have hlen : ((rustGroupedPattern true ".").toList.flatMap charUtf8Bytes).length = 6 := by
          decide
        rw [hlen]; exact Nat.le_trans (by decide) h24leIsize
      · simp only [StringRepresentable, stringUtf8Bytes]
        have hlen : ((rustBasePattern true ["."]).toList.flatMap charUtf8Bytes).length = 6 := by
          decide
        rw [hlen]; exact Nat.le_trans (by decide) h24leIsize
      · simp only [StringRepresentable, stringUtf8Bytes]
        have hlen :
            ((rustFinalPattern true false false ["."]).toList.flatMap charUtf8Bytes).length = 6 :=
          by decide
        rw [hlen]; exact Nat.le_trans (by decide) h24leIsize
    · have hsDot : strToString sDot = some "." :=
        strToString_of_utf8Bytes sDot "." (by decide)
      simp [fEscape, hsDot]; decide
    · have hsG : strToString sG = some "g" :=
        strToString_of_utf8Bytes sG "g" (by decide)
      simp [fHmGet, hsG, hm1]
    · simp [v, hayAA, pcre2IterStreamFromSearch, pcre2IterStreamFromSearch.go,
        toyBaseSearchAt, toyBaseFindOpt, h2u]
    · simp [fCapLocs, rZero, jitStackAllocOkBool]
    · simp [fFindAt, rZero, hayAA, jitStackAllocOkBool]
    · simp [fFindIter, rZero, hayAA, jitStackAllocOkBool]
    · simp [fCapLocs, rMax, jitStackAllocOkBool, hNotMax]
    · simp [fFindAt, rMax, hayAA, jitStackAllocOkBool, hNotMax]
    · simp [fFindIter, rMax, hayAA, jitStackAllocOkBool, hNotMax]
    · refine ⟨⟨(0#usize, 1#usize), by decide⟩, ?_⟩
      have h0ltU : 0 < Usize.max := by scalar_tac
      simp [fCapReadAt, v, rZero, clFresh, clPop, hayAA, toyFindAtRes, toyFindAtOpt,
        toyBaseFindOpt, findPredByte, findPredByteGo, h0ltU, hmk01]
    · exact ⟨rfl, by decide⟩
    · intro hpop; exact Bool.noConfusion hpop.1
    · simp [fFindAt, rG, hayAA]
    · simp [fCapReadAt, rG, clFresh, hayAA]
    · intro st m hmem
      rw [hStreamAA] at hmem
      simp only [pcre2ReachableCalls, pcre2TryFindIterTrace, List.map_cons, List.map_nil,
        List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simp [cbStop]
    · rw [hStreamAA]
      rfl

/-! ## Kernel-checked behavioral checkpoints (`has_uppercase_literal`, `pcre2Escape`) -/

/-- Complete ASCII and Unicode 18.0.0 `has_uppercase_literal` checkpoints
(explicitly including Latin-1 `'É'`/`'é'`, `'Ä'`/`'ä'`, Greek `'Δ'`/`'δ'`,
Cyrillic `'Ж'`/`'ж'`, Kelvin `'K'`, unescaped, singly escaped, and doubled
backslash) hold for EVERY `isUpper` satisfying `RustUnicodeUppercaseSpec`. -/
theorem hasUppercaseLiteral_unicode_checkpoints (isUpper : Char → Bool)
    (hU : RustUnicodeUppercaseSpec isUpper) :
    hasUppercaseLiteralChars isUpper "abc".toList = false ∧
    hasUppercaseLiteralChars isUpper "aBc".toList = true ∧
    hasUppercaseLiteralChars isUpper "\\A".toList = false ∧
    hasUppercaseLiteralChars isUpper "\\\\A".toList = true ∧
    hasUppercaseLiteralChars isUpper "[^\\S\\s]".toList = false ∧
    hasUppercaseLiteralChars isUpper "É".toList = true ∧
    hasUppercaseLiteralChars isUpper "é".toList = false ∧
    hasUppercaseLiteralChars isUpper "\\É".toList = false ∧
    hasUppercaseLiteralChars isUpper "\\\\É".toList = true ∧
    hasUppercaseLiteralChars isUpper "δ".toList = false ∧
    hasUppercaseLiteralChars isUpper "Δ".toList = true ∧
    hasUppercaseLiteralChars isUpper "\\Δ".toList = false ∧
    hasUppercaseLiteralChars isUpper "\\\\Δ".toList = true ∧
    hasUppercaseLiteralChars isUpper "Ä".toList = true ∧
    hasUppercaseLiteralChars isUpper "ä".toList = false ∧
    hasUppercaseLiteralChars isUpper "Ж".toList = true ∧
    hasUppercaseLiteralChars isUpper "ж".toList = false ∧
    hasUppercaseLiteralChars isUpper "K".toList = true := by
  have heq : isUpper = rustUnicodeUppercase := funext hU
  subst heq
  decide

/-- Exact `pcre2Escape` checkpoints (non-identity on all metacharacters). -/
theorem pcre2Escape_checkpoints :
    pcre2Escape "." = "\\." ∧
    pcre2Escape "a+b*?" = "a\\+b\\*\\?" ∧
    pcre2Escape "plain123" = "plain123" := by
  decide

/-- `JitChoice` last-call-wins setter order contrast and `ucp`→`effectiveUtf` check. -/
theorem jitChoice_and_effectiveUtf_checkpoints :
    let setJit (c : Pcre2BuilderConfig) (y : Bool) :=
      { c with jit := if y then .always else .never }
    let setJitAvail (c : Pcre2BuilderConfig) (y : Bool) :=
      { c with jit := if y then .attempt else .never }
    (setJitAvail (setJit {} true) true).jit = .attempt ∧
    (setJit (setJitAvail {} true) true).jit = .always ∧
    (setJitAvail (setJit {} true) false).jit = .never ∧
    ({ ucp := true } : Pcre2BuilderConfig).effectiveUtf = true := by
  decide

end Specs.GrepPcre2
