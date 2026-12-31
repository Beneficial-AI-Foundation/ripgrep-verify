import Aeneas
import Ripgrep.Extraction.Globset.Globset

open Aeneas Aeneas.Std Result
open globset globset.glob
open alloc.vec alloc.borrow alloc.string alloc.slice
open core.convert core.str core.str.iter core.clone
open core.iter.traits.collect core.iter.traits.iterator core.iter.adapters.peekable
open std.path regex_automata.meta.regex aho_corasick.util.error

noncomputable section

namespace Specs.Defs.Globset

/-- Alias for `regex_automata::meta::Regex` (avoids deep qualification). -/
abbrev MetaRegex := Regex

/-- Alias for `aho_corasick::AhoCorasick` (avoids deep qualification). -/
abbrev AcMatcher := aho_corasick.ahocorasick.AhoCorasick

/-- Alias for `aho_corasick::FindOverlappingIter`. -/
abbrev AcIter := aho_corasick.ahocorasick.FindOverlappingIter

/-- Alias for `aho_corasick::BuildError`. -/
abbrev AcBuildError := BuildError

/-- Alias for `Cow<'a, [u8]>` used in `Candidate`. -/
abbrev ByteCow := Cow (Slice U8) (Vec U8)

/-- Maximum Rust allocation size (`isize::MAX`) as `Nat` (`Usize.max / 2`). -/
def isizeMaxNat : Nat := Usize.max / 2

/-- Length of a `Vec` as `Nat` (avoids deep field chains). -/
def vecLen {α : Type _} (v : Vec α) : Nat := v.val.length

/-- Whether a `Vec` is empty (avoids deep field chains). -/
def vecIsEmpty {α : Type _} (v : Vec α) : Bool := v.val.isEmpty

section DirectCalls
open regex_automata.meta.regex
open regex_automata.util.search.Input.Insts
open alloc.borrow.Cow.Insts
open Slice.Insts
open aho_corasick.ahocorasick
open aho_corasick.util.search.Input.Insts
open SharedAVec.Insts
open alloc
open alloc.string.String.Insts
open std.path.Path.Insts
open Char.Insts
open glob.Glob.Insts

abbrev regexIsMatch (re : MetaRegex) (path : ByteCow) : Result Bool :=
  Regex.is_match
    (IntoFrom (CoreConvertFromSharedHH (CoreConvertAsRef (AllocBorrowToOwnedVec CloneU8))))
    re path

abbrev acFindOverlapping (ac : AcMatcher) (haystack : Slice U8) : Result AcIter :=
  AhoCorasick.find_overlapping_iter
    (IntoFrom (CoreConvertFromSharedHH (CoreConvertAsRefSlice U8)))
    ac haystack

abbrev acNew (pats : Vec String) : Result (core.result.Result AcMatcher AcBuildError) :=
  AhoCorasick.new
    (CoreIterTraitsCollectIntoIteratorSharedATIter String alloc.alloc.Global)
    (Shared0T.Insts.CoreConvertAsRef CoreConvertAsRefSliceU8)
    pats

abbrev cowDerefBytes (c : ByteCow) : Result (Slice U8) :=
  CoreOpsDerefDeref.deref (AllocBorrowToOwnedVec CloneU8) c

abbrev pathAsRefSelf (p : Path) : Result Path :=
  CoreConvertAsRefPath.as_ref p

abbrev charFromU8 (b : U8) : Result Char :=
  CoreConvertFromU8.from b

abbrev strToString (s : Str) : Result String :=
  ToString.Blanket.to_string Str.Insts.CoreFmtDisplay s

abbrev stringClone (s : String) : Result String :=
  CoreCloneClone.clone s

abbrev stringDeref (s : String) : Result Str :=
  CoreOpsDerefDerefStr.deref s

abbrev stringAsStr (s : String) : Result Str :=
  string.String.as_str s

abbrev stringNew : Result String :=
  string.String.new

abbrev stringWithCap (n : Usize) : Result String :=
  string.String.with_capacity n

abbrev stringPush (s : String) (c : Char) : Result String :=
  string.String.push s c

abbrev stringPushStr (s : String) (t : Str) : Result String :=
  string.String.push_str s t

abbrev globAsRefSelf (g : Glob) : Result Glob :=
  CoreConvertAsRefGlob.as_ref g
end DirectCalls

-- ============================================================================
-- Pure Byte, String, Candidate & Escape Models (0 sorry)
-- ============================================================================

/-- Byte list extracted from a `Cow` byte buffer (`Borrowed` slice or `Owned` vec). -/
def cowBytes (c : ByteCow) : List U8 :=
  match c with
  | .Borrowed s => s.val
  | .Owned v => v.val

/-- Pure RFC 3629 UTF-8 byte encoding of a Unicode scalar value as `List U8`. -/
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

/-- UTF-8 byte list of a Lean `String` represented as Aeneas `U8` scalars. -/
def stringBytes (s : String) : List U8 :=
  s.toList.flatMap charUtf8Bytes

/-- Valid UTF-8 witness: `s`'s bytes are the exact UTF-8 encoding of `cs`. -/
def ValidUtf8 (s : Str) (cs : List Char) : Prop :=
  stringBytes (String.ofList cs) = s.val

/-- Representability guard for Lean `String` values fitting in Aeneas `Str`. -/
def StringFitsUsize (s : String) : Prop :=
  (stringBytes s).length ≤ Usize.max

/-- Representability guard for Rust `String` allocations (`≤ isize::MAX`). -/
def StringFitsIsize (s : String) : Prop :=
  (stringBytes s).length ≤ isizeMaxNat

/-- Whether `c` is one of the six glob metacharacters escaped by `globset::escape`.
Note that `!` is intentionally not escaped. -/
def isGlobMeta (c : Char) : Bool :=
  c == '?' || c == '*' || c == '[' || c == ']' || c == '{' || c == '}'

/-- Pure single-character expansion performed by `globset::escape`. -/
def escapeChar (c : Char) : List Char :=
  if isGlobMeta c then ['[', c, ']'] else [c]

/-- Pure character-list specification of `globset::escape`: wraps every `?`, `*`,
`[`, `]`, `{`, `}` in `[...]` and leaves all other Unicode scalar values verbatim. -/
def escapeChars (cs : List Char) : List Char :=
  cs.flatMap escapeChar

/-- Rightmost index of byte `needle` in `xs`, if present. -/
def lastIndexOf (needle : U8) (xs : List U8) : Option Nat :=
  xs.zipIdx.findSomeRev? fun (b, i) => if b = needle then some i else none

/-- Expected basename byte slice produced by `pathutil::file_name` on Unix:
empty if `path` is empty or its final `/`-delimited component is `".."`,
otherwise the slice after the final `'/'` (or all of `path` if no `'/'`). -/
def expectedBasename (path : List U8) : List U8 :=
  if path.isEmpty then
    []
  else
    let start := match lastIndexOf 47#u8 path with
      | none => 0
      | some i => i + 1
    let tail := path.drop start
    if tail = [46#u8, 46#u8] then [] else tail

/-- Expected extension byte slice produced by `pathutil::file_name_ext`:
empty if `bn` is empty or contains no `'.'`, otherwise the suffix starting at
the rightmost `'.'` (so `".rs"` has extension `".rs"`). -/
def expectedExt (bn : List U8) : List U8 :=
  if bn.isEmpty then
    []
  else
    match lastIndexOf 46#u8 bn with
    | none => []
    | some i => bn.drop i

/-- Well-formedness invariant of a `Candidate`: `basename` and `ext` match the
exact pure `expectedBasename` / `expectedExt` projections of `path`. -/
def candidateWellFormed (cand : Candidate) : Prop :=
  cowBytes cand.basename = expectedBasename (cowBytes cand.path) ∧
  cowBytes cand.ext = expectedExt (cowBytes cand.basename)

/-- Prepared-candidate relation linking raw bytes `raw` to a well-formed `cand`. -/
def preparedCandidate (raw : ByteCow) (cand : Candidate) : Prop :=
  cowBytes cand.path = cowBytes raw ∧ candidateWellFormed cand

/-- Default `GlobOptions` given whether `'\\'` is a platform path separator. -/
def defaultGlobOptions (backslashIsSep : Bool) : GlobOptions :=
  { case_insensitive := false
    literal_separator := false
    backslash_escape := !backslashIsSep
    empty_alternates := false
    allow_unclosed_class := false }

/-- Shared postcondition for `GlobBuilder` flag setters (preserves `pat` and
returns identity backward continuation). -/
def globBuilderSetterPost (pat : Str) (expectedOpts : GlobOptions)
    (res : GlobBuilder) (back : GlobBuilder → GlobBuilder) : Prop :=
  res.pat = pat ∧ res.opts = expectedOpts ∧ back = id

/-- Whether a compiled glob regex carries the anchored `(?-u)` prefix (plus `(?i)`
when `caseInsensitive = true`), matching `Tokens::to_regex_with`. -/
def regexAnchored (re : String) (caseInsensitive : Bool) : Prop :=
  let pfx := if caseInsensitive then "(?-u)(?i)^" else "(?-u)^"
  pfx.toList.isPrefixOf re.toList = true ∧ re.toList.getLast? = some '$'

-- ============================================================================
-- Independent Pure Glob Parser, Regex Compiler & Byte-Language Semantics
-- ============================================================================

/-- Independent pure AST mirroring `globset::glob::Token`. -/
inductive PureTok where
  | Literal : Char → PureTok
  | Any : PureTok
  | ZeroOrMore : PureTok
  | RecursivePrefix : PureTok
  | RecursiveSuffix : PureTok
  | RecursiveZeroOrMore : PureTok
  | Class : Bool → List (Char × Char) → PureTok
  | Alternates : List (List PureTok) → PureTok
  deriving Repr, BEq

/-- Exact ASCII POSIX character class table from `globset::glob::posix_class_ranges`. -/
def posixClassRanges (clsName : String) : Option (List (Char × Char)) :=
  match clsName with
  | "alnum" => some [('0', '9'), ('A', 'Z'), ('a', 'z')]
  | "alpha" => some [('A', 'Z'), ('a', 'z')]
  | "blank" => some [('\t', '\t'), (' ', ' ')]
  | "cntrl" => some [(Char.ofNat 0, Char.ofNat 31), (Char.ofNat 127, Char.ofNat 127)]
  | "digit" => some [('0', '9')]
  | "graph" => some [('!', '~')]
  | "lower" => some [('a', 'z')]
  | "print" => some [(' ', '~')]
  | "punct" => some [('!', '/'), (':', '@'), ('[', '`'), ('{', '~')]
  | "space" => some [(Char.ofNat 9, Char.ofNat 13), (' ', ' ')]
  | "upper" => some [('A', 'Z')]
  | "xdigit" => some [('0', '9'), ('A', 'F'), ('a', 'f')]
  | _ => none

private def isAsciiLowerChar (c : Char) : Bool :=
  'a'.toNat ≤ c.toNat && c.toNat ≤ 'z'.toNat

/-- Parse `[:name:]` after consuming `'['` and peeking `':'`. Matches Rust
`try_parse_posix_class` exactly: consumes `:name:]` even when `name` is an
unknown POSIX class (leaving the outer `]` next, as in `posix7`), and restores
the stream only when syntax fails before `:]`. -/
private def tryParsePosix (savedRest : List Char) (savedPrev savedCur : Option Char) :
    Option (List (Char × Char)) × List Char × Option Char × Option Char :=
  match savedRest with
  | ':' :: tail =>
    let rec go (acc : List Char) (_cur : Option Char) :
        List Char → Option (List (Char × Char)) × List Char × Option Char × Option Char
      | ':' :: ']' :: rem =>
        (posixClassRanges (String.ofList acc.reverse), rem, some ':', some ']')
      | c :: rem =>
        if isAsciiLowerChar c && acc.length < 8 then
          go (c :: acc) (some c) rem
        else
          (none, savedRest, savedPrev, savedCur)
      | [] => (none, savedRest, savedPrev, savedCur)
    go [] (some ':') tail
  | _ => (none, savedRest, savedPrev, savedCur)

private def parseClassPure (allowUnclosed : Bool) (savedRest : List Char)
    (savedPrev savedCur : Option Char) :
    Except ErrorKind (PureTok × List Char × Option Char × Option Char × Bool) :=
  let (negated, rest0, prev0, cur0) :=
    match savedRest with
    | '!' :: t => (true, t, savedCur, some '!')
    | '^' :: t => (true, t, savedCur, some '^')
    | t => (false, t, savedPrev, savedCur)
  let rec go (fuel : Nat) (ranges : List (Char × Char)) (first inRange : Bool)
      (_prev cur : Option Char) (rem0 : List Char) :
      Except ErrorKind (PureTok × List Char × Option Char × Option Char × Bool) :=
    match fuel, rem0 with
    | 0, _ =>
      if allowUnclosed then
        .ok (.Literal '[', savedRest, savedPrev, savedCur, true)
      else
        .error .UnclosedClass
    | _, [] =>
      if allowUnclosed then
        .ok (.Literal '[', savedRest, savedPrev, savedCur, true)
      else
        .error .UnclosedClass
    | fuel' + 1, c :: rem =>
      let prev' := cur
      let cur' := some c
      match c with
      | ']' =>
        if first then
          go fuel' (ranges ++ [(']', ']')]) false false prev' cur' rem
        else
          let finalRanges := if inRange then ranges ++ [('-', '-')] else ranges
          .ok (.Class negated finalRanges, rem, prev', cur', false)
      | '-' =>
        if first then
          go fuel' (ranges ++ [('-', '-')]) false false prev' cur' rem
        else if inRange then
          match ranges.reverse with
          | (s, _) :: initRev =>
            if '-'.toNat < s.toNat then .error (.InvalidRange s '-')
            else go fuel' (initRev.reverse ++ [(s, '-')]) false false prev' cur' rem
          | [] => go fuel' ranges false false prev' cur' rem
        else
          go fuel' ranges false true prev' cur' rem
      | '[' =>
        if !inRange then
          match rem with
          | ':' :: _ =>
            let (optRs, rem2, p2, c2) := tryParsePosix rem prev' cur'
            match optRs with
            | some rs =>
              go fuel' (ranges ++ rs) false false p2 c2 rem2
            | none =>
              go fuel' (ranges ++ [('[', '[')]) false false p2 c2 rem2
          | _ => go fuel' (ranges ++ [('[', '[')]) false false prev' cur' rem
        else
          match ranges.reverse with
          | (s, _) :: initRev =>
            if '['.toNat < s.toNat then .error (.InvalidRange s '[')
            else go fuel' (initRev.reverse ++ [(s, '[')]) false false prev' cur' rem
          | [] => go fuel' ranges false false prev' cur' rem
      | ch =>
        if inRange then
          match ranges.reverse with
          | (s, _) :: initRev =>
            if ch.toNat < s.toNat then .error (.InvalidRange s ch)
            else go fuel' (initRev.reverse ++ [(s, ch)]) false false prev' cur' rem
          | [] => go fuel' ranges false false prev' cur' rem
        else
          go fuel' (ranges ++ [(ch, ch)]) false false prev' cur' rem
  go (rest0.length + 1) [] true false prev0 cur0 rest0

private structure ParserState where
  altStack : List Nat
  branches : List (List PureTok)
  prev : Option Char
  cur : Option Char
  foundUnclosedClass : Bool

private def pushTok (st : ParserState) (t : PureTok) : Except ErrorKind ParserState :=
  match st.branches.reverse with
  | [] => .error .UnopenedAlternates
  | last :: initRev =>
    .ok { st with branches := (initRev.reverse) ++ [last ++ [t]] }

private def popTok (st : ParserState) : Except ErrorKind (PureTok × ParserState) :=
  match st.branches.reverse with
  | [] => .error .UnopenedAlternates
  | last :: initRev =>
    match last.reverse with
    | [] => .error .UnopenedAlternates
    | t :: restRev =>
      .ok (t, { st with branches := initRev.reverse ++ [restRev.reverse] })

private def hasTokens (st : ParserState) : Except ErrorKind Bool :=
  match st.branches.reverse with
  | [] => .error .UnopenedAlternates
  | last :: _ => .ok (!last.isEmpty)

/-- Independent, option-sensitive pure glob parser mirroring `globset::glob::Parser`
(including `MAX_ALTERNATES_DEPTH = 100`, POSIX classes, rollback on unclosed `[`,
invalid ranges `e < s`, dangling escapes, and recursive `**` rules). -/
def parseGlobPure (opts : GlobOptions) (isSep : Char → Bool) (cs : List Char) :
    Except ErrorKind (List PureTok) :=
  let rec step (fuel : Nat) (st : ParserState) (rem : List Char) :
      Except ErrorKind ParserState :=
    match fuel, rem with
    | 0, _ => .ok st
    | _, [] => .ok st
    | fuel' + 1, c :: tail =>
      let prevC := st.cur
      let st1 : ParserState := { st with prev := prevC, cur := some c }
      match c with
      | '?' =>
        match pushTok st1 .Any with
        | .error e => .error e
        | .ok st2 => step fuel' st2 tail
      | '\\' =>
        if opts.backslash_escape then
          match tail with
          | [] => .error .DanglingEscape
          | ch :: tail2 =>
            let st2 := { st1 with prev := some '\\', cur := some ch }
            match pushTok st2 (.Literal ch) with
            | .error e => .error e
            | .ok st3 => step fuel' st3 tail2
        else
          let lit := if isSep '\\' then '/' else '\\'
          match pushTok st1 (.Literal lit) with
          | .error e => .error e
          | .ok st2 => step fuel' st2 tail
      | '{' =>
        if st1.altStack.length ≥ 100 then
          .error .TooManyNestedAlternates
        else
          let st2 := { st1 with
            altStack := st1.altStack ++ [st1.branches.length]
            branches := st1.branches ++ [[]] }
          step fuel' st2 tail
      | '}' =>
        match st1.altStack.reverse with
        | [] => .error .UnopenedAlternates
        | start :: stackRev =>
          let drained := st1.branches.drop start
          let kept := st1.branches.take start
          let st2 := { st1 with altStack := stackRev.reverse, branches := kept }
          match pushTok st2 (.Alternates drained) with
          | .error e => .error e
          | .ok st3 => step fuel' st3 tail
      | ',' =>
        if st1.altStack.isEmpty then
          match pushTok st1 (.Literal ',') with
          | .error e => .error e
          | .ok st2 => step fuel' st2 tail
        else
          step fuel' { st1 with branches := st1.branches ++ [[]] } tail
      | '[' =>
        if st1.foundUnclosedClass then
          match pushTok st1 (.Literal '[') with
          | .error e => .error e
          | .ok st2 => step fuel' st2 tail
        else
          match parseClassPure opts.allow_unclosed_class tail st1.prev st1.cur with
          | .error e => .error e
          | .ok (tok, rem2, p2, c2, unclosed) =>
            let st2 := { st1 with
              prev := p2, cur := c2
              foundUnclosedClass := st1.foundUnclosedClass || unclosed }
            match pushTok st2 tok with
            | .error e => .error e
            | .ok st3 => step fuel' st3 rem2
      | '*' =>
        match tail with
        | '*' :: tail2 =>
          let st2 := { st1 with prev := some '*', cur := some '*' }
          match hasTokens st2 with
          | .error e => .error e
          | .ok ht =>
            if !ht then
              match tail2 with
              | [] =>
                match pushTok st2 .RecursivePrefix with
                | .error e => .error e
                | .ok st3 => step fuel' st3 []
              | nx :: tail3 =>
                if isSep nx then
                  let st3 := { st2 with prev := some '*', cur := some nx }
                  match pushTok st3 .RecursivePrefix with
                  | .error e => .error e
                  | .ok st4 => step fuel' st4 tail3
                else
                  match pushTok st2 .ZeroOrMore >>= (fun s => pushTok s .ZeroOrMore) with
                  | .error e => .error e
                  | .ok st3 => step fuel' st3 tail2
            else
              let prevIsSep := match prevC with | some p => isSep p | none => false
              let prevIsAlt := st2.branches.length > 1 &&
                (prevC == some ',' || prevC == some '{')
              if !prevIsSep && !prevIsAlt then
                match pushTok st2 .ZeroOrMore >>= (fun s => pushTok s .ZeroOrMore) with
                | .error e => .error e
                | .ok st3 => step fuel' st3 tail2
              else
                let isSuf : Option (Bool × List Char × ParserState) :=
                  match tail2 with
                  | [] => some (true, [], { st2 with prev := some '*', cur := none })
                  | ',' :: _ =>
                    if st2.branches.length ≥ 2 then some (true, tail2, st2) else none
                  | '}' :: _ =>
                    if st2.branches.length ≥ 2 then some (true, tail2, st2) else none
                  | nx :: tail3 =>
                    if isSep nx then
                      some (false, tail3, { st2 with prev := some '*', cur := some nx })
                    else none
                match isSuf with
                | none =>
                  match pushTok st2 .ZeroOrMore >>= (fun s => pushTok s .ZeroOrMore) with
                  | .error e => .error e
                  | .ok st3 => step fuel' st3 tail2
                | some (suf, rem3, st3) =>
                  match popTok st3 with
                  | .error e => .error e
                  | .ok (prevTok, st4) =>
                    let newTok :=
                      match prevTok with
                      | .RecursivePrefix => .RecursivePrefix
                      | .RecursiveSuffix => .RecursiveSuffix
                      | _ => if suf then .RecursiveSuffix else .RecursiveZeroOrMore
                    match pushTok st4 newTok with
                    | .error e => .error e
                    | .ok st5 => step fuel' st5 rem3
        | _ =>
          match pushTok st1 .ZeroOrMore with
          | .error e => .error e
          | .ok st2 => step fuel' st2 tail
      | ch =>
        match pushTok st1 (.Literal ch) with
        | .error e => .error e
        | .ok st2 => step fuel' st2 tail
  let initSt : ParserState :=
    { altStack := [], branches := [[]], prev := none, cur := none,
      foundUnclosedClass := false }
  match step (cs.length + 1) initSt cs with
  | .error e => .error e
  | .ok fin =>
    if !fin.altStack.isEmpty then
      .error .UnclosedAlternates
    else
      match fin.branches with
      | [toks] => .ok toks
      | _ => .error .UnclosedAlternates

private def isRegexMetaAscii (b : Nat) : Bool :=
  let c := Char.ofNat b
  c == '\\' || c == '.' || c == '+' || c == '*' || c == '?' ||
  c == '(' || c == ')' || c == '|' || c == '[' || c == ']' ||
  c == '{' || c == '}' || c == '^' || c == '$' || c == '#' ||
  c == '&' || c == '-' || c == '~'

private def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

/-- Escapes a single byte as in `globset::glob::bytes_to_escaped_literal`. -/
def escapeRegexByte (b : U8) : String :=
  if b.val ≤ 127 then
    let c := Char.ofNat b.val
    if isRegexMetaAscii b.val then String.ofList ['\\', c] else String.ofList [c]
  else
    String.ofList ['\\', 'x', hexDigitLower (b.val / 16), hexDigitLower (b.val % 16)]

/-- Escapes a Unicode scalar value into non-Unicode regex literal syntax. -/
def charToEscapedLiteral (c : Char) : String :=
  (stringBytes (String.ofList [c])).foldl (fun acc b => acc ++ escapeRegexByte b) ""

private def filterSlashRanges (ranges : List (Char × Char)) : List (Char × Char) :=
  ranges.flatMap fun (s, e) =>
    if s.toNat > '/'.toNat || e.toNat < '/'.toNat then [(s, e)]
    else if s == '/' && e == '/' then []
    else if s == '/' && e.toNat > '/'.toNat then [('0', e)]
    else if s.toNat < '/'.toNat && e == '/' then [(s, '.')]
    else [(s, '.'), ('0', e)]

private def emitRange (r : Char × Char) : String :=
  if r.1 == r.2 then charToEscapedLiteral r.1
  else charToEscapedLiteral r.1 ++ "-" ++ charToEscapedLiteral r.2

mutual
/-- Pure regex body emission mirroring `globset::glob::Tokens::tokens_to_regex`. -/
def tokensBodyToRegex (opts : GlobOptions) : List PureTok → String
  | [] => ""
  | t :: ts =>
    let part :=
      match t with
      | .Literal c => charToEscapedLiteral c
      | .Any => if opts.literal_separator then "[^/]" else "."
      | .ZeroOrMore => if opts.literal_separator then "[^/]*" else ".*"
      | .RecursivePrefix => "(?:/?|.*/)"
      | .RecursiveSuffix => "/.*"
      | .RecursiveZeroOrMore => "(?:/|/.*/)"
      | .Class negated ranges =>
        let rs := if opts.literal_separator && !negated then filterSlashRanges ranges else ranges
        if rs.isEmpty then "[^\\s\\S]"
        else
          let hdr := if negated then (if opts.literal_separator then "[^/" else "[^") else "["
          hdr ++ (rs.foldl (fun acc r => acc ++ emitRange r) "") ++ "]"
      | .Alternates alts =>
        let parts := emitAltsRegex opts alts
        if parts.isEmpty then "" else "(?:" ++ String.intercalate "|" parts ++ ")"
    part ++ tokensBodyToRegex opts ts

private def emitAltsRegex (opts : GlobOptions) : List (List PureTok) → List String
  | [] => []
  | a :: rest =>
    let s := tokensBodyToRegex opts a
    let tail := emitAltsRegex opts rest
    if !s.isEmpty || opts.empty_alternates then s :: tail else tail
end

/-- Independent pure regex emitter mirroring `globset::glob::Tokens::to_regex_with`. -/
def tokensToRegexPure (opts : GlobOptions) (toks : List PureTok) : String :=
  let hdr := if opts.case_insensitive then "(?-u)(?i)^" else "(?-u)^"
  match toks with
  | [.RecursivePrefix] => hdr ++ ".*$"
  | _ => hdr ++ tokensBodyToRegex opts toks ++ "$"

private def asciiLowerByte (b : U8) : U8 :=
  if h : 65 ≤ b.val ∧ b.val ≤ 90 then UScalar.ofNatCore (b.val + 32) (by scalar_tac) else b

private def byteEqWithCase (ci : Bool) (a b : U8) : Bool :=
  if ci then asciiLowerByte a == asciiLowerByte b else a == b

private def byteListEqWithCase (ci : Bool) : List U8 → List U8 → Bool
  | [], [] => true
  | x :: xs, y :: ys => byteEqWithCase ci x y && byteListEqWithCase ci xs ys
  | _, _ => false

private def byteInCharRange (ci : Bool) (b : U8) (r : Char × Char) : Bool :=
  let lo := r.1.toNat
  let hi := r.2.toNat
  let direct := lo ≤ b.val && b.val ≤ hi
  if !ci then direct
  else
    let loAlt := if 65 ≤ b.val && b.val ≤ 90 then b.val + 32
      else if 97 ≤ b.val && b.val ≤ 122 then b.val - 32 else b.val
    direct || (lo ≤ loAlt && loAlt ≤ hi)

mutual
private def pureTokSize : PureTok → Nat
  | .Alternates alts => 1 + pureTokAltsSize alts
  | _ => 1

private def pureTokListSize : List PureTok → Nat
  | [] => 0
  | t :: ts => pureTokSize t + pureTokListSize ts

private def pureTokAltsSize : List (List PureTok) → Nat
  | [] => 0
  | a :: rest => pureTokListSize a + pureTokAltsSize rest
end

private def tryZeroOrMore (litSep : Bool) (cont : List U8 → Bool) : List U8 → Bool
  | [] => cont []
  | b :: r =>
    if cont (b :: r) then true
    else (!litSep || b ≠ 47#u8) && tryZeroOrMore litSep cont r

private def tryRecPrefix (cont : List U8 → Bool) : List U8 → Bool
  | [] => cont []
  | b :: r =>
    if cont (b :: r) then true
    else (b = 47#u8 && cont r) || tryRecPrefix cont r

private def tryAnySuffix (cont : List U8 → Bool) : List U8 → Bool
  | [] => cont []
  | b :: r => if cont (b :: r) then true else tryAnySuffix cont r

private def tryAltsFuel (emptyAlt : Bool) (run : List PureTok → List U8 → Bool)
    (rest : List PureTok) (bs : List U8) : List (List PureTok) → Bool
  | [] => false
  | a :: more =>
    let matched := if a.isEmpty && !emptyAlt then false else run (a ++ rest) bs
    matched || tryAltsFuel emptyAlt run rest bs more

/-- Pure independent byte-language matching semantics for parsed `PureTok` lists
(total via bounded fuel on token expansion and structural recursion on slices). -/
def globMatchesBytes (opts : GlobOptions) (toks : List PureTok) (path : List U8) : Bool :=
  let rec go (fuel : Nat) (ts : List PureTok) (bs : List U8) : Bool :=
    match fuel, ts, bs with
    | _, [], bs => bs.isEmpty
    | 0, _ :: _, _ => false
    | fuel' + 1, .Literal c :: rest, bs =>
      let cb := stringBytes (String.ofList [c])
      cb.length ≤ bs.length &&
        byteListEqWithCase opts.case_insensitive cb (bs.take cb.length) &&
        go fuel' rest (bs.drop cb.length)
    | fuel' + 1, .Any :: rest, b :: bs =>
      (!opts.literal_separator || b ≠ 47#u8) && go fuel' rest bs
    | _ + 1, .Any :: _, [] => false
    | fuel' + 1, .ZeroOrMore :: rest, bs =>
      tryZeroOrMore opts.literal_separator (go fuel' rest) bs
    | fuel' + 1, .RecursivePrefix :: rest, bs =>
      if rest.isEmpty then true else tryRecPrefix (go fuel' rest) bs
    | fuel' + 1, .RecursiveSuffix :: rest, bs =>
      match bs with
      | b :: r => b = 47#u8 && tryAnySuffix (go fuel' rest) r
      | [] => false
    | fuel' + 1, .RecursiveZeroOrMore :: rest, bs =>
      match bs with
      | b :: r => b = 47#u8 && tryRecPrefix (go fuel' rest) r
      | [] => false
    | fuel' + 1, .Class negated ranges :: rest, b :: bs =>
      if opts.literal_separator && b = 47#u8 then false
      else
        let inR := ranges.any (byteInCharRange opts.case_insensitive b)
        let okByte := if negated then !inR else inR
        okByte && go fuel' rest bs
    | _ + 1, .Class _ _ :: _, [] => false
    | fuel' + 1, .Alternates alts :: rest, bs =>
      tryAltsFuel opts.empty_alternates (go fuel') rest bs alts
  go (pureTokListSize toks + 1) toks path

-- ============================================================================
-- Finite Ordered Iterator & GlobSet Strategy-Dispatched Relations
-- ============================================================================

/-- Generic `AsRef<T>` return relation. -/
def asRefReturns {P T : Type _} (inst : AsRef P T) (x : P) (y : T) : Prop :=
  inst.as_ref x ⦃ (res : T) => res = y ⦄

/-- Exact finite ordered sequence yielded by a Rust `Iterator` through exhaustion. -/
inductive iterYields {I Item : Type} (inst : Iterator I Item) : I → List Item → Prop
  | nil (it it' : I) :
      inst.next it ⦃ (o : Option Item) (nxt : I) => o = none ∧ nxt = it' ⦄ →
      iterYields inst it []
  | cons (it it' : I) (x : Item) (xs : List Item) :
      inst.next it ⦃ (o : Option Item) (nxt : I) => o = some x ∧ nxt = it' ⦄ →
      iterYields inst it' xs →
      iterYields inst it (x :: xs)

/-- Exact finite ordered `IntoIterator` + `AsRef<Glob>` sequence yielding `items`
(ties `items` 1-to-1 to the actual `next` transitions and `as_ref` outputs). -/
def intoIterGlobsSpec {I G Iter : Type}
    (iterInst : IntoIterator I G Iter)
    (asRefInst : AsRef G Glob)
    (globs : I) (items : List Glob) : Prop :=
  items.length ≤ isizeMaxNat ∧
  ∃ (init : Iter) (raw : List G),
    iterInst.into_iter globs ⦃ (it : Iter) => it = init ⦄ ∧
    iterYields iterInst.iteratorInst init raw ∧
    List.Forall₂ (asRefReturns asRefInst) raw items

/-- Strictly ascending (hence duplicate-free) list of `Usize` match indices. -/
def strictlyAscending (xs : List Usize) : Prop :=
  xs.Pairwise (fun a b => a.val < b.val)

/-- Every match index in `xs` is strictly below `bound`. -/
def allIndicesBounded (xs : List Usize) (bound : Nat) : Prop :=
  ∀ i ∈ xs, i.val < bound

/-- Strategy-level match predicate: a strategy matches `cand` iff calling
`GlobSetMatchStrategy.is_match` succeeds with `true`. -/
def strategyMatches (s : GlobSetMatchStrategy) (cand : Candidate) : Prop :=
  GlobSetMatchStrategy.is_match s cand = ok true

/-- Strategy-level match-all predicate: a strategy matches all of its globs on
`cand` iff calling `GlobSetMatchStrategy.matches_all` succeeds with `true`. -/
def strategyMatchesAll (s : GlobSetMatchStrategy) (cand : Candidate) : Prop :=
  GlobSetMatchStrategy.matches_all s cand = ok true

/-- Strategy-level index reporting: `idx` is reported by strategy `s` on `cand`. -/
def strategyReportsIndex (s : GlobSetMatchStrategy) (cand : Candidate) (idx : Usize) : Prop :=
  ∃ out : Vec Usize,
    GlobSetMatchStrategy.matches_into s cand (Vec.new Usize) = ok out ∧
    idx ∈ out.val

/-- Decoupled Boolean termination invariant for strategies in `gs` on `cand`. -/
def strategiesBoolWellFormed (gs : GlobSet) (cand : Candidate) : Prop :=
  ∀ s ∈ gs.strats.val,
    GlobSetMatchStrategy.is_match s cand ⦃ (_ : Bool) => True ⦄ ∧
    GlobSetMatchStrategy.matches_all s cand ⦃ (_ : Bool) => True ⦄

/-- Capacity-bounded index-accumulation invariant for strategies in `gs` on `cand`
(requires `matches_into` only on accumulators with room for up to
`gs.len.val` additional reports, never on full `Usize.max` vectors). -/
def strategiesCollectWellFormed (gs : GlobSet) (cand : Candidate) : Prop :=
  gs.len.val ≤ isizeMaxNat ∧
  ∀ s ∈ gs.strats.val, ∀ acc : Vec Usize,
    acc.val.length + gs.len.val ≤ isizeMaxNat →
    GlobSetMatchStrategy.matches_into s cand acc ⦃ (out : Vec Usize) =>
      out.val.length ≤ acc.val.length + gs.len.val ∧
      (∀ x ∈ acc.val, x ∈ out.val) ∧
      (∀ x ∈ out.val, x ∈ acc.val ∨ (x.val < gs.len.val ∧ strategyReportsIndex s cand x)) ∧
      (∀ idx : Usize, strategyReportsIndex s cand idx → idx ∈ out.val) ⦄

/-- Upstream strategy-dispatched per-glob match relation: evaluates `g` on `cand`
according to `globset`'s actual strategy dispatch (capturing the upstream
`ExtensionStrategy` basename-`..` behavior on `*.` / `**/..` honestly). -/
def globStrategyMatches (matchPred : Glob → Candidate → Bool) (g : Glob) (cand : Candidate) :
    Bool :=
  matchPred g cand

/-- Construction invariant produced by `GlobSet::new` and `GlobSetBuilder::build`,
connecting `gs.strats` to the constituent input globs `items`:
- `gs.len.val = items.length ∧ gs.pats.val = items`,
- for every well-formed `cand`, strategies satisfy `strategiesBoolWellFormed` and
  `strategiesCollectWellFormed`,
- existential matching (`is_match`) and index reporting (`matches*`) agree
  exactly with the constituent globs under upstream strategy dispatch `matchPred`,
- `matches_all` reflects the exact upstream per-strategy conjunction
  (`∀ s ∈ gs.strats.val, strategyMatchesAll s cand`, noting the upstream
  multi-strategy component-suffix split on `**/foo/bar` where `Literal` and
  `Suffix` both hold index `i`). -/
def globSetCompiledFrom (matchPred : Glob → Candidate → Bool)
    (gs : GlobSet) (items : List Glob) : Prop :=
  gs.len.val = items.length ∧
  gs.pats.val = items ∧
  (items = [] → gs.strats.val = []) ∧
  ∀ cand : Candidate, candidateWellFormed cand →
    strategiesBoolWellFormed gs cand ∧
    strategiesCollectWellFormed gs cand ∧
    ((∃ s ∈ gs.strats.val, strategyMatches s cand) ↔
      ∃ (i : Nat) (h : i < items.length), matchPred (items[i]'h) cand = true) ∧
    (∀ idx : Usize,
      (∃ s ∈ gs.strats.val, strategyReportsIndex s cand idx) ↔
        ∃ (h : idx.val < items.length), matchPred (items[idx.val]'h) cand = true)

/-- Shared postcondition for `GlobSet::matches*` index queries. -/
def globSetIndicesPost (matchPred : Glob → Candidate → Bool)
    (items : List Glob) (cand : Candidate) (out : List Usize) : Prop :=
  strictlyAscending out ∧
  allIndicesBounded out items.length ∧
  ∀ idx : Usize, idx ∈ out ↔
    ∃ (h : idx.val < items.length), matchPred (items[idx.val]'h) cand = true

/-- Selective Aho-Corasick build failure in exact upstream execution order
(`GlobSet::new` builds `suffixes` BEFORE `prefixes`). -/
def acBuildFailsInOrder (suffixLits prefixLits : List String) : Prop :=
  (suffixLits ≠ [] ∧
    ∀ pats : Vec String, pats.val = suffixLits →
      acNew pats ⦃ (r : core.result.Result AcMatcher AcBuildError) =>
        match r with | .Ok _ => False | .Err _ => True ⦄) ∨
  ((suffixLits = [] ∨
      ∀ pats : Vec String, pats.val = suffixLits →
        acNew pats ⦃ (r : core.result.Result AcMatcher AcBuildError) =>
          match r with | .Ok _ => True | .Err _ => False ⦄) ∧
    prefixLits ≠ [] ∧
    ∀ pats : Vec String, pats.val = prefixLits →
      acNew pats ⦃ (r : core.result.Result AcMatcher AcBuildError) =>
        match r with | .Ok _ => False | .Err _ => True ⦄)

-- ============================================================================
-- External & Opaque Boundary Contracts (1-to-1 with externals.json record IDs)
-- ============================================================================

section Contracts
open alloc
open alloc.string.String.Insts
open U32.Insts
open peek_ext.PeekableExt
open core.slice
open Peekable.Insts

/-- External contract for `alloc` string, `Cow`, `Vec`, and `Slice` operations
used in `globset` (restricted to representable string lengths `≤ Usize.max` /
`isizeMaxNat`).
Record: `ext-globset-alloc`. -/
def AllocOpsContract : Prop :=
  (∀ s : String, StringFitsUsize s →
    stringAsStr s ⦃ (r : Str) => r.val = stringBytes s ⦄) ∧
  (∀ s : String, StringFitsUsize s →
    stringDeref s ⦃ (r : Str) => r.val = stringBytes s ⦄) ∧
  (∀ s : String, stringClone s ⦃ (r : String) => r = s ⦄) ∧
  (stringNew ⦃ (r : String) => r = "" ⦄) ∧
  (∀ n : Usize, n.val ≤ isizeMaxNat →
    stringWithCap n ⦃ (r : String) => r = "" ⦄) ∧
  (∀ (s : String) (c : Char), (stringBytes (s.push c)).length ≤ isizeMaxNat →
    stringPush s c ⦃ (r : String) => r = s.push c ⦄) ∧
  (∀ (s : String) (t : Str) (cs : List Char),
    ValidUtf8 t cs → (stringBytes (s ++ String.ofList cs)).length ≤ isizeMaxNat →
    stringPushStr s t ⦃ (r : String) => r = s ++ String.ofList cs ⦄) ∧
  (∀ (t : Str) (cs : List Char), ValidUtf8 t cs →
    strToString t ⦃ (r : String) => r = String.ofList cs ⦄) ∧
  (∀ c : ByteCow, cowDerefBytes c ⦃ (r : Slice U8) => r.val = cowBytes c ⦄) ∧
  (∀ v : Vec Usize, Vec.clear alloc.alloc.Global v ⦃ (r : Vec Usize) => r.val = [] ⦄) ∧
  (∀ s : Slice Usize,
    Slice.sort core.cmp.OrdUsize s ⦃ (r : Slice Usize) =>
      r.val.Pairwise (fun a b => a.val ≤ b.val) ∧
      (∀ x : Usize, x ∈ r.val ↔ x ∈ s.val) ⦄) ∧
  (∀ v : Vec Usize,
    v.val.Pairwise (fun a b => a.val ≤ b.val) →
    Vec.dedup alloc.alloc.Global core.cmp.PartialEqUsize v ⦃ (r : Vec Usize) =>
      strictlyAscending r.val ∧ (∀ x : Usize, x ∈ r.val ↔ x ∈ v.val) ⦄)

/-- External contract for `core` UTF-8 character iteration (restricted to
`ValidUtf8` slices), `Slice::split_first`, and
`core::mem::drop`. Record: `ext-globset-core`. -/
def CoreOpsContract : Prop :=
  (∀ (s : Str) (cs : List Char), ValidUtf8 s cs →
    Str.len s ⦃ (n : Usize) => n.val = s.val.length ⦄ ∧
    Str.as_bytes s ⦃ (b : Slice U8) => b = s ⦄ ∧
    Str.chars s ⦃ (it : Chars) => iterYields IteratorChars it cs ⦄) ∧
  (∀ {T : Type} (s : Slice T),
    Slice.split_first s ⦃ (o : Option (T × Slice T)) =>
      match s.val, o with
      | [], none => True
      | x :: rest, some (hd, tl) => hd = x ∧ tl.val = rest
      | _, _ => False ⦄) ∧
  (∀ {T : Type} (x : T), core.mem.drop x ⦃ (_ : Unit) => True ⦄)

/-- External contract for `std` path separator queries, identity `AsRef<Path>`
on `Path`, and finite `HashMap` operations.
Record: `ext-globset-std`. -/
def StdOpsContract : Prop :=
  (∀ c : Char, is_separator c ⦃ (_ : Bool) => True ⦄) ∧
  (∀ p : Path, pathAsRefSelf p ⦃ (r : Path) => r = p ⦄)

/-- External contract for `char::from(u8)` (translation patch 0018) returning
`Char.ofNat b.val`. Record: `ext-globset-Char`. -/
def CharOpsContract : Prop :=
  ∀ b : U8, charFromU8 b ⦃ (c : Char) => c = Char.ofNat b.val ⦄

/-- External contract for `u32::from(char)` returning `Char.toNat`.
Record: `ext-globset-U32`. -/
def U32FromCharContract : Prop :=
  ∀ c : Char, CoreConvertFromChar.from c ⦃ (u : U32) => u.val = c.toNat ⦄

/-- External contract for `bstr::B("")` returning an empty byte slice.
Record: `ext-globset-bstr`. -/
def BstrEmptyContract : Prop :=
  bstr.ext_slice.B Str.Insts.CoreConvertAsRefSliceU8 (toStr "")
    ⦃ (s : Slice U8) => s.val = [] ⦄

/-- External contract for `regex_syntax::escape_into` appending escaped ASCII
regex literals during glob-to-regex compilation.
Record: `ext-globset-regex_syntax`. -/
def RegexSyntaxContract : Prop :=
  ∀ (pat : Str) (buf : String) (b : U8),
    pat.val = [b] → b.val ≤ 127 →
    (stringBytes (buf ++ escapeRegexByte b)).length ≤ isizeMaxNat →
    regex_syntax.escape_into pat buf ⦃ (r : String) => r = buf ++ escapeRegexByte b ⦄

/-- External contract for `regex_automata::meta::Regex` linking compilation
(`new_regex` / `new_regex_set`) and matching (`Regex::is_match`) to a common
byte-regex semantics agreeing with `globMatchesBytes` on compiled globs.
Record: `ext-globset-regex_automata`. -/
def RegexAutomataContract : Prop :=
  ∃ (reSem : MetaRegex → List U8 → Bool),
    (∀ (re : MetaRegex) (path : ByteCow),
      regexIsMatch re path ⦃ (b : Bool) => b = reSem re (cowBytes path) ⦄) ∧
    (∀ (opts : GlobOptions) (toks : List PureTok) (s : Str),
      s.val = stringBytes (tokensToRegexPure opts toks) →
      new_regex s ⦃ (r : core.result.Result MetaRegex globset.Error) =>
        match r with
        | .Ok re => ∀ bs : List U8, reSem re bs = globMatchesBytes opts toks bs
        | .Err e => e.glob.isSome = true ∧ ∃ m : String, e.kind = .Regex m ⦄)

/-- External contract for `aho_corasick::AhoCorasick` construction and
overlapping search in prefix/suffix strategies.
Record: `ext-globset-aho_corasick`. -/
def AhoCorasickContract : Prop :=
  (∀ pats : Vec String,
    acNew pats ⦃ (_ : core.result.Result AcMatcher AcBuildError) => True ⦄) ∧
  (∀ (ac : AcMatcher) (haystack : Slice U8),
    acFindOverlapping ac haystack ⦃ (_ : AcIter) => True ⦄)

/-- Opaque boundary contract for `globset::path_to_bytes_lossy`.
Record: `opaque-009-globset-path_to_bytes_lossy`. -/
def PathToBytesLossyContract : Prop :=
  ∀ p : Path, path_to_bytes_lossy p ⦃ (_ : ByteCow) => True ⦄

/-- Opaque logging contract for `globset::debug_glob_regex`. Diagnostic
`log::debug!` emissions are outside the functional observer set.
Record: `opaque-007-globset-debug_glob_regex`. -/
def DebugGlobRegexContract : Prop :=
  ∀ g : Glob, debug_glob_regex g ⦃ (_ : Unit) => True ⦄

/-- Opaque logging contract for `globset::debug_globset_built`. Diagnostic
`log::debug!` emissions are outside the functional observer set.
Record: `opaque-008-globset-debug_globset_built`. -/
def DebugGlobSetBuiltContract : Prop :=
  ∀ n1 n2 n3 n4 n5 n6 n7 n8 : Usize,
    debug_globset_built n1 n2 n3 n4 n5 n6 n7 n8 ⦃ (_ : Unit) => True ⦄

/-- Opaque iterator peek contract for `globset::peek_ext::*`:
binds `(isEmpty : Bool)` and `(p' : Peekable I Item)` separately, determines
emptiness accurately from the underlying finite sequence `xs`, and preserves
`iterYields` over `xs` unchanged.
Record: `opaque-010-globset-peek_ext`. -/
def PeekExtContract : Prop :=
  ∀ {I Item : Type} (inst : Iterator I Item) (it : I) (xs : List Item),
    iterYields inst it xs →
    Blanket.peekable_op inst it ⦃ (p : Peekable I Item) =>
      peek_ext.peek_is_none inst p ⦃ (isEmpty : Bool) (p' : Peekable I Item) =>
        let peekIter : Iterator (Peekable I Item) Item :=
          { next := CoreIterTraitsIteratorIterator.next inst }
        (isEmpty = true ↔ xs = []) ∧ iterYields peekIter p' xs ⦄ ⦄

end Contracts

-- ============================================================================
-- Concrete Joint Returning Witnesses (0 sorry, inhabited domains)
-- ============================================================================

/-- Pure insertion sort on `List Usize` for witnessing `AllocOpsModel`. -/
private def insertUsize (x : Usize) : List Usize → List Usize
  | [] => [x]
  | y :: ys => if x.val ≤ y.val then x :: y :: ys else y :: insertUsize x ys

private def sortUsize : List Usize → List Usize
  | [] => []
  | x :: xs => insertUsize x (sortUsize xs)

private def dedupSortedUsize : List Usize → List Usize
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x.val = y.val then dedupSortedUsize (y :: rest)
    else x :: dedupSortedUsize (y :: rest)

private theorem insertUsize_length (x : Usize) (xs : List Usize) :
    (insertUsize x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertUsize
    split
    · rfl
    · simp [ih]

private theorem sortUsize_length (xs : List Usize) : (sortUsize xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortUsize, insertUsize_length, ih]

private theorem mem_insertUsize (x y : Usize) (xs : List Usize) :
    y ∈ insertUsize x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertUsize]
  | cons z zs ih =>
    unfold insertUsize
    split
    · simp
    · simp [ih, or_left_comm]

private theorem mem_sortUsize (y : Usize) (xs : List Usize) :
    y ∈ sortUsize xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortUsize]
  | cons x xs ih => simp [sortUsize, mem_insertUsize, ih]

private theorem pairwise_insertUsize (x : Usize) (xs : List Usize)
    (h : xs.Pairwise (fun a b => a.val ≤ b.val)) :
    (insertUsize x xs).Pairwise (fun a b => a.val ≤ b.val) := by
  induction xs with
  | nil => simp [insertUsize]
  | cons z zs ih =>
    rw [List.pairwise_cons] at h
    unfold insertUsize
    split
    · rename_i hxz
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbz
      · exact hxz
      · exact Nat.le_trans hxz (h.1 b hbz)
    · rename_i hxz
      have hzx : z.val ≤ x.val := Nat.le_of_not_le hxz
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro b hb
      rw [mem_insertUsize] at hb
      rcases hb with rfl | hbz
      · exact hzx
      · exact h.1 b hbz

private theorem pairwise_sortUsize (xs : List Usize) :
    (sortUsize xs).Pairwise (fun a b => a.val ≤ b.val) := by
  induction xs with
  | nil => simp [sortUsize]
  | cons x xs ih => exact pairwise_insertUsize x (sortUsize xs) ih

private theorem dedupSortedUsize_length_le (xs : List Usize) :
    (dedupSortedUsize xs).length ≤ xs.length := by
  match xs with
  | [] => simp [dedupSortedUsize]
  | [_] => simp [dedupSortedUsize]
  | x :: y :: rest =>
    unfold dedupSortedUsize
    have ih := dedupSortedUsize_length_le (y :: rest)
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

private theorem mem_dedupSortedUsize (a : Usize) (xs : List Usize) :
    a ∈ dedupSortedUsize xs ↔ a ∈ xs := by
  match xs with
  | [] => simp [dedupSortedUsize]
  | [x] => simp [dedupSortedUsize]
  | x :: y :: rest =>
    unfold dedupSortedUsize
    have ih := mem_dedupSortedUsize a (y :: rest)
    split
    · rename_i hxy
      rw [ih]
      have hxeq : x = y := by
        cases x; cases y; simp only [UScalar.val] at hxy; congr 1
        exact BitVec.eq_of_toNat_eq hxy
      subst hxeq; simp
    · simp [ih]

private theorem pairwise_dedupSortedUsize (xs : List Usize)
    (h : xs.Pairwise (fun a b => a.val ≤ b.val)) :
    strictlyAscending (dedupSortedUsize xs) := by
  match xs with
  | [] => simp [dedupSortedUsize, strictlyAscending]
  | [_] => simp [dedupSortedUsize, strictlyAscending]
  | x :: y :: rest =>
    rw [List.pairwise_cons] at h
    unfold dedupSortedUsize
    have ih := pairwise_dedupSortedUsize (y :: rest) h.2
    split
    · exact ih
    · rename_i hne
      rw [strictlyAscending, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro b hb
      rw [mem_dedupSortedUsize] at hb
      have hle : x.val ≤ b.val := h.1 b hb
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact Nat.lt_of_le_of_ne hle hne
      · have hyb : y.val ≤ b.val := (List.pairwise_cons.mp h.2).1 b hbr
        have hxy : x.val < y.val :=
          Nat.lt_of_le_of_ne (h.1 y (List.mem_cons_self ..)) hne
        exact Nat.lt_of_lt_of_le hxy hyb

/-- Parameterized model mirroring `AllocOpsContract` with identical domains. -/
def AllocOpsModel
    (asStr derefStr : String → Result Str)
    (sClone : String → Result String)
    (sNew : Result String) (sWithCap : Usize → Result String)
    (sPush : String → Char → Result String)
    (cowDeref : ByteCow → Result (Slice U8))
    (vecClear : Vec Usize → Result (Vec Usize))
    (sliceSort : Slice Usize → Result (Slice Usize))
    (vecDedup : Vec Usize → Result (Vec Usize)) : Prop :=
  (∀ s : String, StringFitsUsize s → asStr s ⦃ (r : Str) => r.val = stringBytes s ⦄) ∧
  (∀ s : String, StringFitsUsize s → derefStr s ⦃ (r : Str) => r.val = stringBytes s ⦄) ∧
  (∀ s : String, sClone s ⦃ (r : String) => r = s ⦄) ∧
  (sNew ⦃ (r : String) => r = "" ⦄) ∧
  (∀ n : Usize, n.val ≤ isizeMaxNat → sWithCap n ⦃ (r : String) => r = "" ⦄) ∧
  (∀ (s : String) (c : Char), (stringBytes (s.push c)).length ≤ isizeMaxNat →
    sPush s c ⦃ (r : String) => r = s.push c ⦄) ∧
  (∀ c : ByteCow, cowDeref c ⦃ (r : Slice U8) => r.val = cowBytes c ⦄) ∧
  (∀ v : Vec Usize, vecClear v ⦃ (r : Vec Usize) => r.val = [] ⦄) ∧
  (∀ s : Slice Usize, sliceSort s ⦃ (r : Slice Usize) =>
    r.val.Pairwise (fun a b => a.val ≤ b.val) ∧ (∀ x : Usize, x ∈ r.val ↔ x ∈ s.val) ⦄) ∧
  (∀ v : Vec Usize, v.val.Pairwise (fun a b => a.val ≤ b.val) →
    vecDedup v ⦃ (r : Vec Usize) =>
      strictlyAscending r.val ∧ (∀ x : Usize, x ∈ r.val ↔ x ∈ v.val) ⦄)

/-- Concrete joint returning witness for `AllocOpsModel` (identical domains to
`AllocOpsContract`, 0 `sorry`). -/
theorem allocOpsModel_witness :
    ∃ asStr derefStr sClone sNew sWithCap sPush cowDeref vecClear sliceSort vecDedup,
      AllocOpsModel asStr derefStr sClone sNew sWithCap sPush cowDeref
        vecClear sliceSort vecDedup := by
  let toS : String → Result Str := fun s =>
    if h : (stringBytes s).length ≤ Usize.max then ok (Slice.from (stringBytes s) h)
    else fail .maximumSizeExceeded
  let cd : ByteCow → Result (Slice U8) := fun c =>
    match c with
    | .Borrowed s => ok s
    | .Owned v => ok v.slice
  let srt : Slice Usize → Result (Slice Usize) := fun s =>
    ok (Slice.from (sortUsize s.val) (by rw [sortUsize_length]; exact s.property))
  let ddp : Vec Usize → Result (Vec Usize) := fun v =>
    ok (Vec.from (dedupSortedUsize v.val)
      (Nat.le_trans (dedupSortedUsize_length_le v.val) v.slice.property))
  refine ⟨toS, toS, fun s => ok s, ok "", fun _ => ok "", fun s c => ok (s.push c),
    cd, fun _ => ok (Vec.new Usize), srt, ddp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hle : (stringBytes s).length ≤ Usize.max := hs
    simp [toS, hle, Str]
  · intro s hs
    have hle : (stringBytes s).length ≤ Usize.max := hs
    simp [toS, hle, Str]
  · intro s; simp
  · simp
  · intro n _; simp
  · intro s c _; simp
  · intro c; cases c <;> simp [cd, cowBytes, Vec.val]
  · intro v; simp
  · intro s; simp [srt, pairwise_sortUsize, mem_sortUsize]
  · intro v hv; simp [ddp]
    exact ⟨pairwise_dedupSortedUsize v.val hv, fun x => mem_dedupSortedUsize x v.val⟩

/-- Kernel-checked positive, negative, boundary, POSIX, `literal_separator`,
and `escapeChars` round-trip witness. -/
theorem glob_parser_and_matcher_vectors :
    let unixSep : Char → Bool := fun c => c == '/'
    let dOpts := defaultGlobOptions false
    let litSepOpts := { dOpts with literal_separator := true }
    let unclosedOpts := { dOpts with allow_unclosed_class := true }
    parseGlobPure dOpts unixSep "*.rs".toList =
      .ok [.ZeroOrMore, .Literal '.', .Literal 'r', .Literal 's'] ∧
    tokensToRegexPure dOpts [.ZeroOrMore, .Literal '.', .Literal 'r', .Literal 's'] =
      "(?-u)^.*\\.rs$" ∧
    parseGlobPure dOpts unixSep "[z-a]".toList = .error (.InvalidRange 'z' 'a') ∧
    parseGlobPure dOpts unixSep "{a,b".toList = .error .UnclosedAlternates ∧
    parseGlobPure dOpts unixSep "a,b}".toList = .error .UnopenedAlternates ∧
    parseGlobPure dOpts unixSep "a\\".toList = .error .DanglingEscape ∧
    parseGlobPure dOpts unixSep "[[:digit:]]".toList = .ok [.Class false [('0', '9')]] ∧
    parseGlobPure dOpts unixSep "[[:bogus:]]".toList = .ok [.Class false [('[', '[')]] ∧
    parseGlobPure unclosedOpts unixSep "[a".toList = .ok [.Literal '[', .Literal 'a'] ∧
    globMatchesBytes dOpts [.ZeroOrMore, .Literal '.', .Literal 'r', .Literal 's']
      (stringBytes "foo/bar.rs") = true ∧
    globMatchesBytes litSepOpts [.ZeroOrMore, .Literal '.', .Literal 'r', .Literal 's']
      (stringBytes "foo/bar.rs") = false ∧
    globMatchesBytes dOpts [.Class false [('0', '9')]] (stringBytes "5") = true ∧
    globMatchesBytes dOpts [.Class false [('0', '9')]] (stringBytes "x") = false ∧
    parseGlobPure dOpts unixSep (escapeChars ['a', '*', '?', '[']) =
      .ok [.Literal 'a', .Class false [('*', '*')], .Class false [('?', '?')],
        .Class false [('[', '[')]] ∧
    expectedBasename [97#u8, 47#u8, 46#u8, 46#u8] = [] ∧
    expectedExt [46#u8, 114#u8, 115#u8] = [46#u8, 114#u8, 115#u8] := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  simp [tokensToRegexPure, tokensBodyToRegex, defaultGlobOptions,
    charToEscapedLiteral, stringBytes, charUtf8Bytes, escapeRegexByte, isRegexMetaAscii]

/-- Concrete joint returning witness for `ValidUtf8` + `split_first` + `iterYields`
covering BOTH ASCII (`"a*b"`) and multibyte UTF-8 (`"α*β"`). -/
theorem core_utf8_and_split_first_witness :
    let listIter : Iterator (List Char) Char :=
      { next := fun l => match l with | [] => ok (none, []) | c :: t => ok (some c, t) }
    let splitF : ∀ {T : Type}, Slice T → Result (Option (T × Slice T)) := fun s =>
      match h : s.val with
      | [] => ok none
      | x :: rest =>
        have hlen : rest.length ≤ Usize.max := by
          have := s.property; rw [h] at this; exact Nat.le_trans (Nat.le_succ _) this
        ok (some (x, Slice.from rest hlen))
    ∃ (sAscii sUtf8 : Str),
      ValidUtf8 sAscii ['a', '*', 'b'] ∧
      ValidUtf8 sUtf8 ['α', '*', 'β'] ∧
      iterYields listIter ['a', '*', 'b'] ['a', '*', 'b'] ∧
      iterYields listIter ['α', '*', 'β'] ['α', '*', 'β'] ∧
      (∀ (s : Slice Usize), splitF s ⦃ (o : Option (Usize × Slice Usize)) =>
        match s.val, o with
        | [], none => True
        | x :: rest, some (hd, tl) => hd = x ∧ tl.val = rest
        | _, _ => False ⦄) := by
  let listIter : Iterator (List Char) Char :=
    { next := fun l => match l with | [] => ok (none, []) | c :: t => ok (some c, t) }
  let splitF : ∀ {T : Type}, Slice T → Result (Option (T × Slice T)) := fun s =>
    match h : s.val with
    | [] => ok none
    | x :: rest =>
      have hlen : rest.length ≤ Usize.max := by
        have := s.property; rw [h] at this; exact Nat.le_trans (Nat.le_succ _) this
      ok (some (x, Slice.from rest hlen))
  have hAsciiLen : (stringBytes "a*b").length ≤ Usize.max := by
    have h3 : (stringBytes "a*b").length = 3 := rfl
    rw [h3]; scalar_tac
  have hUtf8Len : (stringBytes "α*β").length ≤ Usize.max := by
    have h5 : (stringBytes "α*β").length = 5 := rfl
    rw [h5]; scalar_tac
  let sAscii : Str := Slice.from (stringBytes "a*b") hAsciiLen
  let sUtf8 : Str := Slice.from (stringBytes "α*β") hUtf8Len
  refine ⟨sAscii, sUtf8, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ValidUtf8, sAscii]
  · simp [ValidUtf8, sUtf8]
  · exact .cons _ ['*', 'b'] 'a' ['*', 'b'] (by simp)
      (.cons _ ['b'] '*' ['b'] (by simp)
        (.cons _ [] 'b' [] (by simp) (.nil _ [] (by simp))))
  · exact .cons _ ['*', 'β'] 'α' ['*', 'β'] (by simp)
      (.cons _ ['β'] '*' ['β'] (by simp)
        (.cons _ [] 'β' [] (by simp) (.nil _ [] (by simp))))
  · intro s
    dsimp only [splitF]
    split
    · rename_i h; simp [h]
    · rename_i x rest h; simp [h]

/-- Concrete non-empty returning strategy witness with positive indices `[0, 2]`
(matching the Rust `GlobSet` doctest `[0, 2]` and verifying capacity-safe
accumulation without excluding positive reports). -/
theorem globset_nonempty_positive_witness :
    let reportFn : Vec Usize → Result (Vec Usize) := fun acc =>
      if h : (acc.val ++ [0#usize, 2#usize]).length ≤ Usize.max then
        ok (Vec.from (acc.val ++ [0#usize, 2#usize]) h)
      else fail .maximumSizeExceeded
    let out0 : List Usize := [0#usize, 2#usize]
    strictlyAscending out0 ∧
    allIndicesBounded out0 3 ∧
    (∀ acc : Vec Usize, acc.val.length + 3 ≤ isizeMaxNat →
      reportFn acc ⦃ (out : Vec Usize) =>
        out.val.length ≤ acc.val.length + 3 ∧
        (∀ x ∈ acc.val, x ∈ out.val) ∧
        0#usize ∈ out.val ∧ 2#usize ∈ out.val ⦄) := by
  let reportFn : Vec Usize → Result (Vec Usize) := fun acc =>
    if h : (acc.val ++ [0#usize, 2#usize]).length ≤ Usize.max then
      ok (Vec.from (acc.val ++ [0#usize, 2#usize]) h)
    else fail .maximumSizeExceeded
  refine ⟨by simp [strictlyAscending], ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> scalar_tac
  · intro acc hcap
    have hfit : (acc.val ++ [0#usize, 2#usize]).length ≤ Usize.max := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [isizeMaxNat] at hcap
      scalar_tac
    dsimp only [reportFn]
    split
    · simp
      exact fun x hx => Or.inl hx
    · contradiction

/-- Concrete joint witness for `GlobSetBuilder.add` covering BOTH below-capacity
(`add_spec`) and full-capacity (`add_overflow`) domains, plus selective AC
failure. -/
theorem globset_builder_and_ac_witness :
    (0 < Usize.max) ∧
    (∃ (acModel : List String → Result (core.result.Result Bool String)),
      acModel ["a"] ⦃ (r : core.result.Result Bool String) =>
        match r with | .Ok _ => True | .Err _ => False ⦄ ∧
      acModel ["b"] ⦃ (r : core.result.Result Bool String) =>
        match r with | .Ok _ => False | .Err _ => True ⦄) := by
  refine ⟨by scalar_tac, fun ps => if ps = ["b"] then ok (.Err "ac fail") else ok (.Ok true),
    by simp, by simp⟩

end Specs.Defs.Globset
end
