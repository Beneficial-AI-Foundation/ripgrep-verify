import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher
import Proofs.GrepSearcher.Lines
import Proofs.GrepSearcher.Mmap
import Proofs.GrepSearcher.Sink

/-!
# Searcher, Builder, and Direct-Slice Specifications (`grep_searcher::searcher`)

Covers `BinaryDetection` (6 methods), `SearcherBuilder` (constructor, default,
15 setters, `build`), `Searcher` (constructor, 10 pure accessors,
`multi_line_with_matcher`), and the non-`RefCell` paths of
`Searcher::search_slice` (`check_config` rejection and direct non-transcoding
`SliceByLine` execution).

## Deferred Items (Aeneas `RefCell` Interior-Mutability Loss & Opaque Types)
- `Searcher::set_binary_detection`, `Searcher::search_reader`,
  `Searcher::search_file`, `Searcher::search_path`, and the transcoding /
  multiline `RefCell`-backed paths of `Searcher::search_slice` are deferred
  because pinned Aeneas does not thread `RefCell` interior-mutable buffer
  updates back into `Searcher`.
- `Encoding::new` / `UnknownEncoding` live inside the opaque `encoding_opaque`
  boundary (`opaque-047-grep_searcher-searcher-encoding_opaque`) and have no
  extracted constructor body.
-/

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink
open grep_searcher.searcher.mmap grep_searcher.searcher.encoding_opaque
open grep_searcher.searcher.glue
open grep_searcher.grep_matcher
open core.convert
open Specs.Defs.GrepSearcher

namespace grep_searcher.searcher

-- ============================================================================
-- BinaryDetection (6 public methods)
-- ============================================================================

/-- **Spec theorem for `BinaryDetection::none`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.none_spec :
    BinaryDetection.none ⦃ (result : BinaryDetection) => result = .None ⦄ := by
  sorry

/-- **Spec theorem for `<BinaryDetection as Default>::default`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.default_spec :
    bdDefault ⦃ (result : BinaryDetection) => result = .None ⦄ := by
  sorry

/-- **Spec theorem for `BinaryDetection::quit`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.quit_spec (byte : U8) :
    BinaryDetection.quit byte ⦃ (result : BinaryDetection) =>
      result = .Quit byte ⦄ := by
  sorry

/-- **Spec theorem for `BinaryDetection::convert`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.convert_spec (byte : U8) :
    BinaryDetection.convert byte ⦃ (result : BinaryDetection) =>
      result = .Convert byte ⦄ := by
  sorry

/-- **Spec theorem for `BinaryDetection::quit_byte`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.quit_byte_spec (self : BinaryDetection) :
    BinaryDetection.quit_byte self ⦃ (result : Option U8) =>
      match self with
      | .Quit b => result = some b
      | .None | .Convert _ => result = Option.none ⦄ := by
  sorry

/-- **Spec theorem for `BinaryDetection::convert_byte`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.convert_byte_spec (self : BinaryDetection) :
    BinaryDetection.convert_byte self ⦃ (result : Option U8) =>
      match self with
      | .Convert b => result = some b
      | .None | .Quit _ => result = Option.none ⦄ := by
  sorry

-- ============================================================================
-- SearcherBuilder (new, default, 15 setters, build)
-- ============================================================================

/-- **Spec theorem for `SearcherBuilder::new`**

Initializes a builder with `defaultSearcherConfig lt` where `lt` is the default
LF terminator (`ltByteView lt = some 10#u8`).
Claim: `conditional` on `h_lt` (`LtDefaultLfClause`). -/
@[step]
theorem SearcherBuilder.new_spec (h_lt : LtDefaultLfClause) :
    SearcherBuilder.new ⦃ (result : SearcherBuilder) =>
      ∃ lt : LineTerminator,
        ltDefault = ok lt ∧
        ltByteView lt = some 10#u8 ∧
        result.config = defaultSearcherConfig lt ⦄ := by
  sorry

/-- **Spec theorem for `<SearcherBuilder as Default>::default`**

Initializes the same default LF builder configuration as `SearcherBuilder::new`.
Claim: `conditional` on `h_lt` (`LtDefaultLfClause`). -/
@[step]
theorem SearcherBuilder.default_spec (h_lt : LtDefaultLfClause) :
    sbDefault ⦃ (result : SearcherBuilder) =>
      ∃ lt : LineTerminator,
        ltDefault = ok lt ∧
        ltByteView lt = some 10#u8 ∧
        result.config = defaultSearcherConfig lt ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::line_terminator`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.line_terminator_spec
    (self : SearcherBuilder) (lt : LineTerminator) :
    SearcherBuilder.line_terminator self lt
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with line_term := lt } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::invert_match`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.invert_match_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.invert_match self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with invert_match := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::line_number`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.line_number_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.line_number self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with line_number := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::multi_line`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.multi_line_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.multi_line self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with multi_line := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::after_context`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.after_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.after_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with after_context := n } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::before_context`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.before_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.before_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with before_context := n } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::passthru`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.passthru_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.passthru self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with passthru := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::heap_limit`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.heap_limit_spec
    (self : SearcherBuilder) (bytes : Option Usize) :
    SearcherBuilder.heap_limit self bytes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with heap_limit := bytes } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::memory_map`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.memory_map_spec
    (self : SearcherBuilder) (strategy : MmapChoice) :
    SearcherBuilder.memory_map self strategy
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with mmap := strategy } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::binary_detection`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.binary_detection_spec
    (self : SearcherBuilder) (det : BinaryDetection) :
    SearcherBuilder.binary_detection self det
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with binary := det } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::encoding`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.encoding_spec
    (self : SearcherBuilder) (enc : Option Encoding) :
    SearcherBuilder.encoding self enc
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with encoding := enc } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::bom_sniffing`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.bom_sniffing_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.bom_sniffing self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with bom_sniffing := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::stop_on_nonmatch`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.stop_on_nonmatch_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.stop_on_nonmatch self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with stop_on_nonmatch := yes } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::max_matches`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.max_matches_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_matches self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with max_matches := limit } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::max_bytes`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.max_bytes_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_bytes self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with max_bytes := limit } res back ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::build`**

Builds a `Searcher` establishing `searcherBuiltInvariant self.config result`
(effective normalized config with `before_context = after_context = 0` when
`passthru = true`, configured `DecodeReaderBytesBuilder`, and initialized
`RefCell` buffers).
Claim: `conditional` on `h_deps` (`SearcherBuildDeps`). -/
@[step]
theorem SearcherBuilder.build_spec (self : SearcherBuilder)
    (h_deps : SearcherBuildDeps) :
    SearcherBuilder.build self ⦃ (result : Searcher) =>
      searcherBuiltInvariant self.config result ⦄ := by
  sorry

-- ============================================================================
-- Searcher constructor, 10 accessors, strategy, and non-RefCell slice search
-- ============================================================================

/-- **Spec theorem for `Searcher::new`**

Builds a default LF `Searcher` (`ltByteView lt = some 10#u8`) satisfying
`searcherBuiltInvariant (defaultSearcherConfig lt) result`.
Claim: `conditional` on `h_deps` (`SearcherBuildDeps`). -/
@[step]
theorem Searcher.new_spec (h_deps : SearcherBuildDeps) :
    Searcher.new ⦃ (result : Searcher) =>
      ∃ lt : LineTerminator,
        ltDefault = ok lt ∧
        ltByteView lt = some 10#u8 ∧
        searcherBuiltInvariant (defaultSearcherConfig lt) result ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::line_terminator`**
Claim: `exact`. -/
@[step]
theorem Searcher.line_terminator_spec (self : Searcher) :
    Searcher.line_terminator self ⦃ (result : LineTerminator) =>
      result = self.config.line_term ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::binary_detection`**
Claim: `exact`. -/
@[step]
theorem Searcher.binary_detection_spec (self : Searcher) :
    Searcher.binary_detection self ⦃ (result : BinaryDetection) =>
      result = self.config.binary ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::invert_match`**
Claim: `exact`. -/
@[step]
theorem Searcher.invert_match_spec (self : Searcher) :
    Searcher.invert_match self ⦃ (result : Bool) =>
      result = self.config.invert_match ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::line_number`**
Claim: `exact`. -/
@[step]
theorem Searcher.line_number_spec (self : Searcher) :
    Searcher.line_number self ⦃ (result : Bool) =>
      result = self.config.line_number ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::multi_line`**
Claim: `exact`. -/
@[step]
theorem Searcher.multi_line_spec (self : Searcher) :
    Searcher.multi_line self ⦃ (result : Bool) =>
      result = self.config.multi_line ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::stop_on_nonmatch`**
Claim: `exact`. -/
@[step]
theorem Searcher.stop_on_nonmatch_spec (self : Searcher) :
    Searcher.stop_on_nonmatch self ⦃ (result : Bool) =>
      result = self.config.stop_on_nonmatch ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::max_matches`**
Claim: `exact`. -/
@[step]
theorem Searcher.max_matches_spec (self : Searcher) :
    Searcher.max_matches self ⦃ (result : Option U64) =>
      result = self.config.max_matches ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::after_context`**
Claim: `exact`. -/
@[step]
theorem Searcher.after_context_spec (self : Searcher) :
    Searcher.after_context self ⦃ (result : Usize) =>
      result = self.config.after_context ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::before_context`**
Claim: `exact`. -/
@[step]
theorem Searcher.before_context_spec (self : Searcher) :
    Searcher.before_context self ⦃ (result : Usize) =>
      result = self.config.before_context ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::passthru`**
Claim: `exact`. -/
@[step]
theorem Searcher.passthru_spec (self : Searcher) :
    Searcher.passthru self ⦃ (result : Bool) =>
      result = self.config.passthru ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::multi_line_with_matcher`**

Exact decision `multiLineDecision self.config ltOpt nmbOpt`: returns `true` iff
`self.config.multi_line = true`, the matcher's `line_terminator` does not equal
`self.config.line_term`, and the matcher's `non_matching_bytes` does not
contain `self.config.line_term.as_byte()`. Depends only on matcher metadata.
Claim: `conditional` on `h_meta` (`matcherMetadataWellBehaved`) and `h_lt`
(`LtMetadataClause`). -/
@[step]
theorem Searcher.multi_line_with_matcher_spec {M C E : Type _}
    (mInst : Matcher M C E) (self : Searcher) (matcher : M)
    (h_meta : matcherMetadataWellBehaved mInst matcher)
    (h_lt : LtMetadataClause) :
    Searcher.multi_line_with_matcher mInst self matcher ⦃ (result : Bool) =>
      ∃ ltOpt nmbOpt,
        mInst.line_terminator matcher = ok ltOpt ∧
        mInst.non_matching_bytes matcher = ok nmbOpt ∧
        result = multiLineDecision self.config ltOpt nmbOpt ⦄ := by
  sorry

/-- **Configuration-rejection spec for `Searcher::search_slice`**

Whenever `checkConfigOutcome self.config ltOpt = Err cerr` (either
`SearchUnavailable` for `heap_limit = some 0 ∧ mmap = Never`, or
`MismatchedLineTerminators` for an unequal matcher terminator), `search_slice`
immediately maps `cerr` via `SinkError::error_config` and returns
`(.Err e, self)` without invoking any `Sink` lifecycle callback.
Claim: `conditional` on `h_meta`, `h_cerr`, `h_err_cfg`, `h_core`, `h_gm`,
and `h_shared`. -/
@[step]
theorem Searcher.search_slice_config_err_spec {M S C ME SE : Type _}
    (mInst : Matcher M C ME) (sInst : Sink S SE)
    (self : Searcher) (matcher : M) (slice : Slice U8) (write_to : S)
    (ltOpt : Option LineTerminator) (cerr : ConfigError)
    (h_lt : mInst.line_terminator matcher = ok ltOpt)
    (h_cerr : checkConfigOutcome self.config ltOpt = .Err cerr)
    (h_err_cfg : sInst.SinkErrorInst.error_config cerr ⦃ (_ : SE) => True ⦄)
    (h_core : SearcherCoreContract)
    (h_gm : SearcherGrepMatcherContract)
    (h_shared : SearcherSharedMatcherContract) :
    Searcher.search_slice mInst sInst self matcher slice write_to
      ⦃ (res : CoreResult Unit SE) (self1 : Searcher) =>
        self1 = self ∧
        ∃ e : SE, sInst.SinkErrorInst.error_config cerr = ok e ∧
          res = .Err e ⦄ := by
  sorry

/-- **Direct non-transcoding `SliceByLine` spec for `Searcher::search_slice`**

When `checkConfigOutcome` succeeds, `slice_needs_transcoding = false`, and
`multi_line_with_matcher = false`, `search_slice` runs `SliceByLine::run`
directly on `slice` without `RefCell` interior mutation, preserving `self.config`
and returning the exact `SliceByLine::run` outcome (including `begin`/`finish`
lifecycle, valid non-empty producer events, matcher-error propagation via
`error_message`, and early sink stop).
Notes on upstream implementation semantics:
- Direct non-transcoding slice dispatch passes `slice` directly without
  applying `self.config.max_bytes`.
- `BinaryDetection::Convert` records binary byte offsets and notifies
  `Sink::binary_data` on whole-slice searches (in-place byte replacement is
  confined to rolling buffers).
Claim: `conditional` on `h_cfg`, `h_no_tc`, `h_no_ml`, `h_m`, `h_s`, and
`h_deps` (`SliceByLineDeps`). -/
@[step]
theorem Searcher.search_slice_by_line_spec {M S C ME SE : Type _}
    (mInst : Matcher M C ME) (sInst : Sink S SE)
    (mErrDisp : core.fmt.Display ME)
    (self : Searcher) (matcher : M) (slice : Slice U8) (write_to : S)
    (ltOpt : Option LineTerminator) (nmbOpt : Option ByteSet)
    (h_lt : mInst.line_terminator matcher = ok ltOpt)
    (h_nmb : mInst.non_matching_bytes matcher = ok nmbOpt)
    (h_cfg : checkConfigOutcome self.config ltOpt = .Ok ())
    (h_no_tc : Searcher.slice_needs_transcoding self slice = ok false)
    (h_no_ml : multiLineDecision self.config ltOpt nmbOpt = false)
    (h_m : matcherWellBehaved mInst matcher)
    (h_s : sinkWellBehaved sInst mErrDisp)
    (h_deps : SliceByLineDeps) :
    Searcher.search_slice mInst sInst self matcher slice write_to
      ⦃ (res : CoreResult Unit SE) (self1 : Searcher) =>
        self1 = self ∧
        ∃ sbl, SliceByLine.new mInst sInst self matcher write_to = ok sbl ∧
          SliceByLine.run mInst sInst sbl self slice = ok res ⦄ := by
  sorry

end grep_searcher.searcher
