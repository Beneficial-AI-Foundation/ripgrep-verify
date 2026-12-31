import Aeneas
import Ripgrep.Extraction.GrepSearcher.GrepSearcher
import Specs.Defs.GrepSearcher
import Proofs.GrepSearcher.Lines
import Proofs.GrepSearcher.Mmap
import Proofs.GrepSearcher.Sink

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink
open grep_searcher.searcher.mmap grep_searcher.searcher.encoding_opaque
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
Initializes a builder with `defaultSearcherConfig lt`.
Claim: `conditional` on `h_lt` (`LineTerminator::default`). -/
@[step]
theorem SearcherBuilder.new_spec (lt : LineTerminator)
    (h_lt : ltDefault ⦃ (r : LineTerminator) => r = lt ⦄) :
    SearcherBuilder.new ⦃ (result : SearcherBuilder) =>
      result.config = defaultSearcherConfig lt ⦄ := by
  sorry

/-- **Spec theorem for `<SearcherBuilder as Default>::default`**
Claim: `conditional` on `h_lt` (`LineTerminator::default`). -/
@[step]
theorem SearcherBuilder.default_spec (lt : LineTerminator)
    (h_lt : ltDefault ⦃ (r : LineTerminator) => r = lt ⦄) :
    sbDefault ⦃ (result : SearcherBuilder) =>
      result.config = defaultSearcherConfig lt ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::line_terminator`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.line_terminator_spec
    (self : SearcherBuilder) (lt : LineTerminator) :
    SearcherBuilder.line_terminator self lt
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with line_term := lt } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::invert_match`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.invert_match_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.invert_match self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with invert_match := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::line_number`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.line_number_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.line_number self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with line_number := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::multi_line`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.multi_line_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.multi_line self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with multi_line := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::after_context`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.after_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.after_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with after_context := n } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::before_context`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.before_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.before_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with before_context := n } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::passthru`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.passthru_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.passthru self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with passthru := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::heap_limit`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.heap_limit_spec
    (self : SearcherBuilder) (bytes : Option Usize) :
    SearcherBuilder.heap_limit self bytes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with heap_limit := bytes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::memory_map`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.memory_map_spec
    (self : SearcherBuilder) (strategy : MmapChoice) :
    SearcherBuilder.memory_map self strategy
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with mmap := strategy } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::binary_detection`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.binary_detection_spec
    (self : SearcherBuilder) (det : BinaryDetection) :
    SearcherBuilder.binary_detection self det
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with binary := det } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::encoding`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.encoding_spec
    (self : SearcherBuilder) (enc : Option Encoding) :
    SearcherBuilder.encoding self enc
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with encoding := enc } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::bom_sniffing`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.bom_sniffing_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.bom_sniffing self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with bom_sniffing := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::stop_on_nonmatch`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.stop_on_nonmatch_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.stop_on_nonmatch self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with stop_on_nonmatch := yes } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::max_matches`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.max_matches_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_matches self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with max_matches := limit } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::max_bytes`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.max_bytes_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_bytes self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with max_bytes := limit } ∧ back = id ⦄ := by
  sorry

/-- **Spec theorem for `SearcherBuilder::build`**

Builds a `Searcher` whose config equals `effectiveBuiltConfig self.config`
(notably resetting `before_context = 0` and `after_context = 0` whenever
`self.config.passthru = true`).
Claim: `conditional` on `h_enc_io`, `h_enc_op`, `h_gm`. -/
@[step]
theorem SearcherBuilder.build_spec (self : SearcherBuilder)
    (h_enc_io : EncodingRsIoContract)
    (h_enc_op : EncodingOpaqueContract)
    (h_gm : SearcherGrepMatcherContract) :
    SearcherBuilder.build self ⦃ (result : Searcher) =>
      result.config = effectiveBuiltConfig self.config ⦄ := by
  sorry

-- ============================================================================
-- Searcher constructor, mutation, 11 accessors, and 4 search entrypoints
-- ============================================================================

/-- **Spec theorem for `Searcher::new`**

Builds a `Searcher` with default configuration.
Claim: `conditional` on `h_lt`, `h_enc_io`, `h_enc_op`, `h_gm`. -/
@[step]
theorem Searcher.new_spec (lt : LineTerminator)
    (h_lt : ltDefault ⦃ (r : LineTerminator) => r = lt ⦄)
    (h_enc_io : EncodingRsIoContract)
    (h_enc_op : EncodingOpaqueContract)
    (h_gm : SearcherGrepMatcherContract) :
    Searcher.new ⦃ (result : Searcher) =>
      result.config = defaultSearcherConfig lt ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::set_binary_detection`**

Updates `self.config.binary` to `detection` while preserving all other config fields.
Claim: `exact`. -/
@[step]
theorem Searcher.set_binary_detection_spec
    (self : Searcher) (detection : BinaryDetection) :
    Searcher.set_binary_detection self detection ⦃ (result : Searcher) =>
      result.config = { self.config with binary := detection } ⦄ := by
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

Returns `false` if `self.config.multi_line = false`, or if the matcher's
`line_terminator` matches `self.config.line_term`, or if the matcher's
`non_matching_bytes` contains `self.config.line_term.as_byte()`; returns `true`
otherwise.
Claim: `conditional` on `h_m` (`matcherWellBehaved`) and `h_gm`. -/
@[step]
theorem Searcher.multi_line_with_matcher_spec {M C E : Type _}
    (mInst : Matcher M C E) (self : Searcher) (matcher : M)
    (h_m : matcherWellBehaved mInst matcher)
    (h_gm : SearcherGrepMatcherContract) :
    Searcher.multi_line_with_matcher mInst self matcher ⦃ (result : Bool) =>
      (self.config.multi_line = false → result = false) ∧
      (result = true → self.config.multi_line = true) ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::search_slice`**

Executes a search over in-memory `slice` with `matcher` and `write_to`,
preserving `self.config` and returning either `Ok ()` (including normal
completion or early `Ok false` sink stop after `finish`) or `Err e` (config
mismatch, matcher error, or sink error).
Claim: `conditional` on `h_m`, `h_s`, `h_memchr`, `h_gm`, `h_alloc`, `h_dec`. -/
@[step]
theorem Searcher.search_slice_spec {M S C ME SE : Type _}
    (mInst : Matcher M C ME) (sInst : Sink S SE)
    (self : Searcher) (matcher : M) (slice : Slice U8) (write_to : S)
    (h_m : matcherWellBehaved mInst matcher)
    (h_s : sinkWellBehaved sInst)
    (h_memchr : MemchrContract)
    (h_gm : SearcherGrepMatcherContract)
    (h_alloc : AllocErrorContract)
    (h_dec : DecoderOpaqueContract) :
    Searcher.search_slice mInst sInst self matcher slice write_to
      ⦃ (res : core.result.Result Unit SE) (self1 : Searcher) =>
        self1.config = self.config ∧
        match res with
        | .Ok () => True
        | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::search_reader`**

Executes a streaming search over `read_from` using `matcher` and `write_to`,
preserving `self.config` and reporting `Err` on `SearchUnavailable`
(`heap_limit = some 0 ∧ mmap = Never`), mismatched line terminators, I/O errors,
or sink errors.
Claim: `conditional` on `h_m`, `h_s`, `h_memchr`, `h_gm`, `h_alloc`, `h_dec`. -/
@[step]
theorem Searcher.search_reader_spec {M R S C ME SE : Type _}
    (mInst : Matcher M C ME) (rInst : IoRead R) (sInst : Sink S SE)
    (self : Searcher) (matcher : M) (read_from : R) (write_to : S)
    (h_m : matcherWellBehaved mInst matcher)
    (h_s : sinkWellBehaved sInst)
    (h_memchr : MemchrContract)
    (h_gm : SearcherGrepMatcherContract)
    (h_alloc : AllocErrorContract)
    (h_dec : DecoderOpaqueContract) :
    Searcher.search_reader mInst rInst sInst self matcher read_from write_to
      ⦃ (res : core.result.Result Unit SE) (self1 : Searcher) =>
        self1.config = self.config ∧
        match res with
        | .Ok () => True
        | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::search_file`**

Searches `file` via memory map (if `mmap = Auto` and eligible) or streaming
reader, preserving `self.config`.
Claim: `conditional` on `h_m`, `h_s`, `h_memchr`, `h_gm`, `h_alloc`, `h_dec`. -/
@[step]
theorem Searcher.search_file_spec {M S C ME SE : Type _}
    (mInst : Matcher M C ME) (sInst : Sink S SE)
    (self : Searcher) (matcher : M) (file : FsFile) (write_to : S)
    (h_m : matcherWellBehaved mInst matcher)
    (h_s : sinkWellBehaved sInst)
    (h_memchr : MemchrContract)
    (h_gm : SearcherGrepMatcherContract)
    (h_alloc : AllocErrorContract)
    (h_dec : DecoderOpaqueContract) :
    Searcher.search_file mInst sInst self matcher file write_to
      ⦃ (res : core.result.Result Unit SE) (self1 : Searcher) =>
        self1.config = self.config ∧
        match res with
        | .Ok () => True
        | .Err _ => True ⦄ := by
  sorry

/-- **Spec theorem for `Searcher::search_path`**

Opens `path` and searches it (via memory map or streaming reader), preserving
`self.config` and mapping open/read errors through `SinkError::error_io`.
Claim: `conditional` on `h_as_ref`, `h_std`, `h_m`, `h_s`, `h_memchr`, `h_gm`,
`h_alloc`, `h_dec`. -/
@[step]
theorem Searcher.search_path_spec {P M S C ME SE : Type _}
    (pInst : AsRef P FsPath) (mInst : Matcher M C ME) (sInst : Sink S SE)
    (self : Searcher) (matcher : M) (path : P) (write_to : S) (fp : FsPath)
    (h_as_ref : pInst.as_ref path ⦃ (r : FsPath) => r = fp ⦄)
    (h_std : SearcherStdContract)
    (h_m : matcherWellBehaved mInst matcher)
    (h_s : sinkWellBehaved sInst)
    (h_memchr : MemchrContract)
    (h_gm : SearcherGrepMatcherContract)
    (h_alloc : AllocErrorContract)
    (h_dec : DecoderOpaqueContract) :
    Searcher.search_path pInst mInst sInst self matcher path write_to
      ⦃ (res : core.result.Result Unit SE) (self1 : Searcher) =>
        self1.config = self.config ∧
        match res with
        | .Ok () => True
        | .Err _ => True ⦄ := by
  sorry

end grep_searcher.searcher
