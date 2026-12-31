import Proofs.GrepSearcher.Searcher

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink
open grep_searcher.searcher.mmap grep_searcher.searcher.encoding_opaque
open grep_searcher.grep_matcher
open core.convert
open Specs.Defs.GrepSearcher

namespace grep_searcher.searcher

recall BinaryDetection.none_spec :
    BinaryDetection.none ⦃ (result : BinaryDetection) => result = .None ⦄

recall BinaryDetection.default_spec :
    bdDefault ⦃ (result : BinaryDetection) => result = .None ⦄

recall BinaryDetection.quit_spec (byte : U8) :
    BinaryDetection.quit byte ⦃ (result : BinaryDetection) =>
      result = .Quit byte ⦄

recall BinaryDetection.convert_spec (byte : U8) :
    BinaryDetection.convert byte ⦃ (result : BinaryDetection) =>
      result = .Convert byte ⦄

recall BinaryDetection.quit_byte_spec (self : BinaryDetection) :
    BinaryDetection.quit_byte self ⦃ (result : Option U8) =>
      match self with
      | .Quit b => result = some b
      | .None | .Convert _ => result = Option.none ⦄

recall BinaryDetection.convert_byte_spec (self : BinaryDetection) :
    BinaryDetection.convert_byte self ⦃ (result : Option U8) =>
      match self with
      | .Convert b => result = some b
      | .None | .Quit _ => result = Option.none ⦄

recall SearcherBuilder.new_spec (lt : LineTerminator)
    (h_lt : ltDefault ⦃ (r : LineTerminator) => r = lt ⦄) :
    SearcherBuilder.new ⦃ (result : SearcherBuilder) =>
      result.config = defaultSearcherConfig lt ⦄

recall SearcherBuilder.default_spec (lt : LineTerminator)
    (h_lt : ltDefault ⦃ (r : LineTerminator) => r = lt ⦄) :
    sbDefault ⦃ (result : SearcherBuilder) =>
      result.config = defaultSearcherConfig lt ⦄

recall SearcherBuilder.line_terminator_spec
    (self : SearcherBuilder) (lt : LineTerminator) :
    SearcherBuilder.line_terminator self lt
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with line_term := lt } ∧ back = id ⦄

recall SearcherBuilder.invert_match_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.invert_match self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with invert_match := yes } ∧ back = id ⦄

recall SearcherBuilder.line_number_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.line_number self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with line_number := yes } ∧ back = id ⦄

recall SearcherBuilder.multi_line_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.multi_line self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with multi_line := yes } ∧ back = id ⦄

recall SearcherBuilder.after_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.after_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with after_context := n } ∧ back = id ⦄

recall SearcherBuilder.before_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.before_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with before_context := n } ∧ back = id ⦄

recall SearcherBuilder.passthru_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.passthru self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with passthru := yes } ∧ back = id ⦄

recall SearcherBuilder.heap_limit_spec
    (self : SearcherBuilder) (bytes : Option Usize) :
    SearcherBuilder.heap_limit self bytes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with heap_limit := bytes } ∧ back = id ⦄

recall SearcherBuilder.memory_map_spec
    (self : SearcherBuilder) (strategy : MmapChoice) :
    SearcherBuilder.memory_map self strategy
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with mmap := strategy } ∧ back = id ⦄

recall SearcherBuilder.binary_detection_spec
    (self : SearcherBuilder) (det : BinaryDetection) :
    SearcherBuilder.binary_detection self det
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with binary := det } ∧ back = id ⦄

recall SearcherBuilder.encoding_spec
    (self : SearcherBuilder) (enc : Option Encoding) :
    SearcherBuilder.encoding self enc
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with encoding := enc } ∧ back = id ⦄

recall SearcherBuilder.bom_sniffing_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.bom_sniffing self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with bom_sniffing := yes } ∧ back = id ⦄

recall SearcherBuilder.stop_on_nonmatch_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.stop_on_nonmatch self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with stop_on_nonmatch := yes } ∧ back = id ⦄

recall SearcherBuilder.max_matches_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_matches self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with max_matches := limit } ∧ back = id ⦄

recall SearcherBuilder.max_bytes_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_bytes self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        res.config = { self.config with max_bytes := limit } ∧ back = id ⦄

recall SearcherBuilder.build_spec (self : SearcherBuilder)
    (h_enc_io : EncodingRsIoContract)
    (h_enc_op : EncodingOpaqueContract)
    (h_gm : SearcherGrepMatcherContract) :
    SearcherBuilder.build self ⦃ (result : Searcher) =>
      result.config = effectiveBuiltConfig self.config ⦄

recall Searcher.new_spec (lt : LineTerminator)
    (h_lt : ltDefault ⦃ (r : LineTerminator) => r = lt ⦄)
    (h_enc_io : EncodingRsIoContract)
    (h_enc_op : EncodingOpaqueContract)
    (h_gm : SearcherGrepMatcherContract) :
    Searcher.new ⦃ (result : Searcher) =>
      result.config = defaultSearcherConfig lt ⦄

recall Searcher.set_binary_detection_spec
    (self : Searcher) (detection : BinaryDetection) :
    Searcher.set_binary_detection self detection ⦃ (result : Searcher) =>
      result.config = { self.config with binary := detection } ⦄

recall Searcher.line_terminator_spec (self : Searcher) :
    Searcher.line_terminator self ⦃ (result : LineTerminator) =>
      result = self.config.line_term ⦄

recall Searcher.binary_detection_spec (self : Searcher) :
    Searcher.binary_detection self ⦃ (result : BinaryDetection) =>
      result = self.config.binary ⦄

recall Searcher.invert_match_spec (self : Searcher) :
    Searcher.invert_match self ⦃ (result : Bool) =>
      result = self.config.invert_match ⦄

recall Searcher.line_number_spec (self : Searcher) :
    Searcher.line_number self ⦃ (result : Bool) =>
      result = self.config.line_number ⦄

recall Searcher.multi_line_spec (self : Searcher) :
    Searcher.multi_line self ⦃ (result : Bool) =>
      result = self.config.multi_line ⦄

recall Searcher.stop_on_nonmatch_spec (self : Searcher) :
    Searcher.stop_on_nonmatch self ⦃ (result : Bool) =>
      result = self.config.stop_on_nonmatch ⦄

recall Searcher.max_matches_spec (self : Searcher) :
    Searcher.max_matches self ⦃ (result : Option U64) =>
      result = self.config.max_matches ⦄

recall Searcher.after_context_spec (self : Searcher) :
    Searcher.after_context self ⦃ (result : Usize) =>
      result = self.config.after_context ⦄

recall Searcher.before_context_spec (self : Searcher) :
    Searcher.before_context self ⦃ (result : Usize) =>
      result = self.config.before_context ⦄

recall Searcher.passthru_spec (self : Searcher) :
    Searcher.passthru self ⦃ (result : Bool) =>
      result = self.config.passthru ⦄

recall Searcher.multi_line_with_matcher_spec {M C E : Type _}
    (mInst : Matcher M C E) (self : Searcher) (matcher : M)
    (h_m : matcherWellBehaved mInst matcher)
    (h_gm : SearcherGrepMatcherContract) :
    Searcher.multi_line_with_matcher mInst self matcher ⦃ (result : Bool) =>
      (self.config.multi_line = false → result = false) ∧
      (result = true → self.config.multi_line = true) ⦄

recall Searcher.search_slice_spec {M S C ME SE : Type _}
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
        | .Err _ => True ⦄

recall Searcher.search_reader_spec {M R S C ME SE : Type _}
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
        | .Err _ => True ⦄

recall Searcher.search_file_spec {M S C ME SE : Type _}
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
        | .Err _ => True ⦄

recall Searcher.search_path_spec {P M S C ME SE : Type _}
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
        | .Err _ => True ⦄

end grep_searcher.searcher
