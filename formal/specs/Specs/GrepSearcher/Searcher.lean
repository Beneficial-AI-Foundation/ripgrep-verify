import Proofs.GrepSearcher.Searcher

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink grep_searcher.searcher
open grep_searcher.searcher.mmap grep_searcher.searcher.encoding_opaque
open grep_searcher.searcher.glue
open grep_searcher.grep_matcher
open core.convert
open Specs.Defs.GrepSearcher

namespace Specs.GrepSearcher.Searcher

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

recall SearcherBuilder.new_spec (env : GsEnv) (h_lt : LtDefaultLfClause env) :
    SearcherBuilder.new ⦃ (result : SearcherBuilder) =>
      ∃ lt : LineTerminator,
        isDefaultLfTerm env lt ∧
        result.config = defaultSearcherConfig lt ⦄

recall SearcherBuilder.default_spec (env : GsEnv) (h_lt : LtDefaultLfClause env) :
    sbDefault ⦃ (result : SearcherBuilder) =>
      ∃ lt : LineTerminator,
        isDefaultLfTerm env lt ∧
        result.config = defaultSearcherConfig lt ⦄

recall SearcherBuilder.line_terminator_spec
    (self : SearcherBuilder) (lt : LineTerminator) :
    SearcherBuilder.line_terminator self lt
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with line_term := lt } res back ⦄

recall SearcherBuilder.invert_match_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.invert_match self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with invert_match := yes } res back ⦄

recall SearcherBuilder.line_number_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.line_number self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with line_number := yes } res back ⦄

recall SearcherBuilder.multi_line_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.multi_line self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with multi_line := yes } res back ⦄

recall SearcherBuilder.after_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.after_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with after_context := n } res back ⦄

recall SearcherBuilder.before_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.before_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with before_context := n } res back ⦄

recall SearcherBuilder.passthru_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.passthru self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with passthru := yes } res back ⦄

recall SearcherBuilder.heap_limit_spec
    (self : SearcherBuilder) (bytes : Option Usize) :
    SearcherBuilder.heap_limit self bytes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with heap_limit := bytes } res back ⦄

recall SearcherBuilder.memory_map_spec
    (self : SearcherBuilder) (strategy : MmapChoice) :
    SearcherBuilder.memory_map self strategy
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with mmap := strategy } res back ⦄

recall SearcherBuilder.binary_detection_spec
    (self : SearcherBuilder) (det : BinaryDetection) :
    SearcherBuilder.binary_detection self det
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with binary := det } res back ⦄

recall SearcherBuilder.encoding_spec
    (self : SearcherBuilder) (enc : Option Encoding) :
    SearcherBuilder.encoding self enc
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with encoding := enc } res back ⦄

recall SearcherBuilder.bom_sniffing_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.bom_sniffing self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with bom_sniffing := yes } res back ⦄

recall SearcherBuilder.stop_on_nonmatch_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.stop_on_nonmatch self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with stop_on_nonmatch := yes } res back ⦄

recall SearcherBuilder.max_matches_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_matches self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with max_matches := limit } res back ⦄

recall SearcherBuilder.max_bytes_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_bytes self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with max_bytes := limit } res back ⦄

recall SearcherBuilder.build_spec (env : GsEnv) (self : SearcherBuilder)
    (h_deps : SearcherBuildDeps env) :
    SearcherBuilder.build self ⦃ (result : Searcher) =>
      searcherBuiltInvariant env self.config result ⦄

recall Searcher.new_spec (env : GsEnv) (h_deps : SearcherBuildDeps env) :
    Searcher.new ⦃ (result : Searcher) =>
      ∃ lt : LineTerminator,
        isDefaultLfTerm env lt ∧
        searcherBuiltInvariant env (defaultSearcherConfig lt) result ⦄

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

recall Searcher.multi_line_with_matcher_spec (env : GsEnv) {M C E : Type _}
    (mInst : Matcher M C E) (self : Searcher) (matcher : M)
    (h_meta : matcherMetadataWellBehaved mInst matcher)
    (h_lt : LtMetadataClause env) :
    Searcher.multi_line_with_matcher mInst self matcher ⦃ (result : Bool) =>
      ∃ ltOpt nmbOpt,
        mInst.line_terminator matcher = ok ltOpt ∧
        mInst.non_matching_bytes matcher = ok nmbOpt ∧
        result = multiLineDecision env self.config ltOpt nmbOpt ⦄

recall Searcher.search_slice_config_err_spec (env : GsEnv) {M S C ME SE : Type _}
    (mInst : Matcher M C ME) (sInst : Sink S SE)
    (self : Searcher) (matcher : M) (slice : Slice U8) (write_to : S)
    (ltOpt : Option LineTerminator) (cerr : ConfigError)
    (h_lt : mInst.line_terminator matcher = ok ltOpt)
    (h_cerr : checkConfigOutcome self.config ltOpt = .Err cerr)
    (h_err_cfg : sInst.SinkErrorInst.error_config cerr ⦃ (_ : SE) => True ⦄)
    (h_core : SearcherCoreContract env)
    (h_lt_meta : LtMetadataClause env)
    (h_shared : SearcherSharedMatcherContract) :
    Searcher.search_slice mInst sInst self matcher slice write_to
      ⦃ (res : CoreResult Unit SE) (self1 : Searcher) =>
        self1 = self ∧
        ∃ e : SE,
          sInst.SinkErrorInst.error_config cerr = ok e ∧
          res = .Err e ∧
          sinkReplayValid sInst self write_to [] res ⦄

recall Searcher.search_slice_by_line_spec (env : GsEnv) {M S C ME SE : Type _}
    (mInst : Matcher M C ME) (sInst : Sink S SE)
    (self : Searcher) (matcher : M) (slice : Slice U8) (write_to : S)
    (ltOpt : Option LineTerminator) (nmbOpt : Option ByteSet)
    (h_lt : mInst.line_terminator matcher = ok ltOpt)
    (h_nmb : mInst.non_matching_bytes matcher = ok nmbOpt)
    (h_cfg : checkConfigOutcome self.config ltOpt = .Ok ())
    (h_no_tc : noTranscodingRequired self.config slice.val)
    (h_no_ml : multiLineDecision env self.config ltOpt nmbOpt = false)
    (h_m : matcherWellBehaved env mInst matcher)
    (h_s : sinkWellBehaved env mInst sInst self slice)
    (h_deps : SliceByLineDeps env) :
    Searcher.search_slice mInst sInst self matcher slice write_to
      ⦃ (res : CoreResult Unit SE) (self1 : Searcher) =>
        self1 = self ∧
        ∃ evs : List SearchEvent,
          validDirectSearchTrace env self slice evs res ∧
          sinkReplayValid sInst self write_to evs res ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'grep_searcher.searcher.BinaryDetection.none_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BinaryDetection.none_spec

/--
info: 'grep_searcher.searcher.BinaryDetection.default_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BinaryDetection.default_spec

/--
info: 'grep_searcher.searcher.BinaryDetection.quit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BinaryDetection.quit_spec

/--
info: 'grep_searcher.searcher.BinaryDetection.convert_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BinaryDetection.convert_spec

/--
info: 'grep_searcher.searcher.BinaryDetection.quit_byte_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BinaryDetection.quit_byte_spec

/--
info: 'grep_searcher.searcher.BinaryDetection.convert_byte_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BinaryDetection.convert_byte_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 core.cell.RefCell,
 LineTerminator.as_byte,
 LineTerminator.as_bytes,
 Encoding,
 core.io.error.Error,
 core.str.error.Utf8Error,
 LineTerminator.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms SearcherBuilder.new_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 core.cell.RefCell,
 LineTerminator.as_byte,
 LineTerminator.as_bytes,
 Encoding,
 core.io.error.Error,
 core.str.error.Utf8Error,
 LineTerminator.Insts.CoreDefaultDefault.default]
-/
#guard_msgs in
#print axioms SearcherBuilder.default_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.line_terminator_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.line_terminator_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.invert_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.invert_match_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.line_number_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.line_number_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.multi_line_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.multi_line_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.after_context_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.after_context_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.before_context_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.before_context_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.passthru_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.passthru_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.heap_limit_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.heap_limit_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.memory_map_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.memory_map_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.binary_detection_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.binary_detection_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.encoding_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.encoding_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.bom_sniffing_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.bom_sniffing_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.stop_on_nonmatch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.stop_on_nonmatch_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.max_matches_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.max_matches_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.max_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LineTerminator,
 Encoding]
-/
#guard_msgs in
#print axioms SearcherBuilder.max_bytes_spec

/--
info: 'grep_searcher.searcher.SearcherBuilder.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 core.cell.RefCell,
 encoding_rs_io.DecodeReaderBytesBuilder.bom_override,
 encoding_rs_io.DecodeReaderBytesBuilder.bom_sniffing,
 encoding_rs_io.DecodeReaderBytesBuilder.new,
 encoding_rs_io.DecodeReaderBytesBuilder.strip_bom,
 encoding_rs_io.DecodeReaderBytesBuilder.utf8_passthru,
 ByteSet.contains,
 LineTerminator.as_byte,
 LineTerminator.as_bytes,
 Match.end,
 Match.is_empty,
 Match.new,
 Match.offset,
 Match.start,
 Match.with_end,
 Match.zero,
 Encoding,
 core.cell.RefCell.new,
 core.io.error.Error,
 core.option.Option.as_ref,
 core.option.Option.map_or,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 Encoding.apply_to,
 LineTerminator.Insts.CoreCloneClone.clone,
 LineTerminator.Insts.CoreCmpPartialEqLineTerminator.eq,
 LineTerminator.Insts.CoreDefaultDefault.default,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 Encoding.Insts.CoreCloneClone.clone,
 core.ops.range.Range.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms SearcherBuilder.build_spec

/--
info: 'grep_searcher.searcher.Searcher.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 core.cell.RefCell,
 encoding_rs_io.DecodeReaderBytesBuilder.bom_override,
 encoding_rs_io.DecodeReaderBytesBuilder.bom_sniffing,
 encoding_rs_io.DecodeReaderBytesBuilder.new,
 encoding_rs_io.DecodeReaderBytesBuilder.strip_bom,
 encoding_rs_io.DecodeReaderBytesBuilder.utf8_passthru,
 ByteSet.contains,
 LineTerminator.as_byte,
 LineTerminator.as_bytes,
 Match.end,
 Match.is_empty,
 Match.new,
 Match.offset,
 Match.start,
 Match.with_end,
 Match.zero,
 Encoding,
 core.cell.RefCell.new,
 core.io.error.Error,
 core.option.Option.as_ref,
 core.option.Option.map_or,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 Encoding.apply_to,
 LineTerminator.Insts.CoreCloneClone.clone,
 LineTerminator.Insts.CoreCmpPartialEqLineTerminator.eq,
 LineTerminator.Insts.CoreDefaultDefault.default,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 Encoding.Insts.CoreCloneClone.clone,
 core.ops.range.Range.Insts.CoreCloneClone.clone]
-/
#guard_msgs in
#print axioms Searcher.new_spec

/--
info: 'grep_searcher.searcher.Searcher.line_terminator_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.line_terminator_spec

/--
info: 'grep_searcher.searcher.Searcher.binary_detection_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.binary_detection_spec

/--
info: 'grep_searcher.searcher.Searcher.invert_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.invert_match_spec

/--
info: 'grep_searcher.searcher.Searcher.line_number_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.line_number_spec

/--
info: 'grep_searcher.searcher.Searcher.multi_line_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.multi_line_spec

/--
info: 'grep_searcher.searcher.Searcher.stop_on_nonmatch_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.stop_on_nonmatch_spec

/--
info: 'grep_searcher.searcher.Searcher.max_matches_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.max_matches_spec

/--
info: 'grep_searcher.searcher.Searcher.after_context_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.after_context_spec

/--
info: 'grep_searcher.searcher.Searcher.before_context_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.before_context_spec

/--
info: 'grep_searcher.searcher.Searcher.passthru_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs_io.DecodeReaderBytesBuilder,
 LineTerminator,
 core.cell.RefCell,
 Encoding]
-/
#guard_msgs in
#print axioms Searcher.passthru_spec

/--
info: 'grep_searcher.searcher.Searcher.multi_line_with_matcher_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encoding_rs.Encoding,
 encoding_rs_io.DecodeReaderBytesBuilder,
 ByteSet,
 LineTerminator,
 Match,
 core.cell.RefCell,
 ByteSet.contains,
 LineTerminator.as_byte,
 LineTerminator.as_bytes,
 Encoding,
 core.io.error.Error,
 core.str.error.Utf8Error,
 LineTerminator.Insts.CoreCloneClone.clone,
 LineTerminator.Insts.CoreCmpPartialEqLineTerminator.eq]
-/
#guard_msgs in
#print axioms Searcher.multi_line_with_matcher_spec

-- === End axiom guards ===

end Specs.GrepSearcher.Searcher
