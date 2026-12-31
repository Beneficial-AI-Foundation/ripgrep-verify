import Proofs.Globset.Glob

open Aeneas Aeneas.Std Result
open globset globset.glob std.path core.convert
open Specs.Defs.Globset

namespace Specs.Globset.Glob
open globset.glob.Glob.Insts

recall GlobBuilder.new_spec (pat : Str) (sep : Bool)
    (h_char : CharOpsContract)
    (h_sep : is_separator '\\' ⦃ (b : Bool) => b = sep ⦄) :
    GlobBuilder.new pat ⦃ (result : GlobBuilder) =>
      result.pat = pat ∧ result.opts = defaultGlobOptions sep ⦄

recall GlobBuilder.case_insensitive_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.case_insensitive self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with case_insensitive := yes } res back ⦄

recall GlobBuilder.literal_separator_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.literal_separator self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with literal_separator := yes } res back ⦄

recall GlobBuilder.backslash_escape_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.backslash_escape self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with backslash_escape := yes } res back ⦄

recall GlobBuilder.empty_alternates_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.empty_alternates self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with empty_alternates := yes } res back ⦄

recall GlobBuilder.allow_unclosed_class_spec (self : GlobBuilder) (yes : Bool) :
    GlobBuilder.allow_unclosed_class self yes ⦃ (res : GlobBuilder)
      (back : GlobBuilder → GlobBuilder) =>
      globBuilderSetterPost self.pat
        { self.opts with allow_unclosed_class := yes } res back ⦄

recall GlobBuilder.build_spec (self : GlobBuilder)
    (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 self.pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity self.opts isSep cs)
    (h_deps : GlobParserContracts) :
    GlobBuilder.build self ⦃ (result : core.result.Result Glob globset.Error) =>
      match parseGlobPure self.opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = self.pat.val ∧
        g.opts = self.opts ∧
        tokensMatchPure g.tokens toks ∧
        g.re = tokensToRegexPure self.opts toks ∧
        regexAnchored g.re self.opts.case_insensitive
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = self.pat.val) ∧
        e.kind = k
      | _, _ => False ⦄

recall Glob.new_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity (defaultGlobOptions (isSep '\\')) isSep cs)
    (h_deps : GlobParserContracts) :
    Glob.new pat ⦃ (result : core.result.Result Glob globset.Error) =>
      let opts := defaultGlobOptions (isSep '\\')
      match parseGlobPure opts isSep cs, result with
      | .ok toks, .Ok g =>
        stringBytes g.pat = pat.val ∧
        g.opts = opts ∧
        tokensMatchPure g.tokens toks ∧
        g.re = tokensToRegexPure opts toks ∧
        regexAnchored g.re false
      | .error k, .Err e =>
        (∃ s : String, e.glob = some s ∧ stringBytes s = pat.val) ∧
        e.kind = k
      | _, _ => False ⦄

recall Glob.from_str_spec (pat : Str) (cs : List Char) (isSep : Char → Bool)
    (h_utf8 : ValidUtf8 pat cs)
    (h_sep : ∀ c : Char, is_separator c ⦃ (b : Bool) => b = isSep c ⦄)
    (h_cap : globParserFitsCapacity (defaultGlobOptions (isSep '\\')) isSep cs)
    (h_deps : GlobParserContracts) :
    CoreStrTraitsFromStrError.from_str pat
      ⦃ (result : core.result.Result Glob globset.Error) =>
        let opts := defaultGlobOptions (isSep '\\')
        match parseGlobPure opts isSep cs, result with
        | .ok toks, .Ok g =>
          stringBytes g.pat = pat.val ∧
          g.opts = opts ∧
          tokensMatchPure g.tokens toks ∧
          g.re = tokensToRegexPure opts toks ∧
          regexAnchored g.re false
        | .error k, .Err e =>
          (∃ s : String, e.glob = some s ∧ stringBytes s = pat.val) ∧
          e.kind = k
        | _, _ => False ⦄

recall Glob.glob_spec (self : Glob)
    (h_fit : StringFitsUsize self.pat) (h_alloc : AllocOpsContract) :
    Glob.glob self ⦃ (result : Str) => result.val = stringBytes self.pat ⦄

recall Glob.regex_spec (self : Glob)
    (h_fit : StringFitsUsize self.re) (h_alloc : AllocOpsContract) :
    Glob.regex self ⦃ (result : Str) => result.val = stringBytes self.re ⦄

recall Glob.as_ref_spec (self : Glob) :
    globAsRefSelf self ⦃ (result : Glob) => result = self ⦄

recall Glob.compile_matcher_spec (self : Glob)
    (toks : List PureTok) (eng : RegexEngineView)
    (h_fit : StringFitsUsize self.re)
    (h_re_src : self.re = tokensToRegexPure self.opts toks)
    (h_valid : tokensByteRegexValid self.opts toks = true)
    (h_alloc : AllocOpsContract)
    (h_ra : RegexAutomataContract eng)
    (h_ok : ∃ compiled : MetaRegex, eng.buildSingle (stringBytes self.re) = .Ok compiled) :
    Glob.compile_matcher self ⦃ (result : GlobMatcher) =>
      result.pat = self ∧
      ∀ bs : List U8, eng.reSem result.re bs = globMatchesBytes self.opts toks bs ⦄

recall Glob.compile_matcher_panic (self : Glob) (eng : RegexEngineView)
    (h_fit : StringFitsUsize self.re)
    (h_alloc : AllocOpsContract)
    (h_ra : RegexAutomataContract eng)
    (h_err : ∃ msg : String, eng.buildSingle (stringBytes self.re) = .Err msg) :
    Glob.compile_matcher self = fail .panic

recall GlobMatcher.glob_spec (self : GlobMatcher) :
    GlobMatcher.glob self ⦃ (result : Glob) => result = self.pat ⦄

recall GlobMatcher.is_match_candidate_spec (self : GlobMatcher)
    (path : Candidate) (toks : List PureTok) (eng : RegexEngineView)
    (h_ra : RegexAutomataContract eng)
    (h_sem : ∀ bs : List U8,
      eng.reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match_candidate self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (cowBytes path.path) ⦄

recall GlobMatcher.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobMatcher) (path : P) (p : Path)
    (pathBytes : Path → List U8) (toks : List PureTok) (eng : RegexEngineView)
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_ra : RegexAutomataContract eng)
    (h_sem : ∀ bs : List U8,
      eng.reSem self.re bs = globMatchesBytes self.pat.opts toks bs) :
    GlobMatcher.is_match inst self path ⦃ (result : Bool) =>
      result = globMatchesBytes self.pat.opts toks (pathBytes p) ⦄

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'globset.glob.GlobBuilder.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 is_separator,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 Char.Insts.CoreConvertFromU8.from]
-/
#guard_msgs in
#print axioms GlobBuilder.new_spec

/--
info: 'globset.glob.GlobBuilder.case_insensitive_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobBuilder.case_insensitive_spec

/--
info: 'globset.glob.GlobBuilder.literal_separator_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobBuilder.literal_separator_spec

/--
info: 'globset.glob.GlobBuilder.backslash_escape_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobBuilder.backslash_escape_spec

/--
info: 'globset.glob.GlobBuilder.empty_alternates_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobBuilder.empty_alternates_spec

/--
info: 'globset.glob.GlobBuilder.allow_unclosed_class_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobBuilder.allow_unclosed_class_spec

/--
info: 'globset.glob.Glob.glob_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 alloc.vec.Vec.clear,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.drain,
 alloc.vec.Vec.pop,
 alloc.vec.drain.Drain,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut]
-/
#guard_msgs in
#print axioms Glob.glob_spec

/--
info: 'globset.glob.Glob.regex_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 alloc.vec.Vec.clear,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.drain,
 alloc.vec.Vec.pop,
 alloc.vec.drain.Drain,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut]
-/
#guard_msgs in
#print axioms Glob.regex_spec

/--
info: 'globset.glob.Glob.as_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glob.as_ref_spec

/--
info: 'globset.glob.Glob.compile_matcher_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Char.Insts.CoreFmtDebug.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 alloc.vec.Vec.clear,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.drain,
 alloc.vec.Vec.pop,
 alloc.vec.drain.Drain,
 core.fmt.Formatter.debug_tuple_field2_finish,
 regex_automata.meta.error.BuildError,
 regex_automata.meta.regex.Builder,
 regex_automata.meta.regex.Config,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 regex_automata.util.syntax.Config,
 alloc.string.ToString.Blanket.to_string,
 regex_automata.meta.regex.Builder.build,
 regex_automata.meta.regex.Builder.build_many,
 regex_automata.meta.regex.Builder.configure,
 regex_automata.meta.regex.Builder.syntax,
 regex_automata.meta.regex.Config.hybrid_cache_capacity,
 regex_automata.meta.regex.Config.match_kind,
 regex_automata.meta.regex.Config.nfa_size_limit,
 regex_automata.meta.regex.Config.utf8_empty,
 regex_automata.meta.regex.Regex.builder,
 regex_automata.meta.regex.Regex.config,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 regex_automata.util.syntax.Config.dot_matches_new_line,
 regex_automata.util.syntax.Config.new,
 regex_automata.util.syntax.Config.utf8,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.option.Option.Insts.CoreFmtDebug.fmt,
 alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 regex_automata.meta.error.BuildError.Insts.CoreFmtDisplay.fmt,
 regex_automata.meta.regex.Regex.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next]
-/
#guard_msgs in
#print axioms Glob.compile_matcher_spec

/--
info: 'globset.glob.Glob.compile_matcher_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Char.Insts.CoreFmtDebug.fmt,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 alloc.vec.Vec.clear,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.drain,
 alloc.vec.Vec.pop,
 alloc.vec.drain.Drain,
 core.fmt.Formatter.debug_tuple_field2_finish,
 regex_automata.meta.error.BuildError,
 regex_automata.meta.regex.Builder,
 regex_automata.meta.regex.Config,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 regex_automata.util.syntax.Config,
 alloc.string.ToString.Blanket.to_string,
 regex_automata.meta.regex.Builder.build,
 regex_automata.meta.regex.Builder.build_many,
 regex_automata.meta.regex.Builder.configure,
 regex_automata.meta.regex.Builder.syntax,
 regex_automata.meta.regex.Config.hybrid_cache_capacity,
 regex_automata.meta.regex.Config.match_kind,
 regex_automata.meta.regex.Config.nfa_size_limit,
 regex_automata.meta.regex.Config.utf8_empty,
 regex_automata.meta.regex.Regex.builder,
 regex_automata.meta.regex.Regex.config,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 regex_automata.util.syntax.Config.dot_matches_new_line,
 regex_automata.util.syntax.Config.new,
 regex_automata.util.syntax.Config.utf8,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.option.Option.Insts.CoreFmtDebug.fmt,
 alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 regex_automata.meta.error.BuildError.Insts.CoreFmtDisplay.fmt,
 regex_automata.meta.regex.Regex.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next]
-/
#guard_msgs in
#print axioms Glob.compile_matcher_panic

/--
info: 'globset.glob.GlobMatcher.glob_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 regex_automata.meta.regex.Regex]
-/
#guard_msgs in
#print axioms GlobMatcher.glob_spec

/--
info: 'globset.glob.GlobMatcher.is_match_candidate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 regex_automata.meta.error.BuildError,
 regex_automata.meta.regex.Builder,
 regex_automata.meta.regex.Config,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 regex_automata.util.syntax.Config,
 alloc.string.ToString.Blanket.to_string,
 regex_automata.meta.regex.Builder.build,
 regex_automata.meta.regex.Builder.build_many,
 regex_automata.meta.regex.Builder.configure,
 regex_automata.meta.regex.Builder.syntax,
 regex_automata.meta.regex.Config.hybrid_cache_capacity,
 regex_automata.meta.regex.Config.match_kind,
 regex_automata.meta.regex.Config.nfa_size_limit,
 regex_automata.meta.regex.Config.utf8_empty,
 regex_automata.meta.regex.Regex.builder,
 regex_automata.meta.regex.Regex.config,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 regex_automata.util.syntax.Config.dot_matches_new_line,
 regex_automata.util.syntax.Config.new,
 regex_automata.util.syntax.Config.utf8,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 regex_automata.meta.error.BuildError.Insts.CoreFmtDisplay.fmt,
 regex_automata.meta.regex.Regex.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next]
-/
#guard_msgs in
#print axioms GlobMatcher.is_match_candidate_spec

/--
info: 'globset.glob.GlobMatcher.is_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 path_to_bytes_lossy,
 bstr.ext_slice.B,
 core.hash.BuildHasherDefault,
 Path,
 is_separator,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 Str.Insts.CoreConvertAsRefSliceU8.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 alloc.vec.Vec.clear,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.drain,
 alloc.vec.Vec.pop,
 alloc.vec.drain.Drain,
 regex_automata.meta.error.BuildError,
 regex_automata.meta.regex.Builder,
 regex_automata.meta.regex.Config,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 regex_automata.util.syntax.Config,
 alloc.string.ToString.Blanket.to_string,
 regex_automata.meta.regex.Builder.build,
 regex_automata.meta.regex.Builder.build_many,
 regex_automata.meta.regex.Builder.configure,
 regex_automata.meta.regex.Builder.syntax,
 regex_automata.meta.regex.Config.hybrid_cache_capacity,
 regex_automata.meta.regex.Config.match_kind,
 regex_automata.meta.regex.Config.nfa_size_limit,
 regex_automata.meta.regex.Config.utf8_empty,
 regex_automata.meta.regex.Regex.builder,
 regex_automata.meta.regex.Regex.config,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 regex_automata.util.syntax.Config.dot_matches_new_line,
 regex_automata.util.syntax.Config.new,
 regex_automata.util.syntax.Config.utf8,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.IntoIter,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 alloc.vec.Vec.Insts.CoreHashHash.hash,
 alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreDefaultDefault.default,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.get_mut,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMap.is_empty,
 std.collections.hash.map.HashMap.len,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 regex_automata.meta.error.BuildError.Insts.CoreFmtDisplay.fmt,
 regex_automata.meta.regex.Regex.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next]
-/
#guard_msgs in
#print axioms GlobMatcher.is_match_spec

-- === End axiom guards ===

end Specs.Globset.Glob
