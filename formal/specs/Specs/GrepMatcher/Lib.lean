import Proofs.GrepMatcher.Lib

/-!
# Public API Specification Restatements for `grep_matcher` (`Specs.GrepMatcher.Lib`)

Restates every theorem declared in `Proofs.GrepMatcher.Lib` using Lean 4.35
built-in `recall`. Guarded `#print axioms` checks are deferred to Stage 3 once
placeholder `sorry` proofs are replaced by completed proofs.
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function
open Specs.External Specs.GrepMatcher

namespace grep_matcher

open Match.Insts SliceU8.Insts Str.Insts LineTerminator.Insts
open NoCaptures.Insts NoError.Insts core.io.error.Error.Insts

/-! ## `Match` -/

recall Match.new_spec (start «end» : Usize) (h_order : start.val ≤ «end».val) :
  Match.new start «end» ⦃ (m : Match) =>
    m.start = start ∧ m.end = «end» ∧ MatchValid m ⦄

recall Match.new_panic (start «end» : Usize) (h_bad : «end».val < start.val) :
  Match.new start «end» = fail .panic

recall Match.zero_spec (offset : Usize) :
  Match.zero offset ⦃ (m : Match) =>
    m.start = offset ∧ m.end = offset ∧ MatchValid m ⦄

recall Match.impl.start_spec (self : Match) :
  Match.impl.start self ⦃ (res : Usize) => res = self.start ⦄

recall Match.impl.end_spec (self : Match) :
  Match.impl.end self ⦃ (res : Usize) => res = self.end ⦄

recall Match.with_start_spec (self : Match) (start : Usize)
  (h_order : start.val ≤ self.end.val) :
  Match.with_start self start ⦃ (m : Match) =>
    m.start = start ∧ m.end = self.end ∧ MatchValid m ⦄

recall Match.with_start_panic (self : Match) (start : Usize)
  (h_bad : self.end.val < start.val) :
  Match.with_start self start = fail .panic

recall Match.with_end_spec (self : Match) («end» : Usize)
  (h_order : self.start.val ≤ «end».val) :
  Match.with_end self «end» ⦃ (m : Match) =>
    m.start = self.start ∧ m.end = «end» ∧ MatchValid m ⦄

recall Match.with_end_panic (self : Match) («end» : Usize)
  (h_bad : «end».val < self.start.val) :
  Match.with_end self «end» = fail .panic

recall Match.offset_spec (self : Match) (amount : Usize)
  (h_start : self.start.val + amount.val ≤ Usize.max)
  (h_end : self.end.val + amount.val ≤ Usize.max) :
  Match.offset self amount ⦃ (m : Match) =>
    m.start.val = self.start.val + amount.val ∧
    m.end.val = self.end.val + amount.val ∧
    (MatchValid self → MatchValid m) ⦄

recall Match.offset_overflow (self : Match) (amount : Usize)
  (h_ovf : Usize.max < self.start.val + amount.val ∨
    Usize.max < self.end.val + amount.val) :
  Match.offset self amount = fail .panic

recall Match.len_spec (self : Match) (h_valid : MatchValid self) :
  Match.len self ⦃ (n : Usize) => n.val = self.end.val - self.start.val ⦄

recall Match.len_underflow (self : Match) (h_bad : self.end.val < self.start.val) :
  Match.len self = fail .integerOverflow

recall Match.is_empty_spec (self : Match) (h_valid : MatchValid self) :
  Match.is_empty self ⦃ (b : Bool) => b = decide (self.start = self.end) ⦄

recall Match.eq_spec (self other : Match) :
  CoreCmpPartialEqMatch.eq self other ⦃ (b : Bool) => b = true ↔ self = other ⦄

recall SliceU8.index_match_spec (self : Slice U8) (index : Match)
  (h_bounds : MatchInBounds index self.val.length) :
  CoreOpsIndexIndexMatchSliceU8.index self index ⦃ (sub : Slice U8) =>
    sub.val = sliceRange self.val index.start.val index.end.val ⦄

recall SliceU8.index_mut_match_spec (self : Slice U8) (index : Match)
  (h_bounds : MatchInBounds index self.val.length) :
  CoreOpsIndexIndexMutMatchSliceU8.index_mut self index ⦃
    (res : Slice U8 × (Slice U8 → Slice U8)) =>
    res.1.val = sliceRange self.val index.start.val index.end.val ∧
    ∀ (s' : Slice U8), s'.val.length = res.1.val.length →
      (res.2 s').val =
        self.val.take index.start.val ++ s'.val ++ self.val.drop index.end.val ⦄

recall Str.index_match_spec (self : Str) (index : Match)
  (h_str_idx : GrepMatcherStrIndexRangeContract)
  (h_bounds : MatchInBounds index self.val.length)
  (h_bstart : isUtf8Boundary self index.start.val)
  (h_bend : isUtf8Boundary self index.end.val) :
  CoreOpsIndexIndexMatchStr.index self index ⦃ (sub : Str) =>
    sub.val = sliceRange self.val index.start.val index.end.val ⦄

/-! ## `LineTerminator` -/

recall LineTerminator.byte_spec (byte : U8) :
  LineTerminator.byte byte ⦃ (lt : LineTerminator) => lt = .Byte byte ⦄

recall LineTerminator.crlf_spec :
  LineTerminator.crlf ⦃ (lt : LineTerminator) => lt = .CRLF ⦄

recall LineTerminator.is_crlf_spec (self : LineTerminator) :
  LineTerminator.is_crlf self ⦃ (b : Bool) => b = true ↔ self = .CRLF ⦄

recall LineTerminator.as_byte_spec (self : LineTerminator) :
  LineTerminator.as_byte self ⦃ (b : U8) => b = lineTermByte self ⦄

recall LineTerminator.as_bytes_crlf_spec :
  LineTerminator.as_bytes .CRLF ⦃ (s : Slice U8) => s.val = [13#u8, 10#u8] ⦄

recall LineTerminator.as_bytes_spec (self : LineTerminator)
  (h_from_ref : GrepMatcherSliceFromRefU8Contract) :
  LineTerminator.as_bytes self ⦃ (s : Slice U8) => s.val = lineTermBytes self ⦄

recall LineTerminator.is_suffix_spec (self : LineTerminator) (slice : Slice U8)
  (h_last : GrepMatcherSliceLastU8Contract)
  (h_map_or : GrepMatcherOptionMapOrContract) :
  LineTerminator.is_suffix self slice ⦃ (b : Bool) =>
    b = (slice.val.getLast? == some (lineTermByte self)) ⦄

recall LineTerminator.default_spec :
  CoreDefaultDefault.default ⦃ (lt : LineTerminator) => lt = .Byte 10#u8 ⦄

recall LineTerminator.eq_spec (self other : LineTerminator) :
  CoreCmpPartialEqLineTerminator.eq self other ⦃ (b : Bool) =>
    b = true ↔ self = other ⦄

/-! ## `ByteSet` -/

recall ByteSet.empty_spec :
  ByteSet.empty ⦃ (bs : ByteSet) => ∀ (b : U8), byteSetMem bs b = false ⦄

recall ByteSet.full_spec :
  ByteSet.full ⦃ (bs : ByteSet) => ∀ (b : U8), byteSetMem bs b = true ⦄

recall ByteSet.contains_spec (self : ByteSet) (byte : U8) :
  ByteSet.contains self byte ⦃ (res : Bool) => res = byteSetMem self byte ⦄

recall ByteSet.add_spec (self : ByteSet) (byte : U8) :
  ByteSet.add self byte ⦃ (bs : ByteSet) =>
    ∀ (b : U8), byteSetMem bs b = (decide (b = byte) || byteSetMem self b) ⦄

recall ByteSet.add_all_spec (self : ByteSet) (start «end» : U8) :
  ByteSet.add_all self start «end» ⦃ (bs : ByteSet) =>
    ∀ (b : U8),
      byteSetMem bs b =
        (decide (start.val ≤ b.val ∧ b.val ≤ «end».val) || byteSetMem self b) ⦄

recall ByteSet.remove_spec (self : ByteSet) (byte : U8) :
  ByteSet.remove self byte ⦃ (bs : ByteSet) =>
    ∀ (b : U8), byteSetMem bs b = (decide (b ≠ byte) && byteSetMem self b) ⦄

recall ByteSet.remove_all_spec (self : ByteSet) (start «end» : U8) :
  ByteSet.remove_all self start «end» ⦃ (bs : ByteSet) =>
    ∀ (b : U8),
      byteSetMem bs b =
        (!(decide (start.val ≤ b.val ∧ b.val ≤ «end».val)) && byteSetMem self b) ⦄

/-! ## `NoCaptures` and `Captures` defaults -/

recall NoCaptures.new_spec :
  NoCaptures.new ⦃ (nc : NoCaptures) => nc = () ⦄

recall NoCaptures.len_spec (self : NoCaptures) :
  Grep_matcherCaptures.len self ⦃ (n : Usize) => n = 0#usize ⦄

recall NoCaptures.get_spec (self : NoCaptures) (i : Usize) :
  Grep_matcherCaptures.get self i ⦃ (res : Option Match) => res = none ⦄

recall NoCaptures.as_match_panic (self : NoCaptures) :
  Grep_matcherCaptures.as_match self = fail .panic

recall NoCaptures.is_empty_spec (self : NoCaptures) :
  Grep_matcherCaptures.is_empty self ⦃ (b : Bool) => b = true ⦄

recall Captures.as_match_default_spec {C : Type} (inst : Captures C)
  (self : C) (m : Match)
  (h_get : inst.get self 0#usize ⦃ (res : Option Match) => res = some m ⦄) :
  Captures.as_match.default inst self ⦃ (res : Match) => res = m ⦄

recall Captures.as_match_default_panic {C : Type} (inst : Captures C) (self : C)
  (h_none : inst.get self 0#usize = ok none) :
  Captures.as_match.default inst self = fail .panic

recall Captures.is_empty_default_spec {C : Type} (inst : Captures C)
  (self : C) (lenVal : Usize)
  (h_len : inst.len self ⦃ (n : Usize) => n = lenVal ⦄) :
  Captures.is_empty.default inst self ⦃ (b : Bool) => b = decide (lenVal = 0#usize) ⦄

recall Captures.interpolate_default_spec {C F : Type} (inst : Captures C)
  (fnInst : FnMut F Str (Option Usize))
  (self : C) (name_to_index : F) (haystack replacement : Slice U8) (dst : Vec U8)
  (getFn : Nat → Option Match) (resolveFn : List U8 → Option Nat)
  (h_memchr : GrepMatcherMemchrContract)
  (h_extend : GrepMatcherVecExtendU8Contract)
  (h_map_or : GrepMatcherOptionMapOrContract)
  (h_utf8 : GrepMatcherFromUtf8AsciiContract)
  (h_parse : GrepMatcherStrParseU32Contract)
  (h_caps : CapturesModel inst self haystack.val.length getFn)
  (h_res : NameResolverModel fnInst resolveFn)
  (h_cap : dst.val.length +
    (interpolateBytes resolveFn getFn haystack.val replacement.val).length ≤ Usize.max) :
  Captures.interpolate.default inst fnInst self name_to_index haystack replacement dst ⦃
    (dst' : Vec U8) =>
    dst'.val = dst.val ++ interpolateBytes resolveFn getFn haystack.val replacement.val ⦄

/-! ## `NoError` -/

recall NoError.description_spec (self : NoError) :
  CoreErrorError.description self ⦃ (s : Str) => s = toStr "no error" ⦄

recall NoError.eq_spec (self other : NoError) :
  CoreCmpPartialEqNoError.eq self other ⦃ (b : Bool) => b = true ⦄

recall NoError.display_panic (self : NoError) (f : core.fmt.Formatter) :
  CoreFmtDisplay.fmt self f = fail .panic

recall NoError.from_io_error_panic (ne : NoError) :
  CoreConvertFromNoError.from ne = fail .panic

/-! ## `Matcher` trait defaults -/

recall Matcher.capture_count_default_spec {M : Type} (C E : Type) (self : M) :
  Matcher.capture_count.default C E self ⦃ (n : Usize) => n = 0#usize ⦄

recall Matcher.capture_index_default_spec {M : Type} (C E : Type)
  (self : M) (capName : Str) :
  Matcher.capture_index.default C E self capName ⦃ (res : Option Usize) => res = none ⦄

recall Matcher.captures_at_default_spec {M C : Type} (E : Type)
  (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) :
  Matcher.captures_at.default E self haystack pos caps ⦃
    (res : core.result.Result Bool E × C) =>
    match res.1 with
    | .Ok b => b = false ∧ res.2 = caps
    | .Err _ => False ⦄

recall Matcher.non_matching_bytes_default_spec {M : Type} (C E : Type) (self : M) :
  Matcher.non_matching_bytes.default C E self ⦃ (res : Option ByteSet) => res = none ⦄

recall Matcher.line_terminator_default_spec {M : Type} (C E : Type) (self : M) :
  Matcher.line_terminator.default C E self ⦃ (res : Option LineTerminator) => res = none ⦄

recall Matcher.find_default_spec {M C E : Type} (inst : Matcher M C E)
  (self : M) (haystack : Slice U8)
  (P : core.result.Result (Option Match) E → Prop)
  (h_find_at : inst.find_at self haystack 0#usize ⦃ r => P r ⦄) :
  Matcher.find.default inst self haystack ⦃ r => P r ⦄

recall Matcher.captures_default_spec {M C E : Type} (inst : Matcher M C E)
  (self : M) (haystack : Slice U8) (caps : C)
  (P : core.result.Result Bool E × C → Prop)
  (h_cap_at : inst.captures_at self haystack 0#usize caps ⦃ r => P r ⦄) :
  Matcher.captures.default inst self haystack caps ⦃ r => P r ⦄

recall Matcher.shortest_match_at_default_spec {M C E : Type} (inst : Matcher M C E)
  (self : M) (haystack : Slice U8) (pos : Usize)
  (findRes : core.result.Result (Option Match) E)
  (h_find_at : inst.find_at self haystack pos ⦃ r => r = findRes ⦄) :
  Matcher.shortest_match_at.default inst self haystack pos ⦃
    (res : core.result.Result (Option Usize) E) =>
    match res with
    | .Ok none => findRes = .Ok none
    | .Ok (some endPos) => ∃ m, findRes = .Ok (some m) ∧ m.end = endPos
    | .Err err => findRes = .Err err ⦄

recall Matcher.shortest_match_default_spec {M C E : Type} (inst : Matcher M C E)
  (self : M) (haystack : Slice U8)
  (P : core.result.Result (Option Usize) E → Prop)
  (h_short_at : inst.shortest_match_at self haystack 0#usize ⦃ r => P r ⦄) :
  Matcher.shortest_match.default inst self haystack ⦃ r => P r ⦄

recall Matcher.is_match_at_default_spec {M C E : Type} (inst : Matcher M C E)
  (self : M) (haystack : Slice U8) (pos : Usize)
  (shortRes : core.result.Result (Option Usize) E)
  (h_short_at : inst.shortest_match_at self haystack pos ⦃ r => r = shortRes ⦄) :
  Matcher.is_match_at.default inst self haystack pos ⦃
    (res : core.result.Result Bool E) =>
    match res with
    | .Ok b => ∃ o, shortRes = .Ok o ∧ b = o.isSome
    | .Err err => shortRes = .Err err ⦄

recall Matcher.is_match_default_spec {M C E : Type} (inst : Matcher M C E)
  (self : M) (haystack : Slice U8)
  (P : core.result.Result Bool E → Prop)
  (h_is_match_at : inst.is_match_at self haystack 0#usize ⦃ r => P r ⦄) :
  Matcher.is_match.default inst self haystack ⦃ r => P r ⦄

recall Matcher.find_candidate_line_default_spec {M C E : Type} (inst : Matcher M C E)
  (self : M) (haystack : Slice U8)
  (shortRes : core.result.Result (Option Usize) E)
  (h_short : inst.shortest_match self haystack ⦃ r => r = shortRes ⦄) :
  Matcher.find_candidate_line.default inst self haystack ⦃
    (res : core.result.Result (Option LineMatchKind) E) =>
    match res with
    | .Ok none => shortRes = .Ok none
    | .Ok (some (.Confirmed off)) => shortRes = .Ok (some off)
    | .Ok (some (.Candidate _)) => False
    | .Err err => shortRes = .Err err ⦄

recall Matcher.try_find_iter_at_default_spec {M F C E E2 : Type}
  (inst : Matcher M C E)
  (fnInst : FnMut F Match (core.result.Result Bool E2))
  (self : M) (haystack : Slice U8) (pos : Usize) (matched : F)
  (findFn : Nat → core.result.Result (Option Match) E)
  (cbFn : F → Match → core.result.Result Bool E2 × F)
  (h_opt_eq : GrepMatcherOptionEqUsizeContract)
  (h_len : haystack.val.length < Usize.max)
  (h_find : FindAtModel inst self haystack findFn)
  (h_cb : CallbackModel fnInst cbFn) :
  Matcher.try_find_iter_at.default inst fnInst self haystack pos matched ⦃
    (res : core.result.Result (core.result.Result Unit E2) E) =>
    res = tryFindIterSpec haystack.val.length findFn cbFn matched pos.val none ⦄

recall Matcher.try_find_iter_default_spec {M F C E E2 : Type}
  (inst : Matcher M C E)
  (fnInst : FnMut F Match (core.result.Result Bool E2))
  (self : M) (haystack : Slice U8) (matched : F)
  (P : core.result.Result (core.result.Result Unit E2) E → Prop)
  (h_iter_at : inst.try_find_iter_at fnInst self haystack 0#usize matched ⦃ r => P r ⦄) :
  Matcher.try_find_iter.default inst fnInst self haystack matched ⦃ r => P r ⦄

recall Matcher.try_captures_iter_at_default_spec {M F C E E2 : Type}
  (inst : Matcher M C E)
  (fnInst : FnMut F C (core.result.Result Bool E2))
  (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
  (capFn : Nat → C → core.result.Result Bool E × C)
  (firstMatchFn : C → Option Match)
  (cbFn : F → C → core.result.Result Bool E2 × F)
  (h_opt_eq : GrepMatcherOptionEqUsizeContract)
  (h_len : haystack.val.length < Usize.max)
  (h_cap : CapturesAtModel inst self haystack capFn firstMatchFn)
  (h_cb : CallbackModel fnInst cbFn) :
  Matcher.try_captures_iter_at.default inst fnInst self haystack pos caps matched ⦃
    (res : core.result.Result (core.result.Result Unit E2) E × C) =>
    res = tryCapturesIterSpec haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none ⦄

recall Matcher.try_captures_iter_at_default_missing_group0_panic {M F C E E2 : Type}
  (inst : Matcher M C E)
  (fnInst : FnMut F C (core.result.Result Bool E2))
  (self : M) (haystack : Slice U8) (pos : Usize) (caps caps1 : C) (matched : F)
  (h_pos : pos.val ≤ haystack.val.length)
  (h_cap : inst.captures_at self haystack pos caps = ok (.Ok true, caps1))
  (h_no_g0 : inst.CapturesInst.get caps1 0#usize = ok none) :
  Matcher.try_captures_iter_at.default inst fnInst self haystack pos caps matched =
    fail .panic

recall Matcher.try_captures_iter_default_spec {M F C E E2 : Type}
  (inst : Matcher M C E)
  (fnInst : FnMut F C (core.result.Result Bool E2))
  (self : M) (haystack : Slice U8) (caps : C) (matched : F)
  (P : core.result.Result (core.result.Result Unit E2) E × C → Prop)
  (h_iter_at :
    inst.try_captures_iter_at fnInst self haystack 0#usize caps matched ⦃ r => P r ⦄) :
  Matcher.try_captures_iter.default inst fnInst self haystack caps matched ⦃ r => P r ⦄

recall Matcher.find_iter_at_default_spec {M F C E : Type}
  (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
  (self : M) (haystack : Slice U8) (pos : Usize) (matched : F)
  (findFn : Nat → core.result.Result (Option Match) E)
  (cbFn : F → Match → Bool × F)
  (h_opaque : MatcherFindIterAtContract)
  (h_len : haystack.val.length < Usize.max)
  (h_find : FindAtModel inst self haystack findFn)
  (h_cb : CallbackModel fnInst cbFn) :
  Matcher.find_iter_at.default inst fnInst self haystack pos matched ⦃
    (res : core.result.Result Unit E) =>
    res = findIterSpec haystack.val.length findFn cbFn matched pos.val none ⦄

recall Matcher.find_iter_default_spec {M F C E : Type}
  (inst : Matcher M C E) (fnInst : FnMut F Match Bool)
  (self : M) (haystack : Slice U8) (matched : F)
  (P : core.result.Result Unit E → Prop)
  (h_iter_at : inst.find_iter_at fnInst self haystack 0#usize matched ⦃ r => P r ⦄) :
  Matcher.find_iter.default inst fnInst self haystack matched ⦃ r => P r ⦄

recall Matcher.captures_iter_at_default_spec {M F C E : Type}
  (inst : Matcher M C E) (fnInst : FnMut F C Bool)
  (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (matched : F)
  (capFn : Nat → C → core.result.Result Bool E × C)
  (firstMatchFn : C → Option Match)
  (cbFn : F → C → Bool × F)
  (h_opaque : MatcherCapturesIterAtContract)
  (h_len : haystack.val.length < Usize.max)
  (h_cap : CapturesAtModel inst self haystack capFn firstMatchFn)
  (h_cb : CallbackModel fnInst cbFn) :
  Matcher.captures_iter_at.default inst fnInst self haystack pos caps matched ⦃
    (res : core.result.Result Unit E × C) =>
    res = capturesIterSpec haystack.val.length capFn firstMatchFn cbFn
      caps matched pos.val none ⦄

recall Matcher.captures_iter_default_spec {M F C E : Type}
  (inst : Matcher M C E) (fnInst : FnMut F C Bool)
  (self : M) (haystack : Slice U8) (caps : C) (matched : F)
  (P : core.result.Result Unit E × C → Prop)
  (h_iter_at :
    inst.captures_iter_at fnInst self haystack 0#usize caps matched ⦃ r => P r ⦄) :
  Matcher.captures_iter.default inst fnInst self haystack caps matched ⦃ r => P r ⦄

recall Matcher.replace_default_spec {M F C E : Type}
  (inst : Matcher M C E) (fnInst : FnMut F (Match × Vec U8) Bool)
  (self : M) (haystack : Slice U8) (dst : Vec U8) (append : F)
  (findFn : Nat → core.result.Result (Option Match) E)
  (appendFn : F → Match → List U8 → Bool × List U8 × F)
  (h_opaque : MatcherReplaceContract)
  (h_len : haystack.val.length < Usize.max)
  (h_find : FindAtModel inst self haystack findFn)
  (h_app : ReplaceAppendModel fnInst appendFn)
  (h_cap : (replaceLoopSpec haystack.val findFn appendFn append
    dst.val 0 0 none).2.length ≤ Usize.max) :
  Matcher.replace.default inst fnInst self haystack dst append ⦃
    (res : core.result.Result Unit E × Vec U8) =>
    let expected := replaceLoopSpec haystack.val findFn appendFn append dst.val 0 0 none
    res.1 = expected.1 ∧ res.2.val = expected.2 ⦄

recall Matcher.replace_with_captures_at_default_spec {M F C E : Type}
  (inst : Matcher M C E) (fnInst : FnMut F (C × Vec U8) Bool)
  (self : M) (haystack : Slice U8) (pos : Usize) (caps : C) (dst : Vec U8) (append : F)
  (capFn : Nat → C → core.result.Result Bool E × C)
  (firstMatchFn : C → Option Match)
  (appendFn : F → C → List U8 → Bool × List U8 × F)
  (h_opaque : MatcherReplaceWithCapturesAtContract)
  (h_len : haystack.val.length < Usize.max)
  (h_pos : pos.val ≤ haystack.val.length)
  (h_cap_model : CapturesAtModel inst self haystack capFn firstMatchFn)
  (h_app : ReplaceAppendModel fnInst appendFn)
  (h_cap : (replaceWithCapturesLoopSpec haystack.val capFn firstMatchFn appendFn
    caps append dst.val pos.val pos.val none).2.2.length ≤ Usize.max) :
  Matcher.replace_with_captures_at.default inst fnInst self haystack pos caps dst append ⦃
    (res : core.result.Result Unit E × C × Vec U8) =>
    let expected := replaceWithCapturesLoopSpec haystack.val capFn firstMatchFn appendFn
      caps append dst.val pos.val pos.val none
    res.1 = expected.1 ∧ res.2.1 = expected.2.1 ∧ res.2.2.val = expected.2.2 ⦄

recall Matcher.replace_with_captures_default_spec {M F C E : Type}
  (inst : Matcher M C E) (fnInst : FnMut F (C × Vec U8) Bool)
  (self : M) (haystack : Slice U8) (caps : C) (dst : Vec U8) (append : F)
  (P : core.result.Result Unit E × C × Vec U8 → Prop)
  (h_rep_at :
    inst.replace_with_captures_at fnInst self haystack 0#usize caps dst append ⦃ r => P r ⦄) :
  Matcher.replace_with_captures.default inst fnInst self haystack caps dst append ⦃
    r => P r ⦄

end grep_matcher
