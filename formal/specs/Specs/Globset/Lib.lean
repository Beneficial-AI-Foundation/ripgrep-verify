import Proofs.Globset.Lib

open Aeneas Aeneas.Std Result
open globset alloc.vec core.convert core.iter.traits.collect std.path
open core.iter.adapters.peekable core.iter.traits.iterator
open Specs.Defs.Globset

namespace Specs.Globset.Lib
open globset.GlobSet.Insts
open Peekable.Insts

recall Error.glob_spec (self : globset.Error)
    (h_fit : ∀ g : String, self.glob = some g → StringFitsUsize g)
    (h_alloc : AllocOpsContract) :
    Error.impl.glob self ⦃ (result : Option Str) =>
      match self.glob, result with
      | none, none => True
      | some g, some s => s.val = stringBytes g
      | _, _ => False ⦄

recall Error.kind_spec (self : globset.Error) :
    Error.impl.kind self ⦃ (result : ErrorKind) =>
      match self.kind with
      | .Regex s => result = .Regex s
      | .UnclosedClass => result = .UnclosedClass
      | .InvalidRange s e => result = .InvalidRange s e
      | .UnopenedAlternates => result = .UnopenedAlternates
      | .UnclosedAlternates => result = .UnclosedAlternates
      | .TooManyNestedAlternates => result = .TooManyNestedAlternates
      | .DanglingEscape => result = .DanglingEscape
      | .InvalidRecursive => result = .InvalidRecursive
      | .NestedAlternates => result = .NestedAlternates ⦄

recall Candidate.from_bytes_spec {P : Type _}
    (inst : AsRef P (Slice U8)) (path : P) (bs : Slice U8)
    (h_as_ref : asRefReturns inst path bs)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.from_bytes inst path ⦃ (result : Candidate) =>
      preparedCandidate (.Borrowed bs) result ⦄

recall Candidate.new_spec {P : Type _}
    (inst : AsRef P Path) (path : P) (p : Path) (pathBytes : Path → List U8)
    (h_as_ref : asRefReturns inst path p)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract) :
    Candidate.new inst path ⦃ (result : Candidate) =>
      preparedCandidateBytes (pathBytes p) result ⦄

recall escape_spec (s : Str) (cs : List Char)
    (h_utf8 : ValidUtf8 s cs)
    (h_cap : StringFitsIsize (String.ofList (escapeChars cs)))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_u32 : U32FromCharContract) :
    escape s ⦃ (result : String) =>
      result = String.ofList (escapeChars cs) ∧
      (escapeChars cs).length ≥ cs.length ⦄

recall GlobSet.empty_spec :
    GlobSet.empty ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄

recall GlobSet.default_spec :
    CoreDefaultDefault.default ⦃ (result : GlobSet) =>
      result.len = 0#usize ∧
      result.strats.val = [] ∧
      result.pats.val = [] ⦄

recall GlobSet.builder_spec :
    GlobSet.builder ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄

recall GlobSet.is_empty_spec (self : GlobSet) :
    GlobSet.is_empty self ⦃ (result : Bool) =>
      result = true ↔ self.len.val = 0 ⦄

recall GlobSet.len_spec (self : GlobSet) :
    GlobSet.impl.len self ⦃ (result : Usize) => result = self.len ⦄

recall GlobSet.is_match_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.len = 0#usize) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = false ⦄

recall GlobSet.is_match_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.is_match_candidate self path ⦃ (result : Bool) =>
      result = true ↔
        ∃ (i : Nat) (h : i < specs.length), globStrategyMatchPure (specs[i]'h) path = true ⦄

recall GlobSet.is_match_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.is_match inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        (result = true ↔
          ∃ (i : Nat) (h : i < specs.length),
            globStrategyMatchPure (specs[i]'h) cand = true) ⦄

recall GlobSet.matches_all_candidate_empty_spec (self : GlobSet)
    (path : Candidate) (h_empty : self.strats.val = [])
    (h_core : CoreOpsContract) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = true ⦄

recall GlobSet.matches_all_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_all_candidate self path ⦃ (result : Bool) =>
      result = globSetMatchesAllPure specs path ⦄

recall GlobSet.matches_all_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_all inst self path ⦃ (result : Bool) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        result = globSetMatchesAllPure specs cand ⦄

recall GlobSet.matches_candidate_into_empty_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (h_empty : self.len = 0#usize) (h_alloc : AllocOpsContract) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) => result.val = [] ⦄

recall GlobSet.matches_candidate_into_spec (self : GlobSet)
    (path : Candidate) (into : Vec Usize)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate_into self path into
      ⦃ (result : Vec Usize) =>
        globSetIndicesPost specs path result.val ⦄

recall GlobSet.matches_candidate_spec (self : GlobSet) (path : Candidate)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_alloc : AllocOpsContract)
    (h_core : CoreOpsContract)
    (h_cand : candidateWellFormed path)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_candidate self path ⦃ (result : Vec Usize) =>
      globSetIndicesPost specs path result.val ⦄

recall GlobSet.matches_into_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (into : Vec Usize)
    (p : Path) (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches_into inst self path into
      ⦃ (result : Vec Usize) =>
        ∃ cand : Candidate,
          preparedCandidateBytes (pathBytes p) cand ∧
          globSetIndicesPost specs cand result.val ⦄

recall GlobSet.matches_spec {P : Type _}
    (inst : AsRef P Path) (self : GlobSet) (path : P) (p : Path)
    (pathBytes : Path → List U8)
    (items : List glob.Glob) (specs : List (glob.GlobOptions × List PureTok))
    (h_as_ref : asRefReturns inst path p)
    (h_std : StdOpsContract)
    (h_lossy : PathToBytesLossyContract pathBytes)
    (h_alloc : AllocOpsContract)
    (h_bstr : BstrEmptyContract)
    (h_core : CoreOpsContract)
    (h_gs : globSetCompiledFrom self items specs) :
    GlobSet.matches inst self path ⦃ (result : Vec Usize) =>
      ∃ cand : Candidate,
        preparedCandidateBytes (pathBytes p) cand ∧
        globSetIndicesPost specs cand result.val ⦄

recall GlobSet.new_spec {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items specs)
    (h_peek_adm : ∀ (init : Iter) (raw : List G),
      iterInst.into_iter globs = ok init →
      iterYields iterInst.iteratorInst init raw →
      iterPeekableAdmissible iterInst.iteratorInst init raw)
    (h_drop : ∀ p : Peekable Iter G,
      iterYields { next := CoreIterTraitsIteratorIterator.next iterInst.iteratorInst } p [] →
      dropAdmissible p)
    (h_valid : ∀ p ∈ specs, tokensByteRegexValid p.1 p.2 = true)
    (h_ac_ok : acBuildsSucceedFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSet.new iterInst asRefInst globs
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if items.isEmpty then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          globSetRegexOutcome eng items specs result ⦄

recall GlobSet.new_aho_corasick_panic {I G Iter : Type}
    (iterInst : IntoIterator I G Iter) (asRefInst : AsRef G glob.Glob)
    (globs : I) (items : List glob.Glob)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_iter : intoIterGlobsSpec iterInst asRefInst globs items specs)
    (h_nonempty : items ≠ [])
    (h_peek_adm : ∀ (init : Iter) (raw : List G),
      iterInst.into_iter globs = ok init →
      iterYields iterInst.iteratorInst init raw →
      iterPeekableAdmissible iterInst.iteratorInst init raw)
    (h_drop : ∀ p : Peekable Iter G,
      iterYields { next := CoreIterTraitsIteratorIterator.next iterInst.iteratorInst } p [] →
      dropAdmissible p)
    (h_ac_fail : acBuildsFailFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSet.new iterInst asRefInst globs = fail .panic

recall GlobSetBuilder.new_spec :
    GlobSetBuilder.new ⦃ (result : GlobSetBuilder) =>
      result.pats.val = [] ⦄

recall GlobSetBuilder.add_spec (self : GlobSetBuilder) (pat : glob.Glob)
    (h_cap : self.pats.length < Usize.max) :
    GlobSetBuilder.add self pat ⦃ (res : GlobSetBuilder)
      (back : GlobSetBuilder → GlobSetBuilder) =>
      res.pats.val = self.pats.val ++ [pat] ∧ back = id ⦄

recall GlobSetBuilder.add_overflow (self : GlobSetBuilder) (pat : glob.Glob)
    (h_full : self.pats.length = Usize.max) :
    GlobSetBuilder.add self pat = fail .maximumSizeExceeded

recall GlobSetBuilder.build_spec (self : GlobSetBuilder)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_len : 2 * vecLen self.pats ≤ isizeMaxNat)
    (h_wf : List.Forall₂ globWellFormed self.pats.val specs)
    (h_valid : ∀ p ∈ specs, tokensByteRegexValid p.1 p.2 = true)
    (h_peek_adm : ∀ it : SliceIter glob.Glob,
      iterYields (IteratorSliceIter glob.Glob) it self.pats.val →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) it self.pats.val)
    (h_drop : ∀ p : Peekable (SliceIter glob.Glob) glob.Glob,
      iterYields
        { next := CoreIterTraitsIteratorIterator.next (IteratorSliceIter glob.Glob) } p [] →
      dropAdmissible p)
    (h_ac_ok : acBuildsSucceedFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSetBuilder.build self
      ⦃ (result : core.result.Result GlobSet globset.Error) =>
        if vecIsEmpty self.pats then
          match result with
          | .Ok gs => gs.len = 0#usize ∧ gs.pats.val = [] ∧ gs.strats.val = []
          | .Err _ => False
        else
          globSetRegexOutcome eng self.pats.val specs result ⦄

recall GlobSetBuilder.build_aho_corasick_panic (self : GlobSetBuilder)
    (specs : List (glob.GlobOptions × List PureTok))
    (eng : RegexEngineView)
    (h_nonempty : self.pats.val ≠ [])
    (h_len : 2 * vecLen self.pats ≤ isizeMaxNat)
    (h_wf : List.Forall₂ globWellFormed self.pats.val specs)
    (h_peek_adm : ∀ it : SliceIter glob.Glob,
      iterYields (IteratorSliceIter glob.Glob) it self.pats.val →
      iterPeekableAdmissible (IteratorSliceIter glob.Glob) it self.pats.val)
    (h_drop : ∀ p : Peekable (SliceIter glob.Glob) glob.Glob,
      iterYields
        { next := CoreIterTraitsIteratorIterator.next (IteratorSliceIter glob.Glob) } p [] →
      dropAdmissible p)
    (h_ac_fail : acBuildsFailFor (buildGlobSetBuckets specs))
    (h_deps : GlobSetBuildContracts eng) :
    GlobSetBuilder.build self = fail .panic

-- === Axiom guards (verified by Lean kernel via #guard_msgs) ===

/--
info: 'globset.Error.glob_spec' depends on axioms: [propext,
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
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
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
#print axioms Error.glob_spec

/--
info: 'globset.Error.kind_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Error.kind_spec

/--
info: 'globset.Candidate.from_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bstr.ext_slice.B,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreConvertAsRefSliceU8.as_ref,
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
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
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
#print axioms Candidate.from_bytes_spec

/--
info: 'globset.Candidate.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 path_to_bytes_lossy,
 bstr.ext_slice.B,
 Path,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreConvertAsRefSliceU8.as_ref,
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
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 alloc.string.ToString.Blanket.to_string,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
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
#print axioms Candidate.new_spec

/--
info: 'globset.escape_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 U32.Insts.CoreConvertFromChar.from,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 Iterator.peekable.default,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next]
-/
#guard_msgs in
#print axioms escape_spec

/--
info: 'globset.GlobSet.empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 core.hash.BuildHasherDefault,
 regex_automata.meta.regex.Regex,
 std.collections.hash.map.HashMap]
-/
#guard_msgs in
#print axioms GlobSet.empty_spec

/--
info: 'globset.GlobSet.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 core.hash.BuildHasherDefault,
 regex_automata.meta.regex.Regex,
 std.collections.hash.map.HashMap]
-/
#guard_msgs in
#print axioms GlobSet.default_spec

/--
info: 'globset.GlobSet.builder_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobSet.builder_spec

/--
info: 'globset.GlobSet.is_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 core.hash.BuildHasherDefault,
 regex_automata.meta.regex.Regex,
 std.collections.hash.map.HashMap]
-/
#guard_msgs in
#print axioms GlobSet.is_empty_spec

/--
info: 'globset.GlobSet.len_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 core.hash.BuildHasherDefault,
 regex_automata.meta.regex.Regex,
 std.collections.hash.map.HashMap]
-/
#guard_msgs in
#print axioms GlobSet.len_spec

/--
info: 'globset.GlobSet.is_match_candidate_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 core.hash.BuildHasherDefault,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 core.slice.Slice.split_first,
 regex_automata.meta.regex.Regex,
 regex_automata.util.search.Input,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.start,
 regex_automata.meta.regex.Regex.is_match,
 std.collections.hash.map.HashMap,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreHashHash.hash,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from]
-/
#guard_msgs in
#print axioms GlobSet.is_match_candidate_empty_spec

/--
info: 'globset.GlobSet.is_match_candidate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 core.hash.BuildHasherDefault,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.len,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 Iterator.peekable.default,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next]
-/
#guard_msgs in
#print axioms GlobSet.is_match_candidate_spec

/--
info: 'globset.GlobSet.is_match_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 path_to_bytes_lossy,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 bstr.ext_slice.B,
 core.hash.BuildHasherDefault,
 Path,
 is_separator,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 Str.Insts.CoreConvertAsRefSliceU8.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.IntoIter,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreDefaultDefault.default,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.get_mut,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMap.is_empty,
 std.collections.hash.map.HashMap.len,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 Iterator.peekable.default,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next,
 std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next]
-/
#guard_msgs in
#print axioms GlobSet.is_match_spec

/--
info: 'globset.GlobSet.matches_all_candidate_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 core.hash.BuildHasherDefault,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.start,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreHashHash.hash,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.len,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 Iterator.peekable.default,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_all_candidate_empty_spec

/--
info: 'globset.GlobSet.matches_all_candidate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 core.hash.BuildHasherDefault,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.len,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 Iterator.peekable.default,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_all_candidate_spec

/--
info: 'globset.GlobSet.matches_all_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 path_to_bytes_lossy,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 bstr.ext_slice.B,
 core.hash.BuildHasherDefault,
 Path,
 is_separator,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 Str.Insts.CoreConvertAsRefSliceU8.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.IntoIter,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreDefaultDefault.default,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.get_mut,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMap.is_empty,
 std.collections.hash.map.HashMap.len,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 Iterator.peekable.default,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next,
 std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_all_spec

/--
info: 'globset.GlobSet.matches_candidate_into_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 core.hash.BuildHasherDefault,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.split_first,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 alloc.string.ToString.Blanket.to_string,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 std.collections.hash.map.HashMap.get,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_candidate_into_empty_spec

/--
info: 'globset.GlobSet.matches_candidate_into_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 core.hash.BuildHasherDefault,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.len,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 Iterator.peekable.default,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_candidate_into_spec

/--
info: 'globset.GlobSet.matches_candidate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 core.hash.BuildHasherDefault,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.len,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 Iterator.peekable.default,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_candidate_spec

/--
info: 'globset.GlobSet.matches_into_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 path_to_bytes_lossy,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 bstr.ext_slice.B,
 core.hash.BuildHasherDefault,
 Path,
 is_separator,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 Str.Insts.CoreConvertAsRefSliceU8.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.IntoIter,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreDefaultDefault.default,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.get_mut,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMap.is_empty,
 std.collections.hash.map.HashMap.len,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 Iterator.peekable.default,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next,
 std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_into_spec

/--
info: 'globset.GlobSet.matches_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 path_to_bytes_lossy,
 aho_corasick.ahocorasick.AhoCorasick,
 aho_corasick.ahocorasick.FindOverlappingIter,
 bstr.ext_slice.B,
 core.hash.BuildHasherDefault,
 Path,
 is_separator,
 Char.Insts.CoreCloneClone.clone,
 Char.Insts.CoreCmpPartialEqChar.eq,
 Char.Insts.CoreCmpPartialEqChar.ne,
 SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
 Slice.Insts.AllocBorrowToOwnedVec.to_owned,
 Slice.Insts.CoreConvertAsRefSlice.as_ref,
 Slice.Insts.CoreHashHash.hash,
 SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,
 Str.Insts.CoreConvertAsRefSliceU8.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 U8.Insts.CoreHashHash.hash,
 aho_corasick.ahocorasick.AhoCorasick.find_overlapping_iter,
 aho_corasick.util.primitives.PatternID,
 aho_corasick.util.search.Input,
 aho_corasick.util.search.Match,
 alloc.slice.Slice.sort,
 alloc.string.String.as_str,
 alloc.string.String.into_bytes,
 alloc.string.String.is_empty,
 alloc.string.String.len,
 alloc.string.String.new,
 alloc.string.String.push,
 alloc.string.String.push_str,
 alloc.string.String.with_capacity,
 Vec.clear,
 Vec.dedup,
 Vec.drain,
 Vec.pop,
 drain.Drain,
 core.slice.Slice.last,
 core.slice.Slice.last_mut,
 core.slice.Slice.split_first,
 core.str.Str.as_bytes,
 core.str.Str.len,
 regex_automata.meta.regex.Regex,
 regex_automata.util.primitives.PatternID,
 regex_automata.util.search.Input,
 regex_automata.util.search.PatternSet,
 regex_automata.util.search.PatternSetIter,
 aho_corasick.util.primitives.PatternID.as_usize,
 aho_corasick.util.search.Match.end,
 aho_corasick.util.search.Match.pattern,
 aho_corasick.util.search.Match.start,
 alloc.string.ToString.Blanket.to_string,
 core.char.methods.Char.encode_utf8,
 core.char.methods.Char.is_ascii_lowercase,
 Peekable,
 regex_automata.meta.regex.Regex.is_match,
 regex_automata.meta.regex.Regex.pattern_len,
 regex_automata.meta.regex.Regex.which_overlapping_matches,
 regex_automata.util.primitives.PatternID.as_usize,
 regex_automata.util.search.Input.new,
 regex_automata.util.search.PatternSet.is_full,
 regex_automata.util.search.PatternSet.iter,
 regex_automata.util.search.PatternSet.new,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.IntoIter,
 aho_corasick.ahocorasick.FindOverlappingIter.Insts.CoreIterTraitsIteratorIteratorMatch.next,
 alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreCloneClone.clone,
 alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
 alloc.string.String.Insts.CoreConvertAsRefSliceU8.as_ref,
 alloc.string.String.Insts.CoreConvertAsRefStr.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.CoreOpsIndexIndex.index,
 Vec.Insts.CoreBorrowBorrowSlice.borrow,
 Vec.Insts.CoreDefaultDefault.default,
 Vec.Insts.CoreHashHash.hash,
 Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
 core.hash.BuildHasherDefault.Insts.CoreDefaultDefault.default,
 core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher.build_hasher,
 Peekable.peek,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.collections.hash.map.HashMap.contains_key,
 std.collections.hash.map.HashMap.get,
 std.collections.hash.map.HashMap.get_mut,
 std.collections.hash.map.HashMap.insert,
 std.collections.hash.map.HashMap.is_empty,
 std.collections.hash.map.HashMap.len,
 Path.Insts.CoreConvertAsRefPath.as_ref,
 aho_corasick.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
 Iterator.peekable.default,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
 core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
 core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut,
 core.str.iter.Chars.Insts.CoreCloneClone.clone,
 regex_automata.util.search.Input.Insts.CoreConvertFromSharedHH.from,
 regex_automata.util.search.PatternSetIter.Insts.CoreIterTraitsIteratorIteratorPatternID.next,
 Peekable.Insts.CoreCloneClone.clone,
 CoreIterTraitsIteratorIterator.next,
 std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next]
-/
#guard_msgs in
#print axioms GlobSet.matches_spec

/--
info: 'globset.GlobSetBuilder.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobSetBuilder.new_spec

/--
info: 'globset.GlobSetBuilder.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobSetBuilder.add_spec

/--
info: 'globset.GlobSetBuilder.add_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GlobSetBuilder.add_overflow

-- === End axiom guards ===

end Specs.Globset.Lib
