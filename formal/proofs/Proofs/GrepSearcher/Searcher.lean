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
`SliceByLine` execution with an independent ordered event-trace specification).

## Deferred Scope (Separated Explicitly)
1. **Aeneas `RefCell` interior-mutability erasure:**
   `Searcher::set_binary_detection` (drops `line_buffer` mutation),
   `Searcher::search_reader`, `Searcher::search_file`, `Searcher::search_path`,
   and the transcoding path of `Searcher::search_slice` (which delegates to
   `search_reader`) are deferred because pinned Aeneas does not thread `RefCell`
   buffer mutations back into `Searcher`.
2. **Direct non-transcoding multiline `search_slice`:**
   Separated explicitly from the `RefCell` deferral because it invokes
   `MultiLine::run` directly on `slice` without `RefCell`; deferred
   independently pending owner disposition on three documented upstream Rust
   edge cases (final multiline match discarding sink stop before
   trailing context, multiline bypassing `stop_on_nonmatch`, and
   direct-slice `max_bytes` bypass).
3. **Opaque encoding constructor (`opaque-047`):**
   `Encoding::new` resides inside `encoding_opaque`; `UnknownEncoding` is a
   public type in `searcher/encoding.rs` without an extracted constructor call.
-/

open Aeneas Aeneas.Std Result
open grep_searcher grep_searcher.lines grep_searcher.sink
open grep_searcher.searcher.mmap grep_searcher.searcher.encoding_opaque
open grep_searcher.searcher.glue
open grep_searcher.grep_matcher
open core.convert
open Specs.Defs.GrepSearcher
open scoped Classical

namespace grep_searcher.searcher

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x => exact ⟨x, rfl, by simpa [hm, WP.spec_ok] using h⟩
  | vis e k => simp [hm, WP.spec_vis] at h
  | div => simp [hm, WP.spec_div] at h

private theorem config_clone_spec (env : GsEnv) (cfg : Config)
    (h_enc : EncodingOpaqueContract env)
    (h_gm : SearcherGrepMatcherContract env)
    (h_core : SearcherCoreContract env) :
    Config.Insts.CoreCloneClone.clone cfg ⦃ (c : Config) => c = cfg ⦄ := by
  unfold Config.Insts.CoreCloneClone.clone
  apply WP.spec_bind (h_gm.2.1.2.2.1 cfg.line_term)
  intro lt hlt; rw [hlt]
  have hcb : ∀ b : Bool, lift (core.clone.impls.CloneBool.clone b) ⦃ (r : Bool) => r = b ⦄ :=
    fun b => (WP.spec_ok _).mpr rfl
  have hcu : ∀ u : Usize, lift (core.clone.impls.CloneUsize.clone u) ⦃ (r : Usize) => r = u ⦄ :=
    fun u => (WP.spec_ok _).mpr rfl
  apply WP.spec_bind (hcb cfg.invert_match); intro b hb; rw [hb]
  apply WP.spec_bind (hcu cfg.after_context); intro i hi; rw [hi]
  apply WP.spec_bind (hcu cfg.before_context); intro i1 hi1; rw [hi1]
  apply WP.spec_bind (hcb cfg.passthru); intro b1 hb1; rw [hb1]
  apply WP.spec_bind (hcb cfg.line_number); intro b2 hb2; rw [hb2]
  have ho_u : optClone core.clone.CloneUsize cfg.heap_limit ⦃ (o : Option Usize) => o = cfg.heap_limit ⦄ :=
    h_core.2.2.1 core.clone.CloneUsize cfg.heap_limit (fun _ _ => (WP.spec_ok _).mpr rfl)
  apply WP.spec_bind ho_u; intro o ho; rw [ho]
  have hmc : MmapChoice.Insts.CoreCloneClone.clone cfg.mmap ⦃ (mc : MmapChoice) => mc = cfg.mmap ⦄ := by
    unfold MmapChoice.Insts.CoreCloneClone.clone
    have himpl : MmapChoiceImpl.Insts.CoreCloneClone.clone cfg.mmap ⦃ (m : MmapChoiceImpl) => m = cfg.mmap ⦄ := by
      unfold MmapChoiceImpl.Insts.CoreCloneClone.clone
      cases cfg.mmap <;> exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind himpl; intro m hm; rw [hm]; exact (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hmc; intro mc hmc_eq; rw [hmc_eq]
  have hbd : BinaryDetection.Insts.CoreCloneClone.clone cfg.binary ⦃ (bd : BinaryDetection) => bd = cfg.binary ⦄ := by
    unfold BinaryDetection.Insts.CoreCloneClone.clone
    have hlb : line_buffer.BinaryDetection.Insts.CoreCloneClone.clone cfg.binary ⦃
        (bd : line_buffer.BinaryDetection) => bd = cfg.binary ⦄ := by
      unfold line_buffer.BinaryDetection.Insts.CoreCloneClone.clone
      cases cfg.binary <;> exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hlb; intro bd hbd1; rw [hbd1]; exact (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hbd; intro bd hbd_eq; rw [hbd_eq]
  apply WP.spec_bind (hcb cfg.multi_line); intro b3 hb3; rw [hb3]
  have ho_e : optClone Encoding.Insts.CoreCloneClone cfg.encoding ⦃
      (o1 : Option Encoding) => o1 = cfg.encoding ⦄ :=
    h_core.2.2.1 Encoding.Insts.CoreCloneClone cfg.encoding (fun e _ => h_enc.1 e)
  apply WP.spec_bind ho_e; intro o1 ho1; rw [ho1]
  apply WP.spec_bind (hcb cfg.bom_sniffing); intro b4 hb4; rw [hb4]
  apply WP.spec_bind (hcb cfg.stop_on_nonmatch); intro b5 hb5; rw [hb5]
  have ho_64a : optClone core.clone.CloneU64 cfg.max_matches ⦃ (o2 : Option U64) => o2 = cfg.max_matches ⦄ :=
    h_core.2.2.1 core.clone.CloneU64 cfg.max_matches (fun _ _ => (WP.spec_ok _).mpr rfl)
  apply WP.spec_bind ho_64a; intro o2 ho2; rw [ho2]
  have ho_64b : optClone core.clone.CloneU64 cfg.max_bytes ⦃ (o3 : Option U64) => o3 = cfg.max_bytes ⦄ :=
    h_core.2.2.1 core.clone.CloneU64 cfg.max_bytes (fun _ _ => (WP.spec_ok _).mpr rfl)
  apply WP.spec_bind ho_64b; intro o3 ho3; rw [ho3]
  exact (WP.spec_ok _).mpr rfl

private theorem shl_1_10_spec :
    1#usize <<< 10#i32 ⦃ (i : Usize) => i.val = 1024 ⦄ := by
  step*
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  · simp [Usize.size, Usize.numBits] at i_post ⊢
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at i_post <;> scalar_tac

private theorem default_buffer_capacity_spec :
    line_buffer.DEFAULT_BUFFER_CAPACITY ⦃ (c : Usize) => c.val = 65536 ⦄ := by
  unfold line_buffer.DEFAULT_BUFFER_CAPACITY
  apply WP.spec_bind shl_1_10_spec
  intro i hi
  step*

private theorem config_line_buffer_returns (env : GsEnv) (cfg : Config)
    (h_gm : SearcherGrepMatcherContract env) :
    Config.line_buffer cfg ⦃ (lb : line_buffer.LineBuffer) => Config.line_buffer cfg = ok lb ⦄ := by
  have hret : Config.line_buffer cfg ⦃ (_ : line_buffer.LineBuffer) => True ⦄ := by
    unfold Config.line_buffer
    have hlbb_new : line_buffer.LineBufferBuilder.new ⦃
        (b : line_buffer.LineBufferBuilder) => b.config.capacity.val = 65536 ⦄ := by
      unfold line_buffer.LineBufferBuilder.new
      have hcdef : line_buffer.Config.Insts.CoreDefaultDefault.default ⦃
          (c : line_buffer.Config) => c.capacity.val = 65536 ⦄ := by
        unfold line_buffer.Config.Insts.CoreDefaultDefault.default
          line_buffer.BufferAllocation.Insts.CoreDefaultDefault.default
          line_buffer.BinaryDetection.Insts.CoreDefaultDefault.default
        apply WP.spec_bind ((WP.spec_ok (p := fun ba => ba = line_buffer.BufferAllocation.Eager) _).mpr rfl)
        intro ba _
        apply WP.spec_bind ((WP.spec_ok (p := fun bd => bd = line_buffer.BinaryDetection.None) _).mpr rfl)
        intro bd _
        apply WP.spec_bind default_buffer_capacity_spec
        intro i hi
        exact (WP.spec_ok _).mpr hi
      apply WP.spec_bind hcdef
      intro c hc
      exact (WP.spec_ok _).mpr hc
    apply WP.spec_bind hlbb_new
    intro builder hbuilder
    apply WP.spec_bind (h_gm.2.1.1 cfg.line_term).1
    intro ltb _
    unfold line_buffer.LineBufferBuilder.line_terminator
      line_buffer.LineBufferBuilder.binary_detection
    apply WP.spec_bind ((WP.spec_ok (p := fun p => (p.2 p.1).config.capacity.val = 65536) _).mpr hbuilder)
    rintro ⟨lbb, lt_back⟩ hlb1
    apply WP.spec_bind ((WP.spec_ok (p := fun p => (p.2 p.1).config.capacity.val = 65536) _).mpr hlb1)
    rintro ⟨lbb1, bd_back⟩ hlb2
    have hstep2 : (match cfg.heap_limit with
      | none => ok (bd_back lbb1)
      | some limit => do
        let i1 ← line_buffer.DEFAULT_BUFFER_CAPACITY
        let (builder3, capacity, additional) ←
          if limit <= i1 then ok (bd_back lbb1, limit, 0#usize)
          else do let i2 ← limit - i1; ok (bd_back lbb1, i1, i2)
        let (lbb2, capacity_back) ← line_buffer.LineBufferBuilder.capacity builder3 capacity
        let builder4 := capacity_back lbb2
        let (lbb3, buffer_alloc_back) ←
          line_buffer.LineBufferBuilder.buffer_alloc builder4 (line_buffer.BufferAllocation.Error additional)
        ok (buffer_alloc_back lbb3)) ⦃ (b2 : line_buffer.LineBufferBuilder) =>
        b2.config.capacity.val ≤ 65536 ⦄ := by
      cases cfg.heap_limit with
      | none => exact (WP.spec_ok _).mpr (by scalar_tac)
      | some limit =>
        apply WP.spec_bind default_buffer_capacity_spec
        intro i1 hi1
        have hbranch : (if limit <= i1 then ok (bd_back lbb1, limit, 0#usize)
            else do let i2 ← limit - i1; ok (bd_back lbb1, i1, i2)) ⦃
            (t : line_buffer.LineBufferBuilder × Usize × Usize) => t.2.1.val ≤ 65536 ⦄ := by
          by_cases hle : limit ≤ i1
          · simp only [hle, ↓reduceIte]
            exact (WP.spec_ok _).mpr (by scalar_tac)
          · simp only [hle, ↓reduceIte]
            have hsub : limit - i1 ⦃ (_ : Usize) => True ⦄ := by step*
            apply WP.spec_bind hsub
            intro i2 _
            exact (WP.spec_ok _).mpr (by scalar_tac)
        apply WP.spec_bind hbranch
        rintro ⟨b3, cap, add⟩ hcap
        have hcap_sp : line_buffer.LineBufferBuilder.capacity b3 cap ⦃
            (p : line_buffer.LineBufferBuilder × (line_buffer.LineBufferBuilder → line_buffer.LineBufferBuilder)) =>
            (p.2 p.1).config.capacity.val ≤ 65536 ⦄ := by
          unfold line_buffer.LineBufferBuilder.capacity
          exact (WP.spec_ok _).mpr hcap
        apply WP.spec_bind hcap_sp
        rintro ⟨lbb2, cb⟩ hcb
        have hba_sp : line_buffer.LineBufferBuilder.buffer_alloc (cb lbb2)
            (line_buffer.BufferAllocation.Error add) ⦃
            (p : line_buffer.LineBufferBuilder × (line_buffer.LineBufferBuilder → line_buffer.LineBufferBuilder)) =>
            (p.2 p.1).config.capacity.val ≤ 65536 ⦄ := by
          unfold line_buffer.LineBufferBuilder.buffer_alloc
          exact (WP.spec_ok _).mpr hcb
        apply WP.spec_bind hba_sp
        rintro ⟨lbb3, bab⟩ hbab
        exact (WP.spec_ok _).mpr hbab
    apply WP.spec_bind hstep2
    intro builder2 hb2
    unfold line_buffer.LineBufferBuilder.build
    have hfe : alloc.vec.from_elem core.clone.CloneU8 0#u8 builder2.config.capacity ⦃
        (_ : alloc.vec.Vec U8) => True ⦄ := by
      step*
    apply WP.spec_bind hfe
    intro v _
    exact (WP.spec_ok _).mpr trivial
  obtain ⟨lb, hlb_eq, _⟩ := exists_ok_of_spec hret
  rw [hlb_eq]
  exact (WP.spec_ok _).mpr rfl

-- ============================================================================
-- BinaryDetection (6 public methods)
-- ============================================================================

/-- **Spec theorem for `BinaryDetection::none`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.none_spec :
    BinaryDetection.none ⦃ (result : BinaryDetection) => result = .None ⦄ := by
  unfold BinaryDetection.none
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `<BinaryDetection as Default>::default`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.default_spec :
    bdDefault ⦃ (result : BinaryDetection) => result = .None ⦄ := by
  unfold bdDefault BinaryDetection.Insts.CoreDefaultDefault.default
  have hlb : line_buffer.BinaryDetection.Insts.CoreDefaultDefault.default ⦃
      (bd : line_buffer.BinaryDetection) => bd = .None ⦄ :=
    (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hlb
  intro bd hbd; rw [hbd]
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `BinaryDetection::quit`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.quit_spec (byte : U8) :
    BinaryDetection.quit byte ⦃ (result : BinaryDetection) =>
      result = .Quit byte ⦄ := by
  unfold BinaryDetection.quit
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `BinaryDetection::convert`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.convert_spec (byte : U8) :
    BinaryDetection.convert byte ⦃ (result : BinaryDetection) =>
      result = .Convert byte ⦄ := by
  unfold BinaryDetection.convert
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `BinaryDetection::quit_byte`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.quit_byte_spec (self : BinaryDetection) :
    BinaryDetection.quit_byte self ⦃ (result : Option U8) =>
      match self with
      | .Quit b => result = some b
      | .None | .Convert _ => result = Option.none ⦄ := by
  unfold BinaryDetection.quit_byte
  cases self <;> exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `BinaryDetection::convert_byte`**
Claim: `exact`. -/
@[step]
theorem BinaryDetection.convert_byte_spec (self : BinaryDetection) :
    BinaryDetection.convert_byte self ⦃ (result : Option U8) =>
      match self with
      | .Convert b => result = some b
      | .None | .Quit _ => result = Option.none ⦄ := by
  unfold BinaryDetection.convert_byte bd_convert_byte
  cases self <;> exact (WP.spec_ok _).mpr rfl

-- ============================================================================
-- SearcherBuilder (new, default, 15 setters, build)
-- ============================================================================

/-- **Spec theorem for `SearcherBuilder::new`**

Initializes a builder with `defaultSearcherConfig lt` where `lt` is the default
singleton LF terminator (`isDefaultLfTerm env lt`).
Claim: `conditional` on `h_lt` (`LtDefaultLfClause env`). -/
@[step]
theorem SearcherBuilder.new_spec (env : GsEnv) (h_lt : LtDefaultLfClause env) :
    SearcherBuilder.new ⦃ (result : SearcherBuilder) =>
      ∃ lt : LineTerminator,
        isDefaultLfTerm env lt ∧
        result.config = defaultSearcherConfig lt ⦄ := by
  unfold SearcherBuilder.new
  obtain ⟨lt, hlt_eq, hlt_post⟩ := exists_ok_of_spec h_lt
  have hcfg : Config.Insts.CoreDefaultDefault.default ⦃
      (c : Config) => c = defaultSearcherConfig lt ⦄ := by
    unfold Config.Insts.CoreDefaultDefault.default
    have hlt_sp : LineTerminator.Insts.CoreDefaultDefault.default ⦃
        (x : LineTerminator) => x = lt ⦄ := by
      have h' : LineTerminator.Insts.CoreDefaultDefault.default = ok lt := hlt_eq
      rw [h']; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hlt_sp
    intro lt1 hlt1; rw [hlt1]
    apply WP.spec_bind MmapChoice.default_spec
    intro mc hmc; rw [hmc]
    apply WP.spec_bind BinaryDetection.default_spec
    intro bd hbd; rw [hbd]
    exact (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hcfg
  intro c hc; rw [hc]
  exact (WP.spec_ok _).mpr ⟨lt, ⟨hlt_eq, hlt_post.1, hlt_post.2.1⟩, rfl⟩

/-- **Spec theorem for `<SearcherBuilder as Default>::default`**

Initializes the same default singleton LF builder configuration as
`SearcherBuilder::new`.
Claim: `conditional` on `h_lt` (`LtDefaultLfClause env`). -/
@[step]
theorem SearcherBuilder.default_spec (env : GsEnv) (h_lt : LtDefaultLfClause env) :
    sbDefault ⦃ (result : SearcherBuilder) =>
      ∃ lt : LineTerminator,
        isDefaultLfTerm env lt ∧
        result.config = defaultSearcherConfig lt ⦄ := by
  unfold sbDefault SearcherBuilder.Insts.CoreDefaultDefault.default
  exact SearcherBuilder.new_spec env h_lt

/-- **Spec theorem for `SearcherBuilder::line_terminator`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.line_terminator_spec
    (self : SearcherBuilder) (lt : LineTerminator) :
    SearcherBuilder.line_terminator self lt
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with line_term := lt } res back ⦄ := by
  unfold SearcherBuilder.line_terminator searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::invert_match`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.invert_match_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.invert_match self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with invert_match := yes } res back ⦄ := by
  unfold SearcherBuilder.invert_match searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::line_number`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.line_number_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.line_number self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with line_number := yes } res back ⦄ := by
  unfold SearcherBuilder.line_number searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::multi_line`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.multi_line_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.multi_line self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with multi_line := yes } res back ⦄ := by
  unfold SearcherBuilder.multi_line searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::after_context`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.after_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.after_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with after_context := n } res back ⦄ := by
  unfold SearcherBuilder.after_context searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::before_context`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.before_context_spec
    (self : SearcherBuilder) (n : Usize) :
    SearcherBuilder.before_context self n
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with before_context := n } res back ⦄ := by
  unfold SearcherBuilder.before_context searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::passthru`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.passthru_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.passthru self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with passthru := yes } res back ⦄ := by
  unfold SearcherBuilder.passthru searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::heap_limit`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.heap_limit_spec
    (self : SearcherBuilder) (bytes : Option Usize) :
    SearcherBuilder.heap_limit self bytes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with heap_limit := bytes } res back ⦄ := by
  unfold SearcherBuilder.heap_limit searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::memory_map`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.memory_map_spec
    (self : SearcherBuilder) (strategy : MmapChoice) :
    SearcherBuilder.memory_map self strategy
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with mmap := strategy } res back ⦄ := by
  unfold SearcherBuilder.memory_map searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::binary_detection`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.binary_detection_spec
    (self : SearcherBuilder) (det : BinaryDetection) :
    SearcherBuilder.binary_detection self det
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with binary := det } res back ⦄ := by
  unfold SearcherBuilder.binary_detection searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::encoding`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.encoding_spec
    (self : SearcherBuilder) (enc : Option Encoding) :
    SearcherBuilder.encoding self enc
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with encoding := enc } res back ⦄ := by
  unfold SearcherBuilder.encoding searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::bom_sniffing`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.bom_sniffing_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.bom_sniffing self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with bom_sniffing := yes } res back ⦄ := by
  unfold SearcherBuilder.bom_sniffing searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::stop_on_nonmatch`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.stop_on_nonmatch_spec
    (self : SearcherBuilder) (yes : Bool) :
    SearcherBuilder.stop_on_nonmatch self yes
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with stop_on_nonmatch := yes } res back ⦄ := by
  unfold SearcherBuilder.stop_on_nonmatch searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::max_matches`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.max_matches_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_matches self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with max_matches := limit } res back ⦄ := by
  unfold SearcherBuilder.max_matches searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::max_bytes`**
Claim: `exact`. -/
@[step]
theorem SearcherBuilder.max_bytes_spec
    (self : SearcherBuilder) (limit : Option U64) :
    SearcherBuilder.max_bytes self limit
      ⦃ (res : SearcherBuilder) (back : SearcherBuilder → SearcherBuilder) =>
        searcherSetterPost { self.config with max_bytes := limit } res back ⦄ := by
  unfold SearcherBuilder.max_bytes searcherSetterPost Specs.Defs.AeneasCommon.builderSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Spec theorem for `SearcherBuilder::build`**

Builds a `Searcher` establishing `searcherBuiltInvariant env self.config result`:
effective normalized config (`before_context = after_context = 0` when
`passthru = true`), configured `DecodeReaderBytesBuilder` (including
`Option::as_ref` borrowing of `self.config.encoding`), 8 KiB zeroed
`decode_buffer`, `line_buffer`, and empty `multi_line_buffer`.
Claim: `conditional` on `h_deps` (`SearcherBuildDeps env`). -/
@[step]
theorem SearcherBuilder.build_spec (env : GsEnv) (self : SearcherBuilder)
    (h_deps : SearcherBuildDeps env) :
    SearcherBuilder.build self ⦃ (result : Searcher) =>
      searcherBuiltInvariant env self.config result ⦄ := by
  rcases h_deps with ⟨h_dec, h_enc, h_gm, h_core⟩
  unfold SearcherBuilder.build
  apply WP.spec_bind (config_clone_spec env self.config h_enc h_gm h_core)
  intro cfg hcfg; rw [hcfg]
  have hctx : (if self.config.passthru = true then ok (0#usize, 0#usize)
      else ok (self.config.after_context, self.config.before_context)) ⦃
      (p : Usize × Usize) =>
      { self.config with after_context := p.1, before_context := p.2 } =
        effectiveBuiltConfig self.config ∧
      (self.config.passthru = true → p.2 = 0#usize ∧ p.1 = 0#usize) ⦄ := by
    unfold effectiveBuiltConfig
    cases hp : self.config.passthru with
    | true => exact (WP.spec_ok _).mpr ⟨by simp [hp], fun _ => ⟨rfl, rfl⟩⟩
    | false => exact (WP.spec_ok _).mpr ⟨by simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [← hp], fun h => by cases h⟩
  apply WP.spec_bind hctx
  rintro ⟨i, i1⟩ ⟨heff, hpass⟩
  apply WP.spec_bind h_dec.1
  intro db0 hdb0
  apply WP.spec_bind (h_core.2.1 self.config.encoding)
  intro o ho; rw [ho]
  apply WP.spec_bind (h_enc.2 db0 self.config.encoding)
  intro db1 hdb1
  apply WP.spec_bind (h_dec.2 db1 true).1
  rintro ⟨drbb, back1⟩ hdb2
  apply WP.spec_bind (h_dec.2 (back1 drbb) self.config.bom_sniffing).2.1
  rintro ⟨drbb1, back2⟩ hdb3
  apply WP.spec_bind (h_dec.2 (back2 drbb1) true).2.2.1
  rintro ⟨drbb2, back3⟩ hdb4
  apply WP.spec_bind (h_dec.2 (back3 drbb2) self.config.bom_sniffing).2.2.2
  rintro ⟨drbb3, back4⟩ hdb5
  apply WP.spec_bind shl_1_10_spec
  intro i2 hi2
  have hmul : 8#usize * i2 ⦃ (i3 : Usize) => i3.val = 8192 ⦄ := by
    step*
  apply WP.spec_bind hmul
  intro i3 hi3
  have hfe : alloc.vec.from_elem core.clone.CloneU8 0#u8 i3 ⦃
      (v : alloc.vec.Vec U8) => v.val = List.replicate 8192 0#u8 ⦄ := by
    step*
  apply WP.spec_bind hfe
  intro v hv
  apply WP.spec_bind (h_core.2.2.2.2.2.2.1 v)
  intro rc hrc
  apply WP.spec_bind (config_line_buffer_returns env self.config h_gm)
  intro lb hlb
  apply WP.spec_bind (h_core.2.2.2.2.2.2.2.1 lb)
  intro rc1 hrc1
  apply WP.spec_bind (h_core.2.2.2.2.2.2.1 (alloc.vec.Vec.new U8))
  intro rc2 hrc2
  apply (WP.spec_ok _).mpr
  unfold searcherBuiltInvariant
  refine ⟨heff, ?_, ?_, ?_, ⟨lb, hlb, hrc1⟩, ?_⟩
  · intro hp; exact hpass hp
  · rw [hdb5, hdb4, hdb3, hdb2, hdb1, hdb0]
  · rw [hrc.1, hv]
  · rw [hrc2.2]; rfl

-- ============================================================================
-- Searcher constructor, 10 accessors, strategy, and non-RefCell slice search
-- ============================================================================

/-- **Spec theorem for `Searcher::new`**

Builds a default singleton LF `Searcher` (`isDefaultLfTerm env lt`) satisfying
`searcherBuiltInvariant env (defaultSearcherConfig lt) result`.
Claim: `conditional` on `h_deps` (`SearcherBuildDeps env`). -/
@[step]
theorem Searcher.new_spec (env : GsEnv) (h_deps : SearcherBuildDeps env) :
    Searcher.new ⦃ (result : Searcher) =>
      ∃ lt : LineTerminator,
        isDefaultLfTerm env lt ∧
        searcherBuiltInvariant env (defaultSearcherConfig lt) result ⦄ := by
  unfold Searcher.new
  apply WP.spec_bind (SearcherBuilder.new_spec env (gm_to_ltDefault h_deps.2.2.1))
  intro sb hsb
  rcases hsb with ⟨lt, hlt, hcfg⟩
  apply WP.spec_mono (SearcherBuilder.build_spec env sb h_deps)
  intro res hres
  rw [hcfg] at hres
  exact ⟨lt, hlt, hres⟩

/-- **Spec theorem for `Searcher::line_terminator`**
Claim: `exact`. -/
@[step]
theorem Searcher.line_terminator_spec (self : Searcher) :
    Searcher.line_terminator self ⦃ (result : LineTerminator) =>
      result = self.config.line_term ⦄ := by
  unfold Searcher.line_terminator
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::binary_detection`**
Claim: `exact`. -/
@[step]
theorem Searcher.binary_detection_spec (self : Searcher) :
    Searcher.binary_detection self ⦃ (result : BinaryDetection) =>
      result = self.config.binary ⦄ := by
  unfold Searcher.binary_detection
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::invert_match`**
Claim: `exact`. -/
@[step]
theorem Searcher.invert_match_spec (self : Searcher) :
    Searcher.invert_match self ⦃ (result : Bool) =>
      result = self.config.invert_match ⦄ := by
  unfold Searcher.invert_match
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::line_number`**
Claim: `exact`. -/
@[step]
theorem Searcher.line_number_spec (self : Searcher) :
    Searcher.line_number self ⦃ (result : Bool) =>
      result = self.config.line_number ⦄ := by
  unfold Searcher.line_number
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::multi_line`**
Claim: `exact`. -/
@[step]
theorem Searcher.multi_line_spec (self : Searcher) :
    Searcher.multi_line self ⦃ (result : Bool) =>
      result = self.config.multi_line ⦄ := by
  unfold Searcher.multi_line
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::stop_on_nonmatch`**
Claim: `exact`. -/
@[step]
theorem Searcher.stop_on_nonmatch_spec (self : Searcher) :
    Searcher.stop_on_nonmatch self ⦃ (result : Bool) =>
      result = self.config.stop_on_nonmatch ⦄ := by
  unfold Searcher.stop_on_nonmatch
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::max_matches`**
Claim: `exact`. -/
@[step]
theorem Searcher.max_matches_spec (self : Searcher) :
    Searcher.max_matches self ⦃ (result : Option U64) =>
      result = self.config.max_matches ⦄ := by
  unfold Searcher.max_matches
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::after_context`**
Claim: `exact`. -/
@[step]
theorem Searcher.after_context_spec (self : Searcher) :
    Searcher.after_context self ⦃ (result : Usize) =>
      result = self.config.after_context ⦄ := by
  unfold Searcher.after_context
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::before_context`**
Claim: `exact`. -/
@[step]
theorem Searcher.before_context_spec (self : Searcher) :
    Searcher.before_context self ⦃ (result : Usize) =>
      result = self.config.before_context ⦄ := by
  unfold Searcher.before_context
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::passthru`**
Claim: `exact`. -/
@[step]
theorem Searcher.passthru_spec (self : Searcher) :
    Searcher.passthru self ⦃ (result : Bool) =>
      result = self.config.passthru ⦄ := by
  unfold Searcher.passthru
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `Searcher::multi_line_with_matcher`**

Exact decision `multiLineDecision env self.config ltOpt nmbOpt`: returns `true`
iff `self.config.multi_line = true`, the matcher's `line_terminator` does not
equal `self.config.line_term`, and the matcher's `non_matching_bytes` does not
contain `env.ltByte self.config.line_term`. Depends only on matcher metadata.
Claim: `conditional` on `h_meta` (`matcherMetadataWellBehaved`) and `h_lt`
(`LtMetadataClause env`). -/
@[step]
theorem Searcher.multi_line_with_matcher_spec (env : GsEnv) {M C E : Type _}
    (mInst : Matcher M C E) (self : Searcher) (matcher : M)
    (h_meta : matcherMetadataWellBehaved mInst matcher)
    (h_lt : LtMetadataClause env) :
    Searcher.multi_line_with_matcher mInst self matcher ⦃ (result : Bool) =>
      ∃ ltOpt nmbOpt,
        mInst.line_terminator matcher = ok ltOpt ∧
        mInst.non_matching_bytes matcher = ok nmbOpt ∧
        result = multiLineDecision env self.config ltOpt nmbOpt ⦄ := by
  obtain ⟨ltOpt, hlt_eq, _⟩ := exists_ok_of_spec h_meta.1
  obtain ⟨nmbOpt, hnmb_eq, _⟩ := exists_ok_of_spec h_meta.2
  unfold Searcher.multi_line_with_matcher multiLineDecision
  apply WP.spec_bind (Searcher.multi_line_spec self)
  intro b hb; rw [hb]
  cases hml : self.config.multi_line with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact (WP.spec_ok _).mpr ⟨ltOpt, nmbOpt, hlt_eq, hnmb_eq, rfl⟩
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    have hlt_sp : mInst.line_terminator matcher ⦃ (o : Option LineTerminator) => o = ltOpt ⦄ := by
      rw [hlt_eq]; exact (WP.spec_ok _).mpr rfl
    have hnmb_sp : mInst.non_matching_bytes matcher ⦃ (o1 : Option ByteSet) => o1 = nmbOpt ⦄ := by
      rw [hnmb_eq]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hlt_sp
    intro o ho; rw [ho]
    cases hlt_c : ltOpt with
    | none =>
      apply WP.spec_bind hnmb_sp
      intro o1 ho1; rw [ho1]
      cases hnmb_c : nmbOpt with
      | none => exact (WP.spec_ok _).mpr ⟨none, none, by rw [← hlt_c]; exact hlt_eq, by rw [← hnmb_c]; exact hnmb_eq, rfl⟩
      | some bs =>
        apply WP.spec_bind (Searcher.line_terminator_spec self)
        intro lt0 hlt0; rw [hlt0]
        apply WP.spec_bind (h_lt.1 self.config.line_term).1
        intro i hi; rw [hi]
        apply WP.spec_bind (h_lt.2.2.2 bs (env.ltByte self.config.line_term))
        intro bc hbc; rw [hbc]
        cases hbn : env.bsContains bs (env.ltByte self.config.line_term) <;>
          exact (WP.spec_ok _).mpr ⟨none, some bs, by rw [← hlt_c]; exact hlt_eq, by rw [← hnmb_c]; exact hnmb_eq, by simp [hbn]⟩
    | some mlt =>
      apply WP.spec_bind (Searcher.line_terminator_spec self)
      intro lt0 hlt0; rw [hlt0]
      apply WP.spec_bind (h_lt.2.1 mlt self.config.line_term)
      intro beq hbeq; rw [hbeq]
      cases hdec : decide (mlt = self.config.line_term) with
      | true =>
        exact (WP.spec_ok _).mpr ⟨some mlt, nmbOpt, by rw [← hlt_c]; exact hlt_eq, hnmb_eq, by simp [hdec]⟩
      | false =>
        apply WP.spec_bind hnmb_sp
        intro o1 ho1; rw [ho1]
        cases hnmb_c : nmbOpt with
        | none =>
          exact (WP.spec_ok _).mpr ⟨some mlt, none, by rw [← hlt_c]; exact hlt_eq, by rw [← hnmb_c]; exact hnmb_eq, by simp [hdec]⟩
        | some bs =>
          apply WP.spec_bind (h_lt.1 self.config.line_term).1
          intro i hi; rw [hi]
          apply WP.spec_bind (h_lt.2.2.2 bs (env.ltByte self.config.line_term))
          intro bc hbc; rw [hbc]
          cases hbn : env.bsContains bs (env.ltByte self.config.line_term) <;>
            exact (WP.spec_ok _).mpr ⟨some mlt, some bs, by rw [← hlt_c]; exact hlt_eq, by rw [← hnmb_c]; exact hnmb_eq, by simp [hdec, hbn]⟩

/-- **Configuration-rejection spec for `Searcher::search_slice`**

Whenever `checkConfigOutcome self.config ltOpt = Err cerr` (either
`SearchUnavailable` for `heap_limit = some 0 ∧ mmap = Never`, or
`MismatchedLineTerminators` for an unequal matcher terminator), `search_slice`
immediately maps `cerr` via `SinkError::error_config`, returning `(.Err e, self)`
with an empty sink event trace (`events = []`, zero sink callbacks invoked).
Claim: `conditional` on `h_lt`, `h_cerr`, `h_err_cfg`, `h_core`, `h_lt_meta`,
and `h_shared`. -/
@[step]
theorem Searcher.search_slice_config_err_spec (env : GsEnv) {M S C ME SE : Type _}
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
          sinkReplayValid sInst self write_to [] res ⦄ := by
  sorry

/-- **Direct non-transcoding `SliceByLine` spec for `Searcher::search_slice`**

When `checkConfigOutcome` succeeds, `noTranscodingRequired self.config slice.val`
holds (no configured encoding and no UTF-8/UTF-16 BOM when `bom_sniffing = true`),
and `multiLineDecision env self.config ltOpt nmbOpt = false`, `search_slice`
executes direct line-by-line search on `slice` without `RefCell` interior
mutation, preserving `self` and producing an independent ordered event trace
`evs` (`validDirectSearchTrace` + `sinkReplayValid`):
- begins with `begin`, emits only valid single-line non-empty producer events
  (`validSinkMatchFor`, `validSinkContextFor`), respects `max_matches` and early
  sink stop (emitting `finish` immediately on `Ok false` with no subsequent
  events), and on matcher or sink error returns `Err e` without `finish`
  (converting matcher errors via `mInst.corefmtDisplayInst`).

Documented upstream Rust behaviors:
- Direct non-transcoding slice dispatch passes `slice` verbatim without
  applying `self.config.max_bytes`.
- `BinaryDetection::Convert` records binary byte offsets and notifies
  `Sink::binary_data` on whole-slice searches.
Claim: `conditional` on `h_lt`, `h_nmb`, `h_cfg`, `h_no_tc`, `h_no_ml`, `h_m`,
`h_s`, and `h_deps`. -/
@[step]
theorem Searcher.search_slice_by_line_spec (env : GsEnv) {M S C ME SE : Type _}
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
          sinkReplayValid sInst self write_to evs res ⦄ := by
  sorry

end grep_searcher.searcher
