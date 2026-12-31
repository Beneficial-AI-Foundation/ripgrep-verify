import Aeneas
import Ripgrep.Extraction.GrepPrinter.GrepPrinter
import Specs.Defs.GrepPrinter

/-!
# Proof Stubs for `grep_printer::hyperlink`

Stage 2 specification statements for `HyperlinkEnvironment`, `HyperlinkFormat`, `HyperlinkConfig`,
`HyperlinkAlias`, `parse_hyperlink_format`, `hyperlink_aliases`, `Interpolator::new`,
`HyperlinkFormat::fmt`, and `HyperlinkFormatError::fmt`.

## Source Behavior & Coverage Notes

- `hyperlink_aliases` (`opaque-076-grep_printer-hyperlink-hyperlink_aliases`) and
  `find_alias_format` (`opaque-077-grep_printer-hyperlink-find_alias_format`) bridge directly
  to the extracted `hyperlink.aliases.HYPERLINK_PATTERN_ALIASES` table (whose 12 sorted Unix
  entries are verified by `extracted_hyperlink_pattern_aliases`).
- `HyperlinkFormat::fmt` and `HyperlinkFormatError::fmt` (`Display`) are specified under
  Aeneas's erased `core.fmt.Formatter` stub (`printerAeneasFmtStubPost`), with explicit
  `String.from_utf8_lossy` capacity and `format_alias_names` (`opaque-078`) premises.
- Joint returning witness: `grepPrinter_master_joint_witness`.
-/

namespace Proofs.GrepPrinter.Hyperlink

open Aeneas Aeneas.Std Result alloc.vec
open Specs.Utf8
open grep_printer grep_printer.hyperlink
open Specs.Defs.GrepPrinter

/-- `opaque-passthrough` (conditional): `HyperlinkEnvironment::default` invokes opaque
`Option::default` once under `GrepPrinterCoreContract` and installs the `none` result in both
`host` and `wsl_prefix`. -/
@[step]
theorem HyperlinkEnvironment.default_spec (hCore : GrepPrinterCoreContract) :
    hEnvDefault ⦃ (e : HyperlinkEnvironment) =>
      e.host = none ∧ e.wsl_prefix = none ⦄ := by
  unfold hEnvDefault hyperlink.HyperlinkEnvironment.Insts.CoreDefaultDefault.default
  step with hCore.1 as ⟨o, ho⟩
  agrind

/-- Conditional specification for `HyperlinkEnvironment::new` (delegates to `default`). -/
@[step]
theorem HyperlinkEnvironment.new_spec (hCore : GrepPrinterCoreContract) :
    hyperlink.HyperlinkEnvironment.new ⦃ (e : HyperlinkEnvironment) =>
      e.host = none ∧ e.wsl_prefix = none ⦄ := by
  unfold hyperlink.HyperlinkEnvironment.new
  exact HyperlinkEnvironment.default_spec hCore

@[step]
theorem HyperlinkEnvironment.host_spec
    (self : HyperlinkEnvironment) (host : Option String) :
    HyperlinkEnvironment.impl.host self host
      ⦃ ((out, back) : HyperlinkEnvironment × (HyperlinkEnvironment → HyperlinkEnvironment)) =>
        out = { self with host := host } ∧ ∀ (e' : HyperlinkEnvironment), back e' = e' ⦄ := by
  unfold HyperlinkEnvironment.impl.host
  simp

@[step]
theorem HyperlinkEnvironment.wsl_prefix_spec
    (self : HyperlinkEnvironment) (prefix_ : Option String) :
    HyperlinkEnvironment.impl.wsl_prefix self prefix_
      ⦃ ((out, back) : HyperlinkEnvironment × (HyperlinkEnvironment → HyperlinkEnvironment)) =>
        out = { self with wsl_prefix := prefix_ } ∧
        ∀ (e' : HyperlinkEnvironment), back e' = e' ⦄ := by
  unfold HyperlinkEnvironment.impl.wsl_prefix
  simp

/-- Conditional specification for `HyperlinkFormat::default`: `parts = []` (via `Vec::default` in
`GrepPrinterAllocContract`) and `is_line_dependent = false`. -/
@[step]
theorem HyperlinkFormat.default_spec (hAlloc : GrepPrinterAllocContract) :
    hFormatDefault ⦃ (f : HyperlinkFormat) =>
      f.parts.val = [] ∧ f.is_line_dependent = false ⦄ := by
  unfold hFormatDefault hyperlink.HyperlinkFormat.Insts.CoreDefaultDefault.default
  step with hAlloc.1 as ⟨v, hv⟩
  simp [core.default.DefaultBool.default, hv]

/-- Conditional specification for `HyperlinkFormat::empty` (delegates to `default`). -/
@[step]
theorem HyperlinkFormat.empty_spec (hAlloc : GrepPrinterAllocContract) :
    hyperlink.HyperlinkFormat.empty ⦃ (f : HyperlinkFormat) =>
      f.parts.val = [] ∧ f.is_line_dependent = false ⦄ := by
  unfold hyperlink.HyperlinkFormat.empty
  exact HyperlinkFormat.default_spec hAlloc

@[step]
theorem HyperlinkFormat.is_empty_spec (self : HyperlinkFormat) :
    HyperlinkFormat.is_empty self ⦃ (b : Bool) => b = List.isEmpty self.parts.val ⦄ := by
  unfold HyperlinkFormat.is_empty
  step as ⟨b, hb⟩
  cases h : self.parts.val
  · have hlen : self.parts.length = 0 := by simp [alloc.vec.Vec.length, h]
    have hbt : b = true := Eq.mpr hb hlen
    simp [hbt]
  · have hlen : self.parts.length ≠ 0 := by simp [alloc.vec.Vec.length, h]
    have hbf : b = false := by
      cases hbval : b
      · rfl
      · exact absurd (Eq.mp hb hbval) hlen
    simp [hbf]

/-- `opaque-passthrough` (conditional): `HyperlinkConfig::new` wraps `{ env, format }` via opaque
`Arc::new` under `ArcOpsContract arcVal` (translated logic: struct construction only).
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem HyperlinkConfig.new_spec
    (env : HyperlinkEnvironment) (fmt : HyperlinkFormat)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal) :
    hyperlink.HyperlinkConfig.new env fmt ⦃ (cfg : HyperlinkConfig) =>
      arcVal cfg = { env := env, format := fmt } ⦄ := by
  unfold hyperlink.HyperlinkConfig.new
  step with hArc.1 { env := env, format := fmt }
  agrind

/-- `opaque-passthrough` (conditional): `HyperlinkConfig::default` delegates directly to opaque
`Arc::default` on `HyperlinkConfigInner::default` under `ArcOpsContract arcVal`,
`GrepPrinterCoreContract`, and `GrepPrinterAllocContract`, producing a disabled config. -/
@[step]
theorem HyperlinkConfig.default_spec
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    hConfigDefault ⦃ (cfg : HyperlinkConfig) =>
      IsDisabledHyperlinkConfig arcVal cfg ⦄ := by
  unfold hConfigDefault hyperlink.HyperlinkConfig.Insts.CoreDefaultDefault.default
    IsDisabledHyperlinkConfig
  have hinner_def :
      hyperlink.HyperlinkConfigInner.Insts.CoreDefaultDefault.default
        ⦃ (hci : HyperlinkConfigInner) =>
          hci.env.host = none ∧ hci.env.wsl_prefix = none ∧
          hci.format.parts.val = [] ∧ hci.format.is_line_dependent = false ⦄ := by
    unfold hyperlink.HyperlinkConfigInner.Insts.CoreDefaultDefault.default
    step with HyperlinkEnvironment.default_spec hCore as ⟨he, hhe⟩
    step with HyperlinkFormat.default_spec hAlloc as ⟨hf, hhf⟩
    agrind
  have hex : ∃ (x : HyperlinkConfigInner),
      hyperlink.HyperlinkConfigInner.Insts.CoreDefaultDefault.default ⦃ (y : HyperlinkConfigInner) => y = x ⦄ ∧
      x.env.host = none ∧ x.env.wsl_prefix = none ∧
      x.format.parts.val = [] ∧ x.format.is_line_dependent = false := by
    cases hm : hyperlink.HyperlinkConfigInner.Insts.CoreDefaultDefault.default
    · rename_i x
      have hx : x.env.host = none ∧ x.env.wsl_prefix = none ∧
          x.format.parts.val = [] ∧ x.format.is_line_dependent = false := by
        simpa [hm, WP.spec_ok] using hinner_def
      exact ⟨x, by simp, hx⟩
    · simp [hm, WP.spec_vis] at hinner_def
    · simp [hm, WP.spec_div] at hinner_def
  rcases hex with ⟨x, hxeq, hxpost⟩
  step with hArc.2.2.2.1 hyperlink.HyperlinkConfigInner.Insts.CoreDefaultDefault x hxeq as ⟨a, ha⟩
  agrind

/-- `opaque-passthrough` (conditional): `HyperlinkConfig::clone` delegates to opaque `Arc::clone`
under `ArcOpsContract arcVal`. -/
@[step]
theorem HyperlinkConfig.clone_spec
    (self : HyperlinkConfig)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal) :
    hConfigClone self ⦃ (cfg : HyperlinkConfig) =>
      arcVal cfg = arcVal self ⦄ := by
  unfold hConfigClone hyperlink.HyperlinkConfig.Insts.CoreCloneClone.clone
  step with hArc.2.1 self
  agrind

/-- `opaque-passthrough` (conditional): `HyperlinkFormat::into_config` delegates directly to
`HyperlinkConfig::new` (wrapping `{ env, format }` via opaque `Arc::new`). -/
@[step]
theorem HyperlinkFormat.into_config_spec
    (self : HyperlinkFormat) (env : HyperlinkEnvironment)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (hArc : ArcOpsContract arcVal) :
    hyperlink.HyperlinkFormat.into_config self env ⦃ (cfg : HyperlinkConfig) =>
      arcVal cfg = { env := env, format := self } ⦄ := by
  unfold hyperlink.HyperlinkFormat.into_config
  exact HyperlinkConfig.new_spec env self arcVal hArc

/-- Conditional specification for `Interpolator::new`: clones `config` via `Arc::clone` and
allocates an empty scratch buffer inside `RefCell::new`. -/
@[step]
theorem Interpolator.new_spec
    (config : HyperlinkConfig)
    (arcVal : PrinterArc HyperlinkConfigInner → HyperlinkConfigInner)
    (bufVal : PrinterRefCell (alloc.vec.Vec Std.U8) → alloc.vec.Vec Std.U8)
    (hArc : ArcOpsContract arcVal)
    (hRc : RefCellOpsContract bufVal) :
    hyperlink.Interpolator.new config ⦃ (it : hyperlink.Interpolator) =>
      arcVal it.config = arcVal config ∧ (bufVal it.buf).val = [] ⦄ := by
  rcases hRc with ⟨refVal, hRcM⟩
  unfold hyperlink.Interpolator.new
  step with HyperlinkConfig.clone_spec config arcVal hArc as ⟨hc, hhc⟩
  step with hRcM.1 (alloc.vec.Vec.new Std.U8) as ⟨rc, hrc⟩
  agrind

private theorem spec_bind_ok_unit {α β : Type} (x : α) (k : α → Result β) (P : β → Prop)
    (h : k x ⦃ P ⦄) : (do let a ← ok x; k a) ⦃ P ⦄ := by
  apply WP.spec_bind (by simp : ok x ⦃ a => a = x ⦄)
  intro a ha
  subst ha
  exact h

private theorem decodeUtf8Chars_to_stringUtf8Bytes_aux :
    ∀ (n : Nat) (bs : List Std.U8) (cs : List Char),
      bs.length ≤ n → decodeUtf8Chars.go n bs = some cs →
      bs = cs.flatMap charUtf8Bytes
  | 0, bs, cs, hlen, hgo => by
    cases bs
    · simp [decodeUtf8Chars.go] at hgo
      subst hgo; rfl
    · exact absurd hlen (Nat.not_succ_le_zero _)
  | n + 1, bs, cs, hlen, hgo => by
    cases bs
    · simp [decodeUtf8Chars.go] at hgo
      subst hgo; rfl
    · rename_i b rest
      simp only [decodeUtf8Chars.go] at hgo
      cases hdec : decodeUtf8HeadChar (b :: rest)
      · simp only [hdec] at hgo; cases hgo
      · rename_i p
        rcases p with ⟨c, k⟩
        simp only [hdec] at hgo
        have hspec := decodeUtf8HeadChar_spec (b :: rest) c k hdec
        cases htail : decodeUtf8Chars.go n ((b :: rest).drop k)
        · simp only [htail] at hgo; cases hgo
        · rename_i cs'
          simp only [htail] at hgo
          injection hgo with hcs
          subst hcs
          have hdl : ((b :: rest).drop k).length ≤ n := by
            simp only [List.length_drop, List.length_cons] at hlen ⊢
            have := hspec.1
            scalar_tac
          have ih := decodeUtf8Chars_to_stringUtf8Bytes_aux n ((b :: rest).drop k) cs' hdl htail
          rw [List.flatMap_cons, hspec.2.2, ← ih, List.take_append_drop]

private theorem decodeUtf8Chars_to_stringUtf8Bytes (bs : List Std.U8) (cs : List Char)
    (h : decodeUtf8Chars bs = some cs) :
    bs = stringUtf8Bytes (String.ofList cs) := by
  have h1 := decodeUtf8Chars_to_stringUtf8Bytes_aux bs.length bs cs (Nat.le_refl _) h
  simpa [stringUtf8Bytes] using h1

private theorem isize_max_lt_usize_max : Isize.max.toNat < Usize.max := by
  cases System.Platform.numBits_eq
  · rename_i h32
    have h1 : Isize.max = 2147483647 := by
      simp [Isize.max, Isize.numBits, h32]
    have h2 : Usize.max = 4294967295 := by
      simp [Usize.max, Usize.numBits, h32]
    rw [h1, h2]
    decide
  · rename_i h64
    have h1 : Isize.max = 9223372036854775807 := by
      simp [Isize.max, Isize.numBits, h64]
    have h2 : Usize.max = 18446744073709551615 := by
      simp [Usize.max, Usize.numBits, h64]
    rw [h1, h2]
    decide

private theorem charUtf8Bytes_bounds (c : Char) :
    1 ≤ (charUtf8Bytes c).length ∧ (charUtf8Bytes c).length ≤ 4 := by
  have hle : c.toNat ≤ 0x10FFFF := by
    have hv := c.valid
    change c.val.toNat ≤ 0x10FFFF
    cases hv
    · rename_i h1
      scalar_tac
    · rename_i h2
      scalar_tac
  unfold charUtf8Bytes
  by_cases h1 : c.toNat ≤ 0x7F
  · simp [h1]
  · by_cases h2 : c.toNat ≤ 0x7FF
    · simp [h1, h2]
    · by_cases h3 : c.toNat ≤ 0xFFFF
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, hle]

private def partsByteCost : List HyperlinkPartModel → Nat
  | [] => 0
  | .text bs :: rest => bs.length + partsByteCost rest
  | _ :: rest => 1 + partsByteCost rest

private theorem partsByteCost_append (xs ys : List HyperlinkPartModel) :
    partsByteCost (xs ++ ys) = partsByteCost xs + partsByteCost ys := by
  induction xs
  · simp [partsByteCost]
  · rename_i x rest ih
    cases x
    · simp only [List.cons_append, partsByteCost, ih]; scalar_tac
    · simp only [List.cons_append, partsByteCost, ih]; scalar_tac
    · simp only [List.cons_append, partsByteCost, ih]; scalar_tac
    · simp only [List.cons_append, partsByteCost, ih]; scalar_tac
    · simp only [List.cons_append, partsByteCost, ih]; scalar_tac
    · simp only [List.cons_append, partsByteCost, ih]; scalar_tac

private theorem partsByteCost_reverse (xs : List HyperlinkPartModel) :
    partsByteCost xs.reverse = partsByteCost xs := by
  induction xs
  · simp [partsByteCost]
  · rename_i x rest ih
    rw [List.reverse_cons, partsByteCost_append, ih]
    cases x
    · simp only [partsByteCost]; scalar_tac
    · simp only [partsByteCost]; scalar_tac
    · simp only [partsByteCost]; scalar_tac
    · simp only [partsByteCost]; scalar_tac
    · simp only [partsByteCost]; scalar_tac
    · simp only [partsByteCost]; scalar_tac

private theorem parts_length_le_cost (ms : List HyperlinkPartModel)
    (hne : ∀ bs, HyperlinkPartModel.text bs ∈ ms → 1 ≤ bs.length) :
    ms.length ≤ partsByteCost ms := by
  induction ms
  · simp [partsByteCost]
  · rename_i x rest ih
    have ih' := ih (fun bs hm => hne bs (List.mem_cons_of_mem x hm))
    cases x
    · rename_i bs
      have h1 := hne bs (List.mem_cons_self ..)
      simp only [List.length_cons, partsByteCost]
      scalar_tac
    · simp only [List.length_cons, partsByteCost]; scalar_tac
    · simp only [List.length_cons, partsByteCost]; scalar_tac
    · simp only [List.length_cons, partsByteCost]; scalar_tac
    · simp only [List.length_cons, partsByteCost]; scalar_tac
    · simp only [List.length_cons, partsByteCost]; scalar_tac

private theorem parts_text_le_cost (ms : List HyperlinkPartModel) (bs : List Std.U8)
    (hmem : HyperlinkPartModel.text bs ∈ ms) : bs.length ≤ partsByteCost ms := by
  induction ms
  · cases hmem
  · rename_i x rest ih
    cases hmem
    · simp only [partsByteCost]; scalar_tac
    · rename_i htail
      have ih' := ih htail
      cases x
      · simp only [partsByteCost]; scalar_tac
      · simp only [partsByteCost]; scalar_tac
      · simp only [partsByteCost]; scalar_tac
      · simp only [partsByteCost]; scalar_tac
      · simp only [partsByteCost]; scalar_tac
      · simp only [partsByteCost]; scalar_tac

private theorem appendHyperlinkChar_cost (ms : List HyperlinkPartModel) (ch : Char) :
    partsByteCost (appendHyperlinkChar ms ch) = partsByteCost ms + (charUtf8Bytes ch).length := by
  unfold appendHyperlinkChar
  cases hrev : ms.reverse
  · have hms : ms = [] := List.reverse_eq_nil_iff.mp hrev
    subst hms
    simp [partsByteCost]
  · rename_i last revTail
    have hms : ms = revTail.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    cases last
    · rename_i prev
      rw [hms, partsByteCost_append, partsByteCost_append]
      simp only [partsByteCost, List.length_append]
      scalar_tac
    · rw [partsByteCost_append]; simp only [partsByteCost]; scalar_tac
    · rw [partsByteCost_append]; simp only [partsByteCost]; scalar_tac
    · rw [partsByteCost_append]; simp only [partsByteCost]; scalar_tac
    · rw [partsByteCost_append]; simp only [partsByteCost]; scalar_tac
    · rw [partsByteCost_append]; simp only [partsByteCost]; scalar_tac

private theorem appendHyperlinkChar_nonempty (ms : List HyperlinkPartModel) (ch : Char)
    (hne : ∀ bs, HyperlinkPartModel.text bs ∈ ms → 1 ≤ bs.length) :
    ∀ bs, HyperlinkPartModel.text bs ∈ appendHyperlinkChar ms ch → 1 ≤ bs.length := by
  have hch := (charUtf8Bytes_bounds ch).1
  intro bs hmem
  unfold appendHyperlinkChar at hmem
  cases hrev : ms.reverse
  · simp only [hrev] at hmem
    rcases List.mem_append.mp hmem with hm1 | hm2
    · exact hne bs hm1
    · simp only [List.mem_singleton, HyperlinkPartModel.text.injEq] at hm2
      rw [hm2]; exact hch
  · rename_i last revTail
    simp only [hrev] at hmem
    have hms : ms = revTail.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    cases last
    · rename_i prev
      rcases List.mem_append.mp hmem with hm1 | hm2
      · exact hne bs (by rw [hms]; exact List.mem_append_left _ hm1)
      · simp only [List.mem_singleton, HyperlinkPartModel.text.injEq] at hm2
        rw [hm2, List.length_append]
        scalar_tac
    · rcases List.mem_append.mp hmem with hm1 | hm2
      · exact hne bs hm1
      · simp only [List.mem_singleton, HyperlinkPartModel.text.injEq] at hm2
        rw [hm2]; exact hch
    · rcases List.mem_append.mp hmem with hm1 | hm2
      · exact hne bs hm1
      · simp only [List.mem_singleton, HyperlinkPartModel.text.injEq] at hm2
        rw [hm2]; exact hch
    · rcases List.mem_append.mp hmem with hm1 | hm2
      · exact hne bs hm1
      · simp only [List.mem_singleton, HyperlinkPartModel.text.injEq] at hm2
        rw [hm2]; exact hch
    · rcases List.mem_append.mp hmem with hm1 | hm2
      · exact hne bs hm1
      · simp only [List.mem_singleton, HyperlinkPartModel.text.injEq] at hm2
        rw [hm2]; exact hch
    · rcases List.mem_append.mp hmem with hm1 | hm2
      · exact hne bs hm1
      · simp only [List.mem_singleton, HyperlinkPartModel.text.injEq] at hm2
        rw [hm2]; exact hch

private theorem vec_extend_from_slice_u8_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (hle : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      ⦃ (v' : alloc.vec.Vec Std.U8) => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hle, ↓reduceDIte]
  step with List.clone_spec (l := s.val) (fun (_ : Std.U8) _ => rfl) as ⟨cl, hcl⟩
  simp [hcl]

private theorem vec_u8_clone_spec (v : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v
      ⦃ (v' : alloc.vec.Vec Std.U8) => v'.val = v.val ⦄ := by
  unfold alloc.vec.CloneVec.clone Slice.clone
  step with List.clone_spec (l := v.slice.val) (fun (_ : Std.U8) _ => rfl) as ⟨cl, hcl⟩
  simp [hcl]

private theorem part_clone_spec (p : hyperlink.Part) :
    hyperlink.Part.Insts.CoreCloneClone.clone p
      ⦃ (p' : hyperlink.Part) =>
        match p, p' with
        | .Text v, .Text v' => v'.val = v.val
        | _, _ => p' = p ⦄ := by
  unfold hyperlink.Part.Insts.CoreCloneClone.clone
  cases p
  · rename_i v
    step with vec_u8_clone_spec v as ⟨v', hv'⟩
    exact hv'
  · simp
  · simp
  · simp
  · simp
  · simp

private theorem part_clone_preserves_model (p : hyperlink.Part) (m : HyperlinkPartModel)
    (hpm : partMatchesModel p m) :
    hyperlink.Part.Insts.CoreCloneClone.clone p
      ⦃ (p' : hyperlink.Part) => partMatchesModel p' m ⦄ := by
  step with part_clone_spec p as ⟨p', hp'⟩
  cases p
  · cases p'
    · cases m <;> simp [partMatchesModel] at hpm ⊢
      rw [hp', hpm]
    · cases hp'
    · cases hp'
    · cases hp'
    · cases hp'
    · cases hp'
  · subst hp'; exact hpm
  · subst hp'; exact hpm
  · subst hp'; exact hpm
  · subst hp'; exact hpm
  · subst hp'; exact hpm

private theorem mapM_with_length_preserves_model
    (ps : List hyperlink.Part) (ms : List HyperlinkPartModel)
    (hmatch : partsMatchModel ps ms) :
    List.mapM_with_length hyperlink.Part.Insts.CoreCloneClone.clone ps
      ⦃ (ys : { l : List hyperlink.Part // l.length = ps.length }) =>
        partsMatchModel ys.val ms ⦄ := by
  induction hmatch
  · simp [List.mapM_with_length, pure, partsMatchModel]
  · rename_i p m ps' ms' hpm _ ih
    unfold List.mapM_with_length
    step with ih as ⟨ys', hys'⟩
    step with part_clone_preserves_model p m hpm as ⟨p', hp'⟩
    exact List.Forall₂.cons hp' hys'

private theorem listN_fromList_toList {α : Type _} (xs : List α) :
    (Data.ListN.ListN.fromList xs).toList = xs := by
  induction xs
  · rfl
  · rename_i a rest ih
    simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

private theorem vec_part_clone_spec (v : alloc.vec.Vec hyperlink.Part)
    (ms : List HyperlinkPartModel) (hmatch : partsMatchModel v.val ms) :
    alloc.vec.CloneVec.clone hyperlink.Part.Insts.CoreCloneClone v
      ⦃ (v' : alloc.vec.Vec hyperlink.Part) => partsMatchModel v'.val ms ⦄ := by
  unfold alloc.vec.CloneVec.clone Slice.clone List.clone
  step with mapM_with_length_preserves_model v.slice.val ms hmatch as ⟨cl, hcl⟩
  simpa [alloc.vec.Vec.val, Slice.from, Slice.val, listN_fromList_toList] using hcl

private theorem part_eq_nonText_spec
    (target p : hyperlink.Part) (tm m : HyperlinkPartModel)
    (ht : partMatchesModel target tm)
    (hp : partMatchesModel p m)
    (hnt : ∀ v, target ≠ hyperlink.Part.Text v) :
    hyperlink.Part.Insts.CoreCmpPartialEqPart.eq target p
      ⦃ (b : Bool) => b = decide (m = tm) ⦄ := by
  unfold hyperlink.Part.Insts.CoreCmpPartialEqPart.eq
  cases target
  · rename_i v; exact absurd rfl (hnt v)
  · cases tm <;> simp [partMatchesModel] at ht
    cases p <;> cases m <;> simp [partMatchesModel, hyperlink.Part.read_discriminant] at hp ⊢
  · cases tm <;> simp [partMatchesModel] at ht
    cases p <;> cases m <;> simp [partMatchesModel, hyperlink.Part.read_discriminant] at hp ⊢
  · cases tm <;> simp [partMatchesModel] at ht
    cases p <;> cases m <;> simp [partMatchesModel, hyperlink.Part.read_discriminant] at hp ⊢
  · cases tm <;> simp [partMatchesModel] at ht
    cases p <;> cases m <;> simp [partMatchesModel, hyperlink.Part.read_discriminant] at hp ⊢
  · cases tm <;> simp [partMatchesModel] at ht
    cases p <;> cases m <;> simp [partMatchesModel, hyperlink.Part.read_discriminant] at hp ⊢

private theorem list_anyM_part_spec
    (ps : List hyperlink.Part) (ms : List HyperlinkPartModel)
    (hmatch : partsMatchModel ps ms)
    (target : hyperlink.Part) (tm : HyperlinkPartModel)
    (ht : partMatchesModel target tm)
    (hnt : ∀ v, target ≠ hyperlink.Part.Text v) :
    List.anyM (hyperlink.Part.Insts.CoreCmpPartialEqPart.eq target) ps
      ⦃ (b : Bool) => b = ms.contains tm ⦄ := by
  induction hmatch
  · simp [List.anyM, pure]
  · rename_i p m ps' ms' hpm _ ih
    unfold List.anyM
    step with part_eq_nonText_spec target p tm m ht hpm hnt as ⟨b, hb⟩
    subst hb
    by_cases hmeq : m = tm
    · subst hmeq
      simp
    · simp only [hmeq, decide_false]
      step with ih as ⟨b2, hb2⟩
      simp [hb2, Ne.symm hmeq]

private theorem slice_contains_part_spec
    (s : Slice hyperlink.Part) (ms : List HyperlinkPartModel)
    (hmatch : partsMatchModel s.val ms)
    (target : hyperlink.Part) (tm : HyperlinkPartModel)
    (ht : partMatchesModel target tm)
    (hnt : ∀ v, target ≠ hyperlink.Part.Text v) :
    core.slice.Slice.contains hyperlink.Part.Insts.CoreCmpPartialEqPart s target
      ⦃ (b : Bool) => b = ms.contains tm ⦄ := by
  unfold core.slice.Slice.contains
  exact list_anyM_part_spec s.val ms hmatch target tm ht hnt

private theorem find_colon_spec (bytes : Slice Std.U8) :
    hyperlink.find_colon bytes
      ⦃ (o : Option Std.Usize) =>
        match o, Specs.External.findByteIdx 58#u8 bytes.val with
        | none, none => True
        | some u, some k => u.val = k ∧ k < bytes.val.length
        | _, _ => False ⦄ := by
  unfold hyperlink.find_colon hyperlink.find_colon_loop
  apply loop.spec_decr_nat
    (measure := fun i => bytes.val.length - i.val)
    (inv := fun i =>
      i.val ≤ bytes.val.length ∧
      ∀ j, j < i.val → bytes.val[j]! ≠ 58#u8)
  · intro i hInv
    rcases hInv with ⟨hle, hprev⟩
    unfold hyperlink.find_colon_loop.body
    by_cases hlt : i < Slice.len bytes
    · simp only [hlt, ↓reduceIte]
      have hlt_val : i.val < bytes.val.length := by
        simpa [Slice.len, Slice.length] using hlt
      step as ⟨b, hb⟩
      by_cases heq : b = 58#u8
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        have hidx : bytes.val[i.val]! = 58#u8 := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_val]
          simpa [heq] using hb.symm
        have hfind : Specs.External.findByteIdx 58#u8 bytes.val = some i.val :=
          (Specs.External.findByteIdx_some_iff 58#u8 bytes.val i.val).mpr
            ⟨hlt_val, hidx, hprev⟩
        simp [hfind, hlt_val]
      · simp only [heq, ↓reduceIte]
        have hmax : i.val + 1 ≤ Usize.max := by
          have := bytes.property
          scalar_tac
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprev j hji
        · have hjeq : j = i.val := by scalar_tac
          subst hjeq
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_val]
          simpa [hb] using heq
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : bytes.val.length ≤ i.val := by
        simp only [Slice.len] at hlt
        scalar_tac
      have hnone : Specs.External.findByteIdx 58#u8 bytes.val = none :=
        (Specs.External.findByteIdx_none_iff 58#u8 bytes.val).mpr
          (fun j hj => hprev j (by scalar_tac))
      simp [hnone]
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem is_valid_scheme_byte_match (b : Std.U8) :
    (match b with
     | 43#uscalar => ok true
     | 45#uscalar => ok true
     | 46#uscalar => ok true
     | _ => ok false) =
    ok (b == 43#u8 || b == 45#u8 || b == 46#u8) := by
  have h1 : ∀ x : BitVec 8,
      (match (⟨x⟩ : Std.U8) with
       | 43#uscalar => true
       | 45#uscalar => true
       | 46#uscalar => true
       | _ => false) =
      ((⟨x⟩ : Std.U8) == 43#u8 || (⟨x⟩ : Std.U8) == 45#u8 || (⟨x⟩ : Std.U8) == 46#u8) := by
    decide +kernel
  rcases b with ⟨bv⟩
  have h := h1 bv
  rw [← h]
  split <;> simp [*]

private theorem is_valid_scheme_byte_branch (b : Std.U8) :
    (if 48#u8 ≤ b then
      if b ≤ 57#u8 then ok true
      else if 65#u8 ≤ b then
        if b ≤ 90#u8 then ok true
        else if 97#u8 ≤ b then
          if b ≤ 122#u8 then ok true
          else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false
        else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false
      else if 97#u8 ≤ b then
        if b ≤ 122#u8 then ok true
        else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false
      else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false
    else if 65#u8 ≤ b then
      if b ≤ 90#u8 then ok true
      else if 97#u8 ≤ b then
        if b ≤ 122#u8 then ok true
        else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false
      else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false
    else if 97#u8 ≤ b then
      if b ≤ 122#u8 then ok true
      else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false
    else match b with | 43#uscalar => ok true | 45#uscalar => ok true | 46#uscalar => ok true | _ => ok false)
    = ok (isValidSchemeByte b) := by
  simp only [is_valid_scheme_byte_match]
  have hall : ∀ (x : BitVec 8),
      (let b : Std.U8 := ⟨x⟩
       (if 48#u8 ≤ b then
         if b ≤ 57#u8 then true
         else if 65#u8 ≤ b then
           if b ≤ 90#u8 then true
           else if 97#u8 ≤ b then
             if b ≤ 122#u8 then true
             else (b == 43#u8 || b == 45#u8 || b == 46#u8)
           else (b == 43#u8 || b == 45#u8 || b == 46#u8)
         else if 97#u8 ≤ b then
           if b ≤ 122#u8 then true
           else (b == 43#u8 || b == 45#u8 || b == 46#u8)
         else (b == 43#u8 || b == 45#u8 || b == 46#u8)
       else if 65#u8 ≤ b then
         if b ≤ 90#u8 then true
         else if 97#u8 ≤ b then
           if b ≤ 122#u8 then true
           else (b == 43#u8 || b == 45#u8 || b == 46#u8)
         else (b == 43#u8 || b == 45#u8 || b == 46#u8)
       else if 97#u8 ≤ b then
         if b ≤ 122#u8 then true
         else (b == 43#u8 || b == 45#u8 || b == 46#u8)
       else (b == 43#u8 || b == 45#u8 || b == 46#u8))
       = isValidSchemeByte b) := by decide +kernel
  rcases b with ⟨bv⟩
  have h := hall bv
  dsimp only at h
  rw [← h]
  by_cases h1 : 48#u8 ≤ (⟨bv⟩ : Std.U8) <;>
  by_cases h2 : (⟨bv⟩ : Std.U8) ≤ 57#u8 <;>
  by_cases h3 : 65#u8 ≤ (⟨bv⟩ : Std.U8) <;>
  by_cases h4 : (⟨bv⟩ : Std.U8) ≤ 90#u8 <;>
  by_cases h5 : 97#u8 ≤ (⟨bv⟩ : Std.U8) <;>
  by_cases h6 : (⟨bv⟩ : Std.U8) ≤ 122#u8 <;>
  simp [h1, h2, h3, h4, h5, h6]

private theorem is_valid_scheme_spec (scheme : Slice Std.U8) :
    hyperlink.is_valid_scheme scheme
      ⦃ (b : Bool) => b = scheme.val.all isValidSchemeByte ⦄ := by
  unfold hyperlink.is_valid_scheme hyperlink.is_valid_scheme_loop
  apply loop.spec_decr_nat
    (measure := fun i => scheme.val.length - i.val)
    (inv := fun i =>
      i.val ≤ scheme.val.length ∧
      (scheme.val.take i.val).all isValidSchemeByte = true)
  · intro i hInv
    rcases hInv with ⟨hle, htake⟩
    unfold hyperlink.is_valid_scheme_loop.body
    by_cases hlt : i < Slice.len scheme
    · simp only [hlt, ↓reduceIte]
      have hlt_val : i.val < scheme.val.length := by
        simpa [Slice.len, Slice.length] using hlt
      step as ⟨b, hb⟩
      apply WP.spec_bind (Pₘ := fun ok1 => ok1 = isValidSchemeByte b)
      · have hbr : _ = ok (isValidSchemeByte b) := is_valid_scheme_byte_branch b
        exact hbr.symm ▸ (by simp : ok (isValidSchemeByte b) ⦃ ok1 => ok1 = isValidSchemeByte b ⦄)
      intro ok1 hok1
      subst hok1
      by_cases hv : isValidSchemeByte b = true
      · simp only [hv, ↓reduceIte]
        have hmax : i.val + 1 ≤ Usize.max := by
          have := scheme.property
          scalar_tac
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have ht1 : scheme.val.take (i.val + 1) = scheme.val.take i.val ++ [scheme.val[i.val]] :=
          List.take_succ_eq_append_getElem hlt_val
        rw [hi2, ht1, List.all_append, htake, List.all_cons, List.all_nil, ← hb, hv]
        rfl
      · have hbf : isValidSchemeByte b = false := by
          cases hvb : isValidSchemeByte b
          · rfl
          · exact absurd hvb hv
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have hmem : b ∈ scheme.val := by
          rw [hb]; exact List.getElem_mem hlt_val
        symm
        rw [List.all_eq_false]
        exact ⟨b, hmem, by simp [hbf]⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : scheme.val.length ≤ i.val := by
        simp only [Slice.len] at hlt
        scalar_tac
      have htake_all : scheme.val.take i.val = scheme.val := List.take_of_length_le hge
      rw [htake_all] at htake
      exact htake.symm
  · exact ⟨Nat.zero_le _, rfl⟩

private theorem validate_scheme_spec
    (fb : hyperlink.FormatBuilder) (ms : List HyperlinkPartModel)
    (hmatch : partsMatchModel fb.parts.val ms)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    hyperlink.FormatBuilder.validate_scheme fb
      ⦃ (r : PrinterRes Unit HyperlinkFormatError) =>
        match r, validateHyperlinkScheme ms with
        | .Ok (), true => True
        | .Err e, false => e.kind = .InvalidScheme
        | _, _ => False ⦄ := by
  unfold hyperlink.FormatBuilder.validate_scheme
  have hfirst := hCore.2.2.2.2.2.2.1 (alloc.vec.Vec.deref fb.parts)
  step with hfirst as ⟨o, ho⟩
  have hderef : (alloc.vec.Vec.deref fb.parts).val = fb.parts.val := by
    simp [alloc.vec.Vec.deref]
  rw [hderef] at ho
  generalize hps_gen : fb.parts.val = ps at hmatch ho
  cases hmatch
  · simp only [List.head?_nil] at ho
    subst ho
    simp [validateHyperlinkScheme]
  · rename_i p m ps' ms' hpm _
    simp only [List.head?_cons] at ho
    subst ho
    cases p
    · rename_i part
      cases m <;> simp [partMatchesModel] at hpm
      rename_i bs
      have has := hAlloc.2.1 part
      step with has as ⟨bytes, hbytes⟩
      rw [hpm] at hbytes
      step with find_colon_spec bytes as ⟨o1, ho1⟩
      rw [hbytes] at ho1
      cases hfc : Specs.External.findByteIdx 58#u8 bs
      · simp only [hfc] at ho1
        cases o1
        · simp [validateHyperlinkScheme, hfc]
        · exact absurd ho1 id
      · rename_i colon
        simp only [hfc] at ho1
        cases o1
        · exact absurd ho1 id
        · rename_i colonU
          rcases ho1 with ⟨hcu, hclt⟩
          have hle : colonU.val ≤ bytes.val.length := by rw [hbytes, hcu]; scalar_tac
          step as ⟨scheme, hscheme⟩
          have hscheme_val : scheme.val = bs.take colon := by
            rw [hscheme, hbytes, hcu]
            simp [List.slice]
          step as ⟨bempty, hbempty⟩
          have hbe : bempty = decide (colon = 0) := by
            have hlen : scheme.val.length = colon := by
              rw [hscheme_val, List.length_take]
              scalar_tac
            cases bempty
            · symm
              have hne : scheme.length ≠ 0 := by
                intro hz
                have : false = true := Eq.mpr hbempty hz
                cases this
              have hcne : colon ≠ 0 := by
                intro hcz
                apply hne
                simpa [Slice.length, hlen] using hcz
              simp [hcne]
            · symm
              have hz : scheme.length = 0 := Eq.mp hbempty rfl
              have hcz : colon = 0 := by simpa [Slice.length, hlen] using hz
              simp [hcz]
          subst hbe
          by_cases hcz : colon = 0
          · subst hcz
            simp [validateHyperlinkScheme, hfc]
          · simp only [hcz, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with is_valid_scheme_spec scheme as ⟨bvalid, hbvalid⟩
            rw [hscheme_val] at hbvalid
            have hgt : (0 < colon) = true := by
              have : 0 < colon := by scalar_tac
              simp [this]
            cases bvalid
            · simp [validateHyperlinkScheme, hfc, hgt, hbvalid.symm]
            · simp [validateHyperlinkScheme, hfc, hgt, hbvalid.symm]
    · cases m <;> simp [partMatchesModel] at hpm; simp [validateHyperlinkScheme]
    · cases m <;> simp [partMatchesModel] at hpm; simp [validateHyperlinkScheme]
    · cases m <;> simp [partMatchesModel] at hpm; simp [validateHyperlinkScheme]
    · cases m <;> simp [partMatchesModel] at hpm; simp [validateHyperlinkScheme]
    · cases m <;> simp [partMatchesModel] at hpm; simp [validateHyperlinkScheme]

private def isTextPartM : HyperlinkPartModel → Bool
  | .text _ => true
  | _ => false

private theorem validate_loop_spec
    (v : alloc.vec.Vec hyperlink.Part) (ms : List HyperlinkPartModel)
    (hmatch : partsMatchModel v.val ms) :
    hyperlink.FormatBuilder.validate_loop v true 0#usize
      ⦃ (b : Bool) => b = ms.all isTextPartM ⦄ := by
  have hlen : v.val.length = ms.length := hmatch.length_eq
  unfold hyperlink.FormatBuilder.validate_loop
  apply loop.spec_decr_nat
    (measure := fun st => v.val.length - st.2.val)
    (inv := fun st =>
      st.2.val ≤ v.val.length ∧
      st.1 = (ms.take st.2.val).all isTextPartM)
  · intro st hInv
    rcases st with ⟨all_text, i⟩
    rcases hInv with ⟨hle, hall⟩
    simp only at hle hall
    unfold hyperlink.FormatBuilder.validate_loop.body
    by_cases hlt : i < alloc.vec.Vec.len v
    · simp only [hlt, ↓reduceIte]
      have hlt_val : i.val < v.val.length := by
        simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using hlt
      have hlt_ms : i.val < ms.length := by scalar_tac
      step as ⟨p, hp⟩
      have hpm : partMatchesModel p ms[i.val] := by
        have h1 := List.forall₂_iff_get.mp hmatch
        simpa [hp] using h1.2 i.val hlt_val hlt_ms
      have hmax : i.val + 1 ≤ Usize.max := by
        have := v.slice.property
        scalar_tac
      have ht1 : ms.take (i.val + 1) = ms.take i.val ++ [ms[i.val]] :=
        List.take_succ_eq_append_getElem hlt_ms
      cases p
      · cases hm : ms[i.val] <;> simp [hm, partMatchesModel] at hpm
        apply spec_bind_ok_unit
        apply spec_bind_ok_unit
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, ht1, List.all_append, List.all_cons, List.all_nil, hm, ← hall]
        simp [isTextPartM]
      · cases hm : ms[i.val] <;> simp [hm, partMatchesModel] at hpm
        apply spec_bind_ok_unit
        apply spec_bind_ok_unit
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, ht1, List.all_append, List.all_cons, List.all_nil, hm]
        simp [isTextPartM]
      · cases hm : ms[i.val] <;> simp [hm, partMatchesModel] at hpm
        apply spec_bind_ok_unit
        apply spec_bind_ok_unit
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, ht1, List.all_append, List.all_cons, List.all_nil, hm]
        simp [isTextPartM]
      · cases hm : ms[i.val] <;> simp [hm, partMatchesModel] at hpm
        apply spec_bind_ok_unit
        apply spec_bind_ok_unit
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, ht1, List.all_append, List.all_cons, List.all_nil, hm]
        simp [isTextPartM]
      · cases hm : ms[i.val] <;> simp [hm, partMatchesModel] at hpm
        apply spec_bind_ok_unit
        apply spec_bind_ok_unit
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, ht1, List.all_append, List.all_cons, List.all_nil, hm]
        simp [isTextPartM]
      · cases hm : ms[i.val] <;> simp [hm, partMatchesModel] at hpm
        apply spec_bind_ok_unit
        apply spec_bind_ok_unit
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, ht1, List.all_append, List.all_cons, List.all_nil, hm]
        simp [isTextPartM]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : ms.length ≤ i.val := by
        simp only [alloc.vec.Vec.len] at hlt
        scalar_tac
      have htall : ms.take i.val = ms := List.take_of_length_le hge
      rw [htall] at hall
      exact hall
  · exact ⟨Nat.zero_le _, rfl⟩

private theorem validateHyperlinkParts_spec_eq (ms : List HyperlinkPartModel) :
    validateHyperlinkParts ms =
      if ms.isEmpty then .Ok ([], false)
      else if ms.all isTextPartM then .Err .NoVariables
      else if !ms.contains .path then .Err .NoPathVariable
      else if ms.contains .column && !ms.contains .line then .Err .NoLineVariable
      else if !validateHyperlinkScheme ms then .Err .InvalidScheme
      else .Ok (ms, ms.contains .line) := by
  unfold validateHyperlinkParts
  have hfn : ∀ p : HyperlinkPartModel,
      (match p with | .text _ => true | _ => false) = isTextPartM p := by
    intro p; cases p <;> rfl
  have hall : (ms.all fun p => match p with | .text _ => true | _ => false) =
      ms.all isTextPartM := by
    induction ms
    · rfl
    · rename_i a rest ih
      simp only [List.all_cons, ih]
      cases a <;> rfl
  change (if ms.isEmpty = true then core.result.Result.Ok ([], false)
    else if (ms.all fun p => match p with | .text _ => true | _ => false) = true then
      core.result.Result.Err HyperlinkFormatErrorKind.NoVariables
    else if (!ms.contains HyperlinkPartModel.path) = true then
      core.result.Result.Err HyperlinkFormatErrorKind.NoPathVariable
    else if (ms.contains HyperlinkPartModel.column && !ms.contains HyperlinkPartModel.line) = true then
      core.result.Result.Err HyperlinkFormatErrorKind.NoLineVariable
    else if (!validateHyperlinkScheme ms) = true then
      core.result.Result.Err HyperlinkFormatErrorKind.InvalidScheme
    else core.result.Result.Ok (ms, ms.contains HyperlinkPartModel.line)) = _
  rw [hall]

private theorem validateHyperlinkParts_ok_eq (ms : List HyperlinkPartModel)
    (p : List HyperlinkPartModel × Bool) (h : validateHyperlinkParts ms = .Ok p) :
    p = (ms, ms.contains .line) := by
  rw [validateHyperlinkParts_spec_eq] at h
  cases hme : ms.isEmpty
  · simp only [hme, Bool.false_eq_true, ↓reduceIte] at h
    cases hat : ms.all isTextPartM
    · simp only [hat, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : ms.contains .path
      · simp only [hp, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hcl : (ms.contains .column && !ms.contains .line)
        · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h
          cases hvs : validateHyperlinkScheme ms
          · simp only [hvs, Bool.not_false, ↓reduceIte] at h; cases h
          · simp only [hvs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            injection h with hEq
            exact hEq.symm
        · simp only [hcl, ↓reduceIte] at h; cases h
    · simp only [hat, ↓reduceIte] at h; cases h
  · have hnil : ms = [] := List.isEmpty_iff.mp hme
    subst hnil
    simp only [List.isEmpty_nil, ↓reduceIte] at h
    injection h with hEq
    simpa using hEq.symm

private theorem validate_spec
    (fb : hyperlink.FormatBuilder) (ms : List HyperlinkPartModel)
    (hmatch : partsMatchModel fb.parts.val ms)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    hyperlink.FormatBuilder.validate fb
      ⦃ (r : PrinterRes Unit HyperlinkFormatError) =>
        match r, validateHyperlinkParts ms with
        | .Ok (), .Ok _ => True
        | .Err e, .Err k => e.kind = k
        | _, _ => False ⦄ := by
  rw [validateHyperlinkParts_spec_eq]
  unfold hyperlink.FormatBuilder.validate
  step as ⟨bempty, hbempty⟩
  have hlen : fb.parts.val.length = ms.length := hmatch.length_eq
  have hbe : bempty = ms.isEmpty := by
    cases ms
    · have hz : fb.parts.length = 0 := by simpa [alloc.vec.Vec.length] using hlen
      have ht : bempty = true := Eq.mpr hbempty hz
      simp [ht]
    · have hne : fb.parts.length ≠ 0 := by
        simp only [alloc.vec.Vec.length, hlen, List.length_cons]
        scalar_tac
      have hf : bempty = false := by
        cases hbv : bempty
        · rfl
        · exact absurd (Eq.mp hbempty hbv) hne
      simp [hf]
  subst hbe
  cases hme : ms.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with validate_loop_spec fb.parts ms hmatch as ⟨all_text, hall⟩
    subst hall
    cases hat : ms.all isTextPartM
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmatch_deref : partsMatchModel (alloc.vec.Vec.deref fb.parts).val ms := by
        simpa [alloc.vec.Vec.deref] using hmatch
      step with slice_contains_part_spec (alloc.vec.Vec.deref fb.parts) ms hmatch_deref
        hyperlink.Part.Path .path trivial (fun _ h => by cases h) as ⟨bpath, hbpath⟩
      subst hbpath
      cases hp : ms.contains .path
      · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        unfold hyperlink.FormatBuilder.validate.closure.Insts.CoreOpsFunctionFnTupleHyperlinkFormatErrorKindHyperlinkFormatError.call
        apply spec_bind_ok_unit
        simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        step with slice_contains_part_spec (alloc.vec.Vec.deref fb.parts) ms hmatch_deref
          hyperlink.Part.Column .column trivial (fun _ h => by cases h) as ⟨bcol, hbcol⟩
        subst hbcol
        cases hc : ms.contains .column
        · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
          step with validate_scheme_spec fb ms hmatch hCore hAlloc as ⟨rv, hrv⟩
          cases hvs : validateHyperlinkScheme ms
          · simp only [hvs, Bool.not_false, ↓reduceIte] at hrv ⊢
            cases rv
            · exact absurd hrv id
            · exact hrv
          · simp only [hvs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrv ⊢
            cases rv
            · trivial
            · exact absurd hrv id
        · simp only [↓reduceIte]
          step with slice_contains_part_spec (alloc.vec.Vec.deref fb.parts) ms hmatch_deref
            hyperlink.Part.Line .line trivial (fun _ h => by cases h) as ⟨bline, hbline⟩
          subst hbline
          cases hl : ms.contains .line
          · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
            unfold hyperlink.FormatBuilder.validate.closure.Insts.CoreOpsFunctionFnTupleHyperlinkFormatErrorKindHyperlinkFormatError.call
            apply spec_bind_ok_unit
            simp
          · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            step with validate_scheme_spec fb ms hmatch hCore hAlloc as ⟨rv, hrv⟩
            cases hvs : validateHyperlinkScheme ms
            · simp only [hvs, Bool.not_false, ↓reduceIte] at hrv ⊢
              cases rv
              · exact absurd hrv id
              · exact hrv
            · simp only [hvs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrv ⊢
              cases rv
              · trivial
              · exact absurd hrv id
    · simp only [↓reduceIte]
      unfold hyperlink.FormatBuilder.validate.closure.Insts.CoreOpsFunctionFnTupleHyperlinkFormatErrorKindHyperlinkFormatError.call
      apply spec_bind_ok_unit
      simp
  · simp

private theorem build_spec
    (fb : hyperlink.FormatBuilder) (ms : List HyperlinkPartModel)
    (hmatch : partsMatchModel fb.parts.val ms)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract) :
    hyperlink.FormatBuilder.build fb
      ⦃ (res : PrinterRes HyperlinkFormat HyperlinkFormatError) =>
        match res, validateHyperlinkParts ms with
        | .Ok hf, .Ok (partsModel, lineDep) =>
          partsMatchModel hf.parts.val partsModel ∧ hf.is_line_dependent = lineDep
        | .Err err, .Err kind => err.kind = kind
        | _, _ => False ⦄ := by
  unfold hyperlink.FormatBuilder.build
  step with validate_spec fb ms hmatch hCore hAlloc as ⟨r, hr⟩
  cases r
  · simp only [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind_ok_unit
    step with vec_part_clone_spec fb.parts ms hmatch as ⟨v, hv⟩
    have hmatch_deref : partsMatchModel (alloc.vec.Vec.deref fb.parts).val ms := by
      simpa [alloc.vec.Vec.deref] using hmatch
    step with slice_contains_part_spec (alloc.vec.Vec.deref fb.parts) ms hmatch_deref
      hyperlink.Part.Line .line trivial (fun _ h => by cases h) as ⟨bline, hbline⟩
    subst hbline
    cases hvp : validateHyperlinkParts ms
    · rename_i p
      have hp := validateHyperlinkParts_ok_eq ms p hvp
      subst hp
      exact ⟨hv, rfl⟩
    · rw [hvp] at hr
      cases hr
  · rename_i err
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind_ok_unit
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      core.convert.FromSame core.convert.FromSame.from
    apply spec_bind_ok_unit
    cases hvp : validateHyperlinkParts ms
    · rw [hvp] at hr
      cases hr
    · rw [hvp] at hr
      simpa using hr

private theorem forall₂_append {α β : Type _} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : List.Forall₂ R xs1 ys1) (h2 : List.Forall₂ R xs2 ys2) :
    List.Forall₂ R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1
  · exact h2
  · rename_i a b _ _ hab _ ih
    exact List.Forall₂.cons hab ih

private theorem forall₂_reverse {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) :
    List.Forall₂ R xs.reverse ys.reverse := by
  induction h
  · exact List.Forall₂.nil
  · rename_i a b _ _ hab _ ih
    simpa [List.reverse_cons] using forall₂_append ih (List.Forall₂.cons hab List.Forall₂.nil)

private theorem partsMatchModel_append
    {ps1 ps2 : List hyperlink.Part} {ms1 ms2 : List HyperlinkPartModel}
    (h1 : partsMatchModel ps1 ms1) (h2 : partsMatchModel ps2 ms2) :
    partsMatchModel (ps1 ++ ps2) (ms1 ++ ms2) :=
  forall₂_append h1 h2

private theorem append_char_spec
    (fb : hyperlink.FormatBuilder) (ms : List HyperlinkPartModel) (ch : Char)
    (hmatch : partsMatchModel fb.parts.val ms)
    (hne : ∀ bs, HyperlinkPartModel.text bs ∈ ms → 1 ≤ bs.length)
    (hbudget : partsByteCost ms + (charUtf8Bytes ch).length ≤ Isize.max.toNat)
    (hCore : GrepPrinterCoreContract) :
    hyperlink.FormatBuilder.append_char fb ch
      ⦃ ((fb1, back) : hyperlink.FormatBuilder × (hyperlink.FormatBuilder → hyperlink.FormatBuilder)) =>
        partsMatchModel (back fb1).parts.val (appendHyperlinkChar ms ch) ⦄ := by
  have hch_b := charUtf8Bytes_bounds ch
  have hmax := isize_max_lt_usize_max
  unfold hyperlink.FormatBuilder.append_char
  step as ⟨s_arr, _, hs_arr⟩
  have hdst : (charUtf8Bytes ch).length ≤ s_arr.val.length := by
    have : s_arr.val.length = 4 := by
      have h1 : (Array.repeat 4#usize 0#u8).val.length = 4 := by simp
      rw [hs_arr]; exact h1
    scalar_tac
  step with hCore.2.2.2.2.1 ch s_arr hdst as ⟨st, _, hst⟩
  step with hCore.2.2.2.2.2.2.2.2.2.1 st as ⟨text, htext⟩
  rw [hst] at htext
  unfold hyperlink.FormatBuilder.append_slice
  simp only [alloc.vec.Vec.deref_mut, lift]
  apply spec_bind_ok_unit
  step with hCore.2.2.2.2.2.2.2.1 fb.parts.slice as ⟨o, last_back, hlast⟩
  rcases hlast with ⟨ho, hback⟩
  have htext_nonempty : text.length ≠ 0 := by
    simp only [Slice.length, htext]
    scalar_tac
  have hparts_len : fb.parts.val.length < Usize.max := by
    have h1 := parts_length_le_cost ms hne
    have h2 := hmatch.length_eq
    scalar_tac
  have hpush_branch : ∀ (s1 : Slice hyperlink.Part), s1.val = fb.parts.val →
      (do
        let b ← core.slice.Slice.is_empty text
        if b then
          ok (({ parts := ({ slice := s1 } : alloc.vec.Vec hyperlink.Part) } : hyperlink.FormatBuilder),
            fun self1 => self1)
        else
          let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 text
          let v2 ← alloc.vec.Vec.push ({ slice := s1 } : alloc.vec.Vec hyperlink.Part)
            (hyperlink.Part.Text v1)
          ok (({ parts := v2 } : hyperlink.FormatBuilder), fun self1 => self1))
      ⦃ ((fb1, back) : hyperlink.FormatBuilder × (hyperlink.FormatBuilder → hyperlink.FormatBuilder)) =>
        partsMatchModel (back fb1).parts.val (ms ++ [.text (charUtf8Bytes ch)]) ⦄ := by
    intro s1 hs1
    step as ⟨bempty, hbempty⟩
    have hbf : bempty = false := by
      cases hbv : bempty
      · rfl
      · exact absurd (Eq.mp hbempty hbv) htext_nonempty
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 text (fun _ _ => rfl) as ⟨v1, hv1⟩
    have hv1_val : v1.val = charUtf8Bytes ch := by
      rw [← htext, hv1]; rfl
    have hpush_ok : ({ slice := s1 } : alloc.vec.Vec hyperlink.Part).length < Usize.max := by
      simpa [alloc.vec.Vec.length, alloc.vec.Vec.val, hs1] using hparts_len
    step as ⟨v2, hv2⟩
    have hv2_val : v2.val = fb.parts.val ++ [hyperlink.Part.Text v1] := by
      rw [hv2, ← hs1]; rfl
    rw [hv2_val]
    exact partsMatchModel_append hmatch (List.Forall₂.cons hv1_val List.Forall₂.nil)
  have hrev_match : List.Forall₂ partMatchesModel fb.parts.val.reverse ms.reverse :=
    forall₂_reverse hmatch
  cases hrev : fb.parts.val.reverse
  · have hps_nil : fb.parts.val = [] := List.reverse_eq_nil_iff.mp hrev
    have hms_nil : ms = [] := by
      rw [hrev] at hrev_match
      cases hrev_ms : ms.reverse
      · exact List.reverse_eq_nil_iff.mp hrev_ms
      · rw [hrev_ms] at hrev_match; cases hrev_match
    subst hms_nil
    have hps_sl : fb.parts.slice.val = [] := hps_nil
    simp only [hps_sl, List.getLast?_nil] at ho
    subst ho
    have hback_nil : (last_back none).val = [] := by
      have : fb.parts.slice.val.reverse = [] := hrev
      simpa [this] using hback
    have hs1_eq : (last_back none).val = fb.parts.val := by rw [hback_nil, hps_nil]
    unfold appendHyperlinkChar
    exact hpush_branch (last_back none) hs1_eq
  · rename_i lastP revTailP
    have hps_eq : fb.parts.val = revTailP.reverse ++ [lastP] := by
      have := congrArg List.reverse hrev
      simpa using this
    have ho_some : o = some lastP := by
      rw [ho]
      have : fb.parts.slice.val = revTailP.reverse ++ [lastP] := hps_eq
      simp [this]
    subst ho_some
    rw [hrev] at hrev_match
    cases hrev_ms : ms.reverse
    · rw [hrev_ms] at hrev_match; cases hrev_match
    · rename_i lastM revTailM
      rw [hrev_ms] at hrev_match
      have hlast_pm : partMatchesModel lastP lastM := (List.forall₂_cons.mp hrev_match).1
      have hinit_pm : partsMatchModel revTailP.reverse revTailM.reverse :=
        forall₂_reverse (List.forall₂_cons.mp hrev_match).2
      have hback_eq : ∀ x, (last_back (some x)).val = revTailP.reverse ++ [x] := by
        have : fb.parts.slice.val.reverse = lastP :: revTailP := hrev
        simpa [this] using hback
      have hback_self : (last_back (some lastP)).val = fb.parts.val := by
        rw [hback_eq lastP, hps_eq]
      cases lastP
      · rename_i contents
        cases lastM <;> simp [partMatchesModel] at hlast_pm
        rename_i prev
        have hprev_mem : HyperlinkPartModel.text prev ∈ ms := by
          have hms_eq : ms = revTailM.reverse ++ [.text prev] := by
            have := congrArg List.reverse hrev_ms
            simpa using this
          rw [hms_eq]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hprev_le : prev.length ≤ partsByteCost ms := parts_text_le_cost ms prev hprev_mem
        have hext_le : contents.length + text.length ≤ Usize.max := by
          simp only [alloc.vec.Vec.length, Slice.length, hlast_pm, htext]
          scalar_tac
        step with vec_extend_from_slice_u8_spec contents text hext_le as ⟨contents1, hc1⟩
        unfold appendHyperlinkChar
        simp only [hrev_ms]
        change partsMatchModel (last_back (some (hyperlink.Part.Text contents1))).val _
        rw [hback_eq]
        apply partsMatchModel_append hinit_pm
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        dsimp only [partMatchesModel]
        rw [hc1, hlast_pm, htext]
      · cases lastM <;> simp [partMatchesModel] at hlast_pm
        simpa [appendHyperlinkChar, hrev_ms] using hpush_branch (last_back (some .Host)) hback_self
      · cases lastM <;> simp [partMatchesModel] at hlast_pm
        simpa [appendHyperlinkChar, hrev_ms] using hpush_branch (last_back (some .WSLPrefix)) hback_self
      · cases lastM <;> simp [partMatchesModel] at hlast_pm
        simpa [appendHyperlinkChar, hrev_ms] using hpush_branch (last_back (some .Path)) hback_self
      · cases lastM <;> simp [partMatchesModel] at hlast_pm
        simpa [appendHyperlinkChar, hrev_ms] using hpush_branch (last_back (some .Line)) hback_self
      · cases lastM <;> simp [partMatchesModel] at hlast_pm
        simpa [appendHyperlinkChar, hrev_ms] using hpush_branch (last_back (some .Column)) hback_self

private theorem toStr_var_bytes :
    (toStr "host").val = stringUtf8Bytes "host" ∧
    (toStr "wslprefix").val = stringUtf8Bytes "wslprefix" ∧
    (toStr "path").val = stringUtf8Bytes "path" ∧
    (toStr "line").val = stringUtf8Bytes "line" ∧
    (toStr "column").val = stringUtf8Bytes "column" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [toStr_val_eq_byteArrayToU8List "host"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "wslprefix"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "path"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "line"]; decide +kernel
  · rw [toStr_val_eq_byteArrayToU8List "column"]; decide +kernel

private theorem str_eq_kw_iff {s kwStr : Str} {vname kw : String}
    (hs : s.val = stringUtf8Bytes vname) (hkw : kwStr.val = stringUtf8Bytes kw) :
    decide (s.val = kwStr.val) = decide (vname = kw) := by
  rw [hs, hkw]
  by_cases h : vname = kw
  · subst h; simp
  · have hne : stringUtf8Bytes vname ≠ stringUtf8Bytes kw := fun he =>
      h (stringUtf8Bytes_injective he)
    simp [h, hne]

private theorem push_var_spec
    (fb : hyperlink.FormatBuilder) (ms : List HyperlinkPartModel)
    (nameStr : Str) (vname : String)
    (hmatch : partsMatchModel fb.parts.val ms)
    (hname : nameStr.val = stringUtf8Bytes vname)
    (hcap : fb.parts.val.length < Usize.max)
    (hStr : GrepPrinterStrContract)
    (hAlloc : GrepPrinterAllocContract) :
    hyperlink.FormatBuilder.push_var fb nameStr
      ⦃ ((r, fb1) : PrinterRes Unit HyperlinkFormatError × hyperlink.FormatBuilder) =>
        match r, parseHyperlinkVar vname with
        | .Ok (), .Ok p => partsMatchModel fb1.parts.val (ms ++ [p])
        | .Err e, .Err k => e.kind = k
        | _, _ => False ⦄ := by
  rcases hAlloc with ⟨_, _, _, _, _, ⟨lowerFn, hStrOps⟩, _, _, _⟩
  have hkw := toStr_var_bytes
  have hpush_len : fb.parts.length < Usize.max := by simpa [alloc.vec.Vec.length] using hcap
  unfold hyperlink.FormatBuilder.push_var
  step with hStr.1 nameStr (toStr "host") as ⟨b0, hb0⟩
  rw [str_eq_kw_iff hname hkw.1] at hb0
  subst hb0
  by_cases h0 : vname = "host"
  · subst h0
    simp only [decide_true, ↓reduceIte]
    step as ⟨v, hv⟩
    simp only [parseHyperlinkVar]
    rw [hv]
    exact partsMatchModel_append hmatch (List.Forall₂.cons trivial List.Forall₂.nil)
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with hStr.1 nameStr (toStr "wslprefix") as ⟨b1, hb1⟩
    rw [str_eq_kw_iff hname hkw.2.1] at hb1
    subst hb1
    by_cases h1 : vname = "wslprefix"
    · subst h1
      simp only [decide_true, ↓reduceIte]
      step as ⟨v, hv⟩
      simp only [parseHyperlinkVar]
      rw [hv]
      exact partsMatchModel_append hmatch (List.Forall₂.cons trivial List.Forall₂.nil)
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with hStr.1 nameStr (toStr "path") as ⟨b2, hb2⟩
      rw [str_eq_kw_iff hname hkw.2.2.1] at hb2
      subst hb2
      by_cases h2 : vname = "path"
      · subst h2
        simp only [decide_true, ↓reduceIte]
        step as ⟨v, hv⟩
        simp only [parseHyperlinkVar]
        rw [hv]
        exact partsMatchModel_append hmatch (List.Forall₂.cons trivial List.Forall₂.nil)
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        step with hStr.1 nameStr (toStr "line") as ⟨b3, hb3⟩
        rw [str_eq_kw_iff hname hkw.2.2.2.1] at hb3
        subst hb3
        by_cases h3 : vname = "line"
        · subst h3
          simp only [decide_true, ↓reduceIte]
          step as ⟨v, hv⟩
          simp only [parseHyperlinkVar]
          rw [hv]
          exact partsMatchModel_append hmatch (List.Forall₂.cons trivial List.Forall₂.nil)
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          step with hStr.1 nameStr (toStr "column") as ⟨b4, hb4⟩
          rw [str_eq_kw_iff hname hkw.2.2.2.2] at hb4
          subst hb4
          by_cases h4 : vname = "column"
          · subst h4
            simp only [decide_true, ↓reduceIte]
            step as ⟨v, hv⟩
            simp only [parseHyperlinkVar]
            rw [hv]
            exact partsMatchModel_append hmatch (List.Forall₂.cons trivial List.Forall₂.nil)
          · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with hStrOps.2.2.2.2.2.2.2.2.2.2.1 nameStr vname hname as ⟨sOut, hsOut⟩
            subst hsOut
            have hne : parseHyperlinkVar sOut = .Err (.InvalidVariable sOut) := by
              unfold parseHyperlinkVar
              split
              · exact absurd rfl h0
              · exact absurd rfl h1
              · exact absurd rfl h2
              · exact absurd rfl h3
              · exact absurd rfl h4
              · rfl
            rw [hne]

private def toPureParseState : hyperlink.parse_hyperlink_format.State → HyperlinkParseState
  | .Verbatim => .verbatim
  | .VerbatimCloseVariable => .verbatimClose
  | .OpenVariable => .openVar
  | .InVariable => .inVar

private theorem string_push_ofList (xs : List Char) (c : Char) :
    (String.ofList xs).push c = String.ofList (xs ++ [c]) := by
  apply String.ext
  simp

private theorem stringUtf8Bytes_ofList_cons (c : Char) (xs : List Char) :
    stringUtf8Bytes (String.ofList (c :: xs)) = charUtf8Bytes c ++ stringUtf8Bytes (String.ofList xs) := by
  simp [stringUtf8Bytes]

private theorem stringUtf8Bytes_push (s : String) (c : Char) :
    stringUtf8Bytes (s.push c) = stringUtf8Bytes s ++ charUtf8Bytes c := by
  simp [stringUtf8Bytes]

/-- Conditional specification for `hyperlink::parse_hyperlink_format`:
exact agreement with pure state machine `parseHyperlinkTemplateChars` (covering empty disabling,
escaped braces `{{` / `}}`, variable names, RFC 1738 scheme validation, `{path}`/`{line}`
requirements, and exact `HyperlinkFormatErrorKind` selection), with `GrepPrinterCoreContract`
(including `Str.chars` + `AeneasStrCharsNextContract`, `Char.encode_utf8`, `Slice.first`,
`Slice.last_mut`), `GrepPrinterAllocContract` (`String.{new, clear, push, deref}`, `Vec.as_slice`),
`GrepPrinterStrContract`, and representable input byte ceiling `input.val.length ≤ Isize.max`.
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem parse_hyperlink_format_spec
    (input : Str) (cs : List Char)
    (hUtf8 : decodeUtf8Chars input.val = some cs)
    (hCap : input.val.length ≤ Isize.max.toNat)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStr : GrepPrinterStrContract) :
    hyperlink.parse_hyperlink_format input
      ⦃ (res : PrinterRes HyperlinkFormat HyperlinkFormatError) =>
        HyperlinkParsePost cs res ⦄ := by
  have hAllocCopy := hAlloc
  have hCoreCopy := hCore
  rcases hCore.2.2.2.2.2.2.2.2.2.2.1 with ⟨charsRem, hNext, hChars⟩
  rcases hAlloc.2.2.2.2.2.1 with ⟨lowerFn, hStrOps⟩
  have hInputBytes : input.val = cs.flatMap charUtf8Bytes := by
    have h1 := decodeUtf8Chars_to_stringUtf8Bytes input.val cs hUtf8
    simpa [stringUtf8Bytes] using h1
  have hmax := isize_max_lt_usize_max
  unfold hyperlink.parse_hyperlink_format hyperlink.FormatBuilder.new
  apply spec_bind_ok_unit
  step with hStrOps.2.2.1 as ⟨name0, hname0⟩
  step with hChars input cs hUtf8 as ⟨iter0, hiter0⟩
  unfold hyperlink.parse_hyperlink_format_loop
  apply loop.spec_decr_nat
    (measure := fun st => (charsRem st.1).length)
    (inv := fun st =>
      ∃ (ms : List HyperlinkPartModel) (nameRev : List Char),
        partsMatchModel st.2.1.parts.val ms ∧
        (∀ bs, HyperlinkPartModel.text bs ∈ ms → 1 ≤ bs.length) ∧
        partsByteCost ms + ((charsRem st.1).flatMap charUtf8Bytes).length ≤ input.val.length ∧
        (st.2.2.2 = .InVariable →
          st.2.2.1 = String.ofList nameRev.reverse ∧
          (stringUtf8Bytes st.2.2.1).length + ((charsRem st.1).flatMap charUtf8Bytes).length ≤
            input.val.length) ∧
        parseHyperlinkTemplateChars.go (charsRem st.1) ms nameRev (toPureParseState st.2.2.2) =
          parseHyperlinkTemplateChars cs)
  · intro st hInv
    rcases st with ⟨iter, builder, vname, state⟩
    rcases hInv with ⟨ms, nameRev, hmatch, hne, hcost, hnameInv, hgo⟩
    simp only at hmatch hne hcost hnameInv hgo
    unfold hyperlink.parse_hyperlink_format_loop.body
    step with hNext iter as ⟨o, iter1, hnext⟩
    cases hrem : charsRem iter
    · rw [hrem] at hnext hgo
      rcases hnext with ⟨ho, _⟩
      subst ho
      cases state
      · simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        step with build_spec builder ms hmatch hCoreCopy hAllocCopy as ⟨r, hr⟩
        unfold HyperlinkParsePost
        rw [← hgo]
        exact hr
      · simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        simp [HyperlinkParsePost, ← hgo]
      · simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        simp [HyperlinkParsePost, ← hgo]
      · simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        simp [HyperlinkParsePost, ← hgo]
    · rename_i ch rest
      rw [hrem] at hnext hgo hcost hnameInv
      rcases hnext with ⟨ho, hrem1⟩
      subst ho
      have hch_pos := (charUtf8Bytes_bounds ch).1
      have hrem_flat : ((ch :: rest).flatMap charUtf8Bytes).length =
          (charUtf8Bytes ch).length + (rest.flatMap charUtf8Bytes).length := by
        simp [List.flatMap_cons]
      rw [hrem_flat] at hcost hnameInv
      cases state
      · -- Verbatim
        simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        by_cases h1 : ch = '{'
        · simp only [h1, ↓reduceIte, WP.spec_ok] at hgo ⊢
          refine ⟨⟨ms, nameRev, hmatch, hne, ?_, (fun h => by cases h), ?_⟩, ?_⟩
          · rw [hrem1]; scalar_tac
          · simpa [hrem1, toPureParseState] using hgo
          · simp [hrem1]
        · simp only [h1, ↓reduceIte] at hgo ⊢
          by_cases h2 : ch = '}'
          · simp only [h2, ↓reduceIte, WP.spec_ok] at hgo ⊢
            refine ⟨⟨ms, nameRev, hmatch, hne, ?_, (fun h => by cases h), ?_⟩, ?_⟩
            · rw [hrem1]; scalar_tac
            · simpa [hrem1, toPureParseState] using hgo
            · simp [hrem1]
          · simp only [h2, ↓reduceIte] at hgo ⊢
            have hbud : partsByteCost ms + (charUtf8Bytes ch).length ≤ Isize.max.toNat := by
              scalar_tac
            step with append_char_spec builder ms ch hmatch hne hbud hCoreCopy as ⟨fb1, back, hfb1⟩
            refine ⟨⟨appendHyperlinkChar ms ch, nameRev, hfb1,
              appendHyperlinkChar_nonempty ms ch hne, ?_, (fun h => by cases h), ?_⟩, ?_⟩
            · rw [appendHyperlinkChar_cost, hrem1]; scalar_tac
            · simpa [hrem1, toPureParseState] using hgo
            · simp [hrem1]
      · -- VerbatimCloseVariable
        simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        by_cases h1 : ch = '}'
        · simp only [h1, ↓reduceIte] at hgo ⊢
          have hch_eq : (charUtf8Bytes '}').length = (charUtf8Bytes ch).length := by rw [h1]
          have hbud : partsByteCost ms + (charUtf8Bytes '}').length ≤ Isize.max.toNat := by
            scalar_tac
          step with append_char_spec builder ms '}' hmatch hne hbud hCoreCopy as ⟨fb1, back, hfb1⟩
          refine ⟨⟨appendHyperlinkChar ms '}', nameRev, hfb1,
            appendHyperlinkChar_nonempty ms '}' hne, ?_, (fun h => by cases h), ?_⟩, ?_⟩
          · rw [appendHyperlinkChar_cost, hrem1]; scalar_tac
          · simpa [hrem1, toPureParseState] using hgo
          · simp [hrem1]
        · simp only [h1, ↓reduceIte] at hgo ⊢
          simp [HyperlinkParsePost, ← hgo]
      · -- OpenVariable
        simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        by_cases h1 : ch = '{'
        · simp only [h1, ↓reduceIte] at hgo ⊢
          have hch_eq : (charUtf8Bytes '{').length = (charUtf8Bytes ch).length := by rw [h1]
          have hbud : partsByteCost ms + (charUtf8Bytes '{').length ≤ Isize.max.toNat := by
            scalar_tac
          step with append_char_spec builder ms '{' hmatch hne hbud hCoreCopy as ⟨fb1, back, hfb1⟩
          refine ⟨⟨appendHyperlinkChar ms '{', [], hfb1,
            appendHyperlinkChar_nonempty ms '{' hne, ?_, (fun h => by cases h), ?_⟩, ?_⟩
          · rw [appendHyperlinkChar_cost, hrem1]; scalar_tac
          · simpa [hrem1, toPureParseState] using hgo
          · simp [hrem1]
        · simp only [h1, ↓reduceIte] at hgo ⊢
          step with hStrOps.2.2.2.1 vname as ⟨name1, hname1⟩
          subst hname1
          by_cases h2 : ch = '}'
          · simp only [h2, ↓reduceIte] at hgo ⊢
            have hrep : StringRepresentable "" := by
              unfold StringRepresentable
              simp [stringUtf8Bytes]
            step with hStrOps.2.2.2.2.2.1 "" hrep as ⟨sEmpty, hsEmpty⟩
            have hparts_lt : builder.parts.val.length < Usize.max := by
              have hlen1 := parts_length_le_cost ms hne
              have hlen2 := hmatch.length_eq
              scalar_tac
            step with push_var_spec builder ms sEmpty "" hmatch hsEmpty hparts_lt hStr hAllocCopy
              as ⟨r, builder1, hr⟩
            simp only [parseHyperlinkVar] at hr hgo
            cases r
            · exact absurd hr id
            · rename_i err
              simp only [core.result.Result.Insts.CoreOpsTry.branch]
              apply spec_bind_ok_unit
              apply WP.spec_bind (Pₘ := fun r1 => r1 = core.result.Result.Err err)
              · unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  core.convert.FromSame core.convert.FromSame.from
                apply spec_bind_ok_unit
                simp
              intro r1 hr1
              subst hr1
              simp only [WP.spec_ok]
              unfold HyperlinkParsePost
              rw [← hgo]
              exact hr
          · simp only [h2, ↓reduceIte] at hgo ⊢
            have hpush_ok : (stringUtf8Bytes "").length + (charUtf8Bytes ch).length ≤ Isize.max.toNat := by
              simp only [stringUtf8Bytes, String.toList_empty, List.flatMap_nil, List.length_nil]
              scalar_tac
            step with hStrOps.2.2.2.2.1 "" ch hpush_ok as ⟨name2, hname2⟩
            subst hname2
            refine ⟨⟨ms, [ch], hmatch, hne, ?_, ?_, ?_⟩, ?_⟩
            · rw [hrem1]; scalar_tac
            · intro _
              refine ⟨?_, ?_⟩
              · change (String.ofList []).push ch = String.ofList [ch]
                rw [string_push_ofList]
                rfl
              · rw [stringUtf8Bytes_push, hrem1]
                simp only [stringUtf8Bytes, String.toList_empty, List.flatMap_nil, List.nil_append]
                scalar_tac
            · simpa [hrem1, toPureParseState] using hgo
            · simp [hrem1]
      · -- InVariable
        rcases hnameInv rfl with ⟨hname_eq, hname_bud⟩
        simp only [toPureParseState, parseHyperlinkTemplateChars.go] at hgo
        by_cases h1 : ch = '}'
        · simp only [h1, ↓reduceIte] at hgo ⊢
          have hrep : StringRepresentable vname := by
            unfold StringRepresentable
            scalar_tac
          step with hStrOps.2.2.2.2.2.1 vname hrep as ⟨sName, hsName⟩
          have hparts_lt : builder.parts.val.length < Usize.max := by
            have hlen1 := parts_length_le_cost ms hne
            have hlen2 := hmatch.length_eq
            scalar_tac
          step with push_var_spec builder ms sName vname hmatch hsName hparts_lt hStr hAllocCopy
            as ⟨r, builder1, hr⟩
          rw [hname_eq] at hr
          cases hpv : parseHyperlinkVar (String.ofList nameRev.reverse)
          · rename_i pModel
            simp only [hpv] at hr hgo
            cases r
            · simp only [core.result.Result.Insts.CoreOpsTry.branch]
              apply spec_bind_ok_unit
              have hp_not_text : ∀ bs, pModel ≠ .text bs := by
                unfold parseHyperlinkVar at hpv
                split at hpv <;> cases hpv <;> intro bs h <;> cases h
              have hcost_p : partsByteCost [pModel] = 1 := by
                cases pModel
                · exact absurd rfl (hp_not_text _)
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
              simp only [WP.spec_ok]
              refine ⟨⟨ms ++ [pModel], nameRev, hr, ?_, ?_, (fun h => by cases h), ?_⟩, ?_⟩
              · intro bs hmem
                rcases List.mem_append.mp hmem with hm1 | hm2
                · exact hne bs hm1
                · simp only [List.mem_singleton] at hm2
                  exact absurd hm2.symm (hp_not_text bs)
              · rw [partsByteCost_append, hcost_p, hrem1]; scalar_tac
              · simpa [hrem1, toPureParseState] using hgo
              · simp [hrem1]
            · exact absurd hr id
          · rename_i errK
            simp only [hpv] at hr hgo
            cases r
            · exact absurd hr id
            · rename_i err
              simp only [core.result.Result.Insts.CoreOpsTry.branch]
              apply spec_bind_ok_unit
              apply WP.spec_bind (Pₘ := fun r1 => r1 = core.result.Result.Err err)
              · unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  core.convert.FromSame core.convert.FromSame.from
                apply spec_bind_ok_unit
                simp
              intro r1 hr1
              subst hr1
              simp only [WP.spec_ok]
              unfold HyperlinkParsePost
              rw [← hgo]
              exact hr
        · simp only [h1, ↓reduceIte] at hgo ⊢
          have hpush_ok : (stringUtf8Bytes vname).length + (charUtf8Bytes ch).length ≤ Isize.max.toNat := by
            scalar_tac
          step with hStrOps.2.2.2.2.1 vname ch hpush_ok as ⟨name1, hname1⟩
          subst hname1
          refine ⟨⟨ms, ch :: nameRev, hmatch, hne, ?_, ?_, ?_⟩, ?_⟩
          · rw [hrem1]; scalar_tac
          · intro _
            refine ⟨?_, ?_⟩
            · rw [hname_eq, string_push_ofList, List.reverse_cons]
            · rw [stringUtf8Bytes_push, List.length_append, hrem1]; scalar_tac
          · simpa [hrem1, toPureParseState] using hgo
          · simp [hrem1]
  · refine ⟨[], [], List.Forall₂.nil, (fun _ h => by cases h), ?_, (fun h => by cases h), ?_⟩
    · simp only [partsByteCost, Nat.zero_add, hiter0, hInputBytes]
      exact Nat.le_refl _
    · simp [hiter0, toPureParseState, parseHyperlinkTemplateChars]

private theorem do_ok_eq {α β : Type u} (x : α) (f : α → Result β) :
    (do let a ← ok x; f a) = f x :=
  bind_tc_ok x f

private theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have hspec : (ok a : Result α) ⦃ x => x = a ⦄ := by simp
  rw [h] at hspec
  have hba : b = a := by simpa using hspec
  exact hba.symm

private theorem findExtractedAlias_bridge
    (aliases : List HyperlinkAlias)
    (entries : List HyperlinkAliasEntry)
    (hmap : aliases.map extractedAliasToTuple = entries.map HyperlinkAliasEntry.toTuple)
    (s : Str) (sStr : String)
    (hbytes : s.val = stringUtf8Bytes sStr) :
    match findExtractedAliasFormat aliases s, entries.find? (fun e => e.aliasName == sStr) with
    | none, none => True
    | some target, some e => target.val = stringUtf8Bytes e.format
    | _, _ => False := by
  induction aliases generalizing entries
  · cases entries
    · simp [findExtractedAliasFormat]
    · simp at hmap
  · rename_i a rest ih
    cases entries
    · simp at hmap
    · rename_i e erest
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hhead, htail⟩
      unfold extractedAliasToTuple HyperlinkAliasEntry.toTuple at hhead
      have hname_eq : a.«name».val = stringUtf8Bytes e.aliasName := congrArg Prod.fst hhead
      have hfmt_eq : a.format.val = stringUtf8Bytes e.format :=
        congrArg (fun p => p.2.2.1) hhead
      have hcond : (a.«name».val == s.val) = (e.aliasName == sStr) := by
        rw [hname_eq, hbytes]
        by_cases heq : e.aliasName = sStr
        · subst heq
          simp
        · have hne : stringUtf8Bytes e.aliasName ≠ stringUtf8Bytes sStr := by
            intro hbe
            exact heq (stringUtf8Bytes_injective hbe)
          simp [heq, hne]
      unfold findExtractedAliasFormat
      simp only [List.find?_cons, hcond]
      cases hmatch : (e.aliasName == sStr)
      · exact ih erest htail
      · simp [hfmt_eq]

private theorem unix_alias_entry_properties (e : HyperlinkAliasEntry)
    (hmem : e ∈ unixHyperlinkAliases) :
    decodeUtf8Chars (stringUtf8Bytes e.format) = some e.format.toList ∧
    (stringUtf8Bytes e.format).length ≤ 100 := by
  have hall : ∀ x ∈ unixHyperlinkAliases,
      decodeUtf8Chars (stringUtf8Bytes x.format) = some x.format.toList ∧
      (stringUtf8Bytes x.format).length ≤ 100 := by
    decide
  exact hall e hmem

private theorem small_nat_le_isize_max (n : Nat) (hn : n ≤ 100) : n ≤ Isize.max.toNat := by
  have h100 : (100 : Int) ≤ Isize.max := by scalar_tac
  scalar_tac

/-- Conditional specification for `HyperlinkFormat::from_str`:
expands any alias in the extracted `HYPERLINK_PATTERN_ALIASES` table via `find_alias_format`,
then parses the resulting template via `parse_hyperlink_format` (sharing `HyperlinkParsePost`).
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem HyperlinkFormat.from_str_spec
    (s : Str) (cs : List Char)
    (hUtf8 : decodeUtf8Chars s.val = some cs)
    (hCap : s.val.length ≤ Isize.max.toNat)
    (hCore : GrepPrinterCoreContract)
    (hAlloc : GrepPrinterAllocContract)
    (hStr : GrepPrinterStrContract)
    (hAlias : GrepPrinterFindAliasContract) :
    hFormatFromStr s ⦃ (res : PrinterRes HyperlinkFormat HyperlinkFormatError) =>
      let effectiveChars :=
        match lookupHyperlinkAlias (String.ofList cs) with
        | some fmt => fmt.toList
        | none => cs
      HyperlinkParsePost effectiveChars res ⦄ := by
  rcases hAlias with ⟨sl, hsl_eq, hfind⟩
  rcases extracted_hyperlink_pattern_aliases with ⟨sl0, hsl0_eq, _, hmap0, _⟩
  have hsleq : sl = sl0 := ok_inj (hsl_eq.symm.trans hsl0_eq)
  subst hsleq
  have hsbytes : s.val = stringUtf8Bytes (String.ofList cs) :=
    decodeUtf8Chars_to_stringUtf8Bytes s.val cs hUtf8
  have hbridge := findExtractedAlias_bridge sl.val unixHyperlinkAliases hmap0 s
    (String.ofList cs) hsbytes
  unfold hFormatFromStr
    hyperlink.HyperlinkFormat.Insts.CoreStrTraitsFromStrHyperlinkFormatError.from_str
    lookupHyperlinkAlias
  step with hfind s as ⟨o, ho⟩
  cases o
  · cases hlu : unixHyperlinkAliases.find? (fun e => e.aliasName == String.ofList cs)
    · simp only [Option.map_none]
      exact parse_hyperlink_format_spec s cs hUtf8 hCap hCore hAlloc hStr
    · rename_i e
      rw [ho, hlu] at hbridge
      exact False.elim hbridge
  · rename_i fmt
    rcases ho with ⟨target, htarget, hfmt_val⟩
    cases hlu : unixHyperlinkAliases.find? (fun e => e.aliasName == String.ofList cs)
    · rw [htarget, hlu] at hbridge
      exact False.elim hbridge
    · rename_i e
      rw [htarget, hlu] at hbridge
      simp only [Option.map_some]
      have hmem : e ∈ unixHyperlinkAliases := List.mem_of_find?_eq_some hlu
      have hprops := unix_alias_entry_properties e hmem
      have hfmt_eq : fmt.val = stringUtf8Bytes e.format := hfmt_val.trans hbridge
      have hfmt_utf8 : decodeUtf8Chars fmt.val = some e.format.toList := by
        rw [hfmt_eq]
        exact hprops.1
      have hfmt_cap : fmt.val.length ≤ Isize.max.toNat := by
        rw [hfmt_eq]
        exact small_nat_le_isize_max _ hprops.2
      exact parse_hyperlink_format_spec fmt e.format.toList hfmt_utf8 hfmt_cap hCore hAlloc hStr

private theorem part_fmt_spec
    (part : hyperlink.Part) (f : core.fmt.Formatter)
    (hAlloc : GrepPrinterAllocContract)
    (hCap : ∀ (v : alloc.vec.Vec Std.U8), part = hyperlink.Part.Text v →
      (lossyUtf8Bytes v.val).length ≤ Isize.max.toNat) :
    hyperlink.Part.Insts.CoreFmtDisplay.fmt part f
      ⦃ (res : PrinterRes Unit core.fmt.Error × core.fmt.Formatter) =>
        printerAeneasFmtStubPost f res ⦄ := by
  unfold hyperlink.Part.Insts.CoreFmtDisplay.fmt printerAeneasFmtStubPost
  cases part
  · rename_i text
    rcases hAlloc.2.2.2.2.2.1 with ⟨lowerFn, hStrOps⟩
    have hfl := hStrOps.2.2.2.2.2.2.2.2.2.2.2.2 (alloc.vec.Vec.deref text)
      (by simpa [alloc.vec.Vec.deref] using hCap text rfl)
    step with hfl as ⟨args, _⟩
    simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)

/-- Conditional specification for `<HyperlinkFormat as core::fmt::Display>::fmt` under Aeneas's
erased `core.fmt.Formatter` stub (`printerAeneasFmtStubPost`), requiring `GrepPrinterAllocContract`
and representable `String::from_utf8_lossy` outputs for every `Part.Text` entry. -/
@[step]
theorem HyperlinkFormat.fmt_spec
    (self : HyperlinkFormat) (f : core.fmt.Formatter)
    (hAlloc : GrepPrinterAllocContract)
    (hTextCap : ∀ (v : alloc.vec.Vec Std.U8),
      hyperlink.Part.Text v ∈ self.parts.val →
      (lossyUtf8Bytes v.val).length ≤ Isize.max.toNat) :
    hFormatFmt self f
      ⦃ (res : PrinterRes Unit core.fmt.Error × core.fmt.Formatter) =>
        printerAeneasFmtStubPost f res ⦄ := by
  unfold hFormatFmt hyperlink.HyperlinkFormat.Insts.CoreFmtDisplay.fmt
    core.slice.Slice.iter hyperlink.HyperlinkFormat.Insts.CoreFmtDisplay.fmt_loop
  apply spec_bind_ok_unit
  apply loop.spec_decr_nat
    (measure := fun st => st.1.slice.val.length - st.1.i)
    (inv := fun st =>
      st.1.slice = alloc.vec.Vec.deref self.parts ∧
      st.1.i ≤ self.parts.val.length ∧
      st.2 = f)
  · intro st hInv
    rcases st with ⟨⟨sl, idx⟩, fcur⟩
    rcases hInv with ⟨hsl, hle, hfeq⟩
    simp only at hsl hle hfeq
    subst hsl
    subst hfeq
    unfold hyperlink.HyperlinkFormat.Insts.CoreFmtDisplay.fmt_loop.body
      core.slice.iter.IteratorSliceIter.next
    by_cases hlt : idx < (alloc.vec.Vec.deref self.parts).len
    · simp only [hlt, ↓reduceDIte]
      apply spec_bind_ok_unit
      have hlt_val : idx < self.parts.val.length := by
        simpa [Slice.len, Slice.length, alloc.vec.Vec.deref] using hlt
      have hmem : (alloc.vec.Vec.deref self.parts)[idx] ∈ self.parts.val := by
        have h1 : (alloc.vec.Vec.deref self.parts)[idx] ∈ (alloc.vec.Vec.deref self.parts).val :=
          List.getElem_mem _
        have hval : (alloc.vec.Vec.deref self.parts).val = self.parts.val := by
          simp [alloc.vec.Vec.deref]
        rwa [hval] at h1
      have hpartCap : ∀ v, (alloc.vec.Vec.deref self.parts)[idx] = hyperlink.Part.Text v →
          (lossyUtf8Bytes v.val).length ≤ Isize.max.toNat := by
        intro v hv
        exact hTextCap v (hv ▸ hmem)
      step with part_fmt_spec (alloc.vec.Vec.deref self.parts)[idx] fcur hAlloc hpartCap
        as ⟨r, f1, hrf⟩
      rcases hrf with ⟨hr, hf1⟩
      simp only at hr hf1
      rw [hr, hf1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      apply spec_bind_ok_unit
      simp only [WP.spec_ok, alloc.vec.Vec.deref]
      refine ⟨trivial, by scalar_tac, trivial, ?_⟩
      have hlen : (Slice.from self.parts.val self.parts.property).val.length =
          self.parts.val.length := by simp
      change (Slice.from self.parts.val self.parts.property).val.length - (idx + 1) <
        (Slice.from self.parts.val self.parts.property).val.length - idx
      rw [hlen]
      scalar_tac
    · simp only [hlt, ↓reduceDIte]
      apply spec_bind_ok_unit
      simp [printerAeneasFmtStubPost]
  · exact ⟨rfl, Nat.zero_le _, rfl⟩

/-- Conditional specification for `<HyperlinkFormatError as core::fmt::Display>::fmt` under
Aeneas's erased `core.fmt.Formatter` stub (`printerAeneasFmtStubPost`), requiring
`GrepPrinterFormatAliasNamesContract` (`opaque-078-grep_printer-hyperlink-format_alias_names`)
for the `NoVariables` branch. -/
@[step]
theorem HyperlinkFormatError.fmt_spec
    (self : HyperlinkFormatError) (f : core.fmt.Formatter)
    (hAliasNames : GrepPrinterFormatAliasNamesContract) :
    hFormatErrorFmt self f
      ⦃ (res : PrinterRes Unit core.fmt.Error × core.fmt.Formatter) =>
        printerAeneasFmtStubPost f res ⦄ := by
  unfold GrepPrinterFormatAliasNamesContract at hAliasNames
  unfold hFormatErrorFmt hyperlink.HyperlinkFormatError.Insts.CoreFmtDisplay.fmt
    printerAeneasFmtStubPost
  cases self.kind
  · step with hAliasNames as ⟨names, _⟩
    simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
      core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (spec_bind_ok_unit _ _ _ (by simp))
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)
  · simp only [core.fmt.Arguments.from_str, core.fmt.Formatter.write_fmt]
    exact spec_bind_ok_unit _ _ _ (by simp)

@[step]
theorem HyperlinkAlias.name_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.name self ⦃ (n : Str) => n = self.«name» ⦄ := by
  unfold HyperlinkAlias.impl.name
  simp

@[step]
theorem HyperlinkAlias.description_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.description self ⦃ (d : Str) => d = self.description ⦄ := by
  unfold HyperlinkAlias.impl.description
  simp

@[step]
theorem HyperlinkAlias.display_priority_spec (self : HyperlinkAlias) :
    HyperlinkAlias.impl.display_priority self ⦃ (p : Option Std.I16) =>
      match p, self.display_priority with
      | none, none => True
      | some a, some b => a = b
      | _, _ => False ⦄ := by
  unfold HyperlinkAlias.impl.display_priority
  cases self.display_priority
  · simp
  · simp

/-- `opaque-passthrough` (conditional): `hyperlink::hyperlink_aliases` is extracted as opaque
`hyperlink.hyperlink_aliases` (`opaque-076-grep_printer-hyperlink-hyperlink_aliases`), governed
by `GrepPrinterHyperlinkAliasesContract` which bridges directly to the extracted
`hyperlink.aliases.HYPERLINK_PATTERN_ALIASES` slice (proved equal to `unixHyperlinkAliases` in
`extracted_hyperlink_pattern_aliases`).
Joint returning witness: `grepPrinter_master_joint_witness`. -/
@[step]
theorem hyperlink_aliases_spec (hAliases : GrepPrinterHyperlinkAliasesContract) :
    hyperlink.hyperlink_aliases ⦃ (v : alloc.vec.Vec HyperlinkAlias) =>
      ∃ (sl : Slice HyperlinkAlias),
        hyperlink.aliases.HYPERLINK_PATTERN_ALIASES = ok sl ∧
        v.val = sl.val ∧
        v.val.map extractedAliasToTuple =
          unixHyperlinkAliases.map HyperlinkAliasEntry.toTuple ⦄ := by
  rcases hAliases with ⟨sl, hsl_eq, hspec⟩
  rcases extracted_hyperlink_pattern_aliases with ⟨sl0, hsl0_eq, _, hmap0, _⟩
  have hsleq : sl = sl0 := ok_inj (hsl_eq.symm.trans hsl0_eq)
  subst hsleq
  apply WP.spec_mono hspec
  intro v hv
  exact ⟨sl, hsl_eq, hv, by rw [hv, hmap0]⟩

end Proofs.GrepPrinter.Hyperlink
