import Aeneas
import Ripgrep.Extraction.GrepCli.GrepCli
import Specs.Defs.GrepCli
import Proofs.GrepCli.Process

/-!
# Specifications for `grep_cli::decompress` (`Proofs.GrepCli.Decompress`)

Covers all public items of `crates/cli/src/decompress.rs`:
- `resolve_binary`
- `DecompressionMatcherBuilder`: `new`, `default`, `defaults`, `try_associate`,
  `associate`, `build`
- `DecompressionMatcher`: `new`, `default`, `command`, `has_command`
- `DecompressionReaderBuilder`: `new`, `default`, `matcher`, `get_matcher`,
  `async_stderr`, `build`, `build_by_magic` (no-magic and magic-enabled)
- `DecompressionReader`: `new`, `close`, `<DecompressionReader as io::Read>::read`
-/

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec
open Specs.Utf8 Specs.GrepCli

namespace grep_cli

open decompress.DecompressionMatcherBuilder decompress.DecompressionMatcherBuilder.Insts
open decompress.DecompressionMatcher decompress.DecompressionMatcher.Insts
open decompress.DecompressionReaderBuilder decompress.DecompressionReaderBuilder.Insts
open decompress.DecompressionReader.Insts
open core.slice std.path std.ffi.os_str std.process std.fs globset

/-! ## `resolve_binary` -/

private theorem try_branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T E) ⦃
      (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T) =>
      cf = .Continue x ⦄ :=
  (WP.spec_ok _).mpr rfl
private theorem try_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) ⦃
      (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T) =>
      cf = .Break (.Err e) ⦄ :=
  (WP.spec_ok _).mpr rfl
private theorem fmt_args_new_ok {N M : Usize} (pcs : Array U8 N) (args : Array core.fmt.rt.Argument M) :
    core.fmt.Arguments.new pcs args ⦃ (_ : core.fmt.Arguments) => True ⦄ :=
  (WP.spec_ok _).mpr trivial
private theorem list_mapM_with_length_id {α : Type} (f : α → Result α)
    (hf : ∀ x, f x ⦃ (x' : α) => x' = x ⦄) :
    ∀ l : List α, List.mapM_with_length f l ⦃ (r : { l' : List α // l'.length = l.length }) =>
      r.val = l ⦄ := by
  intro l
  induction l with
  | nil =>
    unfold List.mapM_with_length
    exact (WP.spec_ok _).mpr rfl
  | cons x xs ih =>
    unfold List.mapM_with_length
    apply WP.spec_bind ih
    rintro ⟨l', hlen⟩ hxs'
    apply WP.spec_bind (hf x)
    intro x' hx'
    apply (WP.spec_ok _).mpr
    dsimp only at hxs'
    simp [hx', hxs']
private theorem slice_clone_id {T : Type} (f : T → Result T)
    (hf : ∀ x, f x ⦃ (x' : T) => x' = x ⦄) (s : Slice T) :
    Slice.clone f s ⦃ (s' : Slice T) => s' = s ⦄ := by
  unfold Slice.clone
  unfold List.clone
  apply WP.spec_bind (list_mapM_with_length_id f hf s.val)
  intro r hr
  apply (WP.spec_ok _).mpr
  exact (Slice.eq_iff _ _).mpr (by simp [hr])
private theorem clone_vec_id {T : Type} (inst : core.clone.Clone T)
    (hf : ∀ x, inst.clone x ⦃ (x' : T) => x' = x ⦄) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v ⦃ (v' : alloc.vec.Vec T) => v' = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (slice_clone_id inst.clone hf v.slice)
  intro s' hs'
  apply (WP.spec_ok _).mpr
  rw [hs']
private theorem slice_to_vec_id {T : Type} (inst : core.clone.Clone T)
    (hf : ∀ x, inst.clone x ⦃ (x' : T) => x' = x ⦄) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s ⦃ (v : alloc.vec.Vec T) => v.val = s.val ⦄ := by
  unfold alloc.slice.Slice.to_vec
  apply WP.spec_bind (slice_clone_id inst.clone hf s)
  intro s' hs'
  apply (WP.spec_ok _).mpr
  rw [hs']; rfl
private theorem vec_extend_from_slice_id {T : Type} (inst : core.clone.Clone T)
    (hf : ∀ x, inst.clone x ⦃ (x' : T) => x' = x ⦄)
    (v : alloc.vec.Vec T) (s : Slice T)
    (hcap : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice inst v s ⦃ (v' : alloc.vec.Vec T) =>
      v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hcap, ↓reduceDIte]
  unfold List.clone
  apply WP.spec_bind (list_mapM_with_length_id inst.clone hf s.val)
  intro r hr
  apply (WP.spec_ok _).mpr
  simp [hr]
private theorem decomp_cmd_clone_id
    (stdv : GrepCliStdViews)
    (h_core : GrepCliCoreContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (c : decompress.DecompressionCommand) :
    decompress.DecompressionCommand.Insts.CoreCloneClone.clone c ⦃
      (c' : decompress.DecompressionCommand) => c' = c ⦄ := by
  unfold decompress.DecompressionCommand.Insts.CoreCloneClone.clone
  apply WP.spec_bind (h_alloc.2.1 c.glob)
  intro s hs
  have hvec_u8 : ∀ v : alloc.vec.Vec U8,
      (core.clone.CloneallocvecVec core.clone.CloneU8).clone v ⦃ (v' : alloc.vec.Vec U8) => v' = v ⦄ := by
    intro v
    exact clone_vec_id core.clone.CloneU8 (fun b => (WP.spec_ok _).mpr rfl) v
  apply WP.spec_bind (h_core.2.2.2.2 (core.clone.CloneallocvecVec core.clone.CloneU8) c.magic
    (fun v _ => hvec_u8 v))
  intro o ho
  apply WP.spec_bind (h_std.2.2.2.2.2.2.2.2.2.2.2.1 c.bin)
  intro pb hpb
  apply WP.spec_bind (clone_vec_id std.ffi.os_str.OsString.Insts.CoreCloneClone
    h_std.2.2.2.2.2.2.2.2.2.2.2.2 c.args)
  intro v hv
  apply (WP.spec_ok _).mpr
  rw [hs, ho, hpb, hv]
private theorem str_to_os_string_spec (stdv : GrepCliStdViews) (h_std : GrepCliStdModel stdv)
    (s : Str) :
    (do
      let os ← std.ffi.os_str.OsStr.new Str.Insts.CoreConvertAsRefOsStr s
      std.ffi.os_str.OsStr.to_os_string os) ⦃ (o : OsString) =>
      stdv.osStringBytes o = s.val ⦄ := by
  apply WP.spec_bind (h_std.2.2.2.2.2.1 s)
  intro os hos
  apply WP.spec_mono (h_std.2.2.2.2.2.2.1 os)
  intro owned howned
  rw [howned, hos]
private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  unfold ByteArray.toList.loop
  by_cases hlt : i < bs.size
  · simp only [hlt, ↓reduceIte]
    have hstep := byteArray_toList_loop_eq bs (i + 1) (bs.get! i :: r)
    rw [hstep, List.reverse_cons, List.append_assoc]
    have hget : bs.get! i = bs.data[i] := by
      show bs.data[i]! = bs.data[i]
      exact getElem!_pos bs.data i hlt
    have hdrop : bs.data.toList.drop i = bs.data[i] :: bs.data.toList.drop (i + 1) := by
      have hlen : i < bs.data.toList.length := hlt
      rw [List.drop_eq_getElem_cons hlen]
      rfl
    rw [hget, hdrop]
    simp
  · simp only [hlt, ↓reduceIte]
    have hge : bs.data.toList.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by bs.size - i
private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop_eq]
  simp
private theorem toStr_val_eq_utf8 (s : String) (h : s.toByteArray.size ≤ U32.max)
    (heq : s.toByteArray.data.toList.map (·.toNat) = (stringUtf8Bytes s).map (·.val)) :
    (toStr s h).val = stringUtf8Bytes s := by
  unfold toStr
  rw [Slice.from_val, byteArray_toList_eq_data_toList]
  apply List.ext_getElem
  · have hl := congrArg List.length heq; simpa using hl
  · intro i hi1 hi2
    apply UScalar.eq_of_val_eq
    have hget := congrArg (fun l => l[i]?) heq
    have hi1' : i < s.toByteArray.data.toList.length := by simpa using hi1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1',
      List.getElem?_eq_getElem hi2] at hget
    injection hget with hnat
    rw [List.getElem_map]
    exact hnat
private theorem valid_utf8_of_toStr (s : String) (h : s.toByteArray.size ≤ U32.max)
    (heq : s.toByteArray.data.toList.map (·.toNat) = (stringUtf8Bytes s).map (·.val))
    (hvalid : ValidUtf8Bytes (stringUtf8Bytes s)) :
    ValidUtf8Bytes (toStr s h).val := by
  rw [toStr_val_eq_utf8 s h heq]
  exact hvalid

/-- **Spec theorem for `grep_cli::resolve_binary` (Unix target)**

On non-Windows (Unix) extraction targets, `resolve_binary` is a no-op that
returns `Ok (prog.as_ref().to_path_buf())` without searching `PATH`.
Claim: `conditional` on `h_as_ref` and `h_to_buf`. -/
@[step]
theorem decompress.resolve_binary_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path) (prog : P) (p : Path) (pb : PathBuf)
    (h_as_ref : asRefInst.as_ref prog ⦃ (r : Path) => r = p ⦄)
    (h_to_buf : Path.to_path_buf p ⦃ (r : PathBuf) => r = pb ⦄) :
    decompress.resolve_binary asRefInst prog ⦃
      (res : core.result.Result PathBuf process.CommandError) =>
      match res with
      | .Ok out => out = pb
      | .Err _ => False ⦄ := by
  unfold decompress.resolve_binary
  apply WP.spec_bind h_as_ref
  intro p1 hp1; rw [hp1]
  apply WP.spec_bind h_to_buf
  intro pb1 hpb1
  apply (WP.spec_ok _).mpr
  exact hpb1

/-! ## `DecompressionMatcherBuilder` -/

/-- **Spec theorem for `DecompressionMatcherBuilder::new`**

Constructs an empty builder with `defaults = true`.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.new_spec :
    decompress.DecompressionMatcherBuilder.new ⦃
      (b : decompress.DecompressionMatcherBuilder) =>
      b.commands.val = [] ∧ b.defaults = true ⦄ := by
  unfold decompress.DecompressionMatcherBuilder.new
  apply (WP.spec_ok _).mpr
  exact ⟨rfl, rfl⟩

/-- **Spec theorem for `<DecompressionMatcherBuilder as Default>::default`**

Defaults to `DecompressionMatcherBuilder::new` (`commands = []`, `defaults = true`).
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.default_spec :
    decompMatcherBuilderDefault ⦃
      (b : decompress.DecompressionMatcherBuilder) =>
      b.commands.val = [] ∧ b.defaults = true ⦄ := by
  unfold decompMatcherBuilderDefault
    decompress.DecompressionMatcherBuilder.Insts.CoreDefaultDefault.default
  exact decompress.DecompressionMatcherBuilder.new_spec

/-- **Spec theorem for `DecompressionMatcherBuilder::defaults`**

Updates only `defaults` to `yes`, preserving `commands`, with identity
write-back.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.defaults_spec
    (self : decompress.DecompressionMatcherBuilder) (yes : Bool) :
    impl.defaults self yes ⦃
      ((b', back) : decompress.DecompressionMatcherBuilder ×
        (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
      b' = { self with defaults := yes } ∧ ∀ b, back b = b ⦄ := by
  unfold impl.defaults
  apply (WP.spec_ok _).mpr
  exact ⟨rfl, fun _ => rfl⟩

private theorem try_resolve_binary_is_exe_spec
    (env : ResolveBinaryEnv) (stdv : GrepCliStdViews) (iv : IoErrView)
    (h_res : ResolveBinaryBoundaryModel env stdv iv)
    (p : Path) :
    decompress.try_resolve_binary.is_exe p ⦃ (b : Bool) => b = env.isExe p ⦄ := by
  unfold decompress.try_resolve_binary.is_exe
  apply WP.spec_bind (h_res.2.2.2.2.2.2.1 p)
  intro r hr
  cases r with
  | Err _ =>
    apply (WP.spec_ok _).mpr
    exact hr.symm
  | Ok md =>
    apply WP.spec_bind hr
    intro b hb
    apply (WP.spec_ok _).mpr
    cases b with
    | true => simpa using hb
    | false => simpa using hb
private theorem com_len_le : "com".toByteArray.size ≤ U32.max := by
  have h : "com".toByteArray.size = 3 := by decide
  rw [h]; scalar_tac
private theorem exe_len_le : "exe".toByteArray.size ≤ U32.max := by
  have h : "exe".toByteArray.size = 3 := by decide
  rw [h]; scalar_tac
private theorem path_err_len_le :
    "system PATH environment variable not found".toByteArray.size ≤ U32.max := by
  have h : "system PATH environment variable not found".toByteArray.size = 42 := by decide
  rw [h]; scalar_tac
private theorem toStr_com_val : (toStr "com" com_len_le).val = stringUtf8Bytes "com" :=
  toStr_val_eq_utf8 "com" com_len_le (by decide)
private theorem toStr_exe_val : (toStr "exe" exe_len_le).val = stringUtf8Bytes "exe" :=
  toStr_val_eq_utf8 "exe" exe_len_le (by decide)
private theorem toStr_path_err_valid :
    ValidUtf8Bytes (toStr "system PATH environment variable not found" path_err_len_le).val :=
  valid_utf8_of_toStr "system PATH environment variable not found" path_err_len_le
    (by decide) (by unfold ValidUtf8Bytes; decide)
private theorem try_resolve_binary_loop_spec
    (env : ResolveBinaryEnv) (stdv : GrepCliStdViews) (iv : IoErrView)
    (h_res : ResolveBinaryBoundaryModel env stdv iv)
    (iterOf : List PathBuf → std.env.SplitPaths)
    (h_next : ∀ ds, splitPathsNext (iterOf ds) ⦃
      ((o, it') : Option PathBuf × std.env.SplitPaths) =>
      match ds with
      | [] => o = none ∧ it' = iterOf []
      | d :: rest => o = some d ∧ it' = iterOf rest ⦄)
    (prog : Path) (dirs : List PathBuf) :
    decompress.try_resolve_binary_loop (iterOf dirs) prog ⦃
      (o : Option PathBuf) => o = resolveBinaryPure.scan env stdv prog dirs ⦄ := by
  induction dirs with
  | nil =>
    unfold decompress.try_resolve_binary_loop
    rw [loop]
    have hbody : decompress.try_resolve_binary_loop.body prog (iterOf []) ⦃
        (cf : ControlFlow std.env.SplitPaths (Option PathBuf)) => cf = .done none ⦄ := by
      unfold decompress.try_resolve_binary_loop.body
      apply WP.spec_bind (h_next [])
      rintro ⟨o, it'⟩ ⟨rfl, _⟩
      exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbody
    intro cf hcf; rw [hcf]
    exact (WP.spec_ok _).mpr rfl
  | cons d rest ih =>
    unfold decompress.try_resolve_binary_loop
    rw [loop]
    have hbody : decompress.try_resolve_binary_loop.body prog (iterOf (d :: rest)) ⦃
        (cf : ControlFlow std.env.SplitPaths (Option PathBuf)) =>
        let dp := stdv.pathBufToPath d
        if (stdv.pathBytes dp).isEmpty then
          cf = .cont (iterOf rest)
        else
          let cand := env.pathJoin dp prog
          let cp := stdv.pathBufToPath cand
          if env.isExe cp then
            cf = .done (some (stdv.pathToBuf cp))
          else if !env.pathHasExt cp then
            let pCom := env.pathWithExt cp (stringUtf8Bytes "com")
            if env.isExe (stdv.pathBufToPath pCom) then
              cf = .done (some pCom)
            else
              let pExe := env.pathWithExt cp (stringUtf8Bytes "exe")
              if env.isExe (stdv.pathBufToPath pExe) then
                cf = .done (some pExe)
              else cf = .cont (iterOf rest)
          else cf = .cont (iterOf rest) ⦄ := by
      unfold decompress.try_resolve_binary_loop.body
      apply WP.spec_bind (h_next (d :: rest))
      rintro ⟨o, it1⟩ ⟨rfl, rfl⟩
      apply WP.spec_bind (h_res.2.2.1 d)
      intro p hp; rw [hp]
      apply WP.spec_bind (h_res.2.2.2.1 (stdv.pathBufToPath d))
      intro os hos; rw [hos]
      apply WP.spec_bind (h_res.2.2.2.2.1 (stdv.pathToOsStr (stdv.pathBufToPath d)))
      intro b hb; rw [hb]
      cases hemp : (stdv.pathBytes (stdv.pathBufToPath d)).isEmpty with
      | true =>
        have hb' : (stdv.osBytes (stdv.pathToOsStr (stdv.pathBufToPath d))).isEmpty = true := hemp
        simp only [hb', ↓reduceIte]
        apply (WP.spec_ok _).mpr
        simp only [hemp, ↓reduceIte]
      | false =>
        have hb' : (stdv.osBytes (stdv.pathToOsStr (stdv.pathBufToPath d))).isEmpty = false := hemp
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (h_res.2.2.2.2.2.1 (stdv.pathBufToPath d) prog)
        intro abs_prog habs; rw [habs]
        apply WP.spec_bind (h_res.2.2.1 (env.pathJoin (stdv.pathBufToPath d) prog))
        intro p1 hp1; rw [hp1]
        apply WP.spec_bind (try_resolve_binary_is_exe_spec env stdv iv h_res _)
        intro b1 hb1; rw [hb1]
        cases hexe1 : env.isExe (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) with
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (h_res.2.1 _)
          intro pb hpb; rw [hpb]
          apply (WP.spec_ok _).mpr
          simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (h_res.2.2.2.2.2.2.2.1 _)
          intro o1 ho1
          have his_none : core.option.Option.is_none o1 = !env.pathHasExt
              (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) := by
            rw [← ho1]
            cases o1 <;> rfl
          rw [his_none]
          cases hext : env.pathHasExt (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            apply (WP.spec_ok _).mpr
            simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            apply WP.spec_bind (h_res.2.2.2.2.2.2.2.2.1 _ (toStr "com" com_len_le))
            intro p_com hp_com
            rw [toStr_com_val] at hp_com
            rw [hp_com]
            apply WP.spec_bind (h_res.2.2.1 _)
            intro p2 hp2; rw [hp2]
            apply WP.spec_bind (try_resolve_binary_is_exe_spec env stdv iv h_res _)
            intro b3 hb3; rw [hb3]
            cases hcom_exe : env.isExe (stdv.pathBufToPath (env.pathWithExt
                (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) (stringUtf8Bytes "com"))) with
            | true =>
              simp only [↓reduceIte]
              apply (WP.spec_ok _).mpr
              simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              apply WP.spec_bind (h_res.2.2.2.2.2.2.2.2.1 _ (toStr "exe" exe_len_le))
              intro p_exe hp_exe
              rw [toStr_exe_val] at hp_exe
              rw [hp_exe]
              apply WP.spec_bind (h_res.2.2.1 _)
              intro p3 hp3; rw [hp3]
              apply WP.spec_bind (try_resolve_binary_is_exe_spec env stdv iv h_res _)
              intro b4 hb4; rw [hb4]
              cases hexe_exe : env.isExe (stdv.pathBufToPath (env.pathWithExt
                  (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) (stringUtf8Bytes "exe"))) with
              | true =>
                simp only [↓reduceIte]
                apply (WP.spec_ok _).mpr
                simp only [hemp, Bool.false_eq_true, ↓reduceIte]
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply (WP.spec_ok _).mpr
                simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind hbody
    intro cf hcf
    dsimp only at hcf
    unfold resolveBinaryPure.scan
    dsimp only
    cases hemp : (stdv.pathBytes (stdv.pathBufToPath d)).isEmpty with
    | true =>
      simp only [hemp, ↓reduceIte] at hcf ⊢
      rw [hcf]; exact ih
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
      cases hexe1 : env.isExe (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) with
      | true =>
        simp only [hexe1, ↓reduceIte] at hcf ⊢
        rw [hcf]; exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [hexe1, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
        cases hext : env.pathHasExt (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) with
        | true =>
          simp only [hext, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
          rw [hcf]; exact ih
        | false =>
          simp only [hext, Bool.not_false, ↓reduceIte] at hcf ⊢
          cases hcom : env.isExe (stdv.pathBufToPath (env.pathWithExt
              (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) (stringUtf8Bytes "com"))) with
          | true =>
            simp only [hcom, ↓reduceIte] at hcf ⊢
            rw [hcf]; exact (WP.spec_ok _).mpr rfl
          | false =>
            simp only [hcom, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
            cases hexe : env.isExe (stdv.pathBufToPath (env.pathWithExt
                (stdv.pathBufToPath (env.pathJoin (stdv.pathBufToPath d) prog)) (stringUtf8Bytes "exe"))) with
            | true =>
              simp only [hexe, ↓reduceIte] at hcf ⊢
              rw [hcf]; exact (WP.spec_ok _).mpr rfl
            | false =>
              simp only [hexe, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
              rw [hcf]; exact ih
private theorem try_resolve_binary_spec
    (env : ResolveBinaryEnv) (stdv : GrepCliStdViews) (iv : IoErrView)
    (pVal : Path)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_std : GrepCliStdModel stdv)
    (h_res : ResolveBinaryBoundaryModel env stdv iv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_alloc : GrepCliAllocContract) :
    decompress.try_resolve_binary
      (Shared0T.Insts.CoreConvertAsRef std.path.Path.Insts.CoreConvertAsRefPath) pVal ⦃
      (res : core.result.Result PathBuf process.CommandError) =>
      match resolveBinaryPure env stdv pVal, res with
      | some bin, .Ok out => out = bin
      | none, .Err err => ∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other
      | _, _ => False ⦄ := by
  unfold decompress.try_resolve_binary
  apply WP.spec_bind (h_shared_as_ref std.path.Path.Insts.CoreConvertAsRefPath pVal
    (fun r => r = pVal) (h_std.2.2.2.2.2.2.2.2.2.2.1 pVal))
  intro prog1 hp1; rw [hp1]
  apply WP.spec_bind (h_res.1 pVal)
  intro b hb; rw [hb]
  unfold resolveBinaryPure
  cases habs : stdv.pathIsAbs pVal with
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (h_res.2.1 pVal)
    intro pb hpb
    apply (WP.spec_ok _).mpr
    exact hpb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h_res.2.2.2.2.2.2.2.2.2.2.1 with ⟨iterOf, h_var, h_next⟩
    apply WP.spec_bind h_var
    intro o ho
    cases hpv : env.pathVar with
    | none =>
      rw [hpv] at ho
      cases o with
      | some _ => exact False.elim ho
      | none =>
        apply WP.spec_bind (h_res.2.2.2.2.2.2.2.2.2.2.2.1 _ toStr_path_err_valid)
        intro e he
        unfold process.CommandError.io
        apply WP.spec_bind ((WP.spec_ok (p := fun ce => ce = { kind := .Io e })
          ({ kind := .Io e } : process.CommandError)).mpr rfl)
        intro ce hce; rw [hce]
        apply (WP.spec_ok _).mpr
        exact ⟨e, rfl, he.1⟩
    | some dirs =>
      rw [hpv] at ho
      cases o with
      | none => exact False.elim ho
      | some raw =>
        apply WP.spec_bind ho
        intro it hit; rw [hit]
        apply WP.spec_bind (try_resolve_binary_loop_spec env stdv iv h_res iterOf h_next pVal dirs)
        intro resolved hres_eq; rw [hres_eq]
        cases hscan : resolveBinaryPure.scan env stdv pVal dirs with
        | some bin =>
          apply (WP.spec_ok _).mpr
          dsimp only; rw [hscan]
        | none =>
          apply WP.spec_bind (h_res.2.2.2.2.2.2.2.2.2.1 pVal)
          intro args _
          have ha : core.fmt.rt.Argument.new_display std.path.Display.Insts.CoreFmtDisplay args ⦃
              (_ : core.fmt.rt.Argument) => True ⦄ := (WP.spec_ok _).mpr trivial
          apply WP.spec_bind ha
          intro a _
          apply WP.spec_bind (fmt_args_new_ok _ _)
          intro a1 _
          apply WP.spec_bind (h_alloc.2.2.2.2.1 a1)
          intro s _
          apply WP.spec_bind (h_hint.1 s)
          intro msg _
          apply WP.spec_bind (h_res.2.2.2.2.2.2.2.2.2.2.2.2 msg)
          intro e he
          unfold process.CommandError.io
          apply WP.spec_bind ((WP.spec_ok (p := fun ce => ce = { kind := .Io e })
            ({ kind := .Io e } : process.CommandError)).mpr rfl)
          intro ce hce; rw [hce]
          apply (WP.spec_ok _).mpr
          dsimp only; rw [hscan]
          exact ⟨e, rfl, he.1⟩

/-- **Spec theorem for `DecompressionMatcherBuilder::try_associate`**

Resolves `program` against the independent PATH/filesystem environment `env`
via `ResolveBinaryBoundaryModel env stdv iv` (deriving `try_resolve_binary`
from `resolveBinaryPure env stdv pVal` without assuming the transparent helper).
On `some resolvedBin`, collects the supplied finite `args` iterator in exact
source order preserving argument byte values under `stdv.osBytes` via
`CollectOsArgsModel`, and appends the exact rule `{ glob := globStr,
magic := none, bin := resolvedBin, args := collectedArgs }` to `self.commands`
(with identity write-back on `Ok`); on `none`, returns `Err { kind := .Io ioe }`
(`iv.kind ioe = .other`) without invoking `args` collection and leaves `self`
completely unchanged.
Claim: `conditional` on `h_utf8`, `h_as_ref`, `h_path_new`, `h_shared_as_ref`,
`h_std`, `h_resolve_env`, `h_hint`, `h_collect`, `h_args_cap`,
`GrepCliAllocContract`, and `h_cap`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.try_associate_spec
    {P I A It : Type}
    (asRefP : core.convert.AsRef P OsStr)
    (iterInst : IntoIterT I A It)
    (asRefA : core.convert.AsRef A OsStr)
    (env : ResolveBinaryEnv) (stdv : GrepCliStdViews) (iv : IoErrView)
    (self : decompress.DecompressionMatcherBuilder)
    (glob : Str) (program : P) (args : I)
    (osVal : OsStr) (pVal : Path)
    (elemsOf : I → List A) (argBytes : A → List U8)
    (h_utf8 : ValidUtf8Bytes glob.val)
    (h_as_ref : asRefP.as_ref program ⦃ (o : OsStr) => o = osVal ⦄)
    (h_path_new : Path.new osStrAsRefOsStrInst osVal ⦃ (p : Path) => p = pVal ⦄)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_std : GrepCliStdModel stdv)
    (h_resolve_env : ResolveBinaryBoundaryModel env stdv iv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_arg_as_ref : ∀ a : A, asRefA.as_ref a ⦃ (os : OsStr) => stdv.osBytes os = argBytes a ⦄)
    (h_collect : CollectOsArgsModel stdv iterInst asRefA elemsOf argBytes
      (decompress.collect_os_args iterInst asRefA))
    (h_args_cap : (elemsOf args).length ≤ Usize.max)
    (h_alloc : GrepCliAllocContract)
    (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
    try_associate asRefP iterInst asRefA self glob program args ⦃
      ((res, back) :
        core.result.Result decompress.DecompressionMatcherBuilder process.CommandError ×
        (core.result.Result decompress.DecompressionMatcherBuilder process.CommandError →
          decompress.DecompressionMatcherBuilder)) =>
      match resolveBinaryPure env stdv pVal, res with
      | some bin, .Ok b =>
        b.defaults = self.defaults ∧
        (∃ cmd : decompress.DecompressionCommand,
          stringUtf8Bytes cmd.glob = glob.val ∧
          cmd.magic = none ∧
          cmd.bin = bin ∧
          (cmd.args.val).map stdv.osStringBytes = (elemsOf args).map argBytes ∧
          builderCmds b = builderCmds self ++ [cmd]) ∧
        (∀ b', back (.Ok b') = b') ∧
        (∀ e', back (.Err e') = b)
      | none, .Err err =>
        (∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other) ∧
        ∀ r, back r = self
      | _, _ => False ⦄ := by
  unfold try_associate
  apply WP.spec_bind (h_alloc.2.2.2.2.2 glob h_utf8)
  intro glob1 hglob1
  apply WP.spec_bind h_as_ref
  intro os hos; rw [hos]
  apply WP.spec_bind h_path_new
  intro p hp; rw [hp]
  apply WP.spec_bind (try_resolve_binary_spec env stdv iv pVal h_shared_as_ref h_std h_resolve_env h_hint h_alloc)
  intro r hr
  cases hrb : resolveBinaryPure env stdv pVal with
  | none =>
    rw [hrb] at hr
    cases r with
    | Ok _ => exact False.elim hr
    | Err e =>
      apply (WP.spec_ok _).mpr
      exact ⟨hr, fun _ => rfl⟩
  | some bin =>
    rw [hrb] at hr
    cases r with
    | Err _ => exact False.elim hr
    | Ok b =>
      rw [hr]
      apply WP.spec_bind (h_collect h_arg_as_ref args h_args_cap)
      intro args1 hargs1
      have hlen_lt : self.commands.length < Usize.max := by
        simp only [alloc.vec.Vec.length]; unfold builderCmds at h_cap; scalar_tac
      let cmd : decompress.DecompressionCommand :=
        { glob := glob1, magic := none, bin := bin, args := args1 }
      have hpush : alloc.vec.Vec.push self.commands cmd ⦃
          (v : alloc.vec.Vec decompress.DecompressionCommand) =>
          v.val = self.commands.val ++ [cmd] ⦄ := by step*
      apply WP.spec_bind hpush
      intro v hv
      apply (WP.spec_ok _).mpr
      refine ⟨rfl, ⟨cmd, hglob1, rfl, rfl, hargs1, ?_⟩, fun _ => rfl, fun _ => rfl⟩
      unfold builderCmds; exact hv

/-- **Spec theorem for `DecompressionMatcherBuilder::associate`**

Delegates to `try_associate`, appending the exact custom rule with ordered
argument byte values on `resolveBinaryPure env stdv pVal = some bin` and
leaving `self` completely unchanged on resolution failure, with identity
write-back.
Claim: `conditional` on the same independent environment hypotheses as
`try_associate_spec`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.associate_spec
    {P I A It : Type}
    (asRefP : core.convert.AsRef P OsStr)
    (iterInst : IntoIterT I A It)
    (asRefA : core.convert.AsRef A OsStr)
    (env : ResolveBinaryEnv) (stdv : GrepCliStdViews) (iv : IoErrView)
    (self : decompress.DecompressionMatcherBuilder)
    (glob : Str) (program : P) (args : I)
    (osVal : OsStr) (pVal : Path)
    (elemsOf : I → List A) (argBytes : A → List U8)
    (h_utf8 : ValidUtf8Bytes glob.val)
    (h_as_ref : asRefP.as_ref program ⦃ (o : OsStr) => o = osVal ⦄)
    (h_path_new : Path.new osStrAsRefOsStrInst osVal ⦃ (p : Path) => p = pVal ⦄)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_std : GrepCliStdModel stdv)
    (h_resolve_env : ResolveBinaryBoundaryModel env stdv iv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_arg_as_ref : ∀ a : A, asRefA.as_ref a ⦃ (os : OsStr) => stdv.osBytes os = argBytes a ⦄)
    (h_collect : CollectOsArgsModel stdv iterInst asRefA elemsOf argBytes
      (decompress.collect_os_args iterInst asRefA))
    (h_args_cap : (elemsOf args).length ≤ Usize.max)
    (h_alloc : GrepCliAllocContract)
    (h_cap : (builderCmds self).length + 1 ≤ Usize.max) :
    associate asRefP iterInst asRefA self glob program args ⦃
      ((b', back) : decompress.DecompressionMatcherBuilder ×
        (decompress.DecompressionMatcherBuilder → decompress.DecompressionMatcherBuilder)) =>
      (∀ b, back b = b) ∧
      b'.defaults = self.defaults ∧
      match resolveBinaryPure env stdv pVal with
      | some bin =>
        ∃ cmd : decompress.DecompressionCommand,
          stringUtf8Bytes cmd.glob = glob.val ∧
          cmd.magic = none ∧
          cmd.bin = bin ∧
          (cmd.args.val).map stdv.osStringBytes = (elemsOf args).map argBytes ∧
          builderCmds b' = builderCmds self ++ [cmd]
      | none => b' = self ⦄ := by
  unfold associate
  apply WP.spec_bind (decompress.DecompressionMatcherBuilder.try_associate_spec
    asRefP iterInst asRefA env stdv iv self glob program args osVal pVal elemsOf argBytes
    h_utf8 h_as_ref h_path_new h_shared_as_ref h_std h_resolve_env h_hint h_arg_as_ref
    h_collect h_args_cap h_alloc h_cap)
  rintro ⟨r, back⟩ hta
  cases hrb : resolveBinaryPure env stdv pVal with
  | none =>
    rw [hrb] at hta
    cases r with
    | Ok _ => exact False.elim hta
    | Err e =>
      rcases hta with ⟨_, hback⟩
      apply (WP.spec_ok _).mpr
      exact ⟨fun _ => rfl, by rw [hback], hback (.Err e)⟩
  | some bin =>
    rw [hrb] at hta
    cases r with
    | Err _ => exact False.elim hta
    | Ok b =>
      rcases hta with ⟨hdef, hcmd, hback_ok, _⟩
      apply (WP.spec_ok _).mpr
      refine ⟨fun _ => rfl, ?_, ?_⟩
      · rw [hback_ok]; exact hdef
      · rw [hback_ok]; exact hcmd

private theorem default_decomp_add_spec
    (stdv : GrepCliStdViews)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (glob : Str) (magic : Option (Slice U8)) (prog a1 a2 : Str)
    (a3 a4 : Option Str)
    (cmds : alloc.vec.Vec decompress.DecompressionCommand)
    (h_glob_utf8 : ValidUtf8Bytes glob.val)
    (h_cap : cmds.val.length + 1 ≤ Usize.max) :
    decompress.default_decompression_commands.add glob magic prog a1 a2 a3 a4 cmds ⦃
      (out : alloc.vec.Vec decompress.DecompressionCommand) =>
      ∃ cmd : decompress.DecompressionCommand,
        out.val = cmds.val ++ [cmd] ∧
        stringUtf8Bytes cmd.glob = glob.val ∧
        cmd.magic.map (·.val) = magic.map (·.val) ∧
        stdv.pathBufBytes cmd.bin = prog.val ∧
        (cmd.args.val).map stdv.osStringBytes =
          [a1.val, a2.val] ++ (match a3 with | some s => [s.val] | none => []) ++
            (match a4 with | some s => [s.val] | none => []) ⦄ := by
  unfold decompress.default_decompression_commands.add
  apply WP.spec_bind (h_std.2.2.2.2.2.2.2.1 prog)
  intro p hp
  have hrb : decompress.resolve_binary
      (Shared0T.Insts.CoreConvertAsRef std.path.Path.Insts.CoreConvertAsRefPath) p ⦃
      (res : core.result.Result PathBuf process.CommandError) =>
      ∃ bin : PathBuf, res = .Ok bin ∧ stdv.pathBufBytes bin = prog.val ⦄ := by
    unfold decompress.resolve_binary
    apply WP.spec_bind (h_shared_as_ref std.path.Path.Insts.CoreConvertAsRefPath p (fun r => r = p)
      (h_std.2.2.2.2.2.2.2.2.2.2.1 p))
    intro p1 hp1; rw [hp1]
    apply WP.spec_bind (h_std.2.2.2.2.2.2.2.2.2.1 p)
    rintro pb ⟨_, hpb⟩
    apply (WP.spec_ok _).mpr
    exact ⟨pb, rfl, by rw [hpb, hp]⟩
  apply WP.spec_bind hrb
  rintro r ⟨bin, rfl, hbuf_bytes⟩
  apply WP.spec_bind (h_alloc.2.2.2.2.2 glob h_glob_utf8)
  intro s hs
  have hcmds_lt : cmds.length < Usize.max := by
    simp only [alloc.vec.Vec.length]; exact h_cap
  -- helper for building args + pushing
  have build_args_push : ∀ (mVal : Option (alloc.vec.Vec U8)),
      mVal.map (·.val) = magic.map (·.val) →
      (do
        let os ← std.ffi.os_str.OsStr.new Str.Insts.CoreConvertAsRefOsStr a1
        let os1 ← std.ffi.os_str.OsStr.to_os_string os
        let os2 ← std.ffi.os_str.OsStr.new Str.Insts.CoreConvertAsRefOsStr a2
        let os3 ← std.ffi.os_str.OsStr.to_os_string os2
        let y ←
          lift (Std.Array.to_slice (Array.make 2#usize [ os1, os3 ] : Array
            std.ffi.os_str.OsString 2#usize))
        let ret := alloc.slice.Slice.into_vec y
        match a3 with
        | none =>
          match a4 with
          | none =>
            alloc.vec.Vec.push cmds
              ({ glob := s, magic := mVal, bin := bin, args := ret } :
              decompress.DecompressionCommand)
          | some s1 =>
            let os4 ← std.ffi.os_str.OsStr.new Str.Insts.CoreConvertAsRefOsStr s1
            let os5 ← std.ffi.os_str.OsStr.to_os_string os4
            let ret1 ← alloc.vec.Vec.push ret os5
            alloc.vec.Vec.push cmds
              ({ glob := s, magic := mVal, bin := bin, args := ret1 } :
              decompress.DecompressionCommand)
        | some s1 =>
          let os4 ← std.ffi.os_str.OsStr.new Str.Insts.CoreConvertAsRefOsStr s1
          let os5 ← std.ffi.os_str.OsStr.to_os_string os4
          let ret1 ← alloc.vec.Vec.push ret os5
          match a4 with
          | none =>
            alloc.vec.Vec.push cmds
              ({ glob := s, magic := mVal, bin := bin, args := ret1 } :
              decompress.DecompressionCommand)
          | some s2 =>
            let os6 ← std.ffi.os_str.OsStr.new Str.Insts.CoreConvertAsRefOsStr s2
            let os7 ← std.ffi.os_str.OsStr.to_os_string os6
            let ret2 ← alloc.vec.Vec.push ret1 os7
            alloc.vec.Vec.push cmds
              ({ glob := s, magic := mVal, bin := bin, args := ret2 } :
              decompress.DecompressionCommand)) ⦃
      (out : alloc.vec.Vec decompress.DecompressionCommand) =>
      ∃ cmd : decompress.DecompressionCommand,
        out.val = cmds.val ++ [cmd] ∧
        stringUtf8Bytes cmd.glob = glob.val ∧
        cmd.magic.map (·.val) = magic.map (·.val) ∧
        stdv.pathBufBytes cmd.bin = prog.val ∧
        (cmd.args.val).map stdv.osStringBytes =
          [a1.val, a2.val] ++ (match a3 with | some s => [s.val] | none => []) ++
            (match a4 with | some s => [s.val] | none => []) ⦄ := by
    intro mVal hmVal
    apply WP.spec_bind (h_std.2.2.2.2.2.1 a1)
    intro os hos
    apply WP.spec_bind (h_std.2.2.2.2.2.2.1 os)
    intro os1 hos1; rw [hos] at hos1
    apply WP.spec_bind (h_std.2.2.2.2.2.1 a2)
    intro os2 hos2
    apply WP.spec_bind (h_std.2.2.2.2.2.2.1 os2)
    intro os3 hos3; rw [hos2] at hos3
    have hy : lift (Std.Array.to_slice (Array.make 2#usize [ os1, os3 ] : Array OsString 2#usize)) ⦃
        (y : Slice OsString) => y.val = [os1, os3] ⦄ := (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hy
    intro y hy_val
    have hret_val : (alloc.slice.Slice.into_vec y).val = [os1, os3] := hy_val
    have hret_len : (alloc.slice.Slice.into_vec y).length = 2 := by
      simp [alloc.vec.Vec.length, hret_val]
    cases a3 with
    | none =>
      cases a4 with
      | none =>
        let cmd : decompress.DecompressionCommand :=
          { glob := s, magic := mVal, bin := bin, args := alloc.slice.Slice.into_vec y }
        have hpush : alloc.vec.Vec.push cmds cmd ⦃
            (out : alloc.vec.Vec decompress.DecompressionCommand) => out.val = cmds.val ++ [cmd] ⦄ := by step*
        apply WP.spec_mono hpush
        intro out hout
        exact ⟨cmd, hout, hs, hmVal, hbuf_bytes, by simp [cmd, hret_val, hos1, hos3]⟩
      | some s1 =>
        apply WP.spec_bind (h_std.2.2.2.2.2.1 s1)
        intro os4 hos4
        apply WP.spec_bind (h_std.2.2.2.2.2.2.1 os4)
        intro os5 hos5; rw [hos4] at hos5
        have hpush1 : alloc.vec.Vec.push (alloc.slice.Slice.into_vec y) os5 ⦃
            (ret1 : alloc.vec.Vec OsString) => ret1.val = [os1, os3, os5] ⦄ := by
          have hlt : (alloc.slice.Slice.into_vec y).length < Usize.max := by scalar_tac
          have h : alloc.vec.Vec.push (alloc.slice.Slice.into_vec y) os5 ⦃
              (ret1 : alloc.vec.Vec OsString) =>
              ret1.val = (alloc.slice.Slice.into_vec y).val ++ [os5] ⦄ := by step*
          apply WP.spec_mono h; intro r hr; rw [hr, hret_val]; rfl
        apply WP.spec_bind hpush1
        intro ret1 hret1
        let cmd : decompress.DecompressionCommand :=
          { glob := s, magic := mVal, bin := bin, args := ret1 }
        have hpush : alloc.vec.Vec.push cmds cmd ⦃
            (out : alloc.vec.Vec decompress.DecompressionCommand) => out.val = cmds.val ++ [cmd] ⦄ := by step*
        apply WP.spec_mono hpush
        intro out hout
        exact ⟨cmd, hout, hs, hmVal, hbuf_bytes, by simp [cmd, hret1, hos1, hos3, hos5]⟩
    | some s1 =>
      apply WP.spec_bind (h_std.2.2.2.2.2.1 s1)
      intro os4 hos4
      apply WP.spec_bind (h_std.2.2.2.2.2.2.1 os4)
      intro os5 hos5; rw [hos4] at hos5
      have hpush1 : alloc.vec.Vec.push (alloc.slice.Slice.into_vec y) os5 ⦃
          (ret1 : alloc.vec.Vec OsString) => ret1.val = [os1, os3, os5] ⦄ := by
        have hlt : (alloc.slice.Slice.into_vec y).length < Usize.max := by scalar_tac
        have h : alloc.vec.Vec.push (alloc.slice.Slice.into_vec y) os5 ⦃
            (ret1 : alloc.vec.Vec OsString) =>
            ret1.val = (alloc.slice.Slice.into_vec y).val ++ [os5] ⦄ := by step*
        apply WP.spec_mono h; intro r hr; rw [hr, hret_val]; rfl
      apply WP.spec_bind hpush1
      intro ret1 hret1
      cases a4 with
      | none =>
        let cmd : decompress.DecompressionCommand :=
          { glob := s, magic := mVal, bin := bin, args := ret1 }
        have hpush : alloc.vec.Vec.push cmds cmd ⦃
            (out : alloc.vec.Vec decompress.DecompressionCommand) => out.val = cmds.val ++ [cmd] ⦄ := by step*
        apply WP.spec_mono hpush
        intro out hout
        exact ⟨cmd, hout, hs, hmVal, hbuf_bytes, by simp [cmd, hret1, hos1, hos3, hos5]⟩
      | some s2 =>
        apply WP.spec_bind (h_std.2.2.2.2.2.1 s2)
        intro os6 hos6
        apply WP.spec_bind (h_std.2.2.2.2.2.2.1 os6)
        intro os7 hos7; rw [hos6] at hos7
        have hpush2 : alloc.vec.Vec.push ret1 os7 ⦃
            (ret2 : alloc.vec.Vec OsString) => ret2.val = [os1, os3, os5, os7] ⦄ := by
          have hlt : ret1.length < Usize.max := by
            simp only [alloc.vec.Vec.length, hret1]; scalar_tac
          have h : alloc.vec.Vec.push ret1 os7 ⦃
              (ret2 : alloc.vec.Vec OsString) => ret2.val = ret1.val ++ [os7] ⦄ := by step*
          apply WP.spec_mono h; intro r hr; rw [hr, hret1]; rfl
        apply WP.spec_bind hpush2
        intro ret2 hret2
        let cmd : decompress.DecompressionCommand :=
          { glob := s, magic := mVal, bin := bin, args := ret2 }
        have hpush : alloc.vec.Vec.push cmds cmd ⦃
            (out : alloc.vec.Vec decompress.DecompressionCommand) => out.val = cmds.val ++ [cmd] ⦄ := by step*
        apply WP.spec_mono hpush
        intro out hout
        exact ⟨cmd, hout, hs, hmVal, hbuf_bytes, by simp [cmd, hret2, hos1, hos3, hos5, hos7]⟩
  cases magic with
  | none => exact build_args_push none rfl
  | some m =>
    apply WP.spec_bind (slice_to_vec_id core.clone.CloneU8 (fun _ => (WP.spec_ok _).mpr rfl) m)
    intro v hv
    exact build_args_push (some v) (by simp [hv])
private theorem default_decompression_commands_spec
    (stdv : GrepCliStdViews)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv) :
    decompress.default_decompression_commands ⦃
      (out : alloc.vec.Vec decompress.DecompressionCommand) =>
      MatchesUnixDefaultDecompTable stdv out.val ⦄ := by
  unfold decompress.default_decompression_commands
  have hnew_len : (alloc.vec.Vec.new decompress.DecompressionCommand).val.length = 0 := rfl
  have hs0 : lift (Array.to_slice (Array.make 2#usize [31#u8, 139#u8])) ⦃
      (s : Slice U8) => s.val = [31#u8, 139#u8] ⦄ := (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hs0; intro s0 hs0v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.gz" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds0 ⟨c0, hc0, hg0, hm0, hp0, ha0⟩
  have hlen0 : cmds0.val.length = 1 := by simp [hc0]
  apply WP.spec_bind hs0; intro s1 hs1v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.tgz" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds1 ⟨c1, hc1, hg1, hm1, hp1, ha1⟩
  have hlen1 : cmds1.val.length = 2 := by simp [hc1, hlen0]
  have hs2 : lift (Array.to_slice (Array.make 3#usize [66#u8, 90#u8, 104#u8])) ⦃
      (s : Slice U8) => s.val = [66#u8, 90#u8, 104#u8] ⦄ := (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hs2; intro s2 hs2v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.bz2" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds2 ⟨c2, hc2, hg2, hm2, hp2, ha2⟩
  have hlen2 : cmds2.val.length = 3 := by simp [hc2, hlen1]
  apply WP.spec_bind hs2; intro s3 hs3v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.tbz2" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds3 ⟨c3, hc3, hg3, hm3, hp3, ha3⟩
  have hlen3 : cmds3.val.length = 4 := by simp [hc3, hlen2]
  have hs4 : lift (Array.to_slice (Array.make 6#usize [253#u8, 55#u8, 122#u8, 88#u8, 90#u8, 0#u8])) ⦃
      (s : Slice U8) => s.val = [253#u8, 55#u8, 122#u8, 88#u8, 90#u8, 0#u8] ⦄ := (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hs4; intro s4 hs4v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.xz" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds4 ⟨c4, hc4, hg4, hm4, hp4, ha4⟩
  have hlen4 : cmds4.val.length = 5 := by simp [hc4, hlen3]
  apply WP.spec_bind hs4; intro s5 hs5v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.txz" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds5 ⟨c5, hc5, hg5, hm5, hp5, ha5⟩
  have hlen5 : cmds5.val.length = 6 := by simp [hc5, hlen4]
  have hs6 : lift (Array.to_slice (Array.make 4#usize [4#u8, 34#u8, 77#u8, 24#u8])) ⦃
      (s : Slice U8) => s.val = [4#u8, 34#u8, 77#u8, 24#u8] ⦄ := (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hs6; intro s6 hs6v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.lz4" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds6 ⟨c6, hc6, hg6, hm6, hp6, ha6⟩
  have hlen6 : cmds6.val.length = 7 := by simp [hc6, hlen5]
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.lzma" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds7 ⟨c7, hc7, hg7, hm7, hp7, ha7⟩
  have hlen7 : cmds7.val.length = 8 := by simp [hc7, hlen6]
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.br" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds8 ⟨c8, hc8, hg8, hm8, hp8, ha8⟩
  have hlen8 : cmds8.val.length = 9 := by simp [hc8, hlen7]
  have hs7 : lift (Array.to_slice (Array.make 4#usize [40#u8, 181#u8, 47#u8, 253#u8])) ⦃
      (s : Slice U8) => s.val = [40#u8, 181#u8, 47#u8, 253#u8] ⦄ := (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hs7; intro s7 hs7v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.zst" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds9 ⟨c9, hc9, hg9, hm9, hp9, ha9⟩
  have hlen9 : cmds9.val.length = 10 := by simp [hc9, hlen8]
  apply WP.spec_bind hs7; intro s8 hs8v
  apply WP.spec_bind (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.zstd" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro cmds10 ⟨c10, hc10, hg10, hm10, hp10, ha10⟩
  have hlen10 : cmds10.val.length = 11 := by simp [hc10, hlen9]
  have hs9 : lift (Array.to_slice (Array.make 2#usize [31#u8, 157#u8])) ⦃
      (s : Slice U8) => s.val = [31#u8, 157#u8] ⦄ := (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hs9; intro s9 hs9v
  apply WP.spec_mono (default_decomp_add_spec stdv h_shared_as_ref h_alloc h_std _ _ _ _ _ _ _ _
    (valid_utf8_of_toStr "*.Z" _ (by decide) (by unfold ValidUtf8Bytes; decide)) (by scalar_tac))
  rintro out ⟨c11, hc11, hg11, hm11, hp11, ha11⟩
  have hout_eq : out.val = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11] := by
    have hnew : (alloc.vec.Vec.new decompress.DecompressionCommand).val = [] := rfl
    simp [hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0, hnew]
  unfold MatchesUnixDefaultDecompTable
  refine ⟨by rw [hout_eq]; rfl, ?_⟩
  intro i
  rw [hout_eq]
  unfold unixDefaultDecompTable
  match i with
  | 0 => exact ⟨by rw [hg0, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm0, Option.map_some, hs0v],
      by rw [hp0, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha0]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 1 => exact ⟨by rw [hg1, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm1, Option.map_some, hs1v],
      by rw [hp1, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha1]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 2 => exact ⟨by rw [hg2, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm2, Option.map_some, hs2v],
      by rw [hp2, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha2]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 3 => exact ⟨by rw [hg3, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm3, Option.map_some, hs3v],
      by rw [hp3, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha3]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 4 => exact ⟨by rw [hg4, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm4, Option.map_some, hs4v],
      by rw [hp4, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha4]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 5 => exact ⟨by rw [hg5, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm5, Option.map_some, hs5v],
      by rw [hp5, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha5]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 6 => exact ⟨by rw [hg6, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm6, Option.map_some, hs6v],
      by rw [hp6, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha6]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 7 => exact ⟨by rw [hg7, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm7]; rfl,
      by rw [hp7, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha7]; simp [toStr_val_eq_utf8 "--format=lzma" _ (by decide), toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 8 => exact ⟨by rw [hg8, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm8]; rfl,
      by rw [hp8, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha8]; simp [toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 9 => exact ⟨by rw [hg9, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm9, Option.map_some, hs7v],
      by rw [hp9, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha9]; simp [toStr_val_eq_utf8 "-q" _ (by decide), toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 10 => exact ⟨by rw [hg10, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm10, Option.map_some, hs8v],
      by rw [hp10, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha10]; simp [toStr_val_eq_utf8 "-q" _ (by decide), toStr_val_eq_utf8 "-d" _ (by decide), toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | 11 => exact ⟨by rw [hg11, toStr_val_eq_utf8 _ _ (by decide)], by rw [hm11, Option.map_some, hs9v],
      by rw [hp11, toStr_val_eq_utf8 _ _ (by decide)],
      by rw [ha11]; simp [toStr_val_eq_utf8 "-c" _ (by decide), toStr_val_eq_utf8 "--" _ (by decide)]⟩
  | _ + 12 => trivial
private theorem matches_unix_table_fits (stdv : GrepCliStdViews)
    (cmds : List decompress.DecompressionCommand)
    (h : MatchesUnixDefaultDecompTable stdv cmds) :
    ∀ c ∈ cmds, StringFitsUsize c.glob := by
  intro c hc
  rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
  have hi_tab : i < unixDefaultDecompTable.length := by rw [← h.1]; exact hi
  have hspec := h.2 i
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi_tab] at hspec
  unfold StringFitsUsize
  rw [hspec.1]
  have hmax : ∀ e ∈ unixDefaultDecompTable, e.globBytes.length ≤ 10 := by decide
  have hmem := hmax unixDefaultDecompTable[i] (List.getElem_mem hi_tab)
  scalar_tac
private theorem build_loop_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_core : GrepCliCoreContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (sl : Slice decompress.DecompressionCommand)
    (h_fits : ∀ c ∈ sl.val, StringFitsUsize c.glob)
    (k : Nat) :
    ∀ (idx : Nat) (gb : GlobSetBuilder) (cmds : alloc.vec.Vec decompress.DecompressionCommand),
      idx ≤ sl.val.length →
      sl.val.length - idx = k →
      cmds.val = sl.val.take idx →
      gv.builderGlobs gb = (sl.val.take idx).map (fun c => stringUtf8Bytes c.glob) →
      decompress.DecompressionMatcherBuilder.build_loop
        { slice := sl, i := idx } gb cmds ⦃
        (res : core.result.Result decompress.DecompressionMatcher process.CommandError) =>
        let allGlobs := sl.val.map (fun c => stringUtf8Bytes c.glob)
        let remGlobs := (sl.val.drop idx).map (fun c => stringUtf8Bytes c.glob)
        let okFlag := remGlobs.all gv.globValid && gv.buildOk allGlobs
        match res with
        | .Ok m =>
          okFlag = true ∧
          matcherCmds m = sl.val ∧
          gv.gsGlobs m.globs = allGlobs
        | .Err err =>
          okFlag = false ∧
          ∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
  induction k with
  | zero =>
    intro idx gb cmds hle hk hcmds hgb
    have hge : sl.val.length ≤ idx := by scalar_tac
    have hnot_lt : ¬ idx < sl.val.length := by scalar_tac
    have htake : sl.val.take idx = sl.val := List.take_of_length_le hge
    have hdrop : sl.val.drop idx = [] := List.drop_eq_nil_of_le hge
    unfold decompress.DecompressionMatcherBuilder.build_loop
    rw [loop]
    have hbody : decompress.DecompressionMatcherBuilder.build_loop.body
        { slice := sl, i := idx } gb cmds ⦃
        (cf : ControlFlow _ (core.result.Result decompress.DecompressionMatcher process.CommandError)) =>
        match cf with
        | .cont _ => False
        | .done res =>
          match res with
          | .Ok m =>
            gv.buildOk (sl.val.map (fun c => stringUtf8Bytes c.glob)) = true ∧
            matcherCmds m = sl.val ∧
            gv.gsGlobs m.globs = sl.val.map (fun c => stringUtf8Bytes c.glob)
          | .Err err =>
            gv.buildOk (sl.val.map (fun c => stringUtf8Bytes c.glob)) = false ∧
            ∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
      unfold decompress.DecompressionMatcherBuilder.build_loop.body
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } ⦃
          (p : Option decompress.DecompressionCommand × core.slice.iter.Iter decompress.DecompressionCommand) =>
          p = (none, { slice := sl, i := idx }) ⦄ := by
        unfold core.slice.iter.IteratorSliceIter.next; simp [hnot_lt]
      apply WP.spec_bind hnext
      rintro ⟨o, it1⟩ hneq; injection hneq with ho _; rw [ho]
      apply WP.spec_bind (h_globset.2.2.2.1 gb)
      intro r hr
      rw [hgb, htake] at hr
      cases r with
      | Ok gs =>
        simp only [core.result.Result.map_err]
        apply WP.spec_bind ((WP.spec_ok (p := fun x => x = .Ok gs)
          (.Ok gs : core.result.Result GlobSet process.CommandError)).mpr rfl)
        intro r1 hr1; rw [hr1]
        apply WP.spec_bind (try_branch_ok gs)
        intro cf hcf; rw [hcf]
        apply (WP.spec_ok _).mpr
        exact ⟨hr.1, by unfold matcherCmds; rw [hcmds, htake], hr.2⟩
      | Err ge =>
        simp only [core.result.Result.map_err,
          build.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorCommandError.call_once]
        have hmap : (do
            let mapped ← do
              let e ← io_err_other globset.Error.Insts.CoreErrorError ge
              process.CommandError.io e
            ok (core.result.Result.Err mapped : core.result.Result GlobSet process.CommandError)) ⦃
            (r1 : core.result.Result GlobSet process.CommandError) =>
            ∃ ioe, r1 = .Err { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
          have hcl : (do
              let e ← io_err_other globset.Error.Insts.CoreErrorError ge
              process.CommandError.io e) ⦃ (ce : process.CommandError) =>
              ∃ ioe, ce = { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
            apply WP.spec_bind (h_io.1 globset.Error.Insts.CoreErrorError ge)
            intro e he
            unfold process.CommandError.io
            exact (WP.spec_ok _).mpr ⟨e, rfl, he⟩
          apply WP.spec_bind hcl
          rintro ce ⟨ioe, rfl, hioe⟩
          exact (WP.spec_ok _).mpr ⟨ioe, rfl, hioe⟩
        apply WP.spec_bind hmap
        rintro r1 ⟨ioe, rfl, hioe⟩
        apply WP.spec_bind (try_branch_err ({ kind := .Io ioe } : process.CommandError))
        intro cf hcf; rw [hcf]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        have hfr : (do
            let mapped ← ok ({ kind := .Io ioe } : process.CommandError)
            ok (core.result.Result.Err mapped : core.result.Result decompress.DecompressionMatcher process.CommandError)) ⦃
            (r2 : core.result.Result decompress.DecompressionMatcher process.CommandError) =>
            r2 = .Err { kind := .Io ioe } ⦄ := by
          apply WP.spec_bind ((WP.spec_ok (p := fun x => x = ({ kind := .Io ioe } : process.CommandError))
            ({ kind := .Io ioe } : process.CommandError)).mpr rfl)
          intro m hm; rw [hm]; exact (WP.spec_ok _).mpr rfl
        apply WP.spec_bind hfr
        intro r2 hr2; rw [hr2]
        apply (WP.spec_ok _).mpr
        exact ⟨hr, ioe, rfl, hioe⟩
    apply WP.spec_bind hbody
    intro cf hcf
    cases cf with
    | cont _ => exact False.elim hcf
    | done res =>
      apply (WP.spec_ok _).mpr
      simp only [hdrop, List.map_nil, List.all_nil, Bool.true_and]
      exact hcf
  | succ k ih =>
    intro idx gb cmds hle hk hcmds hgb
    have hlt : idx < sl.val.length := by scalar_tac
    have hdrop : sl.val.drop idx = sl.val[idx] :: sl.val.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    have htake1 : sl.val.take (idx + 1) = sl.val.take idx ++ [sl.val[idx]] :=
      List.take_succ_eq_append_getElem hlt
    unfold decompress.DecompressionMatcherBuilder.build_loop
    rw [loop]
    have hbody : decompress.DecompressionMatcherBuilder.build_loop.body
        { slice := sl, i := idx } gb cmds ⦃
        (cf : ControlFlow _ (core.result.Result decompress.DecompressionMatcher process.CommandError)) =>
        if gv.globValid (stringUtf8Bytes sl.val[idx].glob) then
          ∃ (gb1 : GlobSetBuilder) (cmds1 : alloc.vec.Vec decompress.DecompressionCommand),
            cf = .cont ({ slice := sl, i := idx + 1 }, gb1, cmds1) ∧
            cmds1.val = sl.val.take (idx + 1) ∧
            gv.builderGlobs gb1 = (sl.val.take (idx + 1)).map (fun c => stringUtf8Bytes c.glob)
        else
          ∃ ioe, cf = .done (.Err { kind := .Io ioe }) ∧ iv.kind ioe = .other ⦄ := by
      unfold decompress.DecompressionMatcherBuilder.build_loop.body
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } ⦃
          (p : Option decompress.DecompressionCommand × core.slice.iter.Iter decompress.DecompressionCommand) =>
          p = (some sl.val[idx], { slice := sl, i := idx + 1 }) ⦄ := by
        unfold core.slice.iter.IteratorSliceIter.next; simp [hlt]; rfl
      apply WP.spec_bind hnext
      rintro ⟨o, it1⟩ hneq; injection hneq with ho hit1; rw [ho, hit1]
      have hfit_i : StringFitsUsize sl.val[idx].glob := h_fits _ (List.getElem_mem hlt)
      apply WP.spec_bind (h_alloc.1 sl.val[idx].glob hfit_i)
      intro s hs
      apply WP.spec_bind (h_globset.1 s)
      intro r hr
      rw [hs] at hr
      cases r with
      | Ok g =>
        simp only [hr.1, ↓reduceIte, core.result.Result.map_err]
        apply WP.spec_bind ((WP.spec_ok (p := fun x => x = .Ok g)
          (.Ok g : core.result.Result globset.glob.Glob process.CommandError)).mpr rfl)
        intro r1 hr1; rw [hr1]
        apply WP.spec_bind (try_branch_ok g)
        intro cf hcf; rw [hcf]
        apply WP.spec_bind (h_globset.2.2.1 gb g)
        rintro ⟨gsb, add_back⟩ ⟨hgsb, hback⟩
        apply WP.spec_bind (decomp_cmd_clone_id stdv h_core h_alloc h_std sl.val[idx])
        intro dc hdc; rw [hdc]
        have hcmds_lt : cmds.length < Usize.max := by
          have hlen_sl := sl.bound
          have hlen_c : cmds.val.length = idx := by rw [hcmds, List.length_take]; scalar_tac
          simp only [alloc.vec.Vec.length]; scalar_tac
        have hpush : alloc.vec.Vec.push cmds sl.val[idx] ⦃
            (cmds1 : alloc.vec.Vec decompress.DecompressionCommand) =>
            cmds1.val = cmds.val ++ [sl.val[idx]] ⦄ := by step*
        apply WP.spec_bind hpush
        intro cmds1 hcmds1
        apply (WP.spec_ok _).mpr
        refine ⟨add_back gsb, cmds1, rfl, ?_, ?_⟩
        · rw [hcmds1, hcmds, htake1]
        · rw [hback, hgsb, hgb, hr.2, htake1, List.map_append]; rfl
      | Err ge =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte, core.result.Result.map_err,
          build.closure.Insts.CoreOpsFunctionFnOnceTupleErrorCommandError.call_once]
        have hmap : (do
            let mapped ← do
              let e ← io_err_other globset.Error.Insts.CoreErrorError ge
              process.CommandError.io e
            ok (core.result.Result.Err mapped : core.result.Result globset.glob.Glob process.CommandError)) ⦃
            (r1 : core.result.Result globset.glob.Glob process.CommandError) =>
            ∃ ioe, r1 = .Err { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
          have hcl : (do
              let e ← io_err_other globset.Error.Insts.CoreErrorError ge
              process.CommandError.io e) ⦃ (ce : process.CommandError) =>
              ∃ ioe, ce = { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
            apply WP.spec_bind (h_io.1 globset.Error.Insts.CoreErrorError ge)
            intro e he
            unfold process.CommandError.io
            exact (WP.spec_ok _).mpr ⟨e, rfl, he⟩
          apply WP.spec_bind hcl
          rintro ce ⟨ioe, rfl, hioe⟩
          exact (WP.spec_ok _).mpr ⟨ioe, rfl, hioe⟩
        apply WP.spec_bind hmap
        rintro r1 ⟨ioe, rfl, hioe⟩
        apply WP.spec_bind (try_branch_err ({ kind := .Io ioe } : process.CommandError))
        intro cf hcf; rw [hcf]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        have hfr : (do
            let mapped ← ok ({ kind := .Io ioe } : process.CommandError)
            ok (core.result.Result.Err mapped : core.result.Result decompress.DecompressionMatcher process.CommandError)) ⦃
            (r2 : core.result.Result decompress.DecompressionMatcher process.CommandError) =>
            r2 = .Err { kind := .Io ioe } ⦄ := by
          apply WP.spec_bind ((WP.spec_ok (p := fun x => x = ({ kind := .Io ioe } : process.CommandError))
            ({ kind := .Io ioe } : process.CommandError)).mpr rfl)
          intro m hm; rw [hm]; exact (WP.spec_ok _).mpr rfl
        apply WP.spec_bind hfr
        intro r2 hr2; rw [hr2]
        apply (WP.spec_ok _).mpr
        exact ⟨ioe, rfl, hioe⟩
    apply WP.spec_bind hbody
    intro cf hcf
    cases hv : gv.globValid (stringUtf8Bytes sl.val[idx].glob) with
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hcf
      rcases hcf with ⟨ioe, rfl, hioe⟩
      apply (WP.spec_ok _).mpr
      simp only [hdrop, List.map_cons, List.all_cons, hv, Bool.false_and]
      exact ⟨trivial, ioe, rfl, hioe⟩
    | true =>
      simp only [hv, ↓reduceIte] at hcf
      rcases hcf with ⟨gb1, cmds1, rfl, hcmds1, hgb1⟩
      have hrec := ih (idx + 1) gb1 cmds1 (by scalar_tac) (by scalar_tac) hcmds1 hgb1
      unfold decompress.DecompressionMatcherBuilder.build_loop at hrec
      apply WP.spec_mono hrec
      intro res hres
      simp only [hdrop, List.map_cons, List.all_cons, hv, Bool.true_and]
      exact hres

/-- **Spec theorem for `DecompressionMatcherBuilder::build`**

Covers BOTH `self.defaults = false` (empty prefix) and `self.defaults = true`
(prepends the exact 12-entry Unix built-in rule list `MatchesUnixDefaultDecompTable`
constructed directly by `default_decompression_commands` from `GrepCliStdModel`,
`GrepCliSharedAsRefContract`, and `GrepCliAllocContract`, without any opaque
default-list assumption). Clones each rule via `GrepCliCoreContract`
(`Option::clone`), `GrepCliAllocContract` (`String::clone`), and
`GrepCliStdModel` (`PathBuf::clone`, `OsString::clone`), compiles every glob in
order into `GlobSetBuilder`, and returns:
- `Ok m` with `matcherCmds m = prefixCmds ++ builderCmds self` and
  `gv.gsGlobs m.globs = (matcherCmds m).map (fun c => stringUtf8Bytes c.glob)`
  iff every glob satisfies `gv.globValid` and `gv.buildOk` holds;
- `Err { kind := .Io ioe }` (`iv.kind ioe = .other`) otherwise.
Note: `ext-grep_cli-globset` is an open unstitched cross-crate boundary.
Claim: `conditional` on `h_cap`, `h_fits`, `GrepCliCoreContract`,
`GrepCliSharedAsRefContract`, `GrepCliSharedVecIterContract`,
`GrepCliAllocContract`, `GrepCliStdModel`, `GrepCliGlobsetModel`, and
`IoErrOtherModel`. -/
@[step]
theorem decompress.DecompressionMatcherBuilder.build_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (self : decompress.DecompressionMatcherBuilder)
    (h_cap : (if self.defaults then unixDefaultDecompTable.length else 0) +
      (builderCmds self).length ≤ Usize.max)
    (h_fits : ∀ c ∈ builderCmds self, StringFitsUsize c.glob)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionMatcherBuilder.build self ⦃
      (res : core.result.Result decompress.DecompressionMatcher process.CommandError) =>
      ∃ prefixCmds : List decompress.DecompressionCommand,
        (if self.defaults then MatchesUnixDefaultDecompTable stdv prefixCmds
         else prefixCmds = []) ∧
        let allCmds := prefixCmds ++ builderCmds self
        let allGlobs := allCmds.map (fun c => stringUtf8Bytes c.glob)
        let allValid := allGlobs.all gv.globValid && gv.buildOk allGlobs
        match res with
        | .Ok m =>
          allValid = true ∧
          matcherCmds m = allCmds ∧
          gv.gsGlobs m.globs = allGlobs
        | .Err err =>
          allValid = false ∧
          ∃ ioe, err = { kind := .Io ioe } ∧ iv.kind ioe = .other ⦄ := by
  unfold decompress.DecompressionMatcherBuilder.build
  have hall_step :
      (if self.defaults = true then decompress.default_decompression_commands
       else ok (alloc.vec.Vec.new decompress.DecompressionCommand)) ⦃
      (all : alloc.vec.Vec decompress.DecompressionCommand) =>
      (if self.defaults then MatchesUnixDefaultDecompTable stdv all.val else all.val = []) ∧
      all.val.length = (if self.defaults then unixDefaultDecompTable.length else 0) ∧
      ∀ c ∈ all.val, StringFitsUsize c.glob ⦄ := by
    cases hd : self.defaults with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply (WP.spec_ok _).mpr
      have hnil : (alloc.vec.Vec.new decompress.DecompressionCommand).val = [] := rfl
      refine ⟨hnil, by simp [hnil], fun c hc => by rw [hnil] at hc; cases hc⟩
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_mono (default_decompression_commands_spec stdv h_shared_as_ref h_alloc h_std)
      intro all hall
      exact ⟨hall, hall.1, matches_unix_table_fits stdv all.val hall⟩
  apply WP.spec_bind hall_step
  rintro all ⟨hall_pref, hall_len, hall_fits⟩
  apply WP.spec_bind h_globset.2.1
  intro gb hgb
  have hcap_ext : all.length + (self.commands.deref).length ≤ Usize.max := by
    have hd : (self.commands.deref).val = self.commands.val := by simp [alloc.vec.Vec.deref]
    have hl1 : all.length = all.val.length := rfl
    have hl2 : (self.commands.deref).length = (builderCmds self).length := by
      simp [Slice.length, hd, builderCmds]
    scalar_tac
  apply WP.spec_bind (vec_extend_from_slice_id decompress.DecompressionCommand.Insts.CoreCloneClone
    (decomp_cmd_clone_id stdv h_core h_alloc h_std) all self.commands.deref hcap_ext)
  intro all1 hall1
  have hall1_val : all1.val = all.val ++ builderCmds self := by
    have hd : (self.commands.deref).val = self.commands.val := by simp [alloc.vec.Vec.deref]
    rw [hall1, hd]; rfl
  apply WP.spec_bind (h_iter all1)
  rintro ⟨sl, idx⟩ ⟨hsl, rfl⟩
  have hsl_fits : ∀ c ∈ sl.val, StringFitsUsize c.glob := by
    intro c hc
    rw [hsl, hall1_val, List.mem_append] at hc
    cases hc with
    | inl h1 => exact hall_fits c h1
    | inr h2 => exact h_fits c h2
  have hloop := build_loop_spec stdv gv iv h_core h_alloc h_std h_globset h_io sl hsl_fits
    sl.val.length 0 gb (alloc.vec.Vec.new decompress.DecompressionCommand)
    (Nat.zero_le _) (by scalar_tac) rfl (by simp [hgb])
  apply WP.spec_mono hloop
  intro res hres
  refine ⟨all.val, hall_pref, ?_⟩
  simpa [hsl, hall1_val] using hres

/-! ## `DecompressionMatcher` -/

/-- **Spec theorem for `DecompressionMatcher::new`**

Builds the default `DecompressionMatcher` from the exact 12-entry Unix built-in
table (`MatchesUnixDefaultDecompTable stdv (matcherCmds out)`) when built-in
globs compile cleanly under `gv`.
Claim: `conditional` on `h_valid`, `GrepCliCoreContract`,
`GrepCliSharedAsRefContract`, `GrepCliSharedVecIterContract`,
`GrepCliAllocContract`, `GrepCliStdModel`, `GrepCliGlobsetModel`, and
`IoErrOtherModel`. -/
@[step]
theorem decompress.DecompressionMatcher.new_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionMatcher.new ⦃
      (out : decompress.DecompressionMatcher) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds out) ∧
      gv.gsGlobs out.globs = unixDefaultDecompTable.map (·.globBytes) ⦄ := by
  unfold decompress.DecompressionMatcher.new
  apply WP.spec_bind decompress.DecompressionMatcherBuilder.new_spec
  rintro dmb ⟨hcmds, hdef⟩
  have hcap : (if dmb.defaults then unixDefaultDecompTable.length else 0) +
      (builderCmds dmb).length ≤ Usize.max := by
    have hlen : unixDefaultDecompTable.length = 12 := rfl
    simp only [hdef, ↓reduceIte, builderCmds, hcmds, List.length_nil]
    scalar_tac
  have hfits : ∀ c ∈ builderCmds dmb, StringFitsUsize c.glob := by
    intro c hc; simp [builderCmds, hcmds] at hc
  apply WP.spec_bind (decompress.DecompressionMatcherBuilder.build_spec stdv gv iv dmb
    hcap hfits h_core h_shared_as_ref h_iter h_alloc h_std h_globset h_io)
  rintro r ⟨pref, hpref, hr⟩
  simp only [hdef, ↓reduceIte] at hpref
  have hglobs_eq : (pref ++ builderCmds dmb).map (fun c => stringUtf8Bytes c.glob) =
      unixDefaultDecompTable.map (·.globBytes) := by
    have hemp : builderCmds dmb = [] := hcmds
    rw [hemp, List.append_nil]
    apply List.ext_getElem (by simp [hpref.1])
    intro i hi1 hi2
    have h1 : i < pref.length := by simpa using hi1
    have h2 : i < unixDefaultDecompTable.length := by simpa using hi2
    have hspec := hpref.2 i
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hspec
    simpa using hspec.1
  cases r with
  | Err err =>
    dsimp only at hr
    rw [hglobs_eq, h_valid.1, h_valid.2] at hr
    cases hr.1
  | Ok m =>
    unfold core.result.Result.expect
    apply (WP.spec_ok _).mpr
    dsimp only at hr
    have hemp : builderCmds dmb = [] := hcmds
    rw [hemp, List.append_nil] at hr
    refine ⟨?_, ?_⟩
    · rw [hr.2.1]; exact hpref
    · rw [hr.2.2, ← hglobs_eq, hemp, List.append_nil]

/-- **Spec theorem for `<DecompressionMatcher as Default>::default`**

Delegates to `DecompressionMatcher::new`, producing the exact 12-entry compiled
Unix built-in decompression rules.
Claim: `conditional` on the same hypotheses as `DecompressionMatcher.new_spec`. -/
@[step]
theorem decompress.DecompressionMatcher.default_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompMatcherDefault ⦃
      (out : decompress.DecompressionMatcher) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds out) ∧
      gv.gsGlobs out.globs = unixDefaultDecompTable.map (·.globBytes) ⦄ := by
  unfold decompMatcherDefault decompress.DecompressionMatcher.Insts.CoreDefaultDefault.default
  exact decompress.DecompressionMatcher.new_spec stdv gv iv h_valid h_core h_shared_as_ref
    h_iter h_alloc h_std h_globset h_io

/-- **Spec theorem for `DecompressionMatcher::has_command`**

`opaque-passthrough`: forwards directly to `GlobSet::is_match`
(`ext-grep_cli-globset`), returning `!(globsetMatchIndices gv self.globs pVal).isEmpty`,
matching `DecompressionMatcher.command_spec` for every generic `AsRef P Path`.
Claim: `conditional` on `h_as_ref` and `GrepCliGlobsetModel`. -/
@[step]
theorem decompress.DecompressionMatcher.has_command_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (self : decompress.DecompressionMatcher)
    (path : P) (pVal : Path)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_globset : GrepCliGlobsetModel gv) :
    has_command asRefInst self path ⦃ (b : Bool) =>
      b = !(globsetMatchIndices gv self.globs pVal).isEmpty ⦄ := by
  unfold has_command
  exact h_globset.2.2.2.2.1 asRefInst self.globs path pVal h_as_ref

private theorem globsetMatchIndices_lt (gv : GlobsetView) (gs : GlobSet) (p : Path)
    (i : Nat) (hmem : i ∈ globsetMatchIndices gv gs p) :
    i < (gv.gsGlobs gs).length := by
  unfold globsetMatchIndices at hmem
  have h1 := (List.mem_filter.mp hmem).1
  exact List.mem_range.mp h1

/-- **Spec theorem for `DecompressionMatcher::command`**

Looks up `idxs := globsetMatchIndices gv self.globs pVal` under the same
`GrepCliGlobsetModel` as `has_command_spec`: returns `none` iff `idxs = []`,
and on non-empty `idxs` constructs a `Command` using non-blocking
`CommandConfigModel cv chv` whose program and arguments equal the LAST matching
rule `(matcherCmds self)[lastIdx]` (establishing last-rule-wins precedence and
`has_command = true ↔ (command).isSome`).
Claim: `conditional` on `h_as_ref`, `h_aligned`, `GrepCliGlobsetModel`, and
`CommandConfigModel`. -/
@[step]
theorem decompress.DecompressionMatcher.command_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionMatcher) (path : P) (pVal : Path)
    (h_as_ref : asRefInst.as_ref path ⦃ (p : Path) => p = pVal ⦄)
    (h_aligned : (gv.gsGlobs self.globs).length = (matcherCmds self).length)
    (h_globset : GrepCliGlobsetModel gv)
    (h_cfg : CommandConfigModel cv chv) :
    command asRefInst self path ⦃ (res : Option Command) =>
      let idxs := globsetMatchIndices gv self.globs pVal
      match idxs.getLast?, res with
      | none, none => True
      | some lastIdx, some cmd =>
        ∃ rule : decompress.DecompressionCommand,
          (matcherCmds self)[lastIdx]? = some rule ∧
          cv.prog cmd = rule.bin ∧
          cv.args cmd = rule.args.val ∧
          cv.stdoutPiped cmd = false ∧
          cv.stderrPiped cmd = false
      | _, _ => False ⦄ := by
  unfold command
  apply WP.spec_bind (h_globset.2.2.2.2.2 asRefInst self.globs path pVal h_as_ref)
  intro ms hms
  have his_emp : alloc.vec.Vec.is_empty ms ⦃ (b : Bool) => b = ms.val.isEmpty ⦄ := by
    unfold alloc.vec.Vec.is_empty
    cases hval : ms.val with
    | nil => simp [alloc.vec.Vec.length, hval]
    | cons _ _ => simp [alloc.vec.Vec.length, hval]
  apply WP.spec_bind his_emp
  intro b hb; rw [hb]
  cases hval : ms.val with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    have hnil : globsetMatchIndices gv self.globs pVal = [] := by
      rw [← hms, hval]; rfl
    apply (WP.spec_ok _).mpr
    simp only [hnil, List.getLast?_nil]
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hms_len : ms.len.val = xs.length + 1 := by
      have : ms.len.val = ms.val.length := rfl
      rw [this, hval, List.length_cons]
    have hsub : (ms.len - 1#usize) ⦃ (i1 : Usize) => i1.val = xs.length ⦄ := by
      have hge : 1 ≤ ms.len.val := by scalar_tac
      have h : (ms.len - 1#usize) ⦃ (i1 : Usize) => i1.val = ms.len.val - 1 ⦄ := by step*
      apply WP.spec_mono h; intro i1 hi1; scalar_tac
    apply WP.spec_bind hsub
    intro i1 hi1
    have hi1_lt : i1.val < ms.val.length := by rw [hval]; scalar_tac
    have hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ms i1 ⦃
        (i2 : Usize) => i2 = ms.val[i1.val] ⦄ := by
      have : i1.val < ms.slice.length := hi1_lt
      step*
    apply WP.spec_bind hidx1
    intro i2 hi2
    have hlast_eq : (globsetMatchIndices gv self.globs pVal).getLast? = some i2.val := by
      have hne : ms.val ≠ [] := by rw [hval]; intro h; cases h
      have hlast_ms : ms.val.getLast? = some i2 := by
        rw [List.getLast?_eq_getElem?]
        have hlen_sub : ms.val.length - 1 = i1.val := by rw [hval]; scalar_tac
        rw [hlen_sub, List.getElem?_eq_getElem hi1_lt, hi2]
      rw [← hms]
      rw [List.getLast?_map, hlast_ms]
      rfl
    have hi2_mem : i2.val ∈ globsetMatchIndices gv self.globs pVal := by
      exact List.mem_of_getLast? hlast_eq
    have hi2_lt : i2.val < self.commands.val.length := by
      have h1 := globsetMatchIndices_lt gv self.globs pVal i2.val hi2_mem
      rw [h_aligned] at h1
      exact h1
    have hidx2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice decompress.DecompressionCommand)
        self.commands i2 ⦃ (dc : decompress.DecompressionCommand) => dc = self.commands.val[i2.val] ⦄ := by
      have : i2.val < self.commands.slice.length := hi2_lt
      step*
    apply WP.spec_bind hidx2
    intro dc hdc; rw [hdc]
    apply WP.spec_bind (h_cfg.1 self.commands.val[i2.val].bin)
    intro cmd hcmd
    apply WP.spec_bind (h_cfg.2.1 cmd self.commands.val[i2.val].args)
    rintro ⟨c, back⟩ ⟨hp, ha, hso, hse, hback⟩
    apply (WP.spec_ok _).mpr
    rw [hlast_eq]
    refine ⟨self.commands.val[i2.val], ?_, ?_, ?_, ?_, ?_⟩
    · exact List.getElem?_eq_getElem hi2_lt
    · rw [(hback c).1, hp, hcmd.1]
    · rw [(hback c).2.1, ha, hcmd.2.1, List.nil_append]
    · rw [(hback c).2.2.1, hso, hcmd.2.2.1]
    · rw [(hback c).2.2.2.1, hse, hcmd.2.2.2]

/-! ## `DecompressionReaderBuilder` -/

/-- **Spec theorem for `DecompressionReaderBuilder::matcher`**

Replaces the builder's `matcher` while preserving `command_builder`, with
identity write-back.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.matcher_spec
    (self : decompress.DecompressionReaderBuilder)
    (m : decompress.DecompressionMatcher) :
    impl.matcher self m ⦃
      ((b', back) : decompress.DecompressionReaderBuilder ×
        (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
      b' = { self with matcher := m } ∧ ∀ b, back b = b ⦄ := by
  unfold impl.matcher
  exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩

/-- **Spec theorem for `DecompressionReaderBuilder::get_matcher`**

Returns the builder's current `DecompressionMatcher`.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.get_matcher_spec
    (self : decompress.DecompressionReaderBuilder) :
    get_matcher self ⦃ (m : decompress.DecompressionMatcher) => m = self.matcher ⦄ := by
  unfold get_matcher
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `DecompressionReaderBuilder::async_stderr`**

Updates `self.command_builder.async_stderr` to `yes`, preserving `self.matcher`,
with identity write-back.
Claim: `exact`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.async_stderr_spec
    (self : decompress.DecompressionReaderBuilder) (yes : Bool) :
    decompress.DecompressionReaderBuilder.async_stderr self yes ⦃
      ((b', back) : decompress.DecompressionReaderBuilder ×
        (decompress.DecompressionReaderBuilder → decompress.DecompressionReaderBuilder)) =>
      b' = { self with command_builder := { async_stderr := yes } } ∧
      ∀ b, back b = b ⦄ := by
  unfold decompress.DecompressionReaderBuilder.async_stderr
    process.CommandReaderBuilder.impl.async_stderr
  apply WP.spec_bind ((WP.spec_ok (p := fun p => p = ({ async_stderr := yes }, fun s => s))
    (({ async_stderr := yes }, fun s => s) :
      process.CommandReaderBuilder × (process.CommandReaderBuilder → process.CommandReaderBuilder))).mpr rfl)
  rintro ⟨crb, back⟩ h
  injection h with h1 h2
  rw [h1, h2]
  exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩

/-- **Spec theorem for `<DecompressionReaderBuilder as Default>::default`**

Constructs a default reader builder with the exact 12-entry compiled Unix
built-in matcher (`MatchesUnixDefaultDecompTable`) and
`command_builder.async_stderr = false`.
Claim: `conditional` on the default matcher compilation hypotheses. -/
@[step]
theorem decompress.DecompressionReaderBuilder.default_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompReaderBuilderDefault ⦃
      (b : decompress.DecompressionReaderBuilder) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds b.matcher) ∧
      gv.gsGlobs b.matcher.globs = unixDefaultDecompTable.map (·.globBytes) ∧
      b.command_builder.async_stderr = false ⦄ := by
  unfold decompReaderBuilderDefault
    decompress.DecompressionReaderBuilder.Insts.CoreDefaultDefault.default
  apply WP.spec_bind (decompress.DecompressionMatcher.default_spec stdv gv iv h_valid h_core
    h_shared_as_ref h_iter h_alloc h_std h_globset h_io)
  rintro dm ⟨hm, hg⟩
  apply WP.spec_bind process.CommandReaderBuilder.default_spec
  intro crb hcrb
  apply (WP.spec_ok _).mpr
  exact ⟨hm, hg, hcrb⟩

/-- **Spec theorem for `DecompressionReaderBuilder::new`**

Delegates to `DecompressionReaderBuilder::default` (`async_stderr = false`).
Claim: `conditional` on the same hypotheses as `DecompressionReaderBuilder.default_spec`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.new_spec
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionReaderBuilder.new ⦃
      (b : decompress.DecompressionReaderBuilder) =>
      MatchesUnixDefaultDecompTable stdv (matcherCmds b.matcher) ∧
      gv.gsGlobs b.matcher.globs = unixDefaultDecompTable.map (·.globBytes) ∧
      b.command_builder.async_stderr = false ⦄ := by
  unfold decompress.DecompressionReaderBuilder.new
  exact decompress.DecompressionReaderBuilder.default_spec stdv gv iv h_valid h_core
    h_shared_as_ref h_iter h_alloc h_std h_globset h_io

private theorem new_passthru_spec (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄) :
    decompress.DecompressionReader.new_passthru pVal ⦃
      (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
      match openRes, res with
      | .Ok f, .Ok dr =>
        match dr.rdr with
        | .Err pr => pr.file = f ∧ pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
        | .Ok _ => False
      | .Err ioe, .Err err => err = { kind := .Io ioe }
      | _, _ => False ⦄ := by
  unfold decompress.DecompressionReader.new_passthru
  cases openRes with
  | Ok f =>
    apply WP.spec_bind h_open
    intro r hr; rw [hr]
    apply WP.spec_bind (try_branch_ok f)
    intro cf hcf; rw [hcf]
    unfold decompress.DecompressionReader.new_passthru_file
    let pr0 : decompress.PassthruReader :=
      { file := f, header := Array.repeat 8#usize 0#u8, header_len := 0#usize, header_pos := 0#usize }
    let dr0 : decompress.DecompressionReader := { rdr := .Err pr0 }
    apply WP.spec_bind ((WP.spec_ok (p := fun dr => dr = dr0) dr0).mpr rfl)
    intro dr hdr; rw [hdr]
    apply (WP.spec_ok _).mpr
    exact ⟨rfl, rfl, rfl⟩
  | Err ioe =>
    apply WP.spec_bind h_open
    intro r hr; rw [hr]
    apply WP.spec_bind (try_branch_err ioe)
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      process.CommandError.Insts.CoreConvertFromError.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun ce => ce = { kind := .Io ioe })
      ({ kind := .Io ioe } : process.CommandError)).mpr rfl)
    intro ce hce; rw [hce]
    exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `DecompressionReaderBuilder::build`**

Supplies BOTH the outer `asRefInst` conversion AND the shared `Path`-to-`Path`
conversion (`GrepCliSharedAsRefContract` + `h_path_as_ref`) required by
`matcher.command` / `GlobSet::matches`, using only non-blocking
`CommandConfigModel cv chv`. Exposes the exact selected last-matching rule,
configured command (`prog = rule.bin`, `args = rule.args ++ [pathToOsArg pVal]`,
piped stdout/stderr), and exact `cv.spawnRes cmd` branch:
- when a rule matches AND `cv.spawnRes cmd = .Ok child`, returns
  `.Ok { rdr := .Ok cr }` carrying `child`'s stdout/stderr/wait state;
- when no rule matches OR `cv.spawnRes cmd = .Err _` (logged via
  `log_spawn_err`), opens `pVal` directly and returns either
  `.Ok { rdr := .Err pr }` (`openRes = .Ok pr.file`, `header_len = 0`,
  `header_pos = 0`) or `.Err { kind := .Io ioe }` (`openRes = .Err ioe`).
Claim: `conditional` on `h_as_ref`, `h_shared_as_ref`, `h_path_as_ref`,
`h_aligned`, `GrepCliGlobsetModel`, `CommandConfigModel`, `h_thread` (async
only), `h_open`, and `DecompressLogSpawnErrContract`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.build_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (gv : GlobsetView) (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionReaderBuilder) (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_path_as_ref : ∀ p : Path, pathAsRefPathInst.as_ref p ⦃ (r : Path) => r = p ⦄)
    (h_aligned : (gv.gsGlobs self.matcher.globs).length = (matcherCmds self.matcher).length)
    (h_globset : GrepCliGlobsetModel gv)
    (h_cfg : CommandConfigModel cv chv)
    (h_thread : self.command_builder.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
          chv.asyncStderr h = chv.syncStderr se ∧
          (chv.stderrTerminates se → chv.joinTerminates h) ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    decompress.DecompressionReaderBuilder.build asRefInst self path ⦃
      (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
      let fallbackPost : Prop :=
        match openRes, res with
        | .Ok f, .Ok dr =>
          match dr.rdr with
          | .Err pr => pr.file = f ∧ pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
          | .Ok _ => False
        | .Err ioe, .Err err => err = { kind := .Io ioe }
        | _, _ => False
      match (globsetMatchIndices gv self.matcher.globs pVal).getLast? with
      | none => fallbackPost
      | some lastIdx =>
        ∃ (rule : decompress.DecompressionCommand) (cmd : Command),
          (matcherCmds self.matcher)[lastIdx]? = some rule ∧
          cv.prog cmd = rule.bin ∧
          cv.args cmd = rule.args.val ++ [cv.pathToOsArg pVal] ∧
          cv.stdoutPiped cmd = true ∧
          cv.stderrPiped cmd = true ∧
          match cv.spawnRes cmd with
          | .Ok child =>
            match res with
            | .Ok dr =>
              match dr.rdr with
              | .Ok cr =>
                cr.eof = false ∧
                chv.hasStdout cr.child = true ∧
                chv.stderrHandle cr.child = none ∧
                chv.stdoutBytes cr.child = chv.stdoutBytes child ∧
                chv.waitRes cr.child = chv.waitRes child ∧
                CommandReaderValid chv cr
              | .Err _ => False
            | .Err _ => False
          | .Err _ => fallbackPost ⦄ := by
  unfold decompress.DecompressionReaderBuilder.build
  apply WP.spec_bind h_as_ref
  intro path1 hpath1; rw [hpath1]
  have hcmd_spec := decompress.DecompressionMatcher.command_spec
    (Shared0T.Insts.CoreConvertAsRef std.path.Path.Insts.CoreConvertAsRefPath)
    gv cv chv self.matcher pVal pVal
    (h_shared_as_ref std.path.Path.Insts.CoreConvertAsRefPath pVal (fun r => r = pVal) (h_path_as_ref pVal))
    h_aligned h_globset h_cfg
  apply WP.spec_bind hcmd_spec
  intro o ho
  cases hlast : (globsetMatchIndices gv self.matcher.globs pVal).getLast? with
  | none =>
    dsimp only at ho; rw [hlast] at ho
    cases o with
    | some _ => exact False.elim ho
    | none =>
      exact new_passthru_spec pVal openRes h_open
  | some lastIdx =>
    dsimp only at ho; rw [hlast] at ho
    cases o with
    | none => exact False.elim ho
    | some cmd =>
      rcases ho with ⟨rule, hrule, hprog, hargs, _, _⟩
      apply WP.spec_bind (h_cfg.2.2.1 cmd pVal)
      rintro ⟨c, arg_back⟩ ⟨hp1, ha1, _, _, hback1⟩
      have hcmd1_prog : cv.prog (arg_back c) = rule.bin := by rw [(hback1 c).1, hp1, hprog]
      have hcmd1_args : cv.args (arg_back c) = rule.args.val ++ [cv.pathToOsArg pVal] := by
        rw [(hback1 c).2.1, ha1, hargs]
      apply WP.spec_bind (process.CommandReaderBuilder.build_spec cv chv self.command_builder (arg_back c)
        h_cfg h_thread)
      rintro ⟨r, cmd2⟩ ⟨hprog2, hargs2, hso2, hse2, hspawn⟩
      rw [hcmd1_prog] at hprog2
      rw [hcmd1_args] at hargs2
      cases hsp : cv.spawnRes cmd2 with
      | Ok child =>
        rw [hsp] at hspawn
        cases r with
        | Err _ => exact False.elim hspawn
        | Ok cr =>
          apply (WP.spec_ok _).mpr
          refine ⟨rule, cmd2, hrule, hprog2, hargs2, hso2, hse2, ?_⟩
          rw [hsp]
          rcases hspawn with ⟨h1, h2, h3, h4, _, _, _, h5, h6, _⟩
          exact ⟨h1, h2, h3, h4, h5, h6⟩
      | Err ioe =>
        rw [hsp] at hspawn
        cases r with
        | Ok _ => exact False.elim hspawn
        | Err err =>
          have hsub : (260#u32 - 1#u32) ⦃ (i : U32) => i = 259#u32 ⦄ := by
            have h : (260#u32 - 1#u32) ⦃ (i : U32) => i.val = 259 ⦄ := by step*
            apply WP.spec_mono h; intro i hi; exact UScalar.eq_of_val_eq hi
          apply WP.spec_bind hsub
          intro i _
          apply WP.spec_bind (h_log i pVal cmd2 err)
          intro _ _
          apply WP.spec_mono (new_passthru_spec pVal openRes h_open)
          intro res hres
          refine ⟨rule, cmd2, hrule, hprog2, hargs2, hso2, hse2, ?_⟩
          rw [hsp]
          exact hres

private theorem has_magic_rules_loop_spec
    (sl : Slice decompress.DecompressionCommand) (k : Nat) :
    ∀ (idx : Nat),
      idx ≤ sl.val.length →
      sl.val.length - idx = k →
      decompress.DecompressionMatcher.has_magic_rules_loop { slice := sl, i := idx } ⦃
        (b : Bool) =>
        b = hasAnyMagicRule (fun c => c.magic.map (·.val)) (sl.val.drop idx) ⦄ := by
  induction k with
  | zero =>
    intro idx hle hk
    have hnot_lt : ¬ idx < sl.val.length := by scalar_tac
    have hdrop : sl.val.drop idx = [] := List.drop_eq_nil_of_le (by scalar_tac)
    unfold decompress.DecompressionMatcher.has_magic_rules_loop
    rw [loop]
    have hbody : decompress.DecompressionMatcher.has_magic_rules_loop.body { slice := sl, i := idx } ⦃
        (cf : ControlFlow _ Bool) => cf = .done false ⦄ := by
      unfold decompress.DecompressionMatcher.has_magic_rules_loop.body
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } ⦃
          (p : Option decompress.DecompressionCommand × core.slice.iter.Iter decompress.DecompressionCommand) =>
          p = (none, { slice := sl, i := idx }) ⦄ := by
        unfold core.slice.iter.IteratorSliceIter.next; simp [hnot_lt]
      apply WP.spec_bind hnext
      rintro ⟨o, _⟩ hneq; injection hneq with ho _; rw [ho]
      exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbody
    intro cf hcf; rw [hcf]
    apply (WP.spec_ok _).mpr
    simp [hdrop, hasAnyMagicRule]
  | succ k ih =>
    intro idx hle hk
    have hlt : idx < sl.val.length := by scalar_tac
    have hdrop : sl.val.drop idx = sl.val[idx] :: sl.val.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    unfold decompress.DecompressionMatcher.has_magic_rules_loop
    rw [loop]
    have hbody : decompress.DecompressionMatcher.has_magic_rules_loop.body { slice := sl, i := idx } ⦃
        (cf : ControlFlow _ Bool) =>
        if (sl.val[idx].magic.map (·.val)).isSome then
          cf = .done true
        else
          cf = .cont { slice := sl, i := idx + 1 } ⦄ := by
      unfold decompress.DecompressionMatcher.has_magic_rules_loop.body
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } ⦃
          (p : Option decompress.DecompressionCommand × core.slice.iter.Iter decompress.DecompressionCommand) =>
          p = (some sl.val[idx], { slice := sl, i := idx + 1 }) ⦄ := by
        unfold core.slice.iter.IteratorSliceIter.next; simp [hlt]; rfl
      apply WP.spec_bind hnext
      rintro ⟨o, it1⟩ hneq; injection hneq with ho hit1; rw [ho, hit1]
      generalize hcur : sl.val[idx] = curCmd
      rcases curCmd with ⟨g, m, bi, ar⟩
      cases m with
      | none =>
        simp only [core.option.Option.is_some, Option.map_none, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok _).mpr rfl
      | some v =>
        simp only [core.option.Option.is_some, Option.map_some, Option.isSome_some, ↓reduceIte]
        exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbody
    intro cf hcf
    cases hs : (sl.val[idx].magic.map (·.val)).isSome with
    | true =>
      simp only [hs, ↓reduceIte] at hcf
      rw [hcf]
      apply (WP.spec_ok _).mpr
      rw [hdrop]; unfold hasAnyMagicRule
      simp only [List.any_cons, hs, Bool.true_or]
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hcf
      rw [hcf]
      have hrec := ih (idx + 1) (by scalar_tac) (by scalar_tac)
      unfold decompress.DecompressionMatcher.has_magic_rules_loop at hrec
      apply WP.spec_mono hrec
      intro b hb
      rw [hdrop]; unfold hasAnyMagicRule
      simp only [List.any_cons, hs, Bool.false_or]
      exact hb
private theorem has_magic_rules_spec
    (self : decompress.DecompressionMatcher)
    (h_iter : GrepCliSharedVecIterContract) :
    decompress.DecompressionMatcher.has_magic_rules self ⦃
      (b : Bool) =>
      b = hasAnyMagicRule (fun c => c.magic.map (·.val)) (matcherCmds self) ⦄ := by
  unfold decompress.DecompressionMatcher.has_magic_rules
  apply WP.spec_bind (h_iter self.commands)
  rintro ⟨sl, idx⟩ ⟨hsl, rfl⟩
  have hloop := has_magic_rules_loop_spec sl sl.val.length 0 (Nat.zero_le _) (by scalar_tac)
  apply WP.spec_mono hloop
  intro b hb
  simpa [hsl, matcherCmds] using hb
private theorem command_by_magic_loop_spec
    (cv : CommandView) (chv : ChildView)
    (h_alloc : GrepCliAllocContract)
    (h_starts : SliceStartsWithU8Model (Slice.starts_with core.cmp.PartialEqU8))
    (h_cfg : CommandConfigModel cv chv)
    (header : Slice U8)
    (sl : Slice decompress.DecompressionCommand) (k : Nat) :
    ∀ (idx : Nat),
      idx ≤ sl.val.length →
      sl.val.length - idx = k →
      decompress.DecompressionMatcher.command_by_magic_loop { slice := sl, i := idx } header ⦃
        (res : Option Command) =>
        match findMagicMatch (fun c => c.magic.map (·.val)) header.val (sl.val.drop idx), res with
        | none, none => True
        | some rule, some cmd =>
          cv.prog cmd = rule.bin ∧
          cv.args cmd = rule.args.val ∧
          cv.stdoutPiped cmd = false ∧
          cv.stderrPiped cmd = false
        | _, _ => False ⦄ := by
  induction k with
  | zero =>
    intro idx hle hk
    have hnot_lt : ¬ idx < sl.val.length := by scalar_tac
    have hdrop : sl.val.drop idx = [] := List.drop_eq_nil_of_le (by scalar_tac)
    unfold decompress.DecompressionMatcher.command_by_magic_loop
    rw [loop]
    have hbody : decompress.DecompressionMatcher.command_by_magic_loop.body header { slice := sl, i := idx } ⦃
        (cf : ControlFlow _ (Option Command)) => cf = .done none ⦄ := by
      unfold decompress.DecompressionMatcher.command_by_magic_loop.body
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } ⦃
          (p : Option decompress.DecompressionCommand × core.slice.iter.Iter decompress.DecompressionCommand) =>
          p = (none, { slice := sl, i := idx }) ⦄ := by
        unfold core.slice.iter.IteratorSliceIter.next; simp [hnot_lt]
      apply WP.spec_bind hnext
      rintro ⟨o, _⟩ hneq; injection hneq with ho _; rw [ho]
      exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbody
    intro cf hcf; rw [hcf]
    apply (WP.spec_ok _).mpr
    simp [hdrop, findMagicMatch]
  | succ k ih =>
    intro idx hle hk
    have hlt : idx < sl.val.length := by scalar_tac
    have hdrop : sl.val.drop idx = sl.val[idx] :: sl.val.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    unfold decompress.DecompressionMatcher.command_by_magic_loop
    rw [loop]
    have hbody : decompress.DecompressionMatcher.command_by_magic_loop.body header { slice := sl, i := idx } ⦃
        (cf : ControlFlow _ (Option Command)) =>
        match sl.val[idx].magic with
        | none => cf = .cont { slice := sl, i := idx + 1 }
        | some m =>
          if List.isPrefixOf m.val header.val then
            ∃ cmd : Command, cf = .done (some cmd) ∧
              cv.prog cmd = sl.val[idx].bin ∧
              cv.args cmd = sl.val[idx].args.val ∧
              cv.stdoutPiped cmd = false ∧
              cv.stderrPiped cmd = false
          else
            cf = .cont { slice := sl, i := idx + 1 } ⦄ := by
      unfold decompress.DecompressionMatcher.command_by_magic_loop.body
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } ⦃
          (p : Option decompress.DecompressionCommand × core.slice.iter.Iter decompress.DecompressionCommand) =>
          p = (some sl.val[idx], { slice := sl, i := idx + 1 }) ⦄ := by
        unfold core.slice.iter.IteratorSliceIter.next; simp [hlt]; rfl
      apply WP.spec_bind hnext
      rintro ⟨o, it1⟩ hneq; injection hneq with ho hit1; rw [ho, hit1]
      generalize hcur : sl.val[idx] = curCmd
      rcases curCmd with ⟨g, mag, bi, ar⟩
      cases mag with
      | none => exact (WP.spec_ok _).mpr rfl
      | some m =>
        apply WP.spec_bind (h_alloc.2.2.1 m)
        intro s hs
        apply WP.spec_bind (h_starts header s)
        intro b hb; rw [hb, hs]
        cases hp : List.isPrefixOf m.val header.val with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply (WP.spec_ok _).mpr
          simp only [hp, Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (h_cfg.1 bi)
          intro cmd hcmd
          apply WP.spec_bind (h_cfg.2.1 cmd ar)
          rintro ⟨c, back⟩ ⟨hp1, ha1, hso1, hse1, hback⟩
          apply (WP.spec_ok _).mpr
          simp only [hp, ↓reduceIte]
          refine ⟨back c, rfl, ?_, ?_, ?_, ?_⟩
          · rw [(hback c).1, hp1, hcmd.1]
          · rw [(hback c).2.1, ha1, hcmd.2.1, List.nil_append]
          · rw [(hback c).2.2.1, hso1, hcmd.2.2.1]
          · rw [(hback c).2.2.2.1, hse1, hcmd.2.2.2]
    apply WP.spec_bind hbody
    intro cf hcf
    cases hm : sl.val[idx].magic with
    | none =>
      rw [hm] at hcf; rw [hcf]
      have hrec := ih (idx + 1) (by scalar_tac) (by scalar_tac)
      unfold decompress.DecompressionMatcher.command_by_magic_loop at hrec
      apply WP.spec_mono hrec
      intro res hres
      rw [hdrop]; unfold findMagicMatch
      simp only [List.find?_cons, hm, Option.map_none]
      exact hres
    | some m =>
      rw [hm] at hcf
      cases hp : List.isPrefixOf m.val header.val with
      | true =>
        simp only [hp, ↓reduceIte] at hcf
        rcases hcf with ⟨cmd, rfl, h1, h2, h3, h4⟩
        apply (WP.spec_ok _).mpr
        rw [hdrop]; unfold findMagicMatch
        simp only [List.find?_cons, hm, Option.map_some, hp]
        exact ⟨h1, h2, h3, h4⟩
      | false =>
        simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcf
        rw [hcf]
        have hrec := ih (idx + 1) (by scalar_tac) (by scalar_tac)
        unfold decompress.DecompressionMatcher.command_by_magic_loop at hrec
        apply WP.spec_mono hrec
        intro res hres
        rw [hdrop]; unfold findMagicMatch
        simp only [List.find?_cons, hm, Option.map_some, hp]
        exact hres
private theorem command_by_magic_spec
    (cv : CommandView) (chv : ChildView)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_starts : SliceStartsWithU8Model (Slice.starts_with core.cmp.PartialEqU8))
    (h_cfg : CommandConfigModel cv chv)
    (self : decompress.DecompressionMatcher) (header : Slice U8) :
    decompress.DecompressionMatcher.command_by_magic self header ⦃
      (res : Option Command) =>
      match findMagicMatch (fun c => c.magic.map (·.val)) header.val (matcherCmds self), res with
      | none, none => True
      | some rule, some cmd =>
        cv.prog cmd = rule.bin ∧
        cv.args cmd = rule.args.val ∧
        cv.stdoutPiped cmd = false ∧
        cv.stderrPiped cmd = false
      | _, _ => False ⦄ := by
  unfold decompress.DecompressionMatcher.command_by_magic
  apply WP.spec_bind (h_iter self.commands)
  rintro ⟨sl, idx⟩ ⟨hsl, rfl⟩
  have hloop := command_by_magic_loop_spec cv chv h_alloc h_starts h_cfg header sl
    sl.val.length 0 (Nat.zero_le _) (by scalar_tac)
  apply WP.spec_mono hloop
  intro res hres
  simpa [hsl, matcherCmds] using hres

/-- **Spec theorem for `DecompressionReaderBuilder::build_by_magic` (no magic rules)**

When no rule in `self.matcher.commands` carries a magic header, `has_magic_rules`
iterates `self.matcher.commands` via `SharedAVec.into_iter` and returns `false`,
so `build_by_magic` returns `Ok none` without opening any file.
Claim: `conditional` on `h_no_magic` and `GrepCliSharedVecIterContract`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.build_by_magic_none_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (self : decompress.DecompressionReaderBuilder) (path : P)
    (h_no_magic :
      hasAnyMagicRule (fun c => c.magic.map (·.val)) (matcherCmds self.matcher) = false)
    (h_iter : GrepCliSharedVecIterContract) :
    build_by_magic asRefInst self path ⦃
      (res : core.result.Result (Option decompress.DecompressionReader) process.CommandError) =>
      match res with
      | .Ok none => True
      | .Ok (some _) => False
      | .Err _ => False ⦄ := by
  unfold build_by_magic
  apply WP.spec_bind (has_magic_rules_spec self.matcher h_iter)
  intro b hb
  rw [hb, h_no_magic]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (WP.spec_ok _).mpr trivial

/-- **Spec theorem for `DecompressionReaderBuilder::build_by_magic` (magic rules present)**

When at least one rule carries a magic header (`hasAnyMagicRule = true`):
- opens `pVal` (propagating exact `openRes` error as `CommandErrorKind.Io`);
- performs a single bounded short read (`FileReadModel svFile`) into `[0u8; 8]`,
  propagating any read error and obtaining exact read count `n ≤ min |rem| 8`
  (with `1 ≤ n` when `rem ≠ []`) and post-sniff file handle `f'`;
- matches magic rules using **exactly** the `n` bytes `hdrPrefix := rem.take n`
  returned by that first read (`findMagicMatch`);
- when a rule matches AND its configured command (`prog = rule.bin`,
  `args = rule.args ++ [pathToOsArg pVal]`, piped stdout/stderr) spawns
  `Ok child`, returns `Ok (some { rdr := .Ok cr })` transporting `child`;
- otherwise (no magic match on `hdrPrefix` or spawn failure logged via
  `log_spawn_err`), returns `Ok (some { rdr := .Err pr })` carrying the exact
  post-sniff file `pr.file = f'` (retaining unread suffix `rem.drop n` and any
  later file error), `pr.header_pos = 0`, `pr.header_len.val = n`, and
  `(passthruHdrBytes pr).take n = hdrPrefix`.
Claim: `conditional` on `h_has_magic`, `h_as_ref`, `h_open`, `FileReadModel`,
`GrepCliSharedVecIterContract`, `GrepCliAllocContract`, `SliceStartsWithU8Model`,
`CommandConfigModel`, `h_thread` (async only), and `DecompressLogSpawnErrContract`. -/
@[step]
theorem decompress.DecompressionReaderBuilder.build_by_magic_enabled_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (cv : CommandView) (chv : ChildView)
    (self : decompress.DecompressionReaderBuilder) (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (svFile : ByteStreamView File)
    (h_has_magic :
      hasAnyMagicRule (fun c => c.magic.map (·.val)) (matcherCmds self.matcher) = true)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_file_read : FileReadModel svFile)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_starts : SliceStartsWithU8Model (Slice.starts_with core.cmp.PartialEqU8))
    (h_cfg : CommandConfigModel cv chv)
    (h_thread : self.command_builder.async_stderr = true →
      ∀ (se : ChildStderr),
        threadSpawn asyncStderrClosureInst se ⦃ (h : JoinHandleT process.CommandError) =>
          chv.asyncStderr h = chv.syncStderr se ∧
          (chv.stderrTerminates se → chv.joinTerminates h) ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    build_by_magic asRefInst self path ⦃
      (res : core.result.Result (Option decompress.DecompressionReader) process.CommandError) =>
      match openRes with
      | .Err ioe => res = .Err { kind := .Io ioe }
      | .Ok f =>
        match svFile.pendingErr f with
        | some ioe => res = .Err { kind := .Io ioe }
        | none =>
          ∃ (n : Nat) (f' : File),
            n ≤ Nat.min (svFile.remaining f).length 8 ∧
            (svFile.remaining f ≠ [] → 1 ≤ n) ∧
            svFile.remaining f' = (svFile.remaining f).drop n ∧
            let hdrPrefix := (svFile.remaining f).take n
            let passthruPost : Prop :=
              match res with
              | .Ok (some dr) =>
                match dr.rdr with
                | .Err pr =>
                  pr.file = f' ∧
                  pr.header_pos = 0#usize ∧
                  pr.header_len.val = n ∧
                  (passthruHdrBytes pr).take n = hdrPrefix
                | .Ok _ => False
              | _ => False
            match findMagicMatch (fun c => c.magic.map (·.val)) hdrPrefix
                (matcherCmds self.matcher) with
            | none => passthruPost
            | some rule =>
              ∃ cmd : Command,
                cv.prog cmd = rule.bin ∧
                cv.args cmd = rule.args.val ++ [cv.pathToOsArg pVal] ∧
                cv.stdoutPiped cmd = true ∧
                cv.stderrPiped cmd = true ∧
                match cv.spawnRes cmd with
                | .Ok child =>
                  match res with
                  | .Ok (some dr) =>
                    match dr.rdr with
                    | .Ok cr =>
                      cr.eof = false ∧
                      chv.hasStdout cr.child = true ∧
                      chv.stderrHandle cr.child = none ∧
                      chv.stdoutBytes cr.child = chv.stdoutBytes child ∧
                      chv.waitRes cr.child = chv.waitRes child ∧
                      CommandReaderValid chv cr
                    | .Err _ => False
                  | _ => False
                | .Err _ => passthruPost ⦄ := by
  unfold build_by_magic
  apply WP.spec_bind (has_magic_rules_spec self.matcher h_iter)
  intro b hb; rw [hb, h_has_magic]
  simp only [↓reduceIte]
  apply WP.spec_bind h_as_ref
  intro path1 hpath1; rw [hpath1]
  cases openRes with
  | Err ioe =>
    apply WP.spec_bind h_open
    intro r hr; rw [hr]
    apply WP.spec_bind (try_branch_err ioe)
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      process.CommandError.Insts.CoreConvertFromError.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun ce => ce = { kind := .Io ioe })
      ({ kind := .Io ioe } : process.CommandError)).mpr rfl)
    intro ce hce; rw [hce]
    exact (WP.spec_ok _).mpr rfl
  | Ok f =>
    apply WP.spec_bind h_open
    intro r hr; rw [hr]
    apply WP.spec_bind (try_branch_ok f)
    intro cf hcf; rw [hcf]
    let hdr0 : Array U8 8#usize := Array.repeat 8#usize 0#u8
    have hsm : lift (Array.to_slice_mut hdr0) ⦃
        (p : Slice U8 × (Slice U8 → Array U8 8#usize)) =>
        p.1.val.length = 8 ∧ ∀ s', s'.val.length = 8 → (p.2 s').val = s'.val ⦄ := by
      apply (WP.spec_ok _).mpr
      refine ⟨by simp [Array.to_slice_mut, hdr0], ?_⟩
      intro s' hs'
      unfold Array.to_slice_mut
      dsimp only
      simp [hs']
    apply WP.spec_bind hsm
    rintro ⟨s, to_slice_mut_back⟩ ⟨hs_len, hback_eq⟩
    apply WP.spec_bind (h_file_read f s)
    rintro ⟨r1, val1, s1⟩ ⟨hstep, _⟩
    cases hpe : svFile.pendingErr f with
    | some ioe =>
      unfold ShortReadStep at hstep
      rw [hpe] at hstep
      rcases hstep with ⟨_, rfl, _, _⟩
      apply WP.spec_bind (try_branch_err ioe)
      intro cf1 hcf1; rw [hcf1]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        process.CommandError.Insts.CoreConvertFromError.from]
      apply WP.spec_bind ((WP.spec_ok (p := fun ce => ce = { kind := .Io ioe })
        ({ kind := .Io ioe } : process.CommandError)).mpr rfl)
      intro ce hce; rw [hce]
      apply (WP.spec_ok _).mpr
      rw [hpe]
    | none =>
      unfold ShortReadStep at hstep
      rw [hpe] at hstep
      rcases hstep with ⟨hs1_len, hok⟩
      cases r1 with
      | Err _ => exact False.elim hok
      | Ok val2 =>
        rcases hok with ⟨hn_le, hn_pos, htake, _, hrem1⟩
        rw [hs_len] at hs1_len hn_le hn_pos
        apply WP.spec_bind (try_branch_ok val2)
        intro cf1 hcf1; rw [hcf1]
        have hhdr1_val : (to_slice_mut_back s1).val = s1.val := hback_eq s1 hs1_len
        have hval2_le : val2.val ≤ 8 := by scalar_tac
        have hidx : core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
            (to_slice_mut_back s1) { «end» := val2 } ⦃
            (s2 : Slice U8) => s2.val = (svFile.remaining f).take val2.val ⦄ := by
          unfold core.array.Array.index core.ops.index.IndexSlice
            core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
          dsimp only
          unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
          have hlen_a : (to_slice_mut_back s1).to_slice.length = 8 := by
            simp [Slice.length, hhdr1_val, hs1_len]
          have hle_sl : val2.val ≤ (to_slice_mut_back s1).to_slice.length := by scalar_tac
          simp only [hle_sl, ↓reduceIte]
          apply (WP.spec_ok _).mpr
          have hslice_eq : List.slice 0 val2.val (to_slice_mut_back s1).to_slice.val =
              (to_slice_mut_back s1).val.take val2.val := by
            simp [List.slice]
          rw [Slice.from_val, hslice_eq, hhdr1_val, htake]
        apply WP.spec_bind hidx
        intro s2 hs2
        apply WP.spec_bind (command_by_magic_spec cv chv h_iter h_alloc h_starts h_cfg self.matcher s2)
        intro o ho
        rw [hs2] at ho
        have hn_pos' : svFile.remaining f ≠ [] → 1 ≤ val2.val := by
          intro hne; exact hn_pos ⟨hne, by scalar_tac⟩
        cases hfind : findMagicMatch (fun c => c.magic.map (·.val))
            ((svFile.remaining f).take val2.val) (matcherCmds self.matcher) with
        | none =>
          rw [hfind] at ho
          cases o with
          | some _ => exact False.elim ho
          | none =>
            unfold decompress.DecompressionReader.new_passthru_file
            let pr0 : decompress.PassthruReader :=
              { file := val1, header := to_slice_mut_back s1, header_len := val2, header_pos := 0#usize }
            let dr0 : decompress.DecompressionReader := { rdr := .Err pr0 }
            apply WP.spec_bind ((WP.spec_ok (p := fun dr => dr = dr0) dr0).mpr rfl)
            intro dr hdr; rw [hdr]
            apply (WP.spec_ok _).mpr
            dsimp only
            rw [hpe]
            refine ⟨val2.val, val1, hn_le, hn_pos', hrem1, ?_⟩
            rw [hfind]
            refine ⟨rfl, rfl, rfl, ?_⟩
            unfold passthruHdrBytes
            rw [hhdr1_val, htake]
        | some rule =>
          rw [hfind] at ho
          cases o with
          | none => exact False.elim ho
          | some cmd =>
            rcases ho with ⟨hprog, hargs, _, _⟩
            apply WP.spec_bind (h_cfg.2.2.1 cmd pVal)
            rintro ⟨c, arg_back⟩ ⟨hp1, ha1, _, _, hback1⟩
            have hcmd1_prog : cv.prog (arg_back c) = rule.bin := by rw [(hback1 c).1, hp1, hprog]
            have hcmd1_args : cv.args (arg_back c) = rule.args.val ++ [cv.pathToOsArg pVal] := by
              rw [(hback1 c).2.1, ha1, hargs]
            apply WP.spec_bind (process.CommandReaderBuilder.build_spec cv chv self.command_builder (arg_back c)
              h_cfg h_thread)
            rintro ⟨r2, cmd2⟩ ⟨hprog2, hargs2, hso2, hse2, hspawn⟩
            rw [hcmd1_prog] at hprog2
            rw [hcmd1_args] at hargs2
            cases hsp : cv.spawnRes cmd2 with
            | Ok child =>
              rw [hsp] at hspawn
              cases r2 with
              | Err _ => exact False.elim hspawn
              | Ok cr =>
                apply (WP.spec_ok _).mpr
                dsimp only
                rw [hpe]
                refine ⟨val2.val, val1, hn_le, hn_pos', hrem1, ?_⟩
                rw [hfind]
                refine ⟨cmd2, hprog2, hargs2, hso2, hse2, ?_⟩
                rw [hsp]
                rcases hspawn with ⟨h1, h2, h3, h4, _, _, _, h5, h6, _⟩
                exact ⟨h1, h2, h3, h4, h5, h6⟩
            | Err _ =>
              rw [hsp] at hspawn
              cases r2 with
              | Ok _ => exact False.elim hspawn
              | Err err =>
                have hsub : (307#u32 - 1#u32) ⦃ (i : U32) => i = 306#u32 ⦄ := by
                  have h : (307#u32 - 1#u32) ⦃ (i : U32) => i.val = 306 ⦄ := by step*
                  apply WP.spec_mono h; intro i hi; exact UScalar.eq_of_val_eq hi
                apply WP.spec_bind hsub
                intro i _
                apply WP.spec_bind (h_log i pVal cmd2 err)
                intro _ _
                unfold decompress.DecompressionReader.new_passthru_file
                let pr0 : decompress.PassthruReader :=
                  { file := val1, header := to_slice_mut_back s1, header_len := val2, header_pos := 0#usize }
                let dr0 : decompress.DecompressionReader := { rdr := .Err pr0 }
                apply WP.spec_bind ((WP.spec_ok (p := fun dr => dr = dr0) dr0).mpr rfl)
                intro dr hdr; rw [hdr]
                apply (WP.spec_ok _).mpr
                dsimp only
                rw [hpe]
                refine ⟨val2.val, val1, hn_le, hn_pos', hrem1, ?_⟩
                rw [hfind]
                refine ⟨cmd2, hprog2, hargs2, hso2, hse2, ?_⟩
                rw [hsp]
                refine ⟨rfl, rfl, rfl, ?_⟩
                unfold passthruHdrBytes
                rw [hhdr1_val, htake]

/-! ## `DecompressionReader` -/

/-- **Spec theorem for `DecompressionReader::new`**

Constructs a `DecompressionReader` using the exact 12-entry Unix built-in
decompression matcher (`async_stderr = false`) and `build` (supplying
`GrepCliSharedAsRefContract` and `GrepCliStdModel`, which provides
`pathAsRefPathInst`): selects the last-matching built-in rule for `pVal`,
configures `prog` + `args ++ [pathToOsArg pVal]` with piped stdout/stderr,
spawns it via `CommandConfigModel`, or falls back to opening `pVal` directly.
Claim: `conditional` on `h_as_ref`, `h_valid`, `GrepCliCoreContract`,
`GrepCliSharedAsRefContract`, `GrepCliSharedVecIterContract`,
`GrepCliAllocContract`, `GrepCliStdModel`, `GrepCliGlobsetModel`,
`IoErrOtherModel`, `CommandConfigModel`, `h_open`, and
`DecompressLogSpawnErrContract`. -/
@[step]
theorem decompress.DecompressionReader.new_spec {P : Type}
    (asRefInst : core.convert.AsRef P Path)
    (stdv : GrepCliStdViews) (gv : GlobsetView) (iv : IoErrView)
    (cv : CommandView) (chv : ChildView)
    (path : P) (pVal : Path)
    (openRes : core.result.Result File IoErr)
    (h_as_ref : asRefInst.as_ref path ⦃ (r : Path) => r = pVal ⦄)
    (h_valid :
      (unixDefaultDecompTable.map (·.globBytes)).all gv.globValid = true ∧
      gv.buildOk (unixDefaultDecompTable.map (·.globBytes)) = true)
    (h_core : GrepCliCoreContract)
    (h_shared_as_ref : GrepCliSharedAsRefContract)
    (h_iter : GrepCliSharedVecIterContract)
    (h_alloc : GrepCliAllocContract)
    (h_std : GrepCliStdModel stdv)
    (h_globset : GrepCliGlobsetModel gv)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err))
    (h_cfg : CommandConfigModel cv chv)
    (h_open : File.open (Shared0T.Insts.CoreConvertAsRef pathAsRefPathInst) pVal ⦃
      (r : core.result.Result File IoErr) => r = openRes ⦄)
    (h_log : DecompressLogSpawnErrContract) :
    decompress.DecompressionReader.new asRefInst path ⦃
      (res : core.result.Result decompress.DecompressionReader process.CommandError) =>
      let defaultGlobs := unixDefaultDecompTable.map (·.globBytes)
      let idxs := (List.range defaultGlobs.length).filter fun i =>
        match defaultGlobs[i]? with
        | some g => gv.globMatches g (gv.pathBytes pVal)
        | none => false
      let fallbackPost : Prop :=
        match openRes, res with
        | .Ok f, .Ok dr =>
          match dr.rdr with
          | .Err pr => pr.file = f ∧ pr.header_len = 0#usize ∧ pr.header_pos = 0#usize
          | .Ok _ => False
        | .Err ioe, .Err err => err = { kind := .Io ioe }
        | _, _ => False
      match idxs.getLast? with
      | none => fallbackPost
      | some lastIdx =>
        ∃ (entry : DefaultDecompEntry) (cmd : Command),
          unixDefaultDecompTable[lastIdx]? = some entry ∧
          stdv.pathBufBytes (cv.prog cmd) = entry.progBytes ∧
          (cv.args cmd).map stdv.osStringBytes =
            entry.argBytes ++ [stdv.osStringBytes (cv.pathToOsArg pVal)] ∧
          cv.stdoutPiped cmd = true ∧
          cv.stderrPiped cmd = true ∧
          match cv.spawnRes cmd with
          | .Ok child =>
            match res with
            | .Ok dr =>
              match dr.rdr with
              | .Ok cr =>
                cr.eof = false ∧
                chv.hasStdout cr.child = true ∧
                chv.stderrHandle cr.child = none ∧
                chv.stdoutBytes cr.child = chv.stdoutBytes child ∧
                chv.waitRes cr.child = chv.waitRes child ∧
                CommandReaderValid chv cr
              | .Err _ => False
            | .Err _ => False
          | .Err _ => fallbackPost ⦄ := by
  unfold decompress.DecompressionReader.new
  apply WP.spec_bind (decompress.DecompressionReaderBuilder.new_spec stdv gv iv h_valid h_core
    h_shared_as_ref h_iter h_alloc h_std h_globset h_io)
  rintro drb ⟨htab, hglobs, hasync⟩
  have haligned : (gv.gsGlobs drb.matcher.globs).length = (matcherCmds drb.matcher).length := by
    rw [hglobs, List.length_map, htab.1]
  have hbuild := decompress.DecompressionReaderBuilder.build_spec asRefInst gv cv chv drb path pVal
    openRes h_as_ref h_shared_as_ref h_std.2.2.2.2.2.2.2.2.2.2.1 haligned h_globset h_cfg
    (fun ht => by rw [hasync] at ht; cases ht) h_open h_log
  apply WP.spec_mono hbuild
  intro res hres
  have hidxs_eq : globsetMatchIndices gv drb.matcher.globs pVal =
      (List.range (unixDefaultDecompTable.map (·.globBytes)).length).filter fun i =>
        match (unixDefaultDecompTable.map (·.globBytes))[i]? with
        | some g => gv.globMatches g (gv.pathBytes pVal)
        | none => false := by
    unfold globsetMatchIndices; rw [hglobs]; rfl
  rw [hidxs_eq] at hres
  dsimp only at hres ⊢
  cases hlast : ((List.range (unixDefaultDecompTable.map (·.globBytes)).length).filter fun i =>
      match (unixDefaultDecompTable.map (·.globBytes))[i]? with
      | some g => gv.globMatches g (gv.pathBytes pVal)
      | none => false).getLast? with
  | none => rw [hlast] at hres; exact hres
  | some lastIdx =>
    rw [hlast] at hres
    rcases hres with ⟨rule, cmd, hrule, hprog, hargs, hso, hse, hspawn⟩
    have hmatch := htab.2 lastIdx
    rw [hrule] at hmatch
    cases hent : unixDefaultDecompTable[lastIdx]? with
    | none => rw [hent] at hmatch; exact False.elim hmatch
    | some entry =>
      rw [hent] at hmatch
      rcases hmatch with ⟨_, _, hbin, harg_bytes⟩
      refine ⟨entry, cmd, hent, ?_, ?_, hso, hse, hspawn⟩
      · rw [hprog, hbin]
      · rw [hargs, List.map_append, List.map_singleton, harg_bytes]

/-- **Spec theorem for `DecompressionReader::close` (passthru case)**

For a passthru reader (`self.rdr = .Err pr`), `close` is a pure no-op returning
`Ok ()` without changing `self`.
Claim: `conditional` on `h_passthru`. -/
@[step]
theorem decompress.DecompressionReader.close_passthru_spec
    (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
    (h_passthru : self.rdr = .Err pr) :
    decompress.DecompressionReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
      match res with
      | .Ok () => self' = self
      | .Err _ => False ⦄ := by
  unfold decompress.DecompressionReader.close
  rw [h_passthru]
  apply (WP.spec_ok _).mpr
  cases self; simp at h_passthru; rw [h_passthru]

/-- **Spec theorem for `DecompressionReader::close` (command-backed case)**

For a valid, close-admissible command-backed reader (`self.rdr = .Ok cr`,
`CommandReaderValid chv cr`, `CommandCloseAdmissible chv cr`), delegates to
`CommandReader::close` using only `ChildCloseModel chv`, preserving the `.Ok`
variant and satisfying the exact shared `CommandClosePost chv iv cr res cr'`.
Claim: `conditional` on `h_cmd`, `h_valid`, `h_adm`, `ChildCloseModel`,
`HintDropCoreModel`, and `IoErrOtherModel`. -/
@[step]
theorem decompress.DecompressionReader.close_command_spec
    (chv : ChildView) (iv : IoErrView)
    (self : decompress.DecompressionReader) (cr : process.CommandReader)
    (h_cmd : self.rdr = .Ok cr)
    (h_valid : CommandReaderValid chv cr)
    (h_adm : CommandCloseAdmissible chv cr)
    (h_close : ChildCloseModel chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    decompress.DecompressionReader.close self ⦃
      ((res, self') : core.result.Result Unit IoErr × decompress.DecompressionReader) =>
      match self'.rdr with
      | .Err _ => False
      | .Ok cr' => CommandClosePost chv iv cr res cr' ⦄ := by
  unfold decompress.DecompressionReader.close
  rw [h_cmd]
  have hcl : process.CommandReader.close cr ⦃
      ((res, cr') : core.result.Result Unit IoErr × process.CommandReader) =>
      CommandClosePost chv iv cr res cr' ⦄ := by
    cases hso : chv.hasStdout cr.child with
    | false =>
      have h := process.CommandReader.close_idempotent_spec chv cr hso h_close
      apply WP.spec_mono h
      rintro ⟨r, cr'⟩ ⟨hcr', _, hr_ok⟩
      cases r with
      | Err _ => exact False.elim hr_ok
      | Ok u =>
        cases u
        unfold CommandClosePost
        rw [hso, hcr']
        exact ⟨hso, rfl, h_valid, by simp⟩
    | true =>
      exact process.CommandReader.close_active_spec chv iv cr hso h_valid h_adm h_close h_hint h_io
  apply WP.spec_bind hcl
  rintro ⟨r, rdr1⟩ hpost
  apply (WP.spec_ok _).mpr
  exact hpost

private theorem list_setSlice_zero_take_drop {α : Type} (buf src : List α)
    (hle : src.length ≤ buf.length) :
    (buf.setSlice! 0 src).length = buf.length ∧
    (buf.setSlice! 0 src).take src.length = src ∧
    (buf.setSlice! 0 src).drop src.length = buf.drop src.length := by
  have hmin : min src.length (buf.length - 0) = src.length := by scalar_tac
  have heq : buf.setSlice! 0 src = src ++ buf.drop src.length := by
    unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, hmin, Nat.zero_add, List.take_length]
  rw [heq]
  refine ⟨by simp [hle], by simp, by simp⟩
private theorem passthru_read_header_helper
    (pr : decompress.PassthruReader) (buf : Slice U8)
    (h_pos_lt : pr.header_pos.val < pr.header_len.val)
    (h_len_le : pr.header_len.val ≤ 8) :
    decompress.PassthruReader.Insts.AllocIoReadRead.read pr buf ⦃
      ((res, pr', buf') : core.result.Result Usize IoErr × decompress.PassthruReader × Slice U8) =>
      let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
      buf'.val.length = buf.val.length ∧
      match res with
      | .Ok k =>
        k.val = n ∧
        n ≤ buf.val.length ∧
        pr'.file = pr.file ∧
        pr'.header_pos.val = pr.header_pos.val + n ∧
        pr'.header_len = pr.header_len ∧
        pr'.header = pr.header ∧
        buf'.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n ∧
        buf'.val.drop n = buf.val.drop n
      | .Err _ => False ⦄ := by
  unfold decompress.PassthruReader.Insts.AllocIoReadRead.read
  have hlt_u : pr.header_pos < pr.header_len := h_pos_lt
  simp only [hlt_u, ↓reduceIte]
  have hhdr_idx : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
      pr.header { start := pr.header_pos, «end» := pr.header_len } ⦃
      (header : Slice U8) =>
      header.val = List.slice pr.header_pos.val pr.header_len.val pr.header.val ∧
      header.val.length = pr.header_len.val - pr.header_pos.val ⦄ := by
    unfold core.array.Array.index core.ops.index.IndexSlice
      core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    dsimp only
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index
    have hlen_a : pr.header.to_slice.length = 8 := by simp [Slice.length]
    have hcond : pr.header_pos ≤ pr.header_len ∧ pr.header_len.val ≤ pr.header.to_slice.length := by
      refine ⟨by scalar_tac, by scalar_tac⟩
    simp only [hcond, and_self, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    have hval : (Slice.from (List.slice pr.header_pos.val pr.header_len.val pr.header.to_slice.val)
        (by
          have h1 : (List.slice pr.header_pos.val pr.header_len.val pr.header.to_slice.val).length ≤ 8 := by
            simp [List.slice]
          scalar_tac)).val = List.slice pr.header_pos.val pr.header_len.val pr.header.val := by
      simp [Slice.from_val]
    refine ⟨hval, ?_⟩
    rw [hval]
    have hlen_hdr : pr.header.val.length = 8 := pr.header.property
    simp [List.slice, hlen_hdr]
    scalar_tac
  apply WP.spec_bind hhdr_idx
  rintro header ⟨hhdr_val, hhdr_len⟩
  have hmin : lift (core.cmp.impls.OrdUsize.min header.len buf.len) ⦃
      (len : Usize) =>
      len.val = passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length ⦄ := by
    apply (WP.spec_ok _).mpr
    unfold passthruHeaderCopyLen core.cmp.impls.OrdUsize.min
    have hl1 : header.len.val = pr.header_len.val - pr.header_pos.val := hhdr_len
    have hl2 : buf.len.val = buf.val.length := rfl
    split <;> scalar_tac
  apply WP.spec_bind hmin
  intro len hlen_val
  have hlen_le_buf : len.val ≤ buf.val.length := by
    rw [hlen_val]; unfold passthruHeaderCopyLen; scalar_tac
  have hlen_le_hdr : len.val ≤ header.val.length := by
    rw [hlen_val, hhdr_len]; unfold passthruHeaderCopyLen; scalar_tac
  have hidx_mut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      buf { «end» := len } ⦃
      ((s, back) : Slice U8 × (Slice U8 → Slice U8)) =>
      s.len = len ∧
      ∀ s' : Slice U8, s'.val.length = len.val →
        (back s').val.length = buf.val.length ∧
        (back s').val.take len.val = s'.val ∧
        (back s').val.drop len.val = buf.val.drop len.val ⦄ := by
    unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    have hle_sl : len.val ≤ buf.length := hlen_le_buf
    simp only [hle_sl, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    dsimp only
    refine ⟨?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      change (Slice.from (List.slice 0 len.val buf.val) _).val.length = len.val
      rw [Slice.from_val]
      simp [List.slice, hlen_le_buf]
    · intro s' hs'
      have hss := list_setSlice_zero_take_drop buf.val s'.val (by scalar_tac)
      rw [hs'] at hss
      simpa [Slice.from_val] using hss
  apply WP.spec_bind hidx_mut
  rintro ⟨s, back⟩ ⟨hs_len, hback⟩
  have hidx_hdr : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      header { «end» := len } ⦃
      (s1 : Slice U8) =>
      s1.len = len ∧
      s1.val.length = len.val ∧
      s1.val = ((passthruHdrBytes pr).drop pr.header_pos.val).take len.val ⦄ := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    have hle_sl : len.val ≤ header.length := hlen_le_hdr
    simp only [hle_sl, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    have hs1_val : (List.slice 0 len.val header.val) =
        ((passthruHdrBytes pr).drop pr.header_pos.val).take len.val := by
      rw [hhdr_val]
      unfold passthruHdrBytes List.slice
      simp only [Nat.sub_zero, List.drop_zero]
      rw [List.take_take]
      have hmin_eq : min len.val (pr.header_len.val - pr.header_pos.val) = len.val := by
        rw [hlen_val]; unfold passthruHeaderCopyLen; scalar_tac
      rw [hmin_eq]
    have hs1_len : (List.slice 0 len.val header.val).length = len.val := by
      simp [List.slice, hlen_le_hdr]
    refine ⟨?_, by rw [Slice.from_val]; exact hs1_len, by rw [Slice.from_val]; exact hs1_val⟩
    apply UScalar.eq_of_val_eq
    change (Slice.from (List.slice 0 len.val header.val) _).val.length = len.val
    rw [Slice.from_val]; exact hs1_len
  apply WP.spec_bind hidx_hdr
  rintro s1 ⟨hs1_len, hs1_vlen, hs1_val⟩
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 ⦃
      (s2 : Slice U8) => s2 = s1 ⦄ := by
    unfold core.slice.Slice.copy_from_slice
    rw [hs_len, hs1_len]
    simp only [↓reduceIte]
    exact (WP.spec_ok _).mpr rfl
  apply WP.spec_bind hcopy
  intro s2 hs2; rw [hs2]
  have hadd : (pr.header_pos + len) ⦃ (i2 : Usize) => i2.val = pr.header_pos.val + len.val ⦄ := by
    have hle_max : pr.header_pos.val + len.val ≤ Usize.max := by
      have : len.val ≤ pr.header_len.val - pr.header_pos.val := by
        rw [hlen_val]; unfold passthruHeaderCopyLen; scalar_tac
      scalar_tac
    step*
  apply WP.spec_bind hadd
  intro i2 hi2
  apply (WP.spec_ok _).mpr
  have hres := hback s1 hs1_vlen
  refine ⟨hres.1, hlen_val, by rw [← hlen_val]; exact hlen_le_buf, rfl,
    by rw [hi2, hlen_val], rfl, rfl, ?_, ?_⟩
  · rw [← hlen_val, hres.2.1, hs1_val]
  · rw [← hlen_val, hres.2.2]

/-- **Spec theorem for `<DecompressionReader as io::Read>::read` (buffered header drain)**

For a passthru reader with unconsumed header bytes (`pr.header_pos < pr.header_len ≤ 8`),
copies `n = min (header_len - header_pos) buf.length` bytes from `pr.header`
into `buf[0..n]`, preserves untouched buffer tail `buf'.val.drop n = buf.val.drop n`,
preserves exact underlying file identity `pr'.file = pr.file`, header bytes
`pr'.header = pr.header`, and `pr'.header_len = pr.header_len`, and advances
`pr.header_pos` by `n` without touching `pr.file`.
Claim: `conditional` on `h_passthru`, `h_pos_lt`, and `h_len_le`. -/
@[step]
theorem decompress.DecompressionReader.read_passthru_header_spec
    (self : decompress.DecompressionReader) (pr : decompress.PassthruReader)
    (buf : Slice U8)
    (h_passthru : self.rdr = .Err pr)
    (h_pos_lt : pr.header_pos.val < pr.header_len.val)
    (h_len_le : pr.header_len.val ≤ 8) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × decompress.DecompressionReader × Slice U8) =>
      let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
      buf'.val.length = buf.val.length ∧
      match res, self'.rdr with
      | .Ok k, .Err pr' =>
        k.val = n ∧
        n ≤ buf.val.length ∧
        pr'.file = pr.file ∧
        pr'.header_pos.val = pr.header_pos.val + n ∧
        pr'.header_len = pr.header_len ∧
        pr'.header = pr.header ∧
        buf'.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n ∧
        buf'.val.drop n = buf.val.drop n
      | _, _ => False ⦄ := by
  unfold AllocIoReadRead.read
  rw [h_passthru]
  apply WP.spec_bind (passthru_read_header_helper pr buf h_pos_lt h_len_le)
  rintro ⟨r, rdr1, buf1⟩ ⟨hlen, hr⟩
  apply (WP.spec_ok _).mpr
  cases r with
  | Err _ => exact False.elim hr
  | Ok k => exact ⟨hlen, hr⟩

/-- **Spec theorem for `<DecompressionReader as io::Read>::read` (general stream dispatch)**

Dispatches to `CommandReader::read` on `.Ok cr` (scoped to `ChildReadModel chv`
and `ChildCloseModel chv`, preserving full stream/wait/stderr/active/EOF frame
and delegating zero-byte reads to exact `CommandClosePost`) or
`PassthruReader::read` on `.Err pr` (draining any remaining sniffed header
preserving `pr.header`/`pr.header_len`/`pr.file`, and once drained performing a
bounded short read via `FileReadModel svFile` preserving complete header bounds
and post-read file state including later file-error observations).
Claim: `conditional` on `h_hdr`, `h_valid`, `h_read_adm`, `h_close_adm`,
`FileReadModel`, `ChildReadModel`, `ChildCloseModel`, `HintDropCoreModel`, and
`IoErrOtherModel`. -/
@[step]
theorem decompress.DecompressionReader.read_spec
    (chv : ChildView) (iv : IoErrView)
    (svFile : ByteStreamView File)
    (self : decompress.DecompressionReader) (buf : Slice U8)
    (h_hdr : match self.rdr with
      | .Ok _ => True
      | .Err pr => pr.header_pos.val ≤ pr.header_len.val ∧ pr.header_len.val ≤ 8)
    (h_valid : match self.rdr with
      | .Ok cr => CommandReaderValid chv cr
      | .Err _ => True)
    (h_read_adm : match self.rdr with
      | .Ok cr => chv.hasStdout cr.child = true → chv.canReadStdout cr.child
      | .Err _ => True)
    (h_close_adm : match self.rdr with
      | .Ok cr => ∀ c, chv.hasStdout c = true →
          chv.waitRes c = chv.waitRes cr.child →
          chv.waitTerminates c = chv.waitTerminates cr.child →
          CommandCloseAdmissible chv { cr with child := c, eof := true }
      | .Err _ => True)
    (h_file_read : FileReadModel svFile)
    (h_read : ChildReadModel chv)
    (h_close : ChildCloseModel chv)
    (h_hint : HintDropCoreModel core.hint.must_use core.mem.drop)
    (h_io : IoErrOtherModel iv (fun {_E} inst err => io_err_other inst err)) :
    AllocIoReadRead.read self buf ⦃
      ((res, self', buf') :
        core.result.Result Usize IoErr × decompress.DecompressionReader × Slice U8) =>
      buf'.val.length = buf.val.length ∧
      match self.rdr, self'.rdr with
      | .Ok cr, .Ok cr' =>
        CommandReaderValid chv cr' ∧
        if chv.hasStdout cr.child = false then
          res = .Ok 0#usize ∧ cr' = cr ∧ buf' = buf
        else
          match chv.stdoutErr cr.child with
          | some ioe => res = .Err ioe ∧ cr'.eof = cr.eof ∧ buf' = buf
          | none =>
            ∃ (rRaw : core.result.Result Usize IoErr) (cMid : Child),
              ShortReadStep (chv.stdoutBytes cr.child) none buf rRaw
                (chv.stdoutBytes cMid) buf' ∧
              chv.hasStdout cMid = true ∧
              chv.stderrHandle cMid = chv.stderrHandle cr.child ∧
              chv.waitTerminates cMid = chv.waitTerminates cr.child ∧
              chv.waitRes cMid = chv.waitRes cr.child ∧
              match rRaw with
              | .Err _ => False
              | .Ok n =>
                if n.val = 0 then
                  ∃ resClose : core.result.Result Unit IoErr,
                    CommandClosePost chv iv { cr with child := cMid, eof := true }
                      resClose cr' ∧
                    match resClose with
                    | .Ok () => res = .Ok 0#usize
                    | .Err e => res = .Err e
                else
                  res = .Ok n ∧ cr' = { cr with child := cMid }
      | .Err pr, .Err pr' =>
        pr'.header = pr.header ∧ pr'.header_len = pr.header_len ∧
        if pr.header_pos.val < pr.header_len.val then
          let n := passthruHeaderCopyLen pr.header_pos.val pr.header_len.val buf.val.length
          pr'.file = pr.file ∧
          pr'.header_pos.val = pr.header_pos.val + n ∧
          buf'.val.take n = ((passthruHdrBytes pr).drop pr.header_pos.val).take n ∧
          buf'.val.drop n = buf.val.drop n ∧
          match res with | .Ok k => k.val = n | .Err _ => False
        else
          pr'.header_pos = pr.header_pos ∧
          ShortReadStep (svFile.remaining pr.file) (svFile.pendingErr pr.file) buf res
            (svFile.remaining pr'.file) buf' ∧
          (svFile.pendingErr pr.file ≠ none → pr'.file = pr.file)
      | _, _ => False ⦄ := by
  unfold AllocIoReadRead.read
  cases hrdr : self.rdr with
  | Ok cr =>
    rw [hrdr] at h_valid h_read_adm h_close_adm
    apply WP.spec_bind (process.CommandReader.read_spec chv iv cr buf h_valid h_read_adm
      h_close_adm h_read h_close h_hint h_io)
    rintro ⟨r, cr', buf'⟩ ⟨hlen, hpost⟩
    apply (WP.spec_ok _).mpr
    exact ⟨hlen, hpost⟩
  | Err pr =>
    rw [hrdr] at h_hdr
    by_cases hlt : pr.header_pos.val < pr.header_len.val
    · apply WP.spec_bind (passthru_read_header_helper pr buf hlt h_hdr.2)
      rintro ⟨r, pr', buf'⟩ ⟨hlen, hr⟩
      apply (WP.spec_ok _).mpr
      cases r with
      | Err _ => exact False.elim hr
      | Ok k =>
        rcases hr with ⟨hk, _, hf, hp, hhl, hh, htk, hdr⟩
        refine ⟨hlen, hh, hhl, ?_⟩
        simp only [hlt, ↓reduceIte]
        exact ⟨hf, hp, htk, hdr, hk⟩
    · have hpt : decompress.PassthruReader.Insts.AllocIoReadRead.read pr buf ⦃
          ((r, pr', buf') : core.result.Result Usize IoErr × decompress.PassthruReader × Slice U8) =>
          buf'.val.length = buf.val.length ∧
          pr'.header = pr.header ∧ pr'.header_len = pr.header_len ∧ pr'.header_pos = pr.header_pos ∧
          ShortReadStep (svFile.remaining pr.file) (svFile.pendingErr pr.file) buf r
            (svFile.remaining pr'.file) buf' ∧
          (svFile.pendingErr pr.file ≠ none → pr'.file = pr.file) ⦄ := by
        unfold decompress.PassthruReader.Insts.AllocIoReadRead.read
        have hnot_u : ¬ pr.header_pos < pr.header_len := hlt
        simp only [hnot_u, ↓reduceIte]
        apply WP.spec_bind (h_file_read pr.file buf)
        rintro ⟨r, f', buf'⟩ ⟨hstep, hpe_eq⟩
        apply (WP.spec_ok _).mpr
        exact ⟨hstep.1, rfl, rfl, rfl, hstep, hpe_eq⟩
      apply WP.spec_bind hpt
      rintro ⟨r, pr', buf'⟩ ⟨hbuf_len, hh, hhl, hhp, hstep, hpe_eq⟩
      apply (WP.spec_ok _).mpr
      refine ⟨hbuf_len, hh, hhl, ?_⟩
      simp only [hlt, ↓reduceIte]
      exact ⟨hhp, hstep, hpe_eq⟩

end grep_cli
