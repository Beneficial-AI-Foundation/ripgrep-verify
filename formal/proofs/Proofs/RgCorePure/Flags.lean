import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Flag Configuration, Conversion, Suggestion & LowArgs Specifications (`rg::flags`)

Pure return-value specifications for `flags::config`, `flags::defs::convert`,
`flags::hiargs`, and `flags::lowargs`.

## Stderr Emission & Logging Domain
Pure return-value assumptions for `emit_read_err`, `emit_parse_err`
(`message!`), `log_no_config_env`, and `log_loaded_args` (`log::debug!`) are
scoped strictly to **disabled emission OR successful stderr writes** (excluding
BOTH `BrokenPipe` `std::process::exit(0)` and other write-error
`std::process::exit(2)` exits of `eprintln_locked!`). Both `emit_read_err` and
`emit_parse_err` invoke `message!`, which does NOT set global `ERRORED` (only
`haystack`'s `err_message!` marks `ERRORED`).

## Deferred Trait Entry Points
The `Default` trait implementations for composite/derived types (`Mode::default`,
`ContextMode::default`, `LowArgs::default`, etc.) and `Display` formatting
(`InputSource::fmt`, which depends on erased `core::fmt::Formatter`) are
outside the 55-theorem `RgCorePure` specification surface and remain explicitly
deferred alongside the six `format!`-dependent `version` helpers and six
global `AtomicBool` switches.
-/

open Aeneas Aeneas.Std Result
open rg rg.flags.config rg.flags.defs.convert rg.flags.hiargs rg.flags.lowargs
open core.convert
open Specs.Utf8 Specs.PureCodecs Specs.Defs.RgCorePure

namespace rg.flags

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

private theorem validUtf8_toStr (s : String) (h : s.toByteArray.size ≤ U32.max)
    (heq : s.toByteArray.data.toList.map (·.toNat) = (stringUtf8Bytes s).map (·.val)) :
    ValidUtf8 (toStr s h) s :=
  (toStr_val_eq_utf8 s h heq).symm

private theorem validUtf8_toStr_eq (s t : String) (h : s.toByteArray.size ≤ U32.max)
    (heq : s = t)
    (hutf : s.toByteArray.data.toList.map (·.toNat) = (stringUtf8Bytes s).map (·.val)) :
    ValidUtf8 (toStr s h) t := by
  subst heq
  exact validUtf8_toStr s h hutf

set_option maxRecDepth 2000 in
private theorem validUtf8_multilineBanner
    (h : ("\n\nConsider enabling multiline mode with the --multiline flag (or -U for short).\nWhen multiline mode is enabled, new line characters can be matched.").toByteArray.size ≤ U32.max) :
    ValidUtf8 (toStr "\n\nConsider enabling multiline mode with the --multiline flag (or -U for short).\nWhen multiline mode is enabled, new line characters can be matched." h) multilineBanner :=
  validUtf8_toStr_eq _ multilineBanner h (by unfold multilineBanner; decide) (by decide)

set_option maxRecDepth 2000 in
private theorem validUtf8_textBanner
    (h : ("\n\nConsider enabling text mode with the --text flag (or -a for short). Otherwise,\nbinary detection is enabled and matching a NUL byte is impossible.").toByteArray.size ≤ U32.max) :
    ValidUtf8 (toStr "\n\nConsider enabling text mode with the --text flag (or -a for short). Otherwise,\nbinary detection is enabled and matching a NUL byte is impossible." h) textBanner :=
  validUtf8_toStr_eq _ textBanner h (by unfold textBanner; decide) (by decide)

-- ============================================================================
-- flags::config (parse_line, parse_reader, parse, args)
-- ============================================================================

/-- **Spec theorem for `rg::flags::config::parse_line`**

Trims leading and trailing Unicode `White_Space` via `trim_bytes`
(`trimUnicodeWsBytes`, matching pinned `bstr 1.14.0`). Leaves `(args, errs)`
unchanged on empty or `#`-comment lines (leading byte `35`). Otherwise converts
the trimmed bytes via the platform-dependent `bytes_to_os_str` helper
(`BytesToOsStrModel`):
- On `TargetPlatform.unix`: preserves arbitrary trimmed bytes verbatim
  (including non-UTF-8 bytes such as `0xFF`, matching `config.rs::tests::error`
  `#[cfg(unix)]`), appending an `OsString` with `env.osStringBytes os = trimmed`
  to `args`.
- On `TargetPlatform.nonUnix`: accepts valid RFC 3629 UTF-8 into `args` and
  appends an error with provenance `.configLine line_number k` (where
  `utf8FirstError trimmed = some k`) to `errs` on invalid UTF-8 (matching
  `config.rs::tests::error` `#[cfg(not(unix))]`).

Amortized growth bounds (`h_args`, `h_errs`) are guarded strictly on the
pushing branches.
Claim: `conditional` on `h_args`, `h_errs`, `h_trim` (`RgTrimBytesContract`),
`h_b2os` (`BytesToOsStrModel`), `h_err` (`ErrLineModel`), and `h_os`
(`RgOsStrModel env`). -/
@[step]
theorem config.parse_line_spec (env : RgEnv) (line_number : I32) (line : Slice U8)
    (args : alloc.vec.Vec OsStringTy) (errs : alloc.vec.Vec AnyhowErr)
    (h_args : let trimmed := trimUnicodeWsBytes line.val
      ¬ (trimmed.isEmpty || trimmed.head? == some 35#u8) →
      (env.platform = .unix ∨ utf8FirstError trimmed = none) →
      NativeGrowFitsIsize (args.val.length + 1) 24)
    (h_errs : let trimmed := trimUnicodeWsBytes line.val
      ¬ (trimmed.isEmpty || trimmed.head? == some 35#u8) →
      env.platform = .nonUnix → utf8FirstError trimmed ≠ none →
      NativeGrowFitsIsize (errs.val.length + 1) 16)
    (h_trim : RgTrimBytesContract)
    (h_b2os : BytesToOsStrModel env.platform env.osStrBytes env.utf8ErrValidUpTo
      bytes_to_os_str)
    (h_err : ErrLineModel env.utf8ErrValidUpTo env.anyhowTag err_line)
    (h_os : RgOsStrModel env) :
    config.parse_line line_number line args errs
      ⦃ (args' : alloc.vec.Vec OsStringTy) (errs' : alloc.vec.Vec AnyhowErr) =>
        let trimmed := trimUnicodeWsBytes line.val
        if trimmed.isEmpty || trimmed.head? == some 35#u8 then
          args' = args ∧ errs' = errs
        else
          match env.platform with
          | .unix =>
            ∃ os : OsStringTy, env.osStringBytes os = trimmed ∧
              args'.val = args.val ++ [os] ∧ errs' = errs
          | .nonUnix =>
            match utf8FirstError trimmed with
            | none =>
              ∃ os : OsStringTy, env.osStringBytes os = trimmed ∧
                args'.val = args.val ++ [os] ∧ errs' = errs
            | some k =>
              ∃ e : AnyhowErr, env.anyhowTag e = .configLine line_number k ∧
                args' = args ∧ errs'.val = errs.val ++ [e] ⦄ := by
  unfold config.parse_line
  apply WP.spec_bind (h_trim line)
  intro line1 hline1
  have his_emp : core.slice.Slice.is_empty line1 ⦃ (b : Bool) => b = line1.val.isEmpty ⦄ := by
    unfold core.slice.Slice.is_empty
    cases hv : line1.val with
    | nil => simp [Slice.length, hv]
    | cons _ _ => simp [Slice.length, hv]
  apply WP.spec_bind his_emp
  intro b hb; rw [hb]
  cases hval : line1.val with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    have ht : trimUnicodeWsBytes line.val = [] := by rw [← hline1, hval]
    simp [ht]
  | cons b0 rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hidx : Slice.index_usize line1 0#usize ⦃ (i : U8) => i = b0 ⦄ := by
      have h0 : (0#usize).val < line1.length := by simp [Slice.length, hval]
      have h : Slice.index_usize line1 0#usize ⦃ (i : U8) => i = line1.val[0] ⦄ := by step*
      apply WP.spec_mono h; intro i hi; rw [hi]; simp [hval]
    apply WP.spec_bind hidx
    intro i hi; rw [hi]
    have ht : trimUnicodeWsBytes line.val = b0 :: rest := by rw [← hline1, hval]
    by_cases hhash : b0 = 35#u8
    · simp only [hhash, ↓reduceIte]
      apply (WP.spec_ok _).mpr
      simp [ht, hhash]
    · simp only [hhash, ↓reduceIte]
      have hnot_skip : ¬ ((trimUnicodeWsBytes line.val).isEmpty ||
          (trimUnicodeWsBytes line.val).head? == some 35#u8) = true := by
        simp [ht, hhash]
      have hskip_false : ((trimUnicodeWsBytes line.val).isEmpty ||
          (trimUnicodeWsBytes line.val).head? == some 35#u8) = false := by
        simp [ht, hhash]
      apply WP.spec_bind (h_b2os line1)
      intro r hr
      cases hplat : env.platform with
      | unix =>
        rw [hplat] at hr
        rcases hr with ⟨osstr, rfl, hosstr⟩
        apply WP.spec_bind (h_os.2.1 osstr)
        intro os hos
        have hgrow := nativeGrowFitsIsize_le_usize (h_args hnot_skip (Or.inl hplat))
        have hlt : args.length < Usize.max := by
          simp only [alloc.vec.Vec.length]; scalar_tac
        have hpush : alloc.vec.Vec.push args os ⦃ (args1 : alloc.vec.Vec OsStringTy) =>
            args1.val = args.val ++ [os] ⦄ := by step*
        apply WP.spec_bind hpush
        intro args1 hargs1
        apply (WP.spec_ok _).mpr
        simp only [hskip_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨os, by rw [hos, hosstr, hline1], hargs1, rfl⟩
      | nonUnix =>
        rw [hplat] at hr
        cases herr : utf8FirstError line1.val with
        | none =>
          rw [herr] at hr
          cases r with
          | Err _ => exact False.elim hr
          | Ok osstr =>
            apply WP.spec_bind (h_os.2.1 osstr)
            intro os hos
            have herr_t : utf8FirstError (trimUnicodeWsBytes line.val) = none := by
              rw [← hline1]; exact herr
            have hgrow := nativeGrowFitsIsize_le_usize (h_args hnot_skip (Or.inr herr_t))
            have hlt : args.length < Usize.max := by
              simp only [alloc.vec.Vec.length]; scalar_tac
            have hpush : alloc.vec.Vec.push args os ⦃ (args1 : alloc.vec.Vec OsStringTy) =>
                args1.val = args.val ++ [os] ⦄ := by step*
            apply WP.spec_bind hpush
            intro args1 hargs1
            apply (WP.spec_ok _).mpr
            simp only [hskip_false, Bool.false_eq_true, ↓reduceIte, herr_t]
            exact ⟨os, by rw [hos, hr, hline1], hargs1, rfl⟩
        | some k =>
          rw [herr] at hr
          cases r with
          | Ok _ => exact False.elim hr
          | Err uerr =>
            apply WP.spec_bind (h_err line_number uerr)
            intro e he
            have herr_t : utf8FirstError (trimUnicodeWsBytes line.val) = some k := by
              rw [← hline1]; exact herr
            have hgrow := nativeGrowFitsIsize_le_usize
              (h_errs hnot_skip hplat (by rw [herr_t]; intro h; cases h))
            have hlt : errs.length < Usize.max := by
              simp only [alloc.vec.Vec.length]; scalar_tac
            have hpush : alloc.vec.Vec.push errs e ⦃ (errs1 : alloc.vec.Vec AnyhowErr) =>
                errs1.val = errs.val ++ [e] ⦄ := by step*
            apply WP.spec_bind hpush
            intro errs1 herrs1
            apply (WP.spec_ok _).mpr
            simp only [hskip_false, Bool.false_eq_true, ↓reduceIte, herr_t]
            exact ⟨e, by rw [he, hr], rfl, herrs1⟩

/-- **Spec theorem for `rg::flags::config::parse_reader`**

Wraps a reader `rdr: R` (quantified over `R: Type`, matching the universe of
`BufReaderNewModel` and `ReadConfigLinesModel`) whose finite trace `tr rdr`
satisfies `ConfigReaderAdmissible env.platform` in a `BufReader` and invokes
`read_config_lines`, returning `Ok (a, e)` matching ordered `foldConfigLines`
accumulation when `tailErr = none`, or `Err aerr` with provenance
`.fromIo errDesc` when `tailErr = some errDesc`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`rg::flags::config::read_config_lines`; assumed contracts: `h_adm`, `h_buf`,
`h_read`, and `h_anyhow`). -/
@[step]
theorem config.parse_reader_spec (env : RgEnv) {R : Type} (readInst : IoRead R)
    (rdr : R) (tr : R → ConfigReaderTrace) (btr : BufRdr R → ConfigReaderTrace)
    (h_adm : ConfigReaderAdmissible env.platform (tr rdr))
    (h_buf : BufReaderNewModel tr btr (rgBufReaderNew readInst))
    (h_read : ReadConfigLinesModel env.platform btr env.osStringBytes
      env.anyhowTag env.ioErrDesc (read_config_lines readInst))
    (h_anyhow : AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo) :
    config.parse_reader readInst rdr
      ⦃ (res : CoreResult
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) =>
        parseReaderPost env (tr rdr) res ⦄ := by
  unfold config.parse_reader
  apply WP.spec_bind (h_buf rdr)
  intro bufrdr hbr
  have hadm_br : ConfigReaderAdmissible env.platform (btr bufrdr) := by
    rw [hbr]; exact h_adm
  apply WP.spec_bind (h_read bufrdr hadm_br)
  rintro ⟨r, _, args, errs⟩ hcr
  rw [hbr] at hcr
  unfold configReadPost at hcr
  unfold parseReaderPost
  cases htail : (tr rdr).tailErr with
  | none =>
    rw [htail] at hcr
    cases r with
    | Err _ => exact False.elim hcr
    | Ok u =>
      cases u
      apply WP.spec_bind (try_branch_ok ())
      intro cf hcf; rw [hcf]
      exact (WP.spec_ok _).mpr hcr
  | some errDesc =>
    rw [htail] at hcr
    cases r with
    | Ok _ => exact False.elim hcr
    | Err ioe =>
      apply WP.spec_bind (try_branch_err ioe)
      intro cf hcf; rw [hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      apply WP.spec_bind (h_anyhow ioe)
      intro aerr haerr
      apply (WP.spec_ok _).mpr
      dsimp only
      rw [haerr, hcr]

/-- **Spec theorem for `rg::flags::config::parse`**

Resolves `path: P` via `asRefInst`, opens the file on `pBytes`, and delegates
to `parse_reader` when open succeeds (under `fileReaderAdmissible env pBytes`),
or returns `Err aerr` with provenance `.openFile pBytes ioErr` when open fails.
Claim: `conditional` on `h_asref`, `h_file`, `h_open_err` (`ErrOpenFileModel`),
`h_buf` (`BufReaderNewModel`), `h_read` (`ReadConfigLinesModel`), `h_anyhow`
(`AnyhowFromIoModel`), and `h_fs` (`RgFsEnvSortModel env`). -/
@[step]
theorem config.parse_spec (env : RgEnv) {P : Type} (asRefInst : AsRef P FsPath)
    (path : P) (pBytes : List U8) (btr : BufRdr FsFile → ConfigReaderTrace)
    (h_asref : asRefInst.as_ref path ⦃ (p : FsPath) => env.pathBytes p = pBytes ⦄)
    (h_file : fileReaderAdmissible env pBytes)
    (h_open_err : ErrOpenFileModel env.pathBytes env.ioErrDesc env.anyhowTag
      err_open_file)
    (h_buf : BufReaderNewModel env.fileTrace btr (rgBufReaderNew fileReadInst))
    (h_read : ReadConfigLinesModel env.platform btr env.osStringBytes
      env.anyhowTag env.ioErrDesc (read_config_lines fileReadInst))
    (h_anyhow : AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo)
    (h_fs : RgFsEnvSortModel env) :
    config.parse asRefInst path
      ⦃ (res : CoreResult
          (alloc.vec.Vec OsStringTy × alloc.vec.Vec AnyhowErr) AnyhowErr) =>
        parseFilePost env pBytes res ⦄ := by
  unfold config.parse
  apply WP.spec_bind h_asref
  intro path1 hp1
  apply WP.spec_bind (h_fs.1 path1)
  intro r hr
  rw [hp1] at hr
  unfold parseFilePost
  cases hopen : env.fileOpenRes pBytes with
  | Ok f =>
    rw [hopen] at hr
    cases r with
    | Err _ => exact False.elim hr
    | Ok f2 =>
      rw [hr]
      exact config.parse_reader_spec env fileReadInst f env.fileTrace btr
        (h_file f hopen) h_buf h_read h_anyhow
  | Err desc =>
    rw [hopen] at hr
    cases r with
    | Ok _ => exact False.elim hr
    | Err ioe =>
      apply WP.spec_bind (h_open_err path1 ioe)
      intro e he
      apply (WP.spec_ok _).mpr
      dsimp only; dsimp only at hr
      rw [he, hp1, hr]

private theorem config_args_loop_spec (env : RgEnv)
    (h_path : RgPathModel env)
    (h_emit_parse : RgEmitParseErrContract)
    (config_path : FsPathBuf) (n : Nat) :
    ∀ (iter : alloc.vec.into_iter.IntoIter AnyhowErr),
      iter.val.length = n →
      config.args_loop iter config_path ⦃ (_ : Unit) => True ⦄ := by
  induction n with
  | zero =>
    intro iter hlen
    unfold config.args_loop
    rw [loop]
    have hbody : config.args_loop.body config_path iter ⦃
        (cf : ControlFlow (alloc.vec.into_iter.IntoIter AnyhowErr) Unit) => cf = .done () ⦄ := by
      rcases iter with ⟨⟨len, hl, hbd⟩⟩
      cases hl with
      | cons _ _ => simp [alloc.vec.Vec.val, Slice.val, Data.ListN.ListN.toList] at hlen
      | nil =>
        unfold config.args_loop.body
        have hnext : alloc.vec.into_iter.IteratorIntoIter.next ⟨⟨0, .nil, hbd⟩⟩ ⦃
            (p : Option AnyhowErr × alloc.vec.into_iter.IntoIter AnyhowErr) => p.1 = none ⦄ := by
          unfold alloc.vec.into_iter.IteratorIntoIter.next
          exact (WP.spec_ok _).mpr rfl
        apply WP.spec_bind hnext
        rintro ⟨o, it1⟩ ho; dsimp only at ho; rw [ho]
        exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hbody
    intro cf hcf; rw [hcf]
    exact (WP.spec_ok _).mpr trivial
  | succ k ih =>
    intro iter hlen
    unfold config.args_loop
    rw [loop]
    have hbody : config.args_loop.body config_path iter ⦃
        (cf : ControlFlow (alloc.vec.into_iter.IntoIter AnyhowErr) Unit) =>
        ∃ it1 : alloc.vec.into_iter.IntoIter AnyhowErr, it1.val.length = k ∧ cf = .cont it1 ⦄ := by
      rcases iter with ⟨⟨len, hl, hbd⟩⟩
      cases hl with
      | nil => simp [alloc.vec.Vec.val, Slice.val, Data.ListN.ListN.toList] at hlen
      | cons err tl =>
        have htl_len : tl.toList.length = k := by
          simp only [alloc.vec.Vec.val, Slice.val, Data.ListN.ListN.toList, List.length_cons] at hlen
          exact Nat.succ.inj hlen
        unfold config.args_loop.body
        have hnext : alloc.vec.into_iter.IteratorIntoIter.next ⟨⟨_, .cons err tl, hbd⟩⟩ ⦃
            (p : Option AnyhowErr × alloc.vec.into_iter.IntoIter AnyhowErr) =>
            p.1 = some err ∧ p.2.val = tl.toList ⦄ := by
          unfold alloc.vec.into_iter.IteratorIntoIter.next
          exact (WP.spec_ok _).mpr ⟨rfl, by simp⟩
        apply WP.spec_bind hnext
        rintro ⟨o, it1⟩ ⟨rfl, hit1⟩
        apply WP.spec_bind (h_path.2.2.2.1 config_path)
        intro p _
        apply WP.spec_bind (h_emit_parse p err)
        intro _ _
        exact (WP.spec_ok _).mpr ⟨it1, by rw [hit1]; exact htl_len, rfl⟩
    apply WP.spec_bind hbody
    intro cf hcf
    rcases hcf with ⟨it1, hit1, rfl⟩
    exact ih it1 hit1

/-- **Spec theorem for `rg::flags::config::args`**

Reads `RIPGREP_CONFIG_PATH`; returns an empty `Vec` if unset, empty, or
unreadable, and otherwise parses the admissible config file (guarded strictly
on non-empty paths via `configEnvFileAdmissible`) and returns arguments whose
byte sequences equal `configArgsExpectedBytes env`. Scoped to disabled emission
or successful stderr writes for `emit_read_err`/`emit_parse_err` (`message!`,
does NOT set `ERRORED`, excluding both `exit(0)` and `exit(2)`).
Claim: `conditional` on `h_env`, `h_open_err`, `h_buf`, `h_read`,
`h_log_none`, `h_log_loaded`, `h_emit_read`, `h_emit_parse`, `h_anyhow`,
`h_shared`, `h_os`, `h_path`, and `h_fs`. -/

@[step]
theorem config.args_spec (env : RgEnv) (btr : BufRdr FsFile → ConfigReaderTrace)
    (h_env : configEnvFileAdmissible env)
    (h_open_err : ErrOpenFileModel env.pathBytes env.ioErrDesc env.anyhowTag
      err_open_file)
    (h_buf : BufReaderNewModel env.fileTrace btr (rgBufReaderNew fileReadInst))
    (h_read : ReadConfigLinesModel env.platform btr env.osStringBytes
      env.anyhowTag env.ioErrDesc (read_config_lines fileReadInst))
    (h_log_none : RgLogNoConfigEnvContract)
    (h_log_loaded : RgLogLoadedArgsContract)
    (h_emit_read : RgEmitReadErrContract)
    (h_emit_parse : RgEmitParseErrContract)
    (h_anyhow : AnyhowFromIoModel env.ioErrDesc env.anyhowTag rgAnyhowFromIo)
    (h_shared : RgSharedAsRefContract)
    (h_os : RgOsStrModel env)
    (h_path : RgPathModel env)
    (h_fs : RgFsEnvSortModel env) :
    config.args ⦃ (result : alloc.vec.Vec OsStringTy) =>
      result.val.map env.osStringBytes = configArgsExpectedBytes env ⦄ := by
  unfold config.args
  apply WP.spec_bind h_fs.2.1
  intro o ho
  unfold configArgsExpectedBytes
  cases hcfg : env.configEnvVar with
  | none =>
    rw [hcfg] at ho
    cases o with
    | some _ => exact False.elim ho
    | none =>
      apply WP.spec_bind h_log_none
      intro _ _
      exact (WP.spec_ok _).mpr rfl
  | some pBytes =>
    rw [hcfg] at ho
    cases o with
    | none => exact False.elim ho
    | some cp =>
      apply WP.spec_bind (h_os.2.2.2.2.1 cp)
      intro os hos
      apply WP.spec_bind (h_os.2.2.1 os)
      intro b hb; rw [hb, hos, ho]
      cases hemp : pBytes.isEmpty with
      | true =>
        simp only [↓reduceIte]
        exact (WP.spec_ok _).mpr (by simp [hemp])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (h_path.2.1 cp)
        intro cp1 hcp1; rw [ho] at hcp1
        have hasref : (Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath).as_ref cp1 ⦃
            (p : FsPath) => env.pathBytes p = pBytes ⦄ := by
          apply h_shared std.path.PathBuf.Insts.CoreConvertAsRefPath cp1 (fun p => env.pathBytes p = pBytes)
          apply WP.spec_mono (h_path.2.2.1 cp1)
          intro p hp; rw [hp, hcp1]
        have hfile_adm : fileReaderAdmissible env pBytes :=
          h_env pBytes hcfg (by simp [hemp])
        apply WP.spec_bind (config.parse_spec env
          (Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath)
          cp1 pBytes btr hasref hfile_adm h_open_err h_buf h_read h_anyhow h_fs)
        intro r hr
        unfold parseFilePost at hr
        cases hopen : env.fileOpenRes pBytes with
        | Err ioe =>
          rw [hopen] at hr; dsimp only at hr
          cases r with
          | Ok _ => exact False.elim hr
          | Err err =>
            apply WP.spec_bind (h_emit_read err)
            intro _ _
            exact (WP.spec_ok _).mpr (by simp [hemp])
        | Ok f =>
          rw [hopen] at hr; dsimp only at hr
          unfold parseReaderPost at hr
          cases htail : (env.fileTrace f).tailErr with
          | some desc =>
            rw [htail] at hr
            cases r with
            | Ok _ => exact False.elim hr
            | Err err =>
              apply WP.spec_bind (h_emit_read err)
              intro _ _
              exact (WP.spec_ok _).mpr (by simp [hemp, htail])
          | none =>
            rw [htail] at hr
            cases r with
            | Err _ => exact False.elim hr
            | Ok pair =>
              rcases pair with ⟨args, errs⟩
              have his_emp : alloc.vec.Vec.is_empty errs ⦃ (b1 : Bool) => b1 = errs.val.isEmpty ⦄ := by
                unfold alloc.vec.Vec.is_empty
                cases hv : errs.val with
                | nil => simp [alloc.vec.Vec.length, hv]
                | cons _ _ => simp [alloc.vec.Vec.length, hv]
              apply WP.spec_bind his_emp
              intro b1 hb1; rw [hb1]
              cases errs.val.isEmpty with
              | true =>
                simp only [↓reduceIte]
                apply WP.spec_bind (h_path.2.2.2.1 cp1)
                intro p1 _
                apply WP.spec_bind (h_log_loaded p1 args.deref)
                intro _ _
                exact (WP.spec_ok _).mpr (by simp only [hemp, Bool.false_eq_true, ↓reduceIte, htail]; exact hr.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hiter : alloc.vec.IntoIteratorVec.into_iter errs ⦃
                    (it : alloc.vec.into_iter.IntoIter AnyhowErr) => it.val = errs.val ⦄ :=
                  (WP.spec_ok _).mpr rfl
                apply WP.spec_bind hiter
                intro iter _
                apply WP.spec_bind (config_args_loop_spec env h_path h_emit_parse cp1 iter.val.length iter rfl)
                intro _ _
                apply WP.spec_bind (h_path.2.2.2.1 cp1)
                intro p1 _
                apply WP.spec_bind (h_log_loaded p1 args.deref)
                intro _ _
                exact (WP.spec_ok _).mpr (by simp only [hemp, Bool.false_eq_true, ↓reduceIte, htail]; exact hr.1)

-- ============================================================================
-- flags::defs::convert (str, string, usize, u64, human_readable_{u64,usize})
-- ============================================================================

/-- **Spec theorem for `rg::flags::defs::convert::str`**

Converts `v: OsStr` to `Str` via `OsStr::to_str`, returning `Ok s` with
`s.val = env.osStrBytes v` iff `utf8FirstError (env.osStrBytes v) = none`, and
`Err a` with provenance `.msg "value is not valid UTF-8"` otherwise.
Claim: `conditional`, `opaque-passthrough` (opaque callees: `OsStr::to_str` and
`err_msg`; wraps `none` in `Err (err_msg "value is not valid UTF-8")`; assumed
contracts: `h_fit`, `h_err`, and `h_os`). -/
@[step]
theorem defs.convert.str_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env) :
    defs.convert.str v
      ⦃ (res : CoreResult Str AnyhowErr) =>
        if utf8FirstError (env.osStrBytes v) = none then
          ∃ s : Str, res = .Ok s ∧ s.val = env.osStrBytes v
        else
          ∃ a : AnyhowErr, res = .Err a ∧
            env.anyhowTag a = .msg "value is not valid UTF-8" ⦄ := by
  unfold defs.convert.str
  apply WP.spec_bind (h_os.1 v h_fit)
  intro o ho
  by_cases hu : utf8FirstError (env.osStrBytes v) = none
  · simp only [hu, ↓reduceIte] at ho ⊢
    rcases ho with ⟨s, rfl, hs⟩
    exact (WP.spec_ok _).mpr ⟨s, rfl, hs⟩
  · simp only [hu, ↓reduceIte] at ho ⊢
    rw [ho]
    apply WP.spec_bind (h_err _ "value is not valid UTF-8" (validUtf8_toStr _ _ (by decide)))
    intro e he
    exact (WP.spec_ok _).mpr ⟨e, rfl, he⟩

/-- **Spec theorem for `rg::flags::defs::convert::string`**

Converts `v: OsString` to `String` via `OsString::into_string`, returning
`Ok s` matching `decodeUtf8Chars (env.osStringBytes v)` iff valid RFC 3629
UTF-8, and `Err a` with provenance `.msg "value is not valid UTF-8"` otherwise.
Claim: `conditional`, `opaque-passthrough` (opaque callees:
`OsString::into_string` and `err_msg`; wraps `Err _` in
`Err (err_msg "value is not valid UTF-8")`; assumed contracts: `h_err` and
`h_os`). -/
@[step]
theorem defs.convert.string_spec (env : RgEnv) (v : OsStringTy)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env) :
    defs.convert.string v
      ⦃ (res : CoreResult String AnyhowErr) =>
        match decodeUtf8Chars (env.osStringBytes v), res with
        | some cs, .Ok s => s = String.ofList cs
        | none, .Err a => env.anyhowTag a = .msg "value is not valid UTF-8"
        | _, _ => False ⦄ := by
  unfold defs.convert.string
  apply WP.spec_bind (h_os.2.2.2.2.2.1 v)
  intro r hr
  cases hd : decodeUtf8Chars (env.osStringBytes v) with
  | some cs =>
    rw [hd] at hr
    cases r with
    | Err _ => exact False.elim hr
    | Ok s => exact (WP.spec_ok _).mpr hr
  | none =>
    rw [hd] at hr
    cases r with
    | Ok _ => exact False.elim hr
    | Err _ =>
      apply WP.spec_bind (h_err _ "value is not valid UTF-8" (validUtf8_toStr _ _ (by decide)))
      intro e he
      exact (WP.spec_ok _).mpr he

/-- **Spec theorem for `rg::flags::defs::convert::usize`**

Parses `v` as UTF-8 and unsigned Rust `usize` (`parseRustUintBytes`, accepting
an optional leading `'+'`), returning `Ok u` with `u.val = n` iff valid and
`n ≤ Usize.max`, or `Err a` preserving either `"value is not valid UTF-8"` or
context `"value is not a valid number"` with underlying cause.
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_parse` (`StrParseStepModel` from `ext-rg-core`),
`h_ctx` (`RgCoreContextModel env` from `ext-rg-core`), and `h_usize`
(`RgUsizeContract`). -/
@[step]
theorem defs.convert.usize_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_parse : StrParseStepModel (@rgStrParse))
    (h_ctx : RgCoreContextModel env)
    (h_usize : RgUsizeContract) :
    defs.convert.usize v
      ⦃ (res : CoreResult Usize AnyhowErr) =>
        convertNumericPost env v Usize.max (fun u => u.val) parseRustUintBytes
          "value is not a valid number" res ⦄ := by
  unfold defs.convert.usize
  apply WP.spec_bind (defs.convert.str_spec env v h_fit h_err h_os)
  intro r hr
  unfold convertNumericPost
  by_cases hu : utf8FirstError (env.osStrBytes v) = none
  · simp only [hu, ↓reduceIte] at hr ⊢
    rcases hr with ⟨s, rfl, hs⟩
    apply WP.spec_bind (try_branch_ok s)
    intro cf hcf; rw [hcf]
    apply WP.spec_bind (h_parse Usize.Insts.CoreStrTraitsFromStrParseIntError s _ (h_usize.2 s))
    intro r1 hr1
    rw [hs] at hr1
    apply WP.spec_mono (h_ctx.1 r1 _ "value is not a valid number" (validUtf8_toStr _ _ (by decide)))
    intro res hres
    cases hp : parseRustUintBytes (env.osStrBytes v) with
    | none =>
      rw [hp] at hr1
      cases r1 with
      | Ok _ => exact False.elim hr1
      | Err pe =>
        cases res with
        | Ok _ => exact False.elim hres
        | Err a => exact ⟨env.parseIntErrDesc pe, hres⟩
    | some n =>
      rw [hp] at hr1
      cases r1 with
      | Ok u =>
        cases res with
        | Err _ => exact False.elim hres
        | Ok u' => rw [← hres]; exact hr1
      | Err pe =>
        cases res with
        | Ok _ => exact False.elim hres
        | Err a => exact ⟨hr1, env.parseIntErrDesc pe, hres⟩
  · simp only [hu, ↓reduceIte] at hr ⊢
    rcases hr with ⟨a, rfl, ha⟩
    apply WP.spec_bind (try_branch_err a)
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = a) a).mpr rfl)
    intro m hm; rw [hm]
    exact (WP.spec_ok _).mpr ha

/-- **Spec theorem for `rg::flags::defs::convert::u64`**

Parses `v` as UTF-8 and unsigned Rust `u64` (`parseRustUintBytes`, accepting an
optional leading `'+'`), returning `Ok u` with `u.val = n` iff valid and
`n ≤ U64.max`, or `Err a` preserving either `"value is not valid UTF-8"` or
context `"value is not a valid number"` with underlying cause.
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_parse` (`StrParseStepModel` from `ext-rg-core`),
`h_ctx` (`RgCoreContextModel env` from `ext-rg-core`), and `h_u64`
(`RgU64Contract`). -/
@[step]
theorem defs.convert.u64_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_parse : StrParseStepModel (@rgStrParse))
    (h_ctx : RgCoreContextModel env)
    (h_u64 : RgU64Contract) :
    defs.convert.u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        convertNumericPost env v U64.max (fun u => u.val) parseRustUintBytes
          "value is not a valid number" res ⦄ := by
  unfold defs.convert.u64
  apply WP.spec_bind (defs.convert.str_spec env v h_fit h_err h_os)
  intro r hr
  unfold convertNumericPost
  by_cases hu : utf8FirstError (env.osStrBytes v) = none
  · simp only [hu, ↓reduceIte] at hr ⊢
    rcases hr with ⟨s, rfl, hs⟩
    apply WP.spec_bind (try_branch_ok s)
    intro cf hcf; rw [hcf]
    apply WP.spec_bind (h_parse U64.Insts.CoreStrTraitsFromStrParseIntError s _ (h_u64 s))
    intro r1 hr1
    rw [hs] at hr1
    apply WP.spec_mono (h_ctx.2.1 r1 _ "value is not a valid number" (validUtf8_toStr _ _ (by decide)))
    intro res hres
    cases hp : parseRustUintBytes (env.osStrBytes v) with
    | none =>
      rw [hp] at hr1
      cases r1 with
      | Ok _ => exact False.elim hr1
      | Err pe =>
        cases res with
        | Ok _ => exact False.elim hres
        | Err a => exact ⟨env.parseIntErrDesc pe, hres⟩
    | some n =>
      rw [hp] at hr1
      cases r1 with
      | Ok u =>
        cases res with
        | Err _ => exact False.elim hres
        | Ok u' => rw [← hres]; exact hr1
      | Err pe =>
        cases res with
        | Ok _ => exact False.elim hres
        | Err a => exact ⟨hr1, env.parseIntErrDesc pe, hres⟩
  · simp only [hu, ↓reduceIte] at hr ⊢
    rcases hr with ⟨a, rfl, ha⟩
    apply WP.spec_bind (try_branch_err a)
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = a) a).mpr rfl)
    intro m hm; rw [hm]
    exact (WP.spec_ok _).mpr ha

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_u64`**

Parses `v` as UTF-8 and via `grep_cli::human::parse_human_readable_size`
(`Specs.PureCodecs.parseHumanSizeOpt`, digit-only prefix without leading `'+'`),
returning `Ok u` with `u.val = n` iff valid and `n ≤ U64.max`, or `Err a`
preserving either `"value is not valid UTF-8"` or context `"invalid size"` with
underlying cause.
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_ctx` (`RgCoreContextModel env` from `ext-rg-core`),
and `h_cli` (`RgGrepCliContract`). -/
@[step]
theorem defs.convert.human_readable_u64_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_ctx : RgCoreContextModel env)
    (h_cli : RgGrepCliContract) :
    defs.convert.human_readable_u64 v
      ⦃ (res : CoreResult U64 AnyhowErr) =>
        convertNumericPost env v U64.max (fun u => u.val) parseHumanSizeOpt
          "invalid size" res ⦄ := by
  unfold defs.convert.human_readable_u64
  apply WP.spec_bind (defs.convert.str_spec env v h_fit h_err h_os)
  intro r hr
  unfold convertNumericPost
  by_cases hu : utf8FirstError (env.osStrBytes v) = none
  · simp only [hu, ↓reduceIte] at hr ⊢
    rcases hr with ⟨s, rfl, hs⟩
    apply WP.spec_bind (try_branch_ok s)
    intro cf hcf; rw [hcf]
    apply WP.spec_bind (h_cli s)
    intro r1 hr1
    rw [hs] at hr1
    apply WP.spec_mono (h_ctx.2.2 r1 _ "invalid size" (validUtf8_toStr _ _ (by decide)))
    intro res hres
    cases hp : parseHumanSizeOpt (env.osStrBytes v) with
    | none =>
      rw [hp] at hr1
      cases r1 with
      | Ok _ => exact False.elim hr1
      | Err pe =>
        cases res with
        | Ok _ => exact False.elim hres
        | Err a => exact ⟨env.parseSizeErrDesc pe, hres⟩
    | some n =>
      rw [hp] at hr1
      cases r1 with
      | Ok u =>
        cases res with
        | Err _ => exact False.elim hres
        | Ok u' => rw [← hres]; exact hr1
      | Err pe =>
        cases res with
        | Ok _ => exact False.elim hres
        | Err a => exact ⟨hr1, env.parseSizeErrDesc pe, hres⟩
  · simp only [hu, ↓reduceIte] at hr ⊢
    rcases hr with ⟨a, rfl, ha⟩
    apply WP.spec_bind (try_branch_err a)
    intro cf hcf; rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    apply WP.spec_bind ((WP.spec_ok (p := fun x => x = a) a).mpr rfl)
    intro m hm; rw [hm]
    exact (WP.spec_ok _).mpr ha

/-- **Spec theorem for `rg::flags::defs::convert::human_readable_usize`**

Parses `v` via `human_readable_u64` (`Specs.PureCodecs.parseHumanSizeOpt`) and
narrows via `usize::try_from`, returning `Ok u` with `u.val = n` iff valid with
`n ≤ Usize.max`, and distinguishing all three rejection causes: non-UTF-8
(`"value is not valid UTF-8"`), invalid/u64-overflowing size (context
`"invalid size"`), and narrowing overflow (`"size is too big"`).
Claim: `conditional` on `h_fit`, `h_err` (`ErrMsgModel`), `h_os`
(`RgOsStrModel env`), `h_ctx` (`RgCoreContextModel env` from `ext-rg-core`),
`h_cli` (`RgGrepCliContract`), and `h_usize` (`RgUsizeContract`). -/
@[step]
theorem defs.convert.human_readable_usize_spec (env : RgEnv) (v : OsStrTy)
    (h_fit : (env.osStrBytes v).length ≤ Usize.max)
    (h_err : ErrMsgModel env.anyhowTag err_msg)
    (h_os : RgOsStrModel env)
    (h_ctx : RgCoreContextModel env)
    (h_cli : RgGrepCliContract)
    (h_usize : RgUsizeContract) :
    defs.convert.human_readable_usize v
      ⦃ (res : CoreResult Usize AnyhowErr) =>
        if utf8FirstError (env.osStrBytes v) = none then
          match parseHumanSizeOpt (env.osStrBytes v), res with
          | some n, .Ok u => n ≤ Usize.max ∧ u.val = n
          | some n, .Err a => n > Usize.max ∧ env.anyhowTag a = .msg "size is too big"
          | none, .Err a => ∃ cause, env.anyhowTag a = .withContext "invalid size" cause
          | _, _ => False
        else
          match res with
          | .Err a => env.anyhowTag a = .msg "value is not valid UTF-8"
          | .Ok _ => False ⦄ := by
  unfold defs.convert.human_readable_usize
  apply WP.spec_bind (defs.convert.human_readable_u64_spec env v h_fit h_err h_os h_ctx h_cli)
  intro r hr
  unfold convertNumericPost at hr
  by_cases hu : utf8FirstError (env.osStrBytes v) = none
  · simp only [hu, ↓reduceIte] at hr ⊢
    cases hp : parseHumanSizeOpt (env.osStrBytes v) with
    | none =>
      rw [hp] at hr
      cases r with
      | Ok _ => exact False.elim hr
      | Err a =>
        apply WP.spec_bind (try_branch_err a)
        intro cf hcf; rw [hcf]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        apply WP.spec_bind ((WP.spec_ok (p := fun x => x = a) a).mpr rfl)
        intro m hm; rw [hm]
        exact (WP.spec_ok _).mpr hr
    | some n =>
      rw [hp] at hr
      cases r with
      | Err a =>
        -- parseHumanSizeOpt returns some n only when n ≤ U64.max!
        have hle_u64 : n ≤ U64.max := by
          unfold parseHumanSizeOpt at hp
          cases hps : parseHumanSizeSpec (env.osStrBytes v) with
          | invalidFormat | invalidInt | overflow => simp [hps] at hp
          | okVal m =>
            simp only [hps] at hp
            injection hp with hm
            rw [← hm]
            unfold parseHumanSizeSpec at hps
            dsimp only at hps
            split at hps
            · cases hps
            · split at hps
              · cases hps
              · split at hps
                · cases hps
                · split at hps
                  · injection hps with hEq; rwa [← hEq]
                  · cases hps
        scalar_tac
      | Ok val =>
        rcases hr with ⟨_, hval_eq⟩
        apply WP.spec_bind (try_branch_ok val)
        intro cf hcf; rw [hcf]
        apply WP.spec_bind (h_usize.1 val)
        intro r1 hr1
        by_cases hle : val.val ≤ Usize.max
        · simp only [hle, ↓reduceIte] at hr1
          rcases hr1 with ⟨u, rfl, hu_eq⟩
          apply (WP.spec_ok _).mpr
          exact ⟨by scalar_tac, by rw [hu_eq, hval_eq]⟩
        · simp only [hle, ↓reduceIte] at hr1
          cases r1 with
          | Ok _ => exact False.elim hr1
          | Err _ =>
            apply WP.spec_bind (h_err _ "size is too big" (validUtf8_toStr _ _ (by decide)))
            intro e he
            apply (WP.spec_ok _).mpr
            exact ⟨by scalar_tac, he⟩
  · simp only [hu, ↓reduceIte] at hr ⊢
    cases r with
    | Ok _ => exact False.elim hr
    | Err a =>
      apply WP.spec_bind (try_branch_err a)
      intro cf hcf; rw [hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = a) a).mpr rfl)
      intro m hm; rw [hm]
      exact (WP.spec_ok _).mpr hr

-- ============================================================================
-- flags::hiargs (stats, format_suggest_*, suggest_*)
-- ============================================================================

/-- **Spec theorem for `rg::flags::hiargs::stats`**

Returns `some s` with all-zero counters (`env.statsView s = StatsView.zero`)
iff `wantsStats low = true`, and `none` otherwise.
Claim: `conditional` on `h_stats` (`StatsNewModel` from `ext-rg-grep_printer`). -/
@[step]
theorem hiargs.stats_spec (env : RgEnv) (low : LowArgs)
    (h_stats : StatsNewModel env.statsView rgStatsNew) :
    hiargs.stats low ⦃ (result : Option PrinterStats) =>
      if wantsStats low then
        ∃ s : PrinterStats, result = some s ∧ env.statsView s = StatsView.zero
      else
        result = none ⦄ := by
  unfold hiargs.stats wantsStats
  cases hm : low.mode with
  | Files =>
    apply WP.spec_bind ((WP.spec_ok (p := fun p => p = (Mode.Files, false)) (Mode.Files, false)).mpr rfl)
    rintro ⟨m, b⟩ h; injection h with h1 h2; rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl
  | Types =>
    apply WP.spec_bind ((WP.spec_ok (p := fun p => p = (Mode.Types, false)) (Mode.Types, false)).mpr rfl)
    rintro ⟨m, b⟩ h; injection h with h1 h2; rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl
  | Generate g =>
    apply WP.spec_bind ((WP.spec_ok (p := fun p => p = (Mode.Generate g, false)) (Mode.Generate g, false)).mpr rfl)
    rintro ⟨m, b⟩ h; injection h with h1 h2; rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl
  | Search sm =>
    apply WP.spec_bind ((WP.spec_ok (p := fun p => p = (Mode.Search sm, true)) (Mode.Search sm, true)).mpr rfl)
    rintro ⟨m, b⟩ h; injection h with h1 h2; rw [h1, h2]
    cases hst : low.stats with
    | true =>
      apply WP.spec_bind h_stats
      intro s hs
      apply (WP.spec_ok _).mpr
      cases sm <;> exact ⟨s, rfl, hs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases sm with
      | JSON =>
        apply WP.spec_bind ((WP.spec_ok (p := fun b1 => b1 = true) true).mpr rfl)
        intro b1 hb1; rw [hb1]
        apply WP.spec_bind h_stats
        intro s hs
        exact (WP.spec_ok _).mpr ⟨s, rfl, hs⟩
      | Standard | FilesWithMatches | FilesWithoutMatch | Count | CountMatches =>
        apply WP.spec_bind ((WP.spec_ok (p := fun b1 => b1 = false) false).mpr rfl)
        intro b1 hb1; rw [hb1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_pcre2`**

Returns `str ++ pcre2Banner` (`formatSuggestPost pcre2Banner`) for valid UTF-8
`msg` whose concatenated UTF-8 byte length satisfies amortized `String` growth
(`StringGrowFitsIsize`).
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.format_suggest_pcre2_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ pcre2Banner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_pcre2 msg ⦃ (result : String) =>
      formatSuggestPost pcre2Banner str result ⦄ := by
  unfold hiargs.format_suggest_pcre2 formatSuggestPost
  apply WP.spec_bind (h_str.2.2.1 msg str h_utf8)
  intro s hs; rw [hs]
  exact h_str.2.2.2.2 str _ pcre2Banner (validUtf8_toStr _ _ (by decide)) h_fit

/-- **Spec theorem for `rg::flags::hiargs::suggest_pcre2`**

In this default (non-PCRE2) build, always returns `none`.
Claim: `exact`. -/
@[step]
theorem hiargs.suggest_pcre2_spec (msg : Str) :
    hiargs.suggest_pcre2 msg ⦃ (result : Option String) => result = none ⦄ := by
  unfold hiargs.suggest_pcre2
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `rg::flags::hiargs::suggest_other_engine`**

In this default (non-PCRE2) build, dereferences `msg` and returns `msg`
unchanged for representable strings (`StringFitsUsize msg`).
Claim: `conditional` on `h_fit` and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.suggest_other_engine_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_other_engine msg ⦃ (result : String) => result = msg ⦄ := by
  unfold hiargs.suggest_other_engine
  apply WP.spec_bind (h_str.2.1 msg h_fit)
  intro s _
  apply WP.spec_bind (hiargs.suggest_pcre2_spec s)
  intro o ho; rw [ho]
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_multiline`**

Returns `str ++ multilineBanner` (`formatSuggestPost multilineBanner`) for
valid UTF-8 `msg` whose concatenated byte length satisfies amortized `String`
growth (`StringGrowFitsIsize`).
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.format_suggest_multiline_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ multilineBanner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_multiline msg ⦃ (result : String) =>
      formatSuggestPost multilineBanner str result ⦄ := by
  unfold hiargs.format_suggest_multiline formatSuggestPost
  apply WP.spec_bind (h_str.2.2.1 msg str h_utf8)
  intro s hs; rw [hs]
  exact h_str.2.2.2.2 str _ multilineBanner (validUtf8_multilineBanner _) h_fit

/-- **Spec theorem for `rg::flags::hiargs::suggest_multiline`**

Appends `multilineBanner` iff `msg` contains both `"the literal"` and
`"not allowed"` (`strContainsPure`); otherwise returns `msg` unchanged. Growth
guard `h_out` applies only on the appending branch.
Claim: `conditional` on `h_fit`, `h_out`, `h_cont` (`RgStrContainsContract`),
and `h_str` (`StringOpsModel` from `ext-rg-alloc`). -/
@[step]
theorem hiargs.suggest_multiline_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : (strContainsPure msg "the literal" &&
      strContainsPure msg "not allowed") = true →
      StringGrowFitsIsize (msg ++ multilineBanner))
    (h_cont : RgStrContainsContract)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_multiline msg ⦃ (result : String) =>
      result =
        if strContainsPure msg "the literal" && strContainsPure msg "not allowed"
        then msg ++ multilineBanner
        else msg ⦄ := by
  unfold hiargs.suggest_multiline
  apply WP.spec_bind (h_str.2.1 msg h_fit)
  intro s hs
  have hv : ValidUtf8 s msg := hs.symm
  apply WP.spec_bind (h_cont s _ msg "the literal" hv (validUtf8_toStr _ _ (by decide)))
  intro b hb; rw [hb]
  cases hc1 : strContainsPure msg "the literal" with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    apply WP.spec_bind (h_cont s _ msg "not allowed" hv (validUtf8_toStr _ _ (by decide)))
    intro b1 hb1; rw [hb1]
    cases hc2 : strContainsPure msg "not allowed" with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte]
      exact hiargs.format_suggest_multiline_spec s msg hv (h_out (by simp [hc1, hc2])) h_str

/-- **Spec theorem for `rg::flags::hiargs::format_suggest_text`**

Returns `str ++ textBanner` (`formatSuggestPost textBanner`) for valid UTF-8
`msg` whose concatenated byte length satisfies amortized `String` growth
(`StringGrowFitsIsize`).
Claim: `conditional` on `h_utf8`, `h_fit`, and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.format_suggest_text_spec (msg : Str) (str : String)
    (h_utf8 : ValidUtf8 msg str)
    (h_fit : StringGrowFitsIsize (str ++ textBanner))
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.format_suggest_text msg ⦃ (result : String) =>
      formatSuggestPost textBanner str result ⦄ := by
  unfold hiargs.format_suggest_text formatSuggestPost
  apply WP.spec_bind (h_str.2.2.1 msg str h_utf8)
  intro s hs; rw [hs]
  exact h_str.2.2.2.2 str _ textBanner (validUtf8_textBanner _) h_fit

/-- **Spec theorem for `rg::flags::hiargs::suggest_text`**

Appends `textBanner` iff `msg` contains the exact source literal
`bannedNulNeedle` (`pattern contains "\0"`, `strContainsPure`); otherwise
returns `msg` unchanged. Growth guard `h_out` applies only on the appending
branch.
Claim: `conditional` on `h_fit`, `h_out`, `h_nul`
(`RgContainsBannedNulContract`), and `h_str` (`StringOpsModel` from
`ext-rg-alloc`). -/
@[step]
theorem hiargs.suggest_text_spec (msg : String)
    (h_fit : StringFitsUsize msg)
    (h_out : strContainsPure msg bannedNulNeedle = true →
      StringGrowFitsIsize (msg ++ textBanner))
    (h_nul : RgContainsBannedNulContract)
    (h_str : StringOpsModel rgStrNew rgStrDeref rgStrFrom rgStrPush rgStrPushStr) :
    hiargs.suggest_text msg ⦃ (result : String) =>
      result =
        if strContainsPure msg bannedNulNeedle then msg ++ textBanner
        else msg ⦄ := by
  unfold hiargs.suggest_text
  apply WP.spec_bind (h_str.2.1 msg h_fit)
  intro s hs
  have hv : ValidUtf8 s msg := hs.symm
  apply WP.spec_bind (h_nul s msg hv)
  intro b hb; rw [hb]
  cases hc : strContainsPure msg bannedNulNeedle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    exact hiargs.format_suggest_text_spec s msg hv (h_out hc) h_str

-- ============================================================================
-- flags::lowargs (Mode, ColorChoice, ContextMode*, *Separator, InputSource, SortMode)
-- ============================================================================

/-- **Spec theorem for `Mode::update`**

Replaces the current mode with `newMode` across all arms.
Note (upstream doc-vs-code quirk): the upstream Rust doc comment states that a
search mode does not override a non-search mode (`--files -l`), whereas the
upstream Rust implementation re-matches `self` in the non-search arm and
unconditionally returns `newMode`; this theorem specifies the exact extracted
upstream implementation behavior.
Claim: `exact`. -/
@[step]
theorem lowargs.Mode.update_spec (self newMode : Mode) :
    Mode.update self newMode ⦃ (result : Mode) => result = newMode ⦄ := by
  unfold Mode.update
  cases self <;> exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `ColorChoice::to_termcolor`**

Exact bijection to `termcolor::ColorChoice` (`Ansi` maps to `AlwaysAnsi`).
Claim: `exact`. -/
@[step]
theorem lowargs.ColorChoice.to_termcolor_spec (self : ColorChoice) :
    ColorChoice.to_termcolor self ⦃ (result : TermColorChoice) =>
      result = colorChoiceToTermcolor self ⦄ := by
  unfold ColorChoice.to_termcolor colorChoiceToTermcolor
  cases self <;> exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `ContextMode::set_before`**

Updates `before:= some lines` via `contextModeUpdate` (transitioning
`Passthru` into `Limited` with empty remaining fields).
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_before_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_before self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with before := some lines }) self ⦄ := by
  unfold ContextMode.set_before contextModeUpdate emptyContextModeLimited
  cases self <;> exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `ContextMode::set_after`**

Updates `after:= some lines` via `contextModeUpdate`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_after_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_after self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with after := some lines }) self ⦄ := by
  unfold ContextMode.set_after contextModeUpdate emptyContextModeLimited
  cases self <;> exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `ContextMode::set_both`**

Updates `both:= some lines` via `contextModeUpdate`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextMode.set_both_spec (self : ContextMode) (lines : Usize) :
    ContextMode.set_both self lines ⦃ (result : ContextMode) =>
      result = contextModeUpdate (fun c => { c with both := some lines }) self ⦄ := by
  unfold ContextMode.set_both contextModeUpdate emptyContextModeLimited
  cases self <;> exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `ContextModeLimited::get`**

Computes the effective `(before, after)` pair via `contextModeGet self`.
Claim: `exact`. -/
@[step]
theorem lowargs.ContextModeLimited.get_spec (self : ContextModeLimited) :
    ContextModeLimited.get self ⦃ (bef : Usize) (aft : Usize) =>
      (bef, aft) = contextModeGet self ⦄ := by
  unfold ContextModeLimited.get contextModeGet
  rcases self with ⟨bef, aft, bot⟩
  cases bot with
  | none =>
    simp only [core.option.Option.map]
    apply WP.spec_bind ((WP.spec_ok (p := fun o => o = none) (none : Option (Usize × Usize))).mpr rfl)
    intro o ho; rw [ho]
    apply WP.spec_bind ((WP.spec_ok (p := fun p => p = (0#usize, 0#usize)) (0#usize, 0#usize)).mpr rfl)
    rintro ⟨b0, a0⟩ h; injection h with hb0 ha0; rw [hb0, ha0]
    cases bef with
    | none =>
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = 0#usize) 0#usize).mpr rfl)
      intro b1 hb1; rw [hb1]
      cases aft with
      | none => exact (WP.spec_ok _).mpr rfl
      | some a => exact (WP.spec_ok _).mpr rfl
    | some b =>
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = b) b).mpr rfl)
      intro b1 hb1; rw [hb1]
      cases aft with
      | none => exact (WP.spec_ok _).mpr rfl
      | some a => exact (WP.spec_ok _).mpr rfl
  | some u =>
    simp only [core.option.Option.map,
      ContextModeLimited.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsizePairUsizeUsize.call_once]
    have hmap : (do let y ← ok (u, u); ok (some y)) ⦃
        (o : Option (Usize × Usize)) => o = some (u, u) ⦄ := by
      apply WP.spec_bind ((WP.spec_ok (p := fun y => y = (u, u)) (u, u)).mpr rfl)
      intro y hy; rw [hy]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hmap
    intro o ho; rw [ho]
    apply WP.spec_bind ((WP.spec_ok (p := fun p => p = (u, u)) (u, u)).mpr rfl)
    rintro ⟨b0, a0⟩ h; injection h with hb0 ha0; rw [hb0, ha0]
    cases bef with
    | none =>
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = u) u).mpr rfl)
      intro b1 hb1; rw [hb1]
      cases aft with
      | none => exact (WP.spec_ok _).mpr rfl
      | some a => exact (WP.spec_ok _).mpr rfl
    | some b =>
      apply WP.spec_bind ((WP.spec_ok (p := fun x => x = b) b).mpr rfl)
      intro b1 hb1; rw [hb1]
      cases aft with
      | none => exact (WP.spec_ok _).mpr rfl
      | some a => exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `ContextSeparator::default`**

Converts `"--"` via `BString::from<&str>` and wraps the result in `some`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; wraps conversion output in `some`;
assumed contract: `h_bstr` from `BstrFromModel` / `ext-rg-bstr`). -/
@[step]
theorem lowargs.ContextSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    ctxSepDefault ⦃ (result : ContextSeparator) =>
      ∃ b : OwnedBString, result = some b ∧
        env.bstrBytes b = stringUtf8Bytes "--" ⦄ := by
  unfold ctxSepDefault ContextSeparator.Insts.CoreDefaultDefault.default
  apply WP.spec_bind (h_bstr.2 _)
  intro b hb
  apply (WP.spec_ok _).mpr
  exact ⟨b, rfl, by rw [hb, toStr_val_eq_utf8 "--" _ (by decide)]⟩

/-- **Spec theorem for `ContextSeparator::new`**

Validates UTF-8 on `os`, unescapes bytes via pinned `bstr 1.14.0`
`unescapeBytesSpec`, and wraps the decoded `BString` in `Ok (some b)` matching
`sepFromOsStrPost`; returns `Err a` with provenance `.msg sepUtf8ErrMsg` on
non-UTF-8 `os`.
Claim: `conditional` on `h_fit`, `h_os` (`RgOsStrModel env`), `h_bail`
(`ErrMsgModel` for `bail_utf8_sep`), `h_unesc` (`RgUnescapeBytesContract`), and
`h_bstr` (`BstrFromModel` from `ext-rg-bstr`). -/
@[step]
theorem lowargs.ContextSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    ContextSeparator.new os
      ⦃ (res : CoreResult ContextSeparator AnyhowErr) =>
        match res with
        | .Ok (some b) => sepFromOsStrPost env os (.Ok b)
        | .Err a => sepFromOsStrPost env os (.Err a)
        | .Ok none => False ⦄ := by
  unfold ContextSeparator.new sepFromOsStrPost
  apply WP.spec_bind (h_os.1 os h_fit)
  intro o ho
  by_cases hu : utf8FirstError (env.osStrBytes os) = none
  · simp only [hu, ↓reduceIte] at ho
    rcases ho with ⟨s, rfl, hs⟩
    apply WP.spec_bind (h_unesc s)
    intro v hv
    unfold core.convert.IntoFrom.into
    apply WP.spec_bind (h_bstr.1 v)
    intro b hb
    apply (WP.spec_ok _).mpr
    simp only [hu, ↓reduceIte]
    exact ⟨b, rfl, by rw [hb, hv, hs]⟩
  · simp only [hu, ↓reduceIte] at ho
    rw [ho]
    apply WP.spec_bind (h_bail _ sepUtf8ErrMsg (validUtf8_toStr _ _ (by decide)))
    intro e he
    apply (WP.spec_ok _).mpr
    simp only [hu, ↓reduceIte]
    exact ⟨e, rfl, he⟩

/-- **Spec theorem for `ContextSeparator::disabled`**

Returns `none` (no context separator).
Claim: `exact`. -/
@[step]
theorem lowargs.ContextSeparator.disabled_spec :
    ContextSeparator.disabled ⦃ (result : ContextSeparator) =>
      result = none ⦄ := by
  unfold ContextSeparator.disabled
  exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `ContextSeparator::into_bytes`**

Returns `none` when disabled (`self = none`), and `some v` with exact
byte-for-byte recovery (`v.val = env.bstrBytes b`) when `self = some b`
(guarded by representability on the `some` branch only).
Claim: `conditional` on `h_fit` and `h_to_vec` (`BstrToVecModel` from
`ext-rg-alloc`). -/
@[step]
theorem lowargs.ContextSeparator.into_bytes_spec (env : RgEnv)
    (self : ContextSeparator)
    (h_fit : ∀ b, self = some b → (env.bstrBytes b).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    ContextSeparator.into_bytes self ⦃ (result : Option (alloc.vec.Vec U8)) =>
      match self, result with
      | none, none => True
      | some b, some v => v.val = env.bstrBytes b
      | _, _ => False ⦄ := by
  unfold ContextSeparator.into_bytes
  cases self with
  | none =>
    simp only [core.option.Option.map]
    exact (WP.spec_ok _).mpr trivial
  | some b =>
    simp only [core.option.Option.map,
      ContextSeparator.into_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleBStringVecU8.call_once,
      core.convert.IntoFrom.into]
    apply WP.spec_bind (h_to_vec b (h_fit b rfl))
    intro v hv
    exact (WP.spec_ok _).mpr hv

/-- **Spec theorem for `FieldContextSeparator::default`**

Converts `"-"` to a `BString` with exact bytes `stringUtf8Bytes "-"`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; assumed contract: `h_bstr` from
`BstrFromModel` / `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldContextSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    fieldCtxSepDefault ⦃ (result : FieldContextSeparator) =>
      env.bstrBytes result = stringUtf8Bytes "-" ⦄ := by
  unfold fieldCtxSepDefault FieldContextSeparator.Insts.CoreDefaultDefault.default
  apply WP.spec_bind (h_bstr.2 _)
  intro b hb
  apply (WP.spec_ok _).mpr
  rw [hb, toStr_val_eq_utf8 "-" _ (by decide)]

/-- **Spec theorem for `FieldContextSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes via `unescapeBytesSpec` into a
`FieldContextSeparator` satisfying `sepFromOsStrPost`.
Claim: `conditional` on `h_fit`, `h_os` (`RgOsStrModel env`), `h_bail`
(`ErrMsgModel` for `bail_utf8_sep`), `h_unesc` (`RgUnescapeBytesContract`), and
`h_bstr` (`BstrFromModel` from `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldContextSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    FieldContextSeparator.new os
      ⦃ (res : CoreResult FieldContextSeparator AnyhowErr) =>
        sepFromOsStrPost env os res ⦄ := by
  unfold FieldContextSeparator.new sepFromOsStrPost
  apply WP.spec_bind (h_os.1 os h_fit)
  intro o ho
  by_cases hu : utf8FirstError (env.osStrBytes os) = none
  · simp only [hu, ↓reduceIte] at ho ⊢
    rcases ho with ⟨s, rfl, hs⟩
    apply WP.spec_bind (h_unesc s)
    intro v hv
    unfold core.convert.IntoFrom.into
    apply WP.spec_bind (h_bstr.1 v)
    intro b hb
    exact (WP.spec_ok _).mpr ⟨b, rfl, by rw [hb, hv, hs]⟩
  · simp only [hu, ↓reduceIte] at ho ⊢
    rw [ho]
    apply WP.spec_bind (h_bail _ sepUtf8ErrMsg (validUtf8_toStr _ _ (by decide)))
    intro e he
    exact (WP.spec_ok _).mpr ⟨e, rfl, he⟩

/-- **Spec theorem for `FieldContextSeparator::into_bytes`**

Recovers the exact byte vector of `self` via `Vec<u8>::from(BString)`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc::vec::Vec<u8>::from<BString>`; assumed contracts: `h_fit` and
`h_to_vec` from `BstrToVecModel` / `ext-rg-alloc`). -/
@[step]
theorem lowargs.FieldContextSeparator.into_bytes_spec (env : RgEnv)
    (self : FieldContextSeparator)
    (h_fit : (env.bstrBytes self).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    FieldContextSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      result.val = env.bstrBytes self ⦄ := by
  unfold FieldContextSeparator.into_bytes core.convert.IntoFrom.into
  exact h_to_vec self h_fit

/-- **Spec theorem for `FieldMatchSeparator::default`**

Converts `":"` to a `BString` with exact bytes `stringUtf8Bytes ":"`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`bstr::bstring::BString::from<&str>`; assumed contract: `h_bstr` from
`BstrFromModel` / `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldMatchSeparator.default_spec (env : RgEnv)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    fieldMatchSepDefault ⦃ (result : FieldMatchSeparator) =>
      env.bstrBytes result = stringUtf8Bytes ":" ⦄ := by
  unfold fieldMatchSepDefault FieldMatchSeparator.Insts.CoreDefaultDefault.default
  apply WP.spec_bind (h_bstr.2 _)
  intro b hb
  apply (WP.spec_ok _).mpr
  rw [hb, toStr_val_eq_utf8 ":" _ (by decide)]

/-- **Spec theorem for `FieldMatchSeparator::new`**

Validates UTF-8 on `os` and unescapes bytes via `unescapeBytesSpec` into a
`FieldMatchSeparator` satisfying `sepFromOsStrPost`.
Claim: `conditional` on `h_fit`, `h_os` (`RgOsStrModel env`), `h_bail`
(`ErrMsgModel` for `bail_utf8_sep`), `h_unesc` (`RgUnescapeBytesContract`), and
`h_bstr` (`BstrFromModel` from `ext-rg-bstr`). -/
@[step]
theorem lowargs.FieldMatchSeparator.new_spec (env : RgEnv) (os : OsStrTy)
    (h_fit : (env.osStrBytes os).length ≤ Usize.max)
    (h_os : RgOsStrModel env)
    (h_bail : ErrMsgModel env.anyhowTag bail_utf8_sep)
    (h_unesc : RgUnescapeBytesContract)
    (h_bstr : BstrFromModel env.bstrBytes rgBStringFromVec rgBStringFromStr) :
    FieldMatchSeparator.new os
      ⦃ (res : CoreResult FieldMatchSeparator AnyhowErr) =>
        sepFromOsStrPost env os res ⦄ := by
  unfold FieldMatchSeparator.new sepFromOsStrPost
  apply WP.spec_bind (h_os.1 os h_fit)
  intro o ho
  by_cases hu : utf8FirstError (env.osStrBytes os) = none
  · simp only [hu, ↓reduceIte] at ho ⊢
    rcases ho with ⟨s, rfl, hs⟩
    apply WP.spec_bind (h_unesc s)
    intro v hv
    unfold core.convert.IntoFrom.into
    apply WP.spec_bind (h_bstr.1 v)
    intro b hb
    exact (WP.spec_ok _).mpr ⟨b, rfl, by rw [hb, hv, hs]⟩
  · simp only [hu, ↓reduceIte] at ho ⊢
    rw [ho]
    apply WP.spec_bind (h_bail _ sepUtf8ErrMsg (validUtf8_toStr _ _ (by decide)))
    intro e he
    exact (WP.spec_ok _).mpr ⟨e, rfl, he⟩

/-- **Spec theorem for `FieldMatchSeparator::into_bytes`**

Recovers the exact byte vector of `self` via `Vec<u8>::from(BString)`.
Claim: `conditional`, `opaque-passthrough` (opaque callee:
`alloc::vec::Vec<u8>::from<BString>`; assumed contracts: `h_fit` and
`h_to_vec` from `BstrToVecModel` / `ext-rg-alloc`). -/
@[step]
theorem lowargs.FieldMatchSeparator.into_bytes_spec (env : RgEnv)
    (self : FieldMatchSeparator)
    (h_fit : (env.bstrBytes self).length ≤ Usize.max)
    (h_to_vec : BstrToVecModel env.bstrBytes rgVecFromBString) :
    FieldMatchSeparator.into_bytes self ⦃ (result : alloc.vec.Vec U8) =>
      result.val = env.bstrBytes self ⦄ := by
  unfold FieldMatchSeparator.into_bytes core.convert.IntoFrom.into
  exact h_to_vec self h_fit

/-- **Spec theorem for `InputSource::is_stdin`**

Returns `inputSourceIsStdin env self`: exact byte equality with `"-"` on
`PositionalArgument` (covering both valid UTF-8 and invalid encodings) and
component-wise `pathEqByComps` equality with `"-"` on `LineTerminated` and
`NulTerminated`.
Claim: `conditional` on `h_os` (`RgOsStrModel env`) and `h_path`
(`RgPathModel env`). -/
@[step]
theorem lowargs.InputSource.is_stdin_spec (env : RgEnv) (self : InputSource)
    (h_os : RgOsStrModel env) (h_path : RgPathModel env) :
    InputSource.is_stdin self ⦃ (result : Bool) =>
      result = inputSourceIsStdin env self ⦄ := by
  unfold InputSource.is_stdin inputSourceIsStdin
  cases self with
  | PositionalArgument osarg =>
    apply WP.spec_bind (h_os.2.2.2.1 _)
    intro os hos
    apply WP.spec_mono (h_os.2.2.2.2.2.2 osarg os)
    intro eq heq
    rw [heq, hos, toStr_val_eq_utf8 "-" _ (by decide)]
  | LineTerminated path =>
    apply WP.spec_bind (h_path.1 _)
    intro p hp
    apply WP.spec_mono (h_path.2.2.2.2.1 path p)
    intro eq heq
    rw [heq, hp, toStr_val_eq_utf8 "-" _ (by decide)]
  | NulTerminated path =>
    apply WP.spec_bind (h_path.1 _)
    intro p hp
    apply WP.spec_mono (h_path.2.2.2.2.1 path p)
    intro eq heq
    rw [heq, hp, toStr_val_eq_utf8 "-" _ (by decide)]

/-- **Spec theorem for `InputSource::flag`**

Returns `inputSourceFlag self` (`none`, `some "--in"`, or `some "--in0"`).
Claim: `exact`. -/
@[step]
theorem lowargs.InputSource.flag_spec (self : InputSource) :
    InputSource.flag self ⦃ (result : Option Str) =>
      result = inputSourceFlag self ⦄ := by
  unfold InputSource.flag inputSourceFlag
  cases self <;> exact (WP.spec_ok _).mpr rfl

/-- **Spec theorem for `InputSource::is_optional_flag`**

Returns `(inputSourceFlag self).isSome` (`false` for `PositionalArgument`,
`true` for `--in` and `--in0`).
Claim: `exact`. -/
@[step]
theorem lowargs.InputSource.is_optional_flag_spec (self : InputSource) :
    InputSource.is_optional_flag self ⦃ (result : Bool) =>
      result = (inputSourceFlag self).isSome ⦄ := by
  unfold InputSource.is_optional_flag inputSourceFlag
  cases self <;> exact (WP.spec_ok _).mpr rfl

private theorem sort_probe_chain_bind_spec (env : RgEnv)
    (h_and : ResAndThenModel (@rgResAndThen))
    (h_fs : RgFsEnvSortModel env)
    {C1 C2 : Type}
    (inst1 : FnOnceTy C1 FsPathBuf (CoreResult FsMetadata IoError))
    (inst2 : FnOnceTy C2 FsMetadata (CoreResult FsSystemTime IoError))
    (c1 : C1) (c2 : C2)
    (tsRes : FsMetadata → CoreResult FsSystemTime String)
    (h_c1 : ∀ pb : FsPathBuf, inst1.call_once c1 pb ⦃ (r : CoreResult FsMetadata IoError) =>
      match env.metadataByBytes (env.pathBufBytes pb), r with
      | .Ok md1, .Ok md2 => md2 = md1
      | .Err desc, .Err e => env.ioErrDesc e = desc
      | _, _ => False ⦄)
    (h_c2 : ∀ md : FsMetadata, inst2.call_once c2 md ⦃ (r : CoreResult FsSystemTime IoError) =>
      match tsRes md, r with
      | .Ok t1, .Ok t2 => t2 = t1
      | .Err desc, .Err e => env.ioErrDesc e = desc
      | _, _ => False ⦄)
    {R : Type} (k : CoreResult FsSystemTime IoError → Result R) (Q : R → Prop)
    (h_k : ∀ md : CoreResult FsSystemTime IoError,
      (match env.currentExeRes with
        | .Err desc => match md with | .Err e => env.ioErrDesc e = desc | .Ok _ => False
        | .Ok pb =>
          match env.metadataByBytes (env.pathBufBytes pb) with
          | .Err desc => match md with | .Err e => env.ioErrDesc e = desc | .Ok _ => False
          | .Ok m =>
            match tsRes m with
            | .Ok _ => match md with | .Ok _ => True | .Err _ => False
            | .Err desc => match md with | .Err e => env.ioErrDesc e = desc | .Ok _ => False) →
      k md ⦃ Q ⦄) :
    (do
      let r ← std.env.current_exe
      let r1 ← core.result.Result.and_then inst1 r c1
      let md ← core.result.Result.and_then inst2 r1 c2
      k md) ⦃ Q ⦄ := by
  apply WP.spec_bind h_fs.2.2.1
  intro r hr
  have h1_ok : ∀ pb, r = .Ok pb → inst1.call_once c1 pb ⦃ (_ : CoreResult FsMetadata IoError) => True ⦄ :=
    fun pb _ => WP.spec_mono (h_c1 pb) (fun _ _ => trivial)
  apply WP.spec_bind (h_and inst1 r c1 h1_ok)
  intro r1 hr1
  have h2_ok : ∀ md, r1 = .Ok md → inst2.call_once c2 md ⦃ (_ : CoreResult FsSystemTime IoError) => True ⦄ :=
    fun md _ => WP.spec_mono (h_c2 md) (fun _ _ => trivial)
  apply WP.spec_bind (h_and inst2 r1 c2 h2_ok)
  intro res hres
  apply h_k res
  cases hexe : env.currentExeRes with
  | Err desc =>
    rw [hexe] at hr
    cases r with
    | Ok _ => exact False.elim hr
    | Err ioe =>
      rw [hr1] at hres
      rw [hres]; exact hr
  | Ok pb =>
    rw [hexe] at hr
    cases r with
    | Err _ => exact False.elim hr
    | Ok pb2 =>
      rw [hr] at hr1
      have hboth1 := WP.spec_and (h_c1 pb) hr1
      obtain ⟨y1, hy1_spec, hy1_eq⟩ := WP.spec_exists hboth1
      rw [← hy1_eq] at hres
      cases hmd : env.metadataByBytes (env.pathBufBytes pb) with
      | Err desc =>
        rw [hmd] at hy1_spec
        cases y1 with
        | Ok _ => exact False.elim hy1_spec
        | Err ioe =>
          rw [hres]; dsimp only; rw [hmd]; exact hy1_spec
      | Ok m =>
        rw [hmd] at hy1_spec
        cases y1 with
        | Err _ => exact False.elim hy1_spec
        | Ok m2 =>
          rw [hy1_spec] at hres
          have hboth2 := WP.spec_and (h_c2 m) hres
          obtain ⟨y2, hy2_spec, hy2_eq⟩ := WP.spec_exists hboth2
          rw [← hy2_eq]
          cases hts : tsRes m with
          | Ok t =>
            rw [hts] at hy2_spec
            cases y2 with
            | Ok _ => dsimp only; rw [hmd]; dsimp only; rw [hts]; trivial
            | Err _ => exact False.elim hy2_spec
          | Err desc =>
            rw [hts] at hy2_spec
            cases y2 with
            | Ok _ => exact False.elim hy2_spec
            | Err ioe => dsimp only; rw [hmd]; dsimp only; rw [hts]; exact hy2_spec

/-- **Spec theorem for `SortMode::supported`**

Independent of `self.reverse`: returns `Ok` iff `sortProbeOutcome env
self.kind =.Ok` (always true for `Path`, and true for `LastModified` /
`LastAccessed` / `Created` iff `current_exe`, `Path::metadata`, and the
selected timestamp query all succeed); on failure returns `Err a` preserving
both the exact timestamp-kind diagnostic prefix (`sortErrPrefix self.kind`) and
the originating I/O error (`ioErr`).
Claim: `conditional` on `h_bail` (`BailSortErrModel`), `h_and`
(`ResAndThenModel`), `h_path` (`RgPathModel env`), and `h_fs`
(`RgFsEnvSortModel env`). -/
@[step]
theorem lowargs.SortMode.supported_spec (env : RgEnv) (self : SortMode)
    (h_bail : BailSortErrModel env.ioErrDesc env.anyhowTag bail_sort_err)
    (h_and : ResAndThenModel (@rgResAndThen))
    (h_path : RgPathModel env)
    (h_fs : RgFsEnvSortModel env) :
    SortMode.supported self
      ⦃ (res : CoreResult Unit AnyhowErr) =>
        match sortProbeOutcome env self.kind, res with
        | .Ok (), .Ok () => True
        | .Err ioErr, .Err a =>
          env.anyhowTag a = .sortUnsupported (sortErrPrefix self.kind) ioErr
        | _, _ => False ⦄ := by
  unfold SortMode.supported sortProbeOutcome sortErrPrefix
  have hmd_cb : ∀ pb : FsPathBuf,
      (do
        let p ← std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb
        std.path.Path.metadata p) ⦃ (r : CoreResult FsMetadata IoError) =>
        match env.metadataByBytes (env.pathBufBytes pb), r with
        | .Ok md1, .Ok md2 => md2 = md1
        | .Err desc, .Err e => env.ioErrDesc e = desc
        | _, _ => False ⦄ := by
    intro pb
    apply WP.spec_bind (h_path.2.2.2.1 pb)
    intro p hp
    apply WP.spec_mono (h_fs.2.2.2.1 p)
    intro r hr
    rw [hp] at hr
    cases hm : env.metadataByBytes (env.pathBufBytes pb) <;> rw [hm] at hr <;> cases r <;> exact hr
  cases hkind : self.kind with
  | Path => exact (WP.spec_ok _).mpr trivial
  | LastModified =>
    dsimp only
    apply sort_probe_chain_bind_spec env h_and h_fs
      SortMode.supported.closure.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError
      SortMode.supported.closure_1.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError
      () () env.mdModifiedRes
      (fun pb => by
        dsimp only [SortMode.supported.closure.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError]
        unfold SortMode.supported.closure.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError.call_once
        exact hmd_cb pb)
      (fun md => by
        dsimp only [SortMode.supported.closure_1.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError]
        unfold SortMode.supported.closure_1.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError.call_once
        apply WP.spec_mono (h_fs.2.2.2.2.1 md)
        intro r hr
        cases hm : env.mdModifiedRes md <;> rw [hm] at hr <;> cases r <;> exact hr)
    intro md hmd
    cases hexe : env.currentExeRes with
    | Err desc =>
      rw [hexe] at hmd; dsimp only at hmd ⊢
      cases md with
      | Ok _ => exact False.elim hmd
      | Err ioe =>
        apply WP.spec_bind (h_bail _ "sorting by last modified isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
        intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
    | Ok pb =>
      rw [hexe] at hmd; dsimp only at hmd ⊢
      cases hmeta : env.metadataByBytes (env.pathBufBytes pb) with
      | Err desc =>
        rw [hmeta] at hmd; dsimp only at hmd ⊢
        cases md with
        | Ok _ => exact False.elim hmd
        | Err ioe =>
          apply WP.spec_bind (h_bail _ "sorting by last modified isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
          intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
      | Ok m =>
        rw [hmeta] at hmd; dsimp only at hmd ⊢
        cases hts : env.mdModifiedRes m with
        | Ok _ =>
          rw [hts] at hmd; dsimp only at hmd ⊢
          cases md with
          | Err _ => exact False.elim hmd
          | Ok _ => exact (WP.spec_ok _).mpr trivial
        | Err desc =>
          rw [hts] at hmd; dsimp only at hmd ⊢
          cases md with
          | Ok _ => exact False.elim hmd
          | Err ioe =>
            apply WP.spec_bind (h_bail _ "sorting by last modified isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
            intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
  | LastAccessed =>
    dsimp only
    apply sort_probe_chain_bind_spec env h_and h_fs
      SortMode.supported.closure_2.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError
      SortMode.supported.closure_3.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError
      () () env.mdAccessedRes
      (fun pb => by
        dsimp only [SortMode.supported.closure_2.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError]
        unfold SortMode.supported.closure_2.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError.call_once
        exact hmd_cb pb)
      (fun md => by
        dsimp only [SortMode.supported.closure_3.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError]
        unfold SortMode.supported.closure_3.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError.call_once
        apply WP.spec_mono (h_fs.2.2.2.2.2.1 md)
        intro r hr
        cases hm : env.mdAccessedRes md <;> rw [hm] at hr <;> cases r <;> exact hr)
    intro md hmd
    cases hexe : env.currentExeRes with
    | Err desc =>
      rw [hexe] at hmd; dsimp only at hmd ⊢
      cases md with
      | Ok _ => exact False.elim hmd
      | Err ioe =>
        apply WP.spec_bind (h_bail _ "sorting by last accessed isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
        intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
    | Ok pb =>
      rw [hexe] at hmd; dsimp only at hmd ⊢
      cases hmeta : env.metadataByBytes (env.pathBufBytes pb) with
      | Err desc =>
        rw [hmeta] at hmd; dsimp only at hmd ⊢
        cases md with
        | Ok _ => exact False.elim hmd
        | Err ioe =>
          apply WP.spec_bind (h_bail _ "sorting by last accessed isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
          intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
      | Ok m =>
        rw [hmeta] at hmd; dsimp only at hmd ⊢
        cases hts : env.mdAccessedRes m with
        | Ok _ =>
          rw [hts] at hmd; dsimp only at hmd ⊢
          cases md with
          | Err _ => exact False.elim hmd
          | Ok _ => exact (WP.spec_ok _).mpr trivial
        | Err desc =>
          rw [hts] at hmd; dsimp only at hmd ⊢
          cases md with
          | Ok _ => exact False.elim hmd
          | Err ioe =>
            apply WP.spec_bind (h_bail _ "sorting by last accessed isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
            intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
  | Created =>
    dsimp only
    apply sort_probe_chain_bind_spec env h_and h_fs
      SortMode.supported.closure_4.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError
      SortMode.supported.closure_5.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError
      () () env.mdCreatedRes
      (fun pb => by
        dsimp only [SortMode.supported.closure_4.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError]
        unfold SortMode.supported.closure_4.Insts.CoreOpsFunctionFnOnceTuplePathBufResultMetadataError.call_once
        exact hmd_cb pb)
      (fun md => by
        dsimp only [SortMode.supported.closure_5.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError]
        unfold SortMode.supported.closure_5.Insts.CoreOpsFunctionFnOnceTupleMetadataResultSystemTimeError.call_once
        apply WP.spec_mono (h_fs.2.2.2.2.2.2.1 md)
        intro r hr
        cases hm : env.mdCreatedRes md <;> rw [hm] at hr <;> cases r <;> exact hr)
    intro md hmd
    cases hexe : env.currentExeRes with
    | Err desc =>
      rw [hexe] at hmd; dsimp only at hmd ⊢
      cases md with
      | Ok _ => exact False.elim hmd
      | Err ioe =>
        apply WP.spec_bind (h_bail _ "sorting by creation time isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
        intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
    | Ok pb =>
      rw [hexe] at hmd; dsimp only at hmd ⊢
      cases hmeta : env.metadataByBytes (env.pathBufBytes pb) with
      | Err desc =>
        rw [hmeta] at hmd; dsimp only at hmd ⊢
        cases md with
        | Ok _ => exact False.elim hmd
        | Err ioe =>
          apply WP.spec_bind (h_bail _ "sorting by creation time isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
          intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])
      | Ok m =>
        rw [hmeta] at hmd; dsimp only at hmd ⊢
        cases hts : env.mdCreatedRes m with
        | Ok _ =>
          rw [hts] at hmd; dsimp only at hmd ⊢
          cases md with
          | Err _ => exact False.elim hmd
          | Ok _ => exact (WP.spec_ok _).mpr trivial
        | Err desc =>
          rw [hts] at hmd; dsimp only at hmd ⊢
          cases md with
          | Ok _ => exact False.elim hmd
          | Err ioe =>
            apply WP.spec_bind (h_bail _ "sorting by creation time isn't supported" ioe (validUtf8_toStr _ _ (by decide)))
            intro e he; exact (WP.spec_ok _).mpr (by dsimp only; rw [he, hmd])

end rg.flags
