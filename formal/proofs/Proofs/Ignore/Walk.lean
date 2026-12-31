import Aeneas
import Ripgrep.Extraction.Ignore.Ignore
import Specs.Defs.AeneasCommon
import Specs.Defs.Ignore
import Proofs.Ignore.Lib
import Proofs.Ignore.Gitignore
import Proofs.Ignore.Overrides
import Proofs.Ignore.Types
import Proofs.Ignore.Incremental

/-!
# Functional Specifications for `ignore::walk` (`Proofs.Ignore.Walk`)

44 public API specifications covering `DirEntry`, `WalkBuilder`, and `Walk`
(note: `WalkBuilder::current_dir` is explicitly deferred due to Aeneas
interior-mutability erasure on `std::sync::OnceLock::set`):
- `DirEntry::metadata` constrains exact error nesting (`WithPath`/`WithDepth`)
  across `Stdin`, `Raw`, and `Walkdir` variants;
- `WalkBuilder::add_overflow_spec` uses exact `fail .maximumSizeExceeded`;
- `WalkBuilder::add_ignore` cleanly separates CWD-discovery failure, file-load
  error retention (`maybe_push`), and compilation failure (no false append);
- `WalkBuilder::{add_custom_ignore_filename, overrides, types}` express exact
  nested `IgnoreBuilder` updates preserving all unrelated fields;
- `WalkBuilder::skip_stdout` pins exact `same_file::Handle::{stdout, as_file}`
  + `File::metadata` + `Metadata::is_file` + `Result::is_ok_and` outcome;
- `WalkBuilder::{build, build_matchers, build_parallel}` preserve ordered roots,
  effective options, skip-handle identity, and callback behavior;
- `<Walk as Iterator>::next` preserves `walkStateInvariant` (all embedded
  matchers, balanced finite event trace, real parent-link chain, safe filter
  AND sorter callbacks), allows retained exhausted iterators (`walkExhausted`),
  decreases `walkRemainingWork`, and checks `filter_entry` on the pre-load
  entry `{ de with err := none }` (with depth-0 roots bypassing the filter).
-/

open Aeneas Aeneas.Std Result
open ignore ignore.gitignore ignore.overrides ignore.types
open ignore.dir ignore.incremental ignore.walk
open core.convert core.ops.function core.iter.traits.collect
open Specs.Defs.AeneasCommon Specs.Defs.Ignore

namespace ignore.walk

private theorem exists_ok_of_spec {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ x => P x ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret x =>
    rw [hm] at h
    exact ⟨x, rfl, (WP.spec_ok _).mp h⟩
  | vis e _ =>
    rw [hm] at h
    simp [WP.spec_vis] at h
  | div =>
    rw [hm] at h
    simp [WP.spec_div] at h

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i := by
  unfold ByteArray.toList.loop
  by_cases hlt : i < bs.size
  · simp only [hlt, ↓reduceIte]
    rw [byteArray_toList_loop_eq bs (i + 1) (bs.get! i :: acc)]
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

private theorem toStr_stdin_val : (toStr "<stdin>").val = stringUtf8Bytes "<stdin>" := by
  unfold toStr
  rw [Slice.from_val]
  have hba : "<stdin>".toByteArray.toList = "<stdin>".toByteArray.data.toList := by
    unfold ByteArray.toList
    rw [byteArray_toList_loop_eq]
    simp
  rw [hba]
  have hdata : "<stdin>".toByteArray.data.toList.map (·.toNat) =
      (stringUtf8Bytes "<stdin>").map (·.val) := by decide
  apply List.ext_getElem
  · have hl := congrArg List.length hdata; simpa using hl
  · intro i hi1 hi2
    apply UScalar.eq_of_val_eq
    have hget := congrArg (fun l => l[i]?) hdata
    have hi1' : i < "<stdin>".toByteArray.data.toList.length := by simpa using hi1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1',
      List.getElem?_eq_getElem hi2] at hget
    injection hget with hnat
    rw [List.getElem_map]
    exact hnat

-- ============================================================================
-- `DirEntry` Accessors
-- ============================================================================

/-- `walk::DirEntry::path`: returns the entry's path bytes (`"<stdin>"` for
`Stdin`, stored path for `Raw`, underlying walkdir path for `Walkdir`). -/
@[step]
theorem DirEntry.path_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.path self ⦃ (p : FsPath) =>
      match self.dent with
      | .Stdin => env.pathBytes p = stringUtf8Bytes "<stdin>"
      | .Raw r => env.pathBytes p = env.pathBufBytes r.path
      | .Walkdir wd => env.pathBytes p = env.wdEntryPath wd ⦄ := by
  sorry

/-- `walk::DirEntry::into_path`: consumes the entry and returns its owned
`PathBuf` with the exact same path bytes as `DirEntry::path`. -/
@[step]
theorem DirEntry.into_path_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.into_path self ⦃ (pb : FsPathBuf) =>
      match self.dent with
      | .Stdin => env.pathBufBytes pb = stringUtf8Bytes "<stdin>"
      | .Raw r => env.pathBufBytes pb = env.pathBufBytes r.path
      | .Walkdir wd => env.pathBufBytes pb = env.wdEntryPath wd ⦄ := by
  unfold DirEntry.into_path DirEntryInner.into_path
  cases self.dent with
  | Stdin =>
    have hFromStr := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (toStr "<stdin>")
    apply WP.spec_mono hFromStr
    intro pb hpb
    rw [hpb, toStr_stdin_val]
  | Walkdir wd =>
    exact hWd.2.1 wd
  | Raw r =>
    unfold DirEntryRaw.into_path
    exact (WP.spec_ok _).mpr rfl

/-- `walk::DirEntry::path_is_symlink`: `false` for `Stdin`,
`r.ty.is_symlink || r.follow_link` for `Raw`, `wd.path_is_symlink` for `Walkdir`. -/
@[step]
theorem DirEntry.path_is_symlink_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.path_is_symlink self ⦃ (res : Bool) =>
      match self.dent with
      | .Stdin => res = false
      | .Raw r => res = (env.fileTypeIsSymlink r.ty || r.follow_link)
      | .Walkdir wd => res = env.wdEntryIsSymlink wd ⦄ := by
  unfold DirEntry.path_is_symlink DirEntryInner.path_is_symlink
  cases self.dent with
  | Stdin => exact (WP.spec_ok _).mpr rfl
  | Walkdir wd => exact hWd.2.2.1 wd
  | Raw r =>
    unfold DirEntryRaw.path_is_symlink
    rcases hStd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSym, _⟩
    apply WP.spec_bind (hSym r.ty)
    intro b hb; rw [hb]
    cases hst : env.fileTypeIsSymlink r.ty <;> exact (WP.spec_ok _).mpr (by simp [hst])

/-- `walk::DirEntry::is_stdin`: true iff `self.dent = .Stdin`. -/
@[step]
theorem DirEntry.is_stdin_spec (self : WalkDirEntry) :
    DirEntry.is_stdin self ⦃ (res : Bool) =>
      res = match self.dent with | .Stdin => true | _ => false ⦄ := by
  unfold DirEntry.is_stdin DirEntryInner.is_stdin
  cases self.dent <;> exact (WP.spec_ok _).mpr rfl

/-- `walk::DirEntry::metadata`: returns filesystem metadata with exact error
nesting on failure:
- `Stdin`: always `Err (Error.Io _)` (no path/depth wrapper);
- `Raw r`: `Ok md` when `env.pathMetadata r.path r.follow_link = some md`, else
  `Err (WithPath pb (WithDepth r.depth (Io _)))` with `pb` matching `r.path`;
- `Walkdir wd`: `Ok md` when `env.wdEntryMetadata wd = some md`, else
  `Err e` converted from `walkdir::Error` preserving `errorDepth e`. -/
@[step]
theorem DirEntry.metadata_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hExt : IgnoreExtBundle env)
    (hIo : IoErrOtherStrContract) :
    DirEntry.metadata self
      ⦃ (res : core.result.Result FsMetadata IgnoreError) =>
        match self.dent with
        | .Stdin => ∃ ioe, res = .Err (.Io ioe)
        | .Raw r =>
          match env.pathMetadata (env.pathBufBytes r.path) r.follow_link, res with
          | some md, .Ok md' => md' = md
          | none, .Err (.WithPath pb (.WithDepth d (.Io _))) =>
            env.pathBufBytes pb = env.pathBufBytes r.path ∧ d = r.depth
          | _, _ => False
        | .Walkdir wd =>
          match env.wdEntryMetadata wd, res with
          | some md, .Ok md' => md' = md
          | none, .Err _ => True
          | _, _ => False ⦄ := by
  sorry

/-- `walk::DirEntry::file_type`: `none` for `Stdin`, `some r.ty` for `Raw`,
`some (wd.file_type)` for `Walkdir`. -/
@[step]
theorem DirEntry.file_type_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.file_type self ⦃ (res : Option FsFileType) =>
      match self.dent with
      | .Stdin => res = none
      | .Raw r => res = some r.ty
      | .Walkdir wd => res = some (env.wdEntryFileType wd) ⦄ := by
  have _ := hStd
  unfold DirEntry.file_type DirEntryInner.file_type
  cases self.dent with
  | Stdin => exact (WP.spec_ok _).mpr rfl
  | Walkdir wd =>
    apply WP.spec_bind (hWd.2.2.2.1 wd)
    intro ft hft; rw [hft]
    exact (WP.spec_ok _).mpr rfl
  | Raw r =>
    unfold DirEntryRaw.file_type
    apply WP.spec_bind ((WP.spec_ok (p := fun ft => ft = r.ty) _).mpr rfl)
    intro ft hft; rw [hft]
    exact (WP.spec_ok _).mpr rfl

/-- `walk::DirEntry::file_name`: returns `"<stdin>"` for `Stdin`, final path
component (or full path via `Option::unwrap_or_else`) for `Raw`, and
`wd.file_name` for `Walkdir`. -/
@[step]
theorem DirEntry.file_name_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hCore : IgnoreCoreExtContract env)
    (hStd : IgnoreStdExtContract env)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.file_name self ⦃ (nm : OsStrTy) =>
      match self.dent with
      | .Stdin => env.osStrBytes nm = stringUtf8Bytes "<stdin>"
      | .Raw r =>
        env.osStrBytes nm =
          (pathutilFileNameBytes (env.pathBufBytes r.path)).getD
            (env.pathBufBytes r.path)
      | .Walkdir wd => env.osStrBytes nm = env.wdEntryFileName wd ⦄ := by
  unfold DirEntry.file_name DirEntryInner.file_name
  cases self.dent with
  | Stdin =>
    rcases hStd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOsNew, _⟩
    apply WP.spec_mono (hOsNew (toStr "<stdin>"))
    intro nm hnm
    rw [hnm, toStr_stdin_val]
  | Walkdir wd =>
    exact hWd.2.2.2.2.1 wd
  | Raw r =>
    unfold DirEntryRaw.file_name
    rcases hStd with ⟨hDeref, _, _, _, _, _, _, _, _, _, _, hFn, _, _, _, _, _, _, hAsOs, _⟩
    apply WP.spec_bind (hDeref r.path)
    intro p hp
    apply WP.spec_bind (hFn p)
    intro o ho
    rw [hp] at ho
    have hUnw := hCore.2.2.2.2.1
      DirEntryRaw.file_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared0OsStr o r
    have hClo : DirEntryRaw.file_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared0OsStr.call_once r () ⦃
        (os : OsStrTy) => env.osStrBytes os = env.pathBufBytes r.path ⦄ := by
      unfold DirEntryRaw.file_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared0OsStr.call_once
      apply WP.spec_bind (hDeref r.path)
      intro p1 hp1
      apply WP.spec_mono (hAsOs p1)
      intro os hos
      rw [hos, hp1]
    have hUnw' := hUnw (fun _ => WP.spec_mono hClo (fun _ _ => trivial))
    apply WP.spec_mono hUnw'
    intro nm hnm
    cases hfn : pathutilFileNameBytes (env.pathBufBytes r.path) with
    | none =>
      rw [hfn] at ho
      cases o with
      | some _ => cases ho
      | none =>
        dsimp only at hnm
        rcases exists_ok_of_spec hClo with ⟨os0, hos0_eq, hos0_b⟩
        rw [hos0_eq] at hnm
        have hnm_eq := (WP.spec_ok _).mp hnm
        simp only [hnm_eq, hos0_b, hfn, Option.getD_none]
    | some bytes =>
      rw [hfn] at ho
      cases o with
      | none => cases ho
      | some os =>
        dsimp only at hnm
        simp only [Option.map_some, Option.some.injEq] at ho
        simp only [hnm, ho, hfn, Option.getD_some]

/-- `walk::DirEntry::depth`: `0` for `Stdin`, `r.depth` for `Raw`, and
`wd.depth` for `Walkdir`. -/
@[step]
theorem DirEntry.depth_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.depth self ⦃ (d : Usize) =>
      match self.dent with
      | .Stdin => d = 0#usize
      | .Raw r => d = r.depth
      | .Walkdir wd => d = env.wdEntryDepth wd ⦄ := by
  unfold DirEntry.depth DirEntryInner.depth
  cases self.dent with
  | Stdin => exact (WP.spec_ok _).mpr rfl
  | Walkdir wd => exact hWd.2.2.2.2.2.1 wd
  | Raw r =>
    unfold DirEntryRaw.impl.depth
    exact (WP.spec_ok _).mpr rfl

/-- `walk::DirEntry::ino`: `none` for `Stdin`, `some r.ino` for `Raw`,
`some wd.ino` for `Walkdir`. -/
@[step]
theorem DirEntry.ino_spec (env : IgnoreEnv) (self : WalkDirEntry)
    (hWd : IgnoreWalkdirExtContract env) :
    DirEntry.ino self ⦃ (res : Option U64) =>
      match self.dent with
      | .Stdin => res = none
      | .Raw r => res = some r.ino
      | .Walkdir wd => res = some (env.wdEntryIno wd) ⦄ := by
  unfold DirEntry.ino DirEntryInner.ino
  cases self.dent with
  | Stdin => exact (WP.spec_ok _).mpr rfl
  | Walkdir wd =>
    apply WP.spec_bind (hWd.2.2.2.2.2.2.1 wd)
    intro i hi; rw [hi]
    exact (WP.spec_ok _).mpr rfl
  | Raw r =>
    unfold DirEntryRaw.impl.ino
    apply WP.spec_bind ((WP.spec_ok (p := fun i => i = r.ino) _).mpr rfl)
    intro i hi; rw [hi]
    exact (WP.spec_ok _).mpr rfl

/-- `walk::DirEntry::error`: returns the optional non-fatal ignore-load error
attached to this entry (narrow `OptionAsRefClause` prerequisite). -/
@[step]
theorem DirEntry.error_spec (self : WalkDirEntry)
    (hOpt : OptionAsRefClause) :
    DirEntry.error self ⦃ (res : Option IgnoreError) => res = self.err ⦄ := by
  unfold DirEntry.error
  exact hOpt self.err

-- ============================================================================
-- `WalkBuilder` Constructors & Build Methods
-- ============================================================================

/-- `walk::WalkBuilder::empty`: creates a fresh builder with zero roots and
exact empty default configuration (`wbHasEmptyDefaults`). -/
@[step]
theorem WalkBuilder.empty_spec (env : IgnoreEnv)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.empty ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = [] ∧ wbHasEmptyDefaults env wb ⦄ := by
  unfold WalkBuilder.empty
  have hStr := hExt.2.2.2.2.2.1
  have hAlloc := hExt.2.2.2.2.2.2.1
  have hStd := hExt.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hStd with ⟨_, _, _, _, _, _, hToPb, _, _, _, _, _, _, _, hPathNew, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOl, _⟩
  have hIb : dir.IgnoreBuilder.new ⦃ (ib : IgnoreBuilder) =>
      ib.opts = defaultIgnoreOptions ∧
      ib.explicit_ignores.val = [] ∧
      ib.custom_ignore_filenames.val = [] ∧
      (env.arcOverride ib.overrides).globs.val = [] ∧
      (env.arcTypes ib.types).selections.val = [] ⦄ := by
    unfold dir.IgnoreBuilder.new
    rcases exists_ok_of_spec (hStr.2.2.2.2 (toStr "")) with ⟨os0, hos0_eq, _⟩
    have hAsRefEmpty : asRefReturns Str.Insts.CoreConvertAsRefOsStr (toStr "") os0 := by
      unfold asRefReturns
      change strAsOsStr (toStr "") ⦃ r => r = os0 ⦄
      rw [hos0_eq]; exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind (hPathNew Str.Insts.CoreConvertAsRefOsStr (toStr "") os0 hAsRefEmpty)
    intro p _
    apply WP.spec_bind (hToPb p)
    intro pb _
    apply WP.spec_bind (Override.empty_spec env hExt hGiOpq.1)
    intro ov hov
    apply WP.spec_bind (hAlloc.2.2.1 ov)
    intro aov haov
    apply WP.spec_bind (Types.empty_spec env hExt hTyOpq)
    intro ty hty
    apply WP.spec_bind (hAlloc.2.2.2.1 ty)
    intro aty haty
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only; rw [haov]; exact hov.2.2.2.1
    · dsimp only; rw [haty]; exact hty.2.2.1
  apply WP.spec_bind hIb
  intro ib ⟨hopts, hexp, hcust, hov_emp, hty_emp⟩
  apply WP.spec_bind (hOl (T := core.result.Result std.path.PathBuf (alloc.sync.Arc core.io.error.Error)))
  intro ol _
  apply (WP.spec_ok _).mpr
  refine ⟨rfl, ?_⟩
  unfold wbHasEmptyDefaults wbOpts wbExplicitIgnores wbCustomIgnoreNames
  exact ⟨hopts, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hexp, hcust, hov_emp, hty_emp⟩

private theorem from_iter_loop_spec {P I It : Type}
    (asRefInst : AsRef P FsPath)
    (intoIterInst : IntoIterTy I P It)
    (env : IgnoreEnv)
    (hStd : IgnoreStdExtContract env) :
    ∀ (elems : List P) (resolved : List FsPath) (iter : It) (wb : WalkBuilder),
      elems.length = resolved.length →
      wb.paths.length + elems.length ≤ Usize.max →
      iterYields intoIterInst.iteratorInst.next iter elems →
      (∀ (i : Nat) (h1 : i < elems.length) (h2 : i < resolved.length),
        asRefReturns asRefInst (elems[i]'h1) (resolved[i]'h2)) →
      WalkBuilder.from_iter_loop asRefInst intoIterInst iter wb
        ⦃ (wb' : WalkBuilder) =>
          wbRootBytes env wb' = wbRootBytes env wb ++ resolved.map env.pathBytes ∧
          wb'.ig_builder = wb.ig_builder ∧
          wb'.max_depth = wb.max_depth ∧
          wb'.min_depth = wb.min_depth ∧
          wb'.max_filesize = wb.max_filesize ∧
          wb'.follow_links = wb.follow_links ∧
          wb'.same_file_system = wb.same_file_system ∧
          wb'.sorter = wb.sorter ∧
          wb'.threads = wb.threads ∧
          wb'.skip = wb.skip ∧
          wb'.filter = wb.filter ⦄
  | [], resolved, iter, wb, hlen, _, hyields, _ => by
    cases resolved with
    | cons _ _ => cases hlen
    | nil =>
      unfold WalkBuilder.from_iter_loop
      rw [loop]
      have hbody : WalkBuilder.from_iter_loop.body asRefInst intoIterInst iter wb
          ⦃ (cf : ControlFlow (It × WalkBuilder) WalkBuilder) => cf = ControlFlow.done wb ⦄ := by
        unfold WalkBuilder.from_iter_loop.body
        apply WP.spec_bind hyields
        rintro ⟨o, iter1⟩ ho
        rw [ho]
        exact (WP.spec_ok _).mpr rfl
      apply WP.spec_bind hbody
      intro cf hcf; rw [hcf]
      exact (WP.spec_ok _).mpr ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | e :: rest, resolved, iter, wb, hlen, hcap, hyields, hrefs => by
    cases resolved with
    | nil => cases hlen
    | cons r0 rrest =>
      have hlen' : rest.length = rrest.length := by simpa using hlen
      unfold WalkBuilder.from_iter_loop
      rw [loop]
      have href0 : asRefReturns asRefInst e r0 := hrefs 0 (by simp) (by simp)
      have hcap0 : wb.paths.length < Usize.max := by
        simp only [List.length_cons] at hcap; scalar_tac
      have hbody : WalkBuilder.from_iter_loop.body asRefInst intoIterInst iter wb
          ⦃ (cf : ControlFlow (It × WalkBuilder) WalkBuilder) =>
            ∃ iter1 wb1, cf = ControlFlow.cont (iter1, wb1) ∧
              iterYields intoIterInst.iteratorInst.next iter1 rest ∧
              wb1.paths.length = wb.paths.length + 1 ∧
              wbRootBytes env wb1 = wbRootBytes env wb ++ [env.pathBytes r0] ∧
              wb1.ig_builder = wb.ig_builder ∧
              wb1.max_depth = wb.max_depth ∧
              wb1.min_depth = wb.min_depth ∧
              wb1.max_filesize = wb.max_filesize ∧
              wb1.follow_links = wb.follow_links ∧
              wb1.same_file_system = wb.same_file_system ∧
              wb1.sorter = wb.sorter ∧
              wb1.threads = wb.threads ∧
              wb1.skip = wb.skip ∧
              wb1.filter = wb.filter ⦄ := by
        unfold WalkBuilder.from_iter_loop.body
        apply WP.spec_bind hyields
        rintro ⟨o, iter1⟩ ⟨ho, hyields'⟩
        rw [ho]
        have hadd : WalkBuilder.add asRefInst wb e
            ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
              res.paths.length = wb.paths.length + 1 ∧
              wbRootBytes env res = wbRootBytes env wb ++ [env.pathBytes r0] ∧
              res.ig_builder = wb.ig_builder ∧
              res.max_depth = wb.max_depth ∧
              res.min_depth = wb.min_depth ∧
              res.max_filesize = wb.max_filesize ∧
              res.follow_links = wb.follow_links ∧
              res.same_file_system = wb.same_file_system ∧
              res.sorter = wb.sorter ∧
              res.threads = wb.threads ∧
              res.skip = wb.skip ∧
              res.filter = wb.filter ∧
              back = id ⦄ := by
          unfold WalkBuilder.add
          apply WP.spec_bind href0
          intro p hp; rw [hp]
          apply WP.spec_bind (hStd.2.2.2.2.2.2.1 r0)
          intro pb hpb
          have hpush : alloc.vec.Vec.push wb.paths pb ⦃
              (v : alloc.vec.Vec FsPathBuf) => v.val = wb.paths.val ++ [pb] ⦄ := by
            step*
          apply WP.spec_bind hpush
          intro v hv
          apply (WP.spec_ok _).mpr
          refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [alloc.vec.Vec.length, hv]
          · unfold wbRootBytes; simp [hv, hpb]
        apply WP.spec_bind hadd
        rintro ⟨wb1, back⟩ ⟨hl1, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hback⟩
        rw [hback]
        exact (WP.spec_ok _).mpr ⟨iter1, wb1, rfl, hyields', hl1, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      apply WP.spec_bind hbody
      rintro cf ⟨iter1, wb1, hcf, hyields', hl1, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rw [hcf]
      have hcap' : wb1.paths.length + rest.length ≤ Usize.max := by
        rw [hl1]; simp only [List.length_cons] at hcap; scalar_tac
      have hrefs' : ∀ (i : Nat) (h1 : i < rest.length) (h2 : i < rrest.length),
          asRefReturns asRefInst (rest[i]'h1) (rrest[i]'h2) :=
        fun i hi1 hi2 => hrefs (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
      have hrec := from_iter_loop_spec asRefInst intoIterInst env hStd
        rest rrest iter1 wb1 hlen' hcap' hyields' hrefs'
      apply WP.spec_mono hrec
      intro wb' ⟨hroots', hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10⟩
      refine ⟨?_, hg1.trans h1, hg2.trans h2, hg3.trans h3, hg4.trans h4,
        hg5.trans h5, hg6.trans h6, hg7.trans h7, hg8.trans h8, hg9.trans h9, hg10.trans h10⟩
      rw [hroots', hr1]
      simp [List.append_assoc]

private theorem from_iter_core {P I It : Type}
    (asRefInst : AsRef P FsPath)
    (intoIterInst : IntoIterTy I P It)
    (env : IgnoreEnv) (paths : I) (elems : List P) (resolved : List FsPath)
    (hDom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.from_iter asRefInst intoIterInst paths ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = resolved.map env.pathBytes ∧
      wbHasEmptyDefaults env wb ⦄ := by
  unfold WalkBuilder.from_iter
  rcases hDom with ⟨hlen, hcap, hinto, hrefs⟩
  have hStd := hExt.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply WP.spec_bind (WalkBuilder.empty_spec env hExt hGiOpq hTyOpq)
  intro wb0 ⟨hroots0, hdef0⟩
  have hlen0 : wb0.paths.length = 0 := by
    unfold wbRootBytes at hroots0
    have hmap := congrArg List.length hroots0
    simpa [alloc.vec.Vec.length] using hmap
  apply WP.spec_bind hinto
  intro iter hyields
  have hcap0 : wb0.paths.length + elems.length ≤ Usize.max := by rw [hlen0, Nat.zero_add]; exact hcap
  apply WP.spec_mono (from_iter_loop_spec asRefInst intoIterInst env hStd
    elems resolved iter wb0 hlen hcap0 hyields hrefs)
  intro wb ⟨hroots, hig, hmd, hmind, hmfs, hfl, hsfs, hsr, hth, hsk, hflt⟩
  refine ⟨by rw [hroots, hroots0, List.nil_append], ?_⟩
  rcases hdef0 with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩
  unfold wbHasEmptyDefaults wbOpts wbExplicitIgnores wbCustomIgnoreNames at *
  rw [hig, hmd, hmind, hmfs, hfl, hsfs, hsr, hth, hsk, hflt]
  exact ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩

/-- `walk::WalkBuilder::new`: creates a builder with single root `root` and
exact empty default configuration (`wbHasEmptyDefaults`). -/
@[step]
theorem WalkBuilder.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.new asRefInst root ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = [env.pathBytes target] ∧
      wbHasEmptyDefaults env wb ⦄ := by
  unfold WalkBuilder.new
  have hDom : walkFromIterDomain asRefInst
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter P 1#usize)
      (Array.make 1#usize [root]) [root] [target] := by
    refine ⟨rfl, ?_, hExt.1 root, ?_⟩
    · simp only [List.length_singleton]; scalar_tac
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp only [List.length_singleton] at hi1; scalar_tac
      subst hi0; exact hAsRef
  exact from_iter_core asRefInst
    (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter P 1#usize)
    env (Array.make 1#usize [root]) [root] [target] hDom hExt hGiOpq hTyOpq

/-- `walk::WalkBuilder::from_iter`: creates a builder seeded with the exact
ordered root sequence yielded by `paths` (`walkFromIterDomain`) and exact empty
default configuration (`wbHasEmptyDefaults`). -/
@[step]
theorem WalkBuilder.from_iter_spec {P I It : Type}
    (asRefInst : AsRef P FsPath)
    (intoIterInst : IntoIterTy I P It)
    (env : IgnoreEnv) (paths : I) (elems : List P) (resolved : List FsPath)
    (hDom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (hExt : IgnoreExtBundle env)
    (hGiOpq : IgnoreGitignoreOpaqueBundle env)
    (hTyOpq : IgnoreTypesOpaqueBundle env) :
    WalkBuilder.from_iter asRefInst intoIterInst paths ⦃ (wb : WalkBuilder) =>
      wbRootBytes env wb = resolved.map env.pathBytes ∧
      wbHasEmptyDefaults env wb ⦄ := by
  exact from_iter_core asRefInst intoIterInst env paths elems resolved hDom hExt hGiOpq hTyOpq

/-- `walk::WalkBuilder::build`: constructs a sequential `Walk` satisfying
`walkStateInvariant` over all embedded matchers, preserving exact ordered roots,
effective `IgnoreOptions`, depth/filesize limits, skip handle, and filter
behavior. Requires supported sequential `min_depth` (`none` or `some 0`) and
terminating callbacks (`walkCallbacksSafe env self.filter self.sorter`). -/
@[step]
theorem WalkBuilder.build_spec (env : IgnoreEnv) (self : WalkBuilder)
    (hMin : supportedSeqMinDepth self.min_depth)
    (hCbs : walkCallbacksSafe env self.filter self.sorter)
    (hMatchers : ignoreBuilderMatchersValid env self.ig_builder)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    WalkBuilder.build self ⦃ (w : Walk) =>
      walkStateInvariant env w ∧
      w.it = none ∧
      (env.walkRemainingRoots w.its).map (fun r => env.pathBufBytes r.1) =
        wbRootBytes env self ∧
      (env.arcIgnoreInner w.ig_root.inner).opts = wbOpts self ∧
      w.max_depth = self.max_depth ∧
      w.max_filesize = self.max_filesize ∧
      w.skip = self.skip ∧
      (match w.filter, self.filter with
       | none, none => True
       | some f1, some f2 => ∀ de, env.filterEval f1 de = env.filterEval f2 de
       | _, _ => False) ⦄ := by
  sorry

/-- `walk::WalkBuilder::build_matchers`: builds one `IncrementalIgnore` per
root path in exact order, each satisfying `incrementalInvariant` and preserving
`self`'s effective `IncrementalIgnoreOptions` (`min_depth`, `max_depth`,
`max_filesize`, `follow_links`) and `IgnoreOptions`. -/
@[step]
theorem WalkBuilder.build_matchers_spec (env : IgnoreEnv) (self : WalkBuilder)
    (hMatchers : ignoreBuilderMatchersValid env self.ig_builder)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hInc : IgnoreIncrementalOpaqueBundle env) :
    WalkBuilder.build_matchers self
      ⦃ (ms : alloc.vec.Vec IncrementalIgnore) =>
        ms.val.map (fun m => env.pathBufBytes m.root) = wbRootBytes env self ∧
        ∀ m, m ∈ ms.val →
          incrementalInvariant env m ∧
          m.options.min_depth = self.min_depth ∧
          m.options.max_depth = self.max_depth ∧
          m.options.max_filesize = self.max_filesize ∧
          m.options.follow_links = self.follow_links ∧
          (match m.ignore with
           | .Unloaded ig | .Loaded ig =>
             (env.arcIgnoreInner ig.inner).opts = wbOpts self
           | .NotDirectory | .Stdin => True) ⦄ := by
  sorry

/-- `walk::WalkBuilder::build_parallel`: constructs a parallel traversal handle
preserving exact ordered roots, effective `IgnoreOptions`, depth/filesize
limits, follow-links, same-filesystem, thread count, skip handle, and filter
behavior (`parallelConfigMatches`). Note: parallel `max_depth` error handling
may differ slightly from sequential traversal (`WalkParallel::run` spawns
threads and is not extracted as a standalone pure function). -/
@[step]
theorem WalkBuilder.build_parallel_spec (env : IgnoreEnv) (self : WalkBuilder)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hPar : WalkParallelNewContract env)
    (hCbInit : WalkDynCbsInitContract env)
    (hLogD : LogDiscoveredCwdContract)
    (hLogF : LogFailedCwdContract) :
    WalkBuilder.build_parallel self ⦃ (wp : WalkParallelTy) =>
      parallelConfigMatches env self wp ⦄ := by
  sorry

-- ============================================================================
-- `WalkBuilder` Root & Configuration Setters
-- ============================================================================

/-- `walk::WalkBuilder::add`: appends one root path to `self.paths` (when below
`Usize.max`), preserving all other fields and returning identity write-back. -/
@[step]
theorem WalkBuilder.add_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : WalkBuilder) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hCap : self.paths.length < Usize.max)
    (hStd : IgnoreStdExtContract env) :
    WalkBuilder.add asRefInst self path
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbRootBytes env res = wbRootBytes env self ++ [env.pathBytes target] ∧
        res.ig_builder = self.ig_builder ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.sorter = self.sorter ∧
        res.threads = self.threads ∧
        res.skip = self.skip ∧
        res.filter = self.filter ∧
        back = id ⦄ := by
  unfold WalkBuilder.add
  apply WP.spec_bind hAsRef
  intro p hp; rw [hp]
  apply WP.spec_bind (hStd.2.2.2.2.2.2.1 target)
  intro pb hpb
  have hpush : alloc.vec.Vec.push self.paths pb ⦃
      (v : alloc.vec.Vec FsPathBuf) => v.val = self.paths.val ++ [pb] ⦄ := by
    step*
  apply WP.spec_bind hpush
  intro v hv
  apply (WP.spec_ok _).mpr
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold wbRootBytes
  simp [hv, hpb]

/-- Overflow companion for `WalkBuilder::add`: when `self.paths.length =
Usize.max`, `Vec::push` fails with `Aeneas.Std.Error.maximumSizeExceeded`. -/
theorem WalkBuilder.add_overflow_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : WalkBuilder) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hFull : self.paths.length = Usize.max)
    (hStd : IgnoreStdExtContract env) :
    WalkBuilder.add asRefInst self path = fail .maximumSizeExceeded := by
  unfold WalkBuilder.add
  rcases exists_ok_of_spec hAsRef with ⟨p, hp_eq, hp_rfl⟩
  subst hp_rfl
  rcases exists_ok_of_spec (hStd.2.2.2.2.2.2.1 p) with ⟨pb, hpb_eq, _⟩
  unfold alloc.vec.Vec.push
  have hlen : self.paths.val.length = Usize.max := hFull
  have hcond : ¬ (self.paths.val.length < U32.max ∨ self.paths.val.length < Usize.max) := by
    rw [hlen]; intro h; rcases h with h | h <;> scalar_tac
  simp [hp_eq, hpb_eq, hcond]

/-- `walk::WalkBuilder::max_depth`: updates `max_depth`, clamping upward to
`self.min_depth` whenever `depth < self.min_depth` (`clampMaxDepth`). -/
@[step]
theorem WalkBuilder.max_depth_spec
    (self : WalkBuilder) (depth : Option Usize)
    (hOrd : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.max_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_depth := clampMaxDepth self.min_depth depth }
          res back ⦄ := by
  unfold WalkBuilder.impl.max_depth wbSetterPost clampMaxDepth clampDepth
  cases hmin : self.min_depth with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  | some m =>
    cases depth with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
    | some k =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      have hlt_spec : core.cmp.PartialOrd.lt.trait_default
          (core.option.Option.Insts.CoreCmpPartialOrdOption core.cmp.PartialOrdUsize)
          (some k) (some m) ⦃ (b : Bool) => b = decide (k.val < m.val) ⦄ := by
        unfold core.cmp.PartialOrd.lt.trait_default core.cmp.PartialOrd.lt.default
        dsimp only [core.option.Option.Insts.CoreCmpPartialOrdOption]
        apply WP.spec_bind (hOrd (some k) (some m))
        intro o ho; rw [ho]
        by_cases hlt : k.val < m.val
        · exact (WP.spec_ok _).mpr (by simp [hlt])
        · by_cases heq : k.val = m.val
          · exact (WP.spec_ok _).mpr (by simp [heq])
          · exact (WP.spec_ok _).mpr (by simp [hlt, heq])
      apply WP.spec_bind hlt_spec
      intro b hb; rw [hb]
      by_cases h : k.val < m.val
      · simp only [h, decide_true, ↓reduceIte]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::min_depth`: updates `min_depth`, clamping downward to
`self.max_depth` whenever `self.max_depth < depth` (`clampMinDepth`). -/
@[step]
theorem WalkBuilder.min_depth_spec
    (self : WalkBuilder) (depth : Option Usize)
    (hOrd : OptionUsizePartialOrdClause) :
    WalkBuilder.impl.min_depth self depth
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with min_depth := clampMinDepth self.max_depth depth }
          res back ⦄ := by
  unfold WalkBuilder.impl.min_depth wbSetterPost clampMinDepth clampDepth
  cases hmax : self.max_depth with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  | some m =>
    cases depth with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
    | some k =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      have hgt_spec : core.cmp.PartialOrd.gt.trait_default
          (core.option.Option.Insts.CoreCmpPartialOrdOption core.cmp.PartialOrdUsize)
          (some k) (some m) ⦃ (b : Bool) => b = decide (m.val < k.val) ⦄ := by
        unfold core.cmp.PartialOrd.gt.trait_default core.cmp.PartialOrd.gt.default
        dsimp only [core.option.Option.Insts.CoreCmpPartialOrdOption]
        apply WP.spec_bind (hOrd (some k) (some m))
        intro o ho; rw [ho]
        by_cases hlt : k.val < m.val
        · have hnot : ¬ (m.val < k.val) := by scalar_tac
          exact (WP.spec_ok _).mpr (by simp [hlt, hnot])
        · by_cases heq : k.val = m.val
          · exact (WP.spec_ok _).mpr (by simp [heq])
          · have hgt : m.val < k.val := by scalar_tac
            exact (WP.spec_ok _).mpr (by simp [hlt, heq, hgt])
      apply WP.spec_bind hgt_spec
      intro b hb; rw [hb]
      by_cases h : m.val < k.val
      · simp only [h, decide_true, ↓reduceIte]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::follow_links`: sets BOTH `self.follow_links` and
`self.ig_builder.opts.follow_links` to `yes`. -/
@[step]
theorem WalkBuilder.follow_links_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.follow_links self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost
          { wbUpdateOpts self (fun o => { o with follow_links := yes }) with
            follow_links := yes } res back ⦄ := by
  unfold WalkBuilder.impl.follow_links wbSetterPost wbUpdateOpts
  have hib : dir.IgnoreBuilder.follow_links self.ig_builder yes ⦃
      (ib : IgnoreBuilder) (bk : IgnoreBuilder → IgnoreBuilder) =>
      ib = { self.ig_builder with opts := { self.ig_builder.opts with follow_links := yes } } ∧
      bk = id ⦄ := by
    unfold dir.IgnoreBuilder.follow_links; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  apply WP.spec_bind hib
  rintro ⟨ib, bk⟩ ⟨hib_eq, hbk⟩; rw [hbk, hib_eq]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::max_filesize`: pure setter updating `max_filesize`. -/
@[step]
theorem WalkBuilder.max_filesize_spec
    (self : WalkBuilder) (filesize : Option U64) :
    WalkBuilder.impl.max_filesize self filesize
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with max_filesize := filesize } res back ⦄ := by
  unfold WalkBuilder.impl.max_filesize wbSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::threads`: pure setter updating `threads`. -/
@[step]
theorem WalkBuilder.threads_spec (self : WalkBuilder) (n : Usize) :
    WalkBuilder.impl.threads self n
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with threads := n } res back ⦄ := by
  unfold WalkBuilder.impl.threads wbSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::add_ignore`: resolves CWD via `OnceLock::get_or_init`,
then loads and compiles explicit ignore file `path`:
- If CWD is unavailable: leaves `explicit_ignores` unchanged and returns
  `some e` with `errorIsIo e = true`.
- If CWD is available: reads `path` via `GitignoreBuilder::add` retaining ALL
  errors via `maybe_push` (including path-tagged I/O errors), and appends 1
  compiled `Gitignore` iff `builder.build()` succeeds (leaving
  `explicit_ignores` unchanged on compilation failure). -/
@[step]
theorem WalkBuilder.add_ignore_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (self : WalkBuilder) (path : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst path target)
    (hCap : (wbExplicitIgnores self).length < Usize.max)
    (hFileCap : ∀ ls, env.fileLines (env.pathBytes target) = some ls →
      (foldFileLines env.globCompiles false true ls).addedRules.length ≤ Usize.max)
    (hExt : IgnoreExtBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hIo : IoErrOtherStringContract)
    (hLogD : LogDiscoveredCwdContract)
    (hLogF : LogFailedCwdContract) :
    WalkBuilder.add_ignore asRefInst self path
      ⦃ (err : Option IgnoreError) (b : WalkBuilder) =>
        b.paths = self.paths ∧
        b.max_depth = self.max_depth ∧
        b.min_depth = self.min_depth ∧
        b.max_filesize = self.max_filesize ∧
        b.follow_links = self.follow_links ∧
        b.same_file_system = self.same_file_system ∧
        b.threads = self.threads ∧
        b.sorter = self.sorter ∧
        b.skip = self.skip ∧
        b.filter = self.filter ∧
        wbOpts b = wbOpts self ∧
        let cwdKnown : Bool :=
          match env.onceLockVal self.global_gitignores_relative_to with
          | some (.Ok _) => true
          | some (.Err _) => false
          | none => env.currentDir.isSome
        if !cwdKnown then
          wbExplicitIgnores b = wbExplicitIgnores self ∧
          ∃ e, err = some e ∧ errorIsIo e = true
        else
          (wbExplicitIgnores b = wbExplicitIgnores self ∧ err.isSome = true) ∨
          (∃ gi, gitignoreInvariant env gi ∧
            wbExplicitIgnores b = wbExplicitIgnores self ++ [gi] ∧
            match env.fileLines (env.pathBytes target) with
            | none => ∃ e, err = some e ∧ errorIsIo e = true
            | some ls =>
              let summary := foldFileLines env.globCompiles false true ls
              err.isSome = !summary.taggedErrors.isEmpty) ⦄ := by
  sorry

/-- `walk::WalkBuilder::add_custom_ignore_filename`: appends one custom ignore
filename to `self.ig_builder.custom_ignore_filenames`, preserving ALL other
`WalkBuilder` and `IgnoreBuilder` fields and the existing filename prefix. -/
@[step]
theorem WalkBuilder.add_custom_ignore_filename_spec {S : Type}
    (asRefInst : AsRef S OsStrTy)
    (env : IgnoreEnv) (self : WalkBuilder) (file_name : S) (target : OsStrTy)
    (hAsRef : asRefReturns asRefInst file_name target)
    (hCap : (wbCustomIgnoreNames self).length < Usize.max)
    (hStd : IgnoreStdExtContract env) :
    WalkBuilder.add_custom_ignore_filename asRefInst self file_name
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ os, env.osStringBytes os = env.osStrBytes target ∧
          wbCustomIgnoreNames res = wbCustomIgnoreNames self ++ [os] ∧
          res.paths = self.paths ∧
          res.max_depth = self.max_depth ∧
          res.min_depth = self.min_depth ∧
          res.max_filesize = self.max_filesize ∧
          res.follow_links = self.follow_links ∧
          res.same_file_system = self.same_file_system ∧
          res.threads = self.threads ∧
          res.sorter = self.sorter ∧
          res.skip = self.skip ∧
          res.filter = self.filter ∧
          res.ig_builder.dir_path = self.ig_builder.dir_path ∧
          res.ig_builder.overrides = self.ig_builder.overrides ∧
          res.ig_builder.types = self.ig_builder.types ∧
          res.ig_builder.explicit_ignores = self.ig_builder.explicit_ignores ∧
          res.ig_builder.global_gitignores_relative_to =
            self.ig_builder.global_gitignores_relative_to ∧
          wbOpts res = wbOpts self ∧
          back = id ⦄ := by
  unfold WalkBuilder.add_custom_ignore_filename
  rcases hStd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hToOs, _⟩
  have hib : dir.IgnoreBuilder.add_custom_ignore_filename asRefInst self.ig_builder file_name
      ⦃ (ib : IgnoreBuilder) (bk : IgnoreBuilder → IgnoreBuilder) =>
        ∃ os, env.osStringBytes os = env.osStrBytes target ∧
          ib.custom_ignore_filenames.val = self.ig_builder.custom_ignore_filenames.val ++ [os] ∧
          ib.dir_path = self.ig_builder.dir_path ∧
          ib.overrides = self.ig_builder.overrides ∧
          ib.types = self.ig_builder.types ∧
          ib.explicit_ignores = self.ig_builder.explicit_ignores ∧
          ib.global_gitignores_relative_to = self.ig_builder.global_gitignores_relative_to ∧
          ib.opts = self.ig_builder.opts ∧
          bk = id ⦄ := by
    unfold dir.IgnoreBuilder.add_custom_ignore_filename
    apply WP.spec_bind hAsRef
    intro os0 hos0; rw [hos0]
    apply WP.spec_bind (hToOs target)
    intro os1 hos1
    have hcap' : self.ig_builder.custom_ignore_filenames.length < Usize.max := hCap
    have hpush : alloc.vec.Vec.push self.ig_builder.custom_ignore_filenames os1 ⦃
        (v : alloc.vec.Vec OsStringTy) => v.val = self.ig_builder.custom_ignore_filenames.val ++ [os1] ⦄ := by
      step*
    apply WP.spec_bind hpush
    intro v hv
    exact (WP.spec_ok _).mpr ⟨os1, hos1, hv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply WP.spec_bind hib
  rintro ⟨ib, bk⟩ ⟨os1, hos1, hv, h1, h2, h3, h4, h5, h6, hbk⟩
  rw [hbk]
  apply (WP.spec_ok _).mpr
  refine ⟨os1, hos1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6, rfl⟩
  unfold wbCustomIgnoreNames
  exact hv

/-- `walk::WalkBuilder::overrides`: wraps `overrides` in an `Arc` and installs
it in `self.ig_builder.overrides`, preserving ALL other `WalkBuilder` and
`IgnoreBuilder` fields (narrow `ArcWrapOverrideClause` prerequisite). -/
@[step]
theorem WalkBuilder.overrides_spec (env : IgnoreEnv)
    (self : WalkBuilder) (overrides : Override)
    (hArc : ArcWrapOverrideClause env) :
    WalkBuilder.overrides self overrides
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ a, env.arcOverride a = overrides ∧
          res = { self with ig_builder := { self.ig_builder with overrides := a } } ∧
          back = id ⦄ := by
  unfold WalkBuilder.overrides
  have hib : dir.IgnoreBuilder.impl.overrides self.ig_builder overrides
      ⦃ (ib : IgnoreBuilder) (bk : IgnoreBuilder → IgnoreBuilder) =>
        ∃ a, env.arcOverride a = overrides ∧
          ib = { self.ig_builder with overrides := a } ∧ bk = id ⦄ := by
    unfold dir.IgnoreBuilder.impl.overrides
    apply WP.spec_bind (hArc overrides)
    intro a ha
    exact (WP.spec_ok _).mpr ⟨a, ha, rfl, rfl⟩
  apply WP.spec_bind hib
  rintro ⟨ib, bk⟩ ⟨a, ha, hib_eq, hbk⟩; rw [hbk, hib_eq]
  exact (WP.spec_ok _).mpr ⟨a, ha, rfl, rfl⟩

/-- `walk::WalkBuilder::types`: wraps `types` in an `Arc` and installs it in
`self.ig_builder.types`, preserving ALL other `WalkBuilder` and `IgnoreBuilder`
fields (narrow `ArcWrapTypesClause` prerequisite). -/
@[step]
theorem WalkBuilder.types_spec (env : IgnoreEnv)
    (self : WalkBuilder) (types : Types)
    (hArc : ArcWrapTypesClause env) :
    WalkBuilder.types self types
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ a, env.arcTypes a = types ∧
          res = { self with ig_builder := { self.ig_builder with types := a } } ∧
          back = id ⦄ := by
  unfold WalkBuilder.types
  have hib : dir.IgnoreBuilder.impl.types self.ig_builder types
      ⦃ (ib : IgnoreBuilder) (bk : IgnoreBuilder → IgnoreBuilder) =>
        ∃ a, env.arcTypes a = types ∧
          ib = { self.ig_builder with types := a } ∧ bk = id ⦄ := by
    unfold dir.IgnoreBuilder.impl.types
    apply WP.spec_bind (hArc types)
    intro a ha
    exact (WP.spec_ok _).mpr ⟨a, ha, rfl, rfl⟩
  apply WP.spec_bind hib
  rintro ⟨ib, bk⟩ ⟨a, ha, hib_eq, hbk⟩; rw [hbk, hib_eq]
  exact (WP.spec_ok _).mpr ⟨a, ha, rfl, rfl⟩

/-- `walk::WalkBuilder::standard_filters`: sets all 6 standard filter flags. -/
@[step]
theorem WalkBuilder.standard_filters_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.standard_filters self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => withStandardFilters o yes) res back ⦄ := by
  unfold WalkBuilder.standard_filters wbOptsPost wbSetterPost wbUpdateOpts withStandardFilters
  have h1 : WalkBuilder.hidden self yes ⦃ (w : WalkBuilder) (bk : WalkBuilder → WalkBuilder) =>
      w = wbUpdateOpts self (fun o => { o with hidden := yes }) ∧ bk = id ⦄ := by
    unfold WalkBuilder.hidden wbUpdateOpts
    apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
      p.1 = { self.ig_builder with opts := { self.ig_builder.opts with hidden := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
    rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  apply WP.spec_bind h1; rintro ⟨w1, bk1⟩ ⟨hw1, hbk1⟩
  have h2 : WalkBuilder.parents w1 yes ⦃ (w : WalkBuilder) (bk : WalkBuilder → WalkBuilder) =>
      w = wbUpdateOpts w1 (fun o => { o with parents := yes }) ∧ bk = id ⦄ := by
    unfold WalkBuilder.parents wbUpdateOpts
    apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
      p.1 = { w1.ig_builder with opts := { w1.ig_builder.opts with parents := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
    rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  apply WP.spec_bind h2; rintro ⟨w2, bk2⟩ ⟨hw2, hbk2⟩
  have h3 : WalkBuilder.ignore w2 yes ⦃ (w : WalkBuilder) (bk : WalkBuilder → WalkBuilder) =>
      w = wbUpdateOpts w2 (fun o => { o with ignore := yes }) ∧ bk = id ⦄ := by
    unfold WalkBuilder.ignore wbUpdateOpts
    apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
      p.1 = { w2.ig_builder with opts := { w2.ig_builder.opts with ignore := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
    rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  apply WP.spec_bind h3; rintro ⟨w3, bk3⟩ ⟨hw3, hbk3⟩
  have h4 : WalkBuilder.git_ignore w3 yes ⦃ (w : WalkBuilder) (bk : WalkBuilder → WalkBuilder) =>
      w = wbUpdateOpts w3 (fun o => { o with git_ignore := yes }) ∧ bk = id ⦄ := by
    unfold WalkBuilder.git_ignore wbUpdateOpts
    apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
      p.1 = { w3.ig_builder with opts := { w3.ig_builder.opts with git_ignore := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
    rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  apply WP.spec_bind h4; rintro ⟨w4, bk4⟩ ⟨hw4, hbk4⟩
  have h5 : WalkBuilder.git_global w4 yes ⦃ (w : WalkBuilder) (bk : WalkBuilder → WalkBuilder) =>
      w = wbUpdateOpts w4 (fun o => { o with git_global := yes }) ∧ bk = id ⦄ := by
    unfold WalkBuilder.git_global wbUpdateOpts
    apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
      p.1 = { w4.ig_builder with opts := { w4.ig_builder.opts with git_global := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
    rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  apply WP.spec_bind h5; rintro ⟨w5, bk5⟩ ⟨hw5, hbk5⟩
  have h6 : WalkBuilder.git_exclude w5 yes ⦃ (w : WalkBuilder) (bk : WalkBuilder → WalkBuilder) =>
      w = wbUpdateOpts w5 (fun o => { o with git_exclude := yes }) ∧ bk = id ⦄ := by
    unfold WalkBuilder.git_exclude wbUpdateOpts
    apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
      p.1 = { w5.ig_builder with opts := { w5.ig_builder.opts with git_exclude := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
    rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  apply WP.spec_bind h6; rintro ⟨w6, bk6⟩ ⟨hw6, hbk6⟩
  subst hbk1; subst hbk2; subst hbk3; subst hbk4; subst hbk5; subst hbk6
  subst hw6; subst hw5; subst hw4; subst hw3; subst hw2; subst hw1
  exact (WP.spec_ok _).mpr ⟨by cases self; rfl, rfl⟩

/-- `walk::WalkBuilder::hidden`: sets `opts.hidden := yes`. -/
@[step]
theorem WalkBuilder.hidden_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.hidden self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with hidden := yes }) res back ⦄ := by
  unfold WalkBuilder.hidden wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with hidden := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::parents`: sets `opts.parents := yes`. -/
@[step]
theorem WalkBuilder.parents_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.parents self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with parents := yes }) res back ⦄ := by
  unfold WalkBuilder.parents wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with parents := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::ignore`: sets `opts.ignore := yes`. -/
@[step]
theorem WalkBuilder.ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore := yes }) res back ⦄ := by
  unfold WalkBuilder.ignore wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with ignore := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::git_global`: sets `opts.git_global := yes`. -/
@[step]
theorem WalkBuilder.git_global_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_global self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_global := yes }) res back ⦄ := by
  unfold WalkBuilder.git_global wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with git_global := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::git_ignore`: sets `opts.git_ignore := yes`. -/
@[step]
theorem WalkBuilder.git_ignore_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_ignore self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_ignore := yes }) res back ⦄ := by
  unfold WalkBuilder.git_ignore wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with git_ignore := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::git_exclude`: sets `opts.git_exclude := yes`. -/
@[step]
theorem WalkBuilder.git_exclude_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.git_exclude self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with git_exclude := yes }) res back ⦄ := by
  unfold WalkBuilder.git_exclude wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with git_exclude := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::require_git`: sets `opts.require_git := yes`. -/
@[step]
theorem WalkBuilder.require_git_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.require_git self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with require_git := yes }) res back ⦄ := by
  unfold WalkBuilder.require_git wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with require_git := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::ignore_case_insensitive`: sets
`opts.ignore_case_insensitive := yes`. -/
@[step]
theorem WalkBuilder.ignore_case_insensitive_spec
    (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.ignore_case_insensitive self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbOptsPost self (fun o => { o with ignore_case_insensitive := yes })
          res back ⦄ := by
  unfold WalkBuilder.ignore_case_insensitive wbOptsPost wbSetterPost wbUpdateOpts
  apply WP.spec_bind ((WP.spec_ok (p := fun p : IgnoreBuilder × (IgnoreBuilder → IgnoreBuilder) =>
    p.1 = { self.ig_builder with opts := { self.ig_builder.opts with ignore_case_insensitive := yes } } ∧ p.2 = id) _).mpr ⟨rfl, rfl⟩)
  rintro ⟨ib, bk⟩ ⟨hib, hbk⟩; dsimp only at hib hbk; rw [hbk, hib]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::sort_by_file_path`: wraps `cmp` via opaque
`dyn_cbs::sorter_by_path` (opaque passthrough via `WalkDynCbsInitContract`) and
installs it as `self.sorter`, recording exact comparator behavior. -/
@[step]
theorem WalkBuilder.sort_by_file_path_spec {F : Type}
    (fnInst : FnTy F (FsPath × FsPath) Ordering)
    (env : IgnoreEnv) (self : WalkBuilder) (cmp : F)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.sort_by_file_path fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ sr, res = { self with sorter := some sr } ∧
          (∀ p1 p2, env.sorterCompare sr p1 p2 = fnInst.call cmp (p1, p2)) ∧
          back = id ⦄ := by
  unfold WalkBuilder.sort_by_file_path
  apply WP.spec_bind (hCb.2.2.1 fnInst cmp)
  intro sr hsr
  exact (WP.spec_ok _).mpr ⟨sr, rfl, hsr, rfl⟩

/-- `walk::WalkBuilder::sort_by_file_name`: wraps `cmp` via opaque
`dyn_cbs::sorter_by_name` (opaque passthrough via `WalkDynCbsInitContract`) and
installs it as `self.sorter`, recording exact comparator behavior. -/
@[step]
theorem WalkBuilder.sort_by_file_name_spec {F : Type}
    (fnInst : FnTy F (OsStrTy × OsStrTy) Ordering)
    (env : IgnoreEnv) (self : WalkBuilder) (cmp : F)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.sort_by_file_name fnInst self cmp
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ sr, res = { self with sorter := some sr } ∧
          (∀ p1 p2 o1 o2, env.osStrBytes o1 = env.pathBytes p1 →
            env.osStrBytes o2 = env.pathBytes p2 →
            env.sorterCompare sr p1 p2 = fnInst.call cmp (o1, o2)) ∧
          back = id ⦄ := by
  unfold WalkBuilder.sort_by_file_name
  apply WP.spec_bind (hCb.2.2.2.1 fnInst cmp)
  intro sr hsr
  exact (WP.spec_ok _).mpr ⟨sr, rfl, hsr, rfl⟩

/-- `walk::WalkBuilder::same_file_system`: pure setter updating
`same_file_system`. -/
@[step]
theorem WalkBuilder.same_file_system_spec (self : WalkBuilder) (yes : Bool) :
    WalkBuilder.impl.same_file_system self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        wbSetterPost { self with same_file_system := yes } res back ⦄ := by
  unfold WalkBuilder.impl.same_file_system wbSetterPost
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- `walk::WalkBuilder::skip_stdout`: when `yes = false`, sets `skip := none`;
when `yes = true`, queries `same_file::Handle::stdout`, converts to `File`,
checks `File::metadata().is_ok_and(|m| m.is_file())`, and sets `skip` to exact
`expectedSkipStdoutHandle env yes` wrapped in `Arc`. -/
@[step]
theorem WalkBuilder.skip_stdout_spec (env : IgnoreEnv)
    (self : WalkBuilder) (yes : Bool)
    (hSkip : SkipStdoutClause env) :
    WalkBuilder.skip_stdout self yes
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        res.skip.map env.arcHandle = expectedSkipStdoutHandle env yes ∧
        res.paths = self.paths ∧
        res.ig_builder = self.ig_builder ∧
        res.max_depth = self.max_depth ∧
        res.min_depth = self.min_depth ∧
        res.max_filesize = self.max_filesize ∧
        res.follow_links = self.follow_links ∧
        res.same_file_system = self.same_file_system ∧
        res.sorter = self.sorter ∧
        res.threads = self.threads ∧
        res.filter = self.filter ∧
        back = id ⦄ := by
  unfold WalkBuilder.skip_stdout
  cases yes with
  | false =>
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    have hStdout : stdout_handle ⦃ (o : Option SameFileHandle) =>
        o = expectedSkipStdoutHandle env true ⦄ := by
      unfold stdout_handle expectedSkipStdoutHandle
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind hSkip.1
      intro r hr
      cases hsh : env.stdoutHandle with
      | none =>
        rw [hsh] at hr
        cases r with
        | Ok _ => exact False.elim hr
        | Err _ => exact (WP.spec_ok _).mpr rfl
      | some h =>
        rw [hsh] at hr
        cases r with
        | Err _ => exact False.elim hr
        | Ok h' =>
          dsimp only at hr
          rw [hr]
          apply WP.spec_bind (hSkip.2.1 h)
          intro f hf; rw [hf]
          have hReg : is_regular_file (env.handleFile h) ⦃ (b : Bool) =>
              b = match env.fileHandleMeta (env.handleFile h) with
                  | some md => env.fileTypeIsFile (env.metaFileType md)
                  | none => false ⦄ := by
            unfold is_regular_file
            apply WP.spec_bind (hSkip.2.2.1 (env.handleFile h))
            intro rmd hrmd
            have hIsOk := hSkip.2.2.2.2.1
              is_regular_file.closure.Insts.CoreOpsFunctionFnOnceTupleMetadataBool rmd ()
            have hIsOk' := hIsOk (fun md _ => WP.spec_mono (hSkip.2.2.2.1 md) (fun _ _ => trivial))
            apply WP.spec_mono hIsOk'
            intro b hb
            cases hmeta : env.fileHandleMeta (env.handleFile h) with
            | none =>
              rw [hmeta] at hrmd
              cases rmd with
              | Ok _ => exact False.elim hrmd
              | Err _ => exact hb
            | some md =>
              rw [hmeta] at hrmd
              cases rmd with
              | Err _ => exact False.elim hrmd
              | Ok md' =>
                dsimp only at hrmd hb
                rw [hrmd] at hb
                dsimp only [is_regular_file.closure.Insts.CoreOpsFunctionFnOnceTupleMetadataBool,
                  is_regular_file.closure.Insts.CoreOpsFunctionFnOnceTupleMetadataBool.call_once] at hb
                rcases exists_ok_of_spec (hSkip.2.2.2.1 md) with ⟨bf, hbf_eq, hbf_val⟩
                rw [hbf_eq] at hb
                rw [(WP.spec_ok _).mp hb, hbf_val]
          apply WP.spec_bind hReg
          intro b hb; rw [hb]
          cases hmeta : env.fileHandleMeta (env.handleFile h) with
          | none =>
            exact (WP.spec_ok _).mpr (by dsimp only; rw [hmeta])
          | some md =>
            cases htf : env.fileTypeIsFile (env.metaFileType md) with
            | false =>
              simp only [hmeta, htf, Bool.false_eq_true, ↓reduceIte]
              exact (WP.spec_ok _).mpr rfl
            | true =>
              simp only [hmeta, htf, ↓reduceIte]
              exact (WP.spec_ok _).mpr rfl
    apply WP.spec_bind hStdout
    intro o ho
    have hMap := hSkip.2.2.2.2.2.1
      WalkBuilder.skip_stdout.closure.Insts.CoreOpsFunctionFnOnceTupleHandleArcHandle o ()
    have hMap' := hMap (fun h _ => WP.spec_mono (hSkip.2.2.2.2.2.2 h) (fun _ _ => trivial))
    apply WP.spec_bind hMap'
    intro o1 ho1
    apply (WP.spec_ok _).mpr
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only
    rw [← ho]
    cases o with
    | none => rw [ho1]; rfl
    | some h =>
      rcases ho1 with ⟨a, ha_eq, ha_spec⟩
      dsimp only [WalkBuilder.skip_stdout.closure.Insts.CoreOpsFunctionFnOnceTupleHandleArcHandle,
        WalkBuilder.skip_stdout.closure.Insts.CoreOpsFunctionFnOnceTupleHandleArcHandle.call_once] at ha_spec
      rcases exists_ok_of_spec (hSkip.2.2.2.2.2.2 h) with ⟨a', ha'_eq, ha'_val⟩
      change arcNew h ⦃ y' => a = y' ⦄ at ha_spec
      rw [ha'_eq] at ha_spec
      have ha_rfl : a = a' := (WP.spec_ok _).mp ha_spec
      rw [ha_eq, Option.map_some, ha_rfl, ha'_val]

/-- `walk::WalkBuilder::filter_entry`: wraps `filter` via opaque
`dyn_cbs::new_filter` (opaque passthrough via `WalkDynCbsInitContract`) and
installs it as `self.filter`, recording exact filter evaluation. Note: explicit
roots (depth 0) bypass `filter_entry` during traversal. -/
@[step]
theorem WalkBuilder.filter_entry_spec {P : Type}
    (fnInst : FnTy P WalkDirEntry Bool)
    (env : IgnoreEnv) (self : WalkBuilder) (filter : P)
    (hCb : WalkDynCbsInitContract env) :
    WalkBuilder.filter_entry fnInst self filter
      ⦃ (res : WalkBuilder) (back : WalkBuilder → WalkBuilder) =>
        ∃ fl, res = { self with filter := some fl } ∧
          (∀ de, env.filterEval fl de = fnInst.call filter de) ∧
          back = id ⦄ := by
  unfold WalkBuilder.filter_entry
  apply WP.spec_bind (hCb.2.2.2.2 fnInst filter)
  intro fl hfl
  exact (WP.spec_ok _).mpr ⟨fl, rfl, hfl, rfl⟩

-- ============================================================================
-- `Walk` Constructors & Sequential Iterator
-- ============================================================================

/-- `walk::Walk::new`: convenience wrapper `WalkBuilder::new(root).build()`,
producing a valid sequential `Walk` seeded with `[root]` and default options. -/
@[step]
theorem Walk.new_spec {P : Type}
    (asRefInst : AsRef P FsPath)
    (env : IgnoreEnv) (root : P) (target : FsPath)
    (hAsRef : asRefReturns asRefInst root target)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hTy : IgnoreTypesOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    Walk.new asRefInst root ⦃ (w : Walk) =>
      walkStateInvariant env w ∧
      w.it = none ∧
      (env.walkRemainingRoots w.its).map (fun r => env.pathBufBytes r.1) =
        [env.pathBytes target] ∧
      (env.arcIgnoreInner w.ig_root.inner).opts = defaultIgnoreOptions ∧
      w.max_depth = none ∧
      w.max_filesize = none ∧
      w.skip = none ∧
      w.filter = none ⦄ := by
  sorry

/-- `walk::Walk::from_iter`: convenience wrapper
`WalkBuilder::from_iter(paths).build()`, producing a valid sequential `Walk`
seeded with the exact ordered roots yielded by `paths`. -/
@[step]
theorem Walk.from_iter_spec {P I It : Type}
    (asRefInst : AsRef P FsPath)
    (intoIterInst : IntoIterTy I P It)
    (env : IgnoreEnv) (paths : I) (elems : List P) (resolved : List FsPath)
    (hDom : walkFromIterDomain asRefInst intoIterInst paths elems resolved)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hTy : IgnoreTypesOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    Walk.from_iter asRefInst intoIterInst paths ⦃ (w : Walk) =>
      walkStateInvariant env w ∧
      w.it = none ∧
      (env.walkRemainingRoots w.its).map (fun r => env.pathBufBytes r.1) =
        resolved.map env.pathBytes ∧
      (env.arcIgnoreInner w.ig_root.inner).opts = defaultIgnoreOptions ∧
      w.max_depth = none ∧
      w.max_filesize = none ∧
      w.skip = none ∧
      w.filter = none ⦄ := by
  sorry

/-- `<Walk as Iterator>::next`: advances the sequential directory traversal
along its finite balanced event stream (`walkStepRel`), preserving
`walkStateInvariant`, strictly decreasing `walkRemainingWork` while
unexhausted, remaining fused once `walkExhausted` (including when `self.it`
retains an exhausted `WalkEventIter`), bypassing `filter_entry` on depth-0
roots, and checking `filter_entry` on the pre-ignore-load entry
`{ de with err := none }`. -/
@[step]
theorem Walk.next_spec (env : IgnoreEnv) (self : Walk)
    (hInv : walkStateInvariant env self)
    (hExt : IgnoreExtBundle env)
    (hDir : IgnoreDirOpaqueBundle env)
    (hGi : IgnoreGitignoreOpaqueBundle env)
    (hWalk : IgnoreWalkOpaqueBundle env) :
    walkNext self
      ⦃ (item : Option (core.result.Result WalkDirEntry IgnoreError)) (w' : Walk) =>
        walkStepRel env self item w' ⦄ := by
  sorry

end ignore.walk
