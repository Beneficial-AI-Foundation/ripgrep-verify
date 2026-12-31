import Aeneas
import Ripgrep.Extraction.RgCorePure.RgCorePure
import Specs.Defs.RgCorePure

/-!
# Message & Path/Error Escaping Specifications (`rg::messages`)

Covers path and error-tree control-character escaping (`escape_path`,
`stderr_path`, `escape_error`, `stderr_error`) plus the exact out-of-bound
extracted stack-limit companion (`escape_error_stack_overflow_spec`).

## Scope, Patched Traversal, and Deferred Boundaries
- **Control-unit semantics**: uses `Specs.PureCodecs.{hasControlUnit,
  replaceControlsBytes}` matching `grep_printer::util::replace_controls`
  (replaces all C0 incl. `\t`/`\n`/`\r`, DEL, 2-byte encoded UTF-8 C1
  `U+0080..=U+009F` as one unit, and standalone invalid bytes `0x80..=0x9F`).
- **Patched iterative vs original recursive `escape_error`**: translation patch
  `0052-rg-core-messages.patch` replaces upstream recursive `escape_error` with
  an iterative heap `Vec<Frame>` traversal (`sizeof(Frame) ≤ 64` bytes).
  `escape_error_spec` certifies the **extracted patched iterative traversal**
  under `NativeGrowFitsIsize (errTreeMaxStack err) 64` (exact live frame count
  `0` for leaves / empty `Partial`, `1 + max child` for non-empty `Partial` and
  unary wrappers). Stack safety of the unpatched recursive Rust source
  (`crates/core/messages.rs:177`) additionally requires `errTreeMaxStack err` to
  fit within the target OS thread-stack frame budget (a separate native runtime
  assumption not implied by heap-vector capacity).
- **Deferred global statics**: the six global `AtomicBool` flag accessors
  (`messages`, `set_messages`, `ignore_messages`, `set_ignore_messages`,
  `errored`, `set_errored`) are explicitly deferred because pinned Aeneas
  translates global statics as pure `new false` calls without threading global
  mutable state.
-/

open Aeneas Aeneas.Std Result
open rg rg.messages
open Specs.PureCodecs Specs.Defs.RgCorePure

namespace rg.messages

/-- **Spec theorem for `rg::messages::escape_path`**

Converts `path` via platform-indexed `path_to_bytes_lossy` (`RgPathLossyModel`)
and replaces UTF-8 control units via `grep_printer::util::replace_controls`
(`ReplaceControlsModel`), returning `Cow::Borrowed path` when clean and
`Cow::Owned pb` with `env.pathBufBytes pb = escapePathExpectedBytes
env.platform (env.pathBytes path)` when any control unit occurs. Growth guard
`h_fit` applies only when a control unit triggers allocation.
Claim: `conditional` on `h_rep`, `h_fit`, `h_lossy` (`RgPathLossyModel env`),
and `h_ctrl` (`ReplaceControlsModel rgReplaceControls`). -/
@[step]
theorem escape_path_spec (env : RgEnv) (path : FsPath)
    (h_rep : (platformLossyBytes env.platform (env.pathBytes path)).length ≤ Usize.max)
    (h_fit : pathBytesEscapeFits env.platform (env.pathBytes path))
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      escapedPathPost env path result ⦄ := by
  unfold escape_path
  apply WP.spec_bind (h_lossy.1 path h_rep)
  intro bytes hbytes
  apply WP.spec_bind (h_lossy.2.1 bytes)
  intro s hs
  have hs_val : s.val = platformLossyBytes env.platform (env.pathBytes path) := by
    cases bytes with
    | Borrowed sl => rw [hs]; exact hbytes
    | Owned v => rw [hs]; exact hbytes
  have hfit_s : hasControlUnit s.val = true → BytesGrowFitsIsize (replaceControlsBytes s.val) := by
    rw [hs_val]; exact h_fit
  apply WP.spec_bind (h_ctrl s hfit_s)
  intro c hc
  rw [hs_val] at hc
  unfold escapedPathPost pathBytesHasCtrl escapePathExpectedBytes
  cases hcu : hasControlUnit (platformLossyBytes env.platform (env.pathBytes path)) with
  | false =>
    simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hc]
    exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [hcu, ↓reduceIte] at hc ⊢
    rcases hc with ⟨out, rfl, hout⟩
    apply WP.spec_bind (h_lossy.2.2.1 out.deref)
    intro pb hpb
    apply (WP.spec_ok _).mpr
    refine ⟨pb, rfl, ?_⟩
    rw [hpb]
    have hderef : (out.deref).val = out.val := by simp [alloc.vec.Vec.deref]
    rw [hderef, hout]

/-- **Spec theorem for `rg::messages::stderr_path`**

Escapes `path` via `escape_path` iff `stderr().is_terminal()` is true
(`env.stderrIsTerm = true`), and otherwise returns `Cow::Borrowed path`
unchanged without requiring path-lossy or allocation-growth preconditions.
Claim: `conditional` on `h_rep`, `h_fit`, `h_lossy` (`RgPathLossyModel env`),
`h_ctrl` (`ReplaceControlsModel rgReplaceControls`), and `h_fs`
(`RgFsEnvSortModel env`). -/
@[step]
theorem stderr_path_spec (env : RgEnv) (path : FsPath)
    (h_rep : env.stderrIsTerm = true →
      (platformLossyBytes env.platform (env.pathBytes path)).length ≤ Usize.max)
    (h_fit : env.stderrIsTerm = true →
      pathBytesEscapeFits env.platform (env.pathBytes path))
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (h_fs : RgFsEnvSortModel env) :
    stderr_path path ⦃ (result : BorrowCow FsPath FsPathBuf) =>
      if env.stderrIsTerm then
        escapedPathPost env path result
      else
        result = .Borrowed path ⦄ := by
  unfold stderr_path
  apply WP.spec_bind h_fs.2.2.2.2.2.2.2
  intro s hs
  apply WP.spec_bind hs
  intro b hb
  rw [hb]
  cases ht : env.stderrIsTerm with
  | true =>
    simp only [↓reduceIte]
    exact escape_path_spec env path (h_rep ht) (h_fit ht) h_lossy h_ctrl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl

private theorem escape_path_into_owned (env : RgEnv) (pb : FsPathBuf)
    (h_rep : (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_fit : pathBytesEscapeFits env.platform (env.pathBufBytes pb))
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    (do
      let p ← std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb
      let c ← escape_path p
      alloc.borrow.Cow.into_owned std.path.Path.Insts.AllocBorrowToOwnedPathBuf c) ⦃
      (pb' : FsPathBuf) =>
      env.pathBufBytes pb' = escapePathExpectedBytes env.platform (env.pathBufBytes pb) ⦄ := by
  apply WP.spec_bind (h_path.2.2.2.1 pb)
  intro p hp
  have hrep_p : (platformLossyBytes env.platform (env.pathBytes p)).length ≤ Usize.max := by
    rw [hp]; exact h_rep
  have hfit_p : pathBytesEscapeFits env.platform (env.pathBytes p) := by
    rw [hp]; exact h_fit
  apply WP.spec_bind (escape_path_spec env p hrep_p hfit_p h_lossy h_ctrl)
  intro c hc
  apply WP.spec_mono (h_lossy.2.2.2 c)
  intro pb' hpb'
  unfold escapedPathPost pathBytesHasCtrl at hc
  cases hcu : hasControlUnit (platformLossyBytes env.platform (env.pathBytes p)) with
  | true =>
    simp only [hcu, ↓reduceIte] at hc
    rcases hc with ⟨pb0, rfl, hpb0⟩
    unfold cowIntoOwnedPost at hpb'
    rw [hpb', hpb0, hp]
  | false =>
    simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hc
    rw [hc] at hpb'
    unfold cowIntoOwnedPost at hpb'
    dsimp only at hpb'
    unfold escapePathExpectedBytes
    rw [hp] at hcu hpb'
    simp only [hcu, Bool.false_eq_true, ↓reduceIte]
    exact hpb'
private theorem escape_path_into_owned_bind {α : Type} (env : RgEnv) (pb : FsPathBuf)
    (h_rep : (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_fit : pathBytesEscapeFits env.platform (env.pathBufBytes pb))
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (k : FsPathBuf → Result α) (Q : α → Prop)
    (hk : ∀ pb', env.pathBufBytes pb' = escapePathExpectedBytes env.platform (env.pathBufBytes pb) →
      k pb' ⦃ Q ⦄) :
    (do
      let p ← std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb
      let c ← escape_path p
      let pb' ← alloc.borrow.Cow.into_owned std.path.Path.Insts.AllocBorrowToOwnedPathBuf c
      k pb') ⦃ Q ⦄ := by
  apply WP.spec_bind (h_path.2.2.2.1 pb)
  intro p hp
  have hrep_p : (platformLossyBytes env.platform (env.pathBytes p)).length ≤ Usize.max := by
    rw [hp]; exact h_rep
  have hfit_p : pathBytesEscapeFits env.platform (env.pathBytes p) := by
    rw [hp]; exact h_fit
  apply WP.spec_bind (escape_path_spec env p hrep_p hfit_p h_lossy h_ctrl)
  intro c hc
  apply WP.spec_bind (h_lossy.2.2.2 c)
  intro pb' hpb'
  apply hk pb'
  unfold escapedPathPost pathBytesHasCtrl at hc
  cases hcu : hasControlUnit (platformLossyBytes env.platform (env.pathBytes p)) with
  | true =>
    simp only [hcu, ↓reduceIte] at hc
    rcases hc with ⟨pb0, rfl, hpb0⟩
    unfold cowIntoOwnedPost at hpb'
    rw [hpb', hpb0, hp]
  | false =>
    simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hc
    rw [hc] at hpb'
    unfold cowIntoOwnedPost at hpb'
    dsimp only at hpb'
    unfold escapePathExpectedBytes
    rw [hp] at hcu hpb'
    simp only [hcu, Bool.false_eq_true, ↓reduceIte]
    exact hpb'
private theorem listN_toList_cons {α : Type} {n : Nat} (x : α) (xs : Aeneas.Data.ListN.ListN α n) :
    (Aeneas.Data.ListN.ListN.cons x xs).toList = x :: xs.toList := rfl
private theorem listN_toList_nil {α : Type} :
    (Aeneas.Data.ListN.ListN.nil : Aeneas.Data.ListN.ListN α 0).toList = [] := rfl
private theorem listN_length_eq {α : Type} {n : Nat} (xs : Aeneas.Data.ListN.ListN α n) :
    xs.toList.length = n := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listN_toList_cons, ih]
private theorem vec_val_eq_toList {α : Type} (v : alloc.vec.Vec α) :
    v.val = v.slice.list.toList := rfl
private theorem partial_rel_of_forall2 (env : RgEnv)
    (v1 v2 : alloc.vec.Vec IgnoreErr)
    (h : List.Forall₂ (escapeErrorTreeRel env) v1.val v2.val) :
    escapeErrorTreeRel env (.Partial v1) (.Partial v2) := by
  rcases v1 with ⟨⟨n1, l1, b1⟩⟩
  rcases v2 with ⟨⟨n2, l2, b2⟩⟩
  have hlen : n1 = n2 := by
    have hl1 := listN_length_eq l1
    have hl2 := listN_length_eq l2
    have hf := List.Forall₂.length_eq h
    simp only [vec_val_eq_toList] at hf
    scalar_tac
  subst hlen
  have go : ∀ {m : Nat} (hm1 hm2 : m ≤ Usize.max)
      (xs ys : Aeneas.Data.ListN.ListN IgnoreErr m),
      List.Forall₂ (escapeErrorTreeRel env) xs.toList ys.toList →
      escapeErrorTreeRel env (.Partial ⟨⟨m, xs, hm1⟩⟩) (.Partial ⟨⟨m, ys, hm2⟩⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm1 hm2 xs ys _
      cases xs; cases ys
      exact ⟨rfl, trivial⟩
    | succ k ih =>
      intro hm1 hm2 xs ys hxy
      cases xs with
      | cons x xrest =>
        cases ys with
        | cons y yrest =>
          simp only [listN_toList_cons, List.forall₂_cons] at hxy
          have hrest := ih (by scalar_tac) (by scalar_tac) xrest yrest hxy.2
          rcases hrest with ⟨_, hr⟩
          exact ⟨rfl, hxy.1, hr⟩
  exact go b1 b2 l1 l2 h
private theorem partial_paths_fit_all (env : RgEnv) {n : Nat} (hb : n ≤ Usize.max)
    (l : Aeneas.Data.ListN.ListN IgnoreErr n) :
    errTreePathsFit env (.Partial ⟨⟨n, l, hb⟩⟩) →
    ∀ e ∈ l.toList, errTreePathsFit env e := by
  induction l with
  | nil => intro _ e he; cases he
  | cons x xs ih =>
    intro h e he
    have hmem : e = x ∨ e ∈ xs.toList := by simpa [listN_toList_cons] using he
    cases hmem with
    | inl hx => subst hx; exact h.1
    | inr hy => exact ih (by scalar_tac) h.2 e hy
private theorem partial_max_stack_all {n : Nat} (hb : n ≤ Usize.max)
    (l : Aeneas.Data.ListN.ListN IgnoreErr n) :
    ∀ e ∈ l.toList, errTreeMaxStack e + 1 ≤ errTreeMaxStack (.Partial ⟨⟨n, l, hb⟩⟩) := by
  induction l with
  | nil => intro e he; cases he
  | cons x xs ih =>
    intro e he
    cases xs with
    | nil =>
      simp only [listN_toList_cons, listN_toList_nil, List.mem_singleton] at he
      subst he
      change errTreeMaxStack e + 1 ≤ 1 + max (errTreeMaxStack e) 0
      scalar_tac
    | cons y ys =>
      have hmem : e = x ∨ e ∈ (Aeneas.Data.ListN.ListN.cons y ys).toList := by
        simpa [listN_toList_cons] using he
      have hstep : errTreeMaxStack (.Partial ⟨⟨_, .cons x (.cons y ys), hb⟩⟩) =
          max (1 + errTreeMaxStack x)
              (errTreeMaxStack (.Partial ⟨⟨_, .cons y ys, by scalar_tac⟩⟩)) := by
        change 1 + max (errTreeMaxStack x) _ = max (1 + errTreeMaxStack x) (1 + _)
        exact (Nat.add_max_add_left 1 _ _).symm
      rw [hstep]
      cases hmem with
      | inl hx => subst hx; scalar_tac
      | inr hy =>
        have hih := ih (by scalar_tac) e hy
        scalar_tac
private theorem forall2_append_singleton {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h1 : List.Forall₂ R xs ys) (h2 : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h1 with
  | nil => exact List.Forall₂.cons h2 List.Forall₂.nil
  | cons ha _ ih => exact List.Forall₂.cons ha ih
private theorem errWeight_list_sum_reverse (w : IgnoreErr → Nat) :
    ∀ xs : List IgnoreErr,
      (xs.reverse.map w).sum = (xs.map w).sum := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [List.reverse_cons, List.map_append, List.sum_append, Nat.add_comm]
mutual
private def errWeight : IgnoreErr → Nat
  | .Partial ⟨_, xs, _⟩ => 2 + errListWeight xs
  | .WithLineNumber _ e => 2 + errWeight e
  | .WithPath _ e => 2 + errWeight e
  | .WithDepth _ e => 2 + errWeight e
  | _ => 1

private def errListWeight : {n : Nat} → Aeneas.Data.ListN.ListN IgnoreErr n → Nat
  | _, .nil => 0
  | _, .cons e rest => (errWeight e + 2) + errListWeight rest
end
private theorem errWeight_pos (e : IgnoreErr) : 1 ≤ errWeight e := by
  cases e <;> simp [errWeight] <;> scalar_tac
private theorem errListWeight_eq_sum {n : Nat} (xs : Aeneas.Data.ListN.ListN IgnoreErr n) :
    errListWeight xs = (xs.toList.map (fun e => errWeight e + 2)).sum := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp [errListWeight, listN_toList_cons, ih]
private def frameWeight : messages.escape_error.Frame → Nat
  | .Partial _ rem => 1 + (rem.val.map (fun e => errWeight e + 2)).sum
  | .Line _ => 1
  | .Path _ => 1
  | .Depth _ => 1
private def stackWeight (frames : List messages.escape_error.Frame) : Nat :=
  (frames.map frameWeight).sum
private theorem stackWeight_append (a b : List messages.escape_error.Frame) :
    stackWeight (a ++ b) = stackWeight a + stackWeight b := by
  simp [stackWeight, List.map_append, List.sum_append]
private def StackValid (env : RgEnv) (B : Nat) :
    Nat → List messages.escape_error.Frame → (IgnoreErr → Prop) → (IgnoreErr → Prop) → Prop
  | 0, [], P_cur, P_root => ∀ x, P_cur x → P_root x
  | d + 1, .Line ln :: rest, P_cur, P_root =>
      StackValid env B d rest (fun y => ∃ x, P_cur x ∧ y = .WithLineNumber ln x) P_root
  | d + 1, .Path pb :: rest, P_cur, P_root =>
      StackValid env B d rest (fun y => ∃ x, P_cur x ∧ y = .WithPath pb x) P_root
  | d + 1, .Depth dp :: rest, P_cur, P_root =>
      StackValid env B d rest (fun y => ∃ x, P_cur x ∧ y = .WithDepth dp x) P_root
  | d + 1, .Partial done rem :: rest, P_cur, P_root =>
      ∃ (origDone : List IgnoreErr) (origCur : IgnoreErr) (origRem : List IgnoreErr),
        done.val.length + 1 + rem.val.length ≤ Usize.max ∧
        rem.val = origRem.reverse ∧
        List.Forall₂ (escapeErrorTreeRel env) origDone done.val ∧
        (∀ y ∈ origRem, errTreePathsFit env y ∧ d + 1 + errTreeMaxStack y ≤ B) ∧
        (∀ x, P_cur x → escapeErrorTreeRel env origCur x) ∧
        StackValid env B d rest
          (fun z => ∃ ys : alloc.vec.Vec IgnoreErr,
            z = .Partial ys ∧
            List.Forall₂ (escapeErrorTreeRel env) (origDone ++ origCur :: origRem) ys.val)
          P_root
  | _, _, _, _ => False
private theorem unwind_loop_eq_1 :
    messages.escape_error_loop0_loop1 = messages.escape_error_loop0_loop0 := rfl
private theorem unwind_loop_eq_2 :
    messages.escape_error_loop0_loop2 = messages.escape_error_loop0_loop0 := rfl
private theorem unwind_loop_eq_3 :
    messages.escape_error_loop0_loop3 = messages.escape_error_loop0_loop0 := rfl
private theorem unwind_loop_eq_4 :
    messages.escape_error_loop0_loop4 = messages.escape_error_loop0_loop0 := rfl
private theorem unwind_loop_eq_5 :
    messages.escape_error_loop0_loop5 = messages.escape_error_loop0_loop0 := rfl
private theorem unwind_loop_spec (env : RgEnv) (B : Nat) (hB : B ≤ Usize.max)
    (h_pop : VecPopModel (@rgVecPop))
    (P_root : IgnoreErr → Prop)
    (n : Nat) :
    ∀ (stack : alloc.vec.Vec messages.escape_error.Frame)
      (cur : IgnoreErr) (P_cur : IgnoreErr → Prop),
      stack.val.length = n →
      n ≤ B →
      P_cur cur →
      StackValid env B n stack.val.reverse P_cur P_root →
      messages.escape_error_loop0_loop0 stack cur ⦃
        ((stack1, cur1, desc) :
          alloc.vec.Vec messages.escape_error.Frame × IgnoreErr × Bool) =>
        match desc with
        | false => P_root cur1
        | true =>
          stack1.val.length + errTreeMaxStack cur1 ≤ B ∧
          errTreePathsFit env cur1 ∧
          errWeight cur1 + stackWeight stack1.val < stackWeight stack.val ∧
          StackValid env B stack1.val.length stack1.val.reverse
            (escapeErrorTreeRel env cur1) P_root ⦄ := by
  have _ := hB
  induction n with
  | zero =>
    intro stack cur P_cur hlen _ hcur hsv
    have hnil : stack.val = [] := List.eq_nil_of_length_eq_zero hlen
    unfold messages.escape_error_loop0_loop0
    rw [loop]
    have hbody : messages.escape_error_loop0_loop0.body stack cur ⦃
        (cf : ControlFlow _ _) => ∃ s1, cf = .done (s1, cur, false) ⦄ := by
      unfold messages.escape_error_loop0_loop0.body
      apply WP.spec_bind (h_pop stack)
      rintro ⟨o, s1⟩ ho
      rw [hnil] at ho
      simp only [List.reverse_nil] at ho
      rcases ho with ⟨rfl, _⟩
      exact (WP.spec_ok _).mpr ⟨s1, rfl⟩
    apply WP.spec_bind hbody
    intro cf hcf
    rcases hcf with ⟨s1, rfl⟩
    apply (WP.spec_ok _).mpr
    rw [hnil] at hsv
    exact hsv cur hcur
  | succ k ih =>
    intro stack cur P_cur hlen hleB hcur hsv
    cases hrev : stack.val.reverse with
    | nil =>
      have : stack.val.length = 0 := by
        have := congrArg List.length hrev
        simp at this; rw [this]; rfl
      scalar_tac
    | cons top rest =>
      have hst_eq : stack.val = rest.reverse ++ [top] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      have hrest_len : rest.length = k := by
        have := congrArg List.length hrev
        simp [hlen] at this; exact this.symm
      have hw_stack : stackWeight stack.val = stackWeight rest.reverse + frameWeight top := by
        rw [hst_eq, stackWeight_append]
        simp [stackWeight]
      rw [hrev] at hsv
      unfold messages.escape_error_loop0_loop0
      rw [loop]
      have hpop_step : messages.escape_error_loop0_loop0.body stack cur ⦃
          (cf : ControlFlow _ _) =>
          match top with
          | .Line ln =>
            ∃ s1 : alloc.vec.Vec messages.escape_error.Frame,
              s1.val = rest.reverse ∧ cf = .cont (s1, .WithLineNumber ln cur)
          | .Path pb =>
            ∃ s1 : alloc.vec.Vec messages.escape_error.Frame,
              s1.val = rest.reverse ∧ cf = .cont (s1, .WithPath pb cur)
          | .Depth dp =>
            ∃ s1 : alloc.vec.Vec messages.escape_error.Frame,
              s1.val = rest.reverse ∧ cf = .cont (s1, .WithDepth dp cur)
          | .Partial done rem =>
            ∃ (s1 : alloc.vec.Vec messages.escape_error.Frame)
              (done2 : alloc.vec.Vec IgnoreErr),
              s1.val = rest.reverse ∧
              done2.val = done.val ++ [cur] ∧
              match rem.val.reverse with
              | [] => cf = .cont (s1, .Partial done2)
              | next :: remRest =>
                ∃ (rem1 : alloc.vec.Vec IgnoreErr)
                  (s2 : alloc.vec.Vec messages.escape_error.Frame),
                  rem1.val = remRest.reverse ∧
                  s2.val = rest.reverse ++ [.Partial done2 rem1] ∧
                  cf = .done (s2, next, true) ⦄ := by
        unfold messages.escape_error_loop0_loop0.body
        apply WP.spec_bind (h_pop stack)
        rintro ⟨o, s1⟩ ho
        rw [hrev] at ho
        rcases ho with ⟨rfl, hs1_val⟩
        cases top with
        | Line ln =>
          apply (WP.spec_ok _).mpr
          exact ⟨s1, hs1_val, rfl⟩
        | Path pb =>
          apply (WP.spec_ok _).mpr
          exact ⟨s1, hs1_val, rfl⟩
        | Depth dp =>
          apply (WP.spec_ok _).mpr
          exact ⟨s1, hs1_val, rfl⟩
        | Partial done rem =>
          rcases hsv with ⟨origDone, origCur, origRem, hdom_le, _, _, _, _, _⟩
          have hdone_lt : done.length < Usize.max := by
            simp only [alloc.vec.Vec.length]; scalar_tac
          have hpush_done : alloc.vec.Vec.push done cur ⦃ (done2 : alloc.vec.Vec IgnoreErr) =>
              done2.val = done.val ++ [cur] ⦄ := by step*
          apply WP.spec_bind hpush_done
          intro done2 hdone2
          apply WP.spec_bind (h_pop rem)
          rintro ⟨o1, rem1⟩ ho1
          cases hrem_rev : rem.val.reverse with
          | nil =>
            rw [hrem_rev] at ho1
            rcases ho1 with ⟨rfl, _⟩
            apply (WP.spec_ok _).mpr
            refine ⟨s1, done2, hs1_val, hdone2, ?_⟩
            rw [hrem_rev]
          | cons next remRest =>
            rw [hrem_rev] at ho1
            rcases ho1 with ⟨rfl, hrem1_val⟩
            have hs1_lt : s1.length < Usize.max := by
              simp only [alloc.vec.Vec.length, hs1_val, List.length_reverse, hrest_len]
              scalar_tac
            have hpush_s : alloc.vec.Vec.push s1 (.Partial done2 rem1) ⦃
                (s2 : alloc.vec.Vec messages.escape_error.Frame) =>
                s2.val = s1.val ++ [.Partial done2 rem1] ⦄ := by step*
            apply WP.spec_bind hpush_s
            intro s2 hs2
            apply (WP.spec_ok _).mpr
            refine ⟨s1, done2, hs1_val, hdone2, ?_⟩
            rw [hrem_rev]
            exact ⟨rem1, s2, hrem1_val, by rw [hs2, hs1_val], rfl⟩
      apply WP.spec_bind hpop_step
      intro cf hcf
      cases top with
      | Line ln =>
        rcases hcf with ⟨s1, hs1_val, rfl⟩
        have hrec := ih s1 (.WithLineNumber ln cur)
          (fun y => ∃ x, P_cur x ∧ y = .WithLineNumber ln x)
          (by simp [hs1_val, hrest_len]) (by scalar_tac) ⟨cur, hcur, rfl⟩
          (by rw [hs1_val, List.reverse_reverse]; exact hsv)
        unfold messages.escape_error_loop0_loop0 at hrec
        apply WP.spec_mono hrec
        rintro ⟨sOut, cOut, desc⟩ hout
        cases desc with
        | false => exact hout
        | true =>
          rcases hout with ⟨hb1, hf1, hw1, hsv1⟩
          refine ⟨hb1, hf1, ?_, hsv1⟩
          rw [hw_stack, ← hs1_val]; simp only [frameWeight]; scalar_tac
      | Path pb =>
        rcases hcf with ⟨s1, hs1_val, rfl⟩
        have hrec := ih s1 (.WithPath pb cur)
          (fun y => ∃ x, P_cur x ∧ y = .WithPath pb x)
          (by simp [hs1_val, hrest_len]) (by scalar_tac) ⟨cur, hcur, rfl⟩
          (by rw [hs1_val, List.reverse_reverse]; exact hsv)
        unfold messages.escape_error_loop0_loop0 at hrec
        apply WP.spec_mono hrec
        rintro ⟨sOut, cOut, desc⟩ hout
        cases desc with
        | false => exact hout
        | true =>
          rcases hout with ⟨hb1, hf1, hw1, hsv1⟩
          refine ⟨hb1, hf1, ?_, hsv1⟩
          rw [hw_stack, ← hs1_val]; simp only [frameWeight]; scalar_tac
      | Depth dp =>
        rcases hcf with ⟨s1, hs1_val, rfl⟩
        have hrec := ih s1 (.WithDepth dp cur)
          (fun y => ∃ x, P_cur x ∧ y = .WithDepth dp x)
          (by simp [hs1_val, hrest_len]) (by scalar_tac) ⟨cur, hcur, rfl⟩
          (by rw [hs1_val, List.reverse_reverse]; exact hsv)
        unfold messages.escape_error_loop0_loop0 at hrec
        apply WP.spec_mono hrec
        rintro ⟨sOut, cOut, desc⟩ hout
        cases desc with
        | false => exact hout
        | true =>
          rcases hout with ⟨hb1, hf1, hw1, hsv1⟩
          refine ⟨hb1, hf1, ?_, hsv1⟩
          rw [hw_stack, ← hs1_val]; simp only [frameWeight]; scalar_tac
      | Partial done rem =>
        rcases hsv with ⟨origDone, origCur, origRem, hdom_le, hrem_eq, hdone_rel, hrem_ok, hcur_rel, hsv_rest⟩
        rcases hcf with ⟨s1, done2, hs1_val, hdone2_val, hrem_case⟩
        have hdone2_rel : List.Forall₂ (escapeErrorTreeRel env) (origDone ++ [origCur]) done2.val := by
          rw [hdone2_val]
          exact forall2_append_singleton hdone_rel (hcur_rel cur hcur)
        cases hrem_rev : rem.val.reverse with
        | nil =>
          rw [hrem_rev] at hrem_case
          rw [hrem_case]
          have horig_nil : origRem = [] := by
            have := congrArg List.reverse hrem_eq
            rw [List.reverse_reverse, hrem_rev] at this
            exact this.symm
          have hdone2_full : List.Forall₂ (escapeErrorTreeRel env) (origDone ++ origCur :: origRem) done2.val := by
            rw [horig_nil]; exact hdone2_rel
          have hrec := ih s1 (.Partial done2)
            (fun z => ∃ ys : alloc.vec.Vec IgnoreErr, z = .Partial ys ∧
              List.Forall₂ (escapeErrorTreeRel env) (origDone ++ origCur :: origRem) ys.val)
            (by simp [hs1_val, hrest_len]) (by scalar_tac) ⟨done2, rfl, hdone2_full⟩
            (by simpa [hs1_val, List.reverse_reverse] using hsv_rest)
          unfold messages.escape_error_loop0_loop0 at hrec
          apply WP.spec_mono hrec
          rintro ⟨sOut, cOut, desc⟩ hout
          cases desc with
          | false => exact hout
          | true =>
            rcases hout with ⟨hb1, hf1, hw1, hsv1⟩
            refine ⟨hb1, hf1, ?_, hsv1⟩
            rw [hw_stack, ← hs1_val]; simp only [frameWeight]; scalar_tac
        | cons next remRest =>
          rw [hrem_rev] at hrem_case
          rcases hrem_case with ⟨rem1, s2, hrem1_val, hs2_val, rfl⟩
          have horig_eq : origRem = next :: remRest := by
            have := congrArg List.reverse hrem_eq
            rw [List.reverse_reverse, hrem_rev] at this
            exact this.symm
          have hnext_ok : errTreePathsFit env next ∧ k + 1 + errTreeMaxStack next ≤ B :=
            hrem_ok next (by rw [horig_eq]; exact List.mem_cons_self)
          have hs2_len : s2.val.length = k + 1 := by
            simp [hs2_val, hrest_len]
          have hs2_rev : s2.val.reverse = .Partial done2 rem1 :: rest := by
            simp [hs2_val, List.reverse_append, List.reverse_reverse]
          have hw_rem : (rem.val.map (fun e => errWeight e + 2)).sum =
              (errWeight next + 2) + (rem1.val.map (fun e => errWeight e + 2)).sum := by
            have h1 := errWeight_list_sum_reverse (fun e => errWeight e + 2) rem.val
            have h2 := errWeight_list_sum_reverse (fun e => errWeight e + 2) remRest
            rw [← h1, hrem_rev, hrem1_val, h2]
            simp
          have hw_lt : errWeight next + stackWeight s2.val < stackWeight stack.val := by
            rw [hs2_val, stackWeight_append, hw_stack]
            simp only [stackWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              frameWeight, hw_rem]
            scalar_tac
          apply (WP.spec_ok _).mpr
          refine ⟨by rw [hs2_len]; exact hnext_ok.2, hnext_ok.1, hw_lt, ?_⟩
          rw [hs2_len, hs2_rev]
          unfold StackValid
          refine ⟨origDone ++ [origCur], next, remRest, ?_, hrem1_val, hdone2_rel, ?_,
            fun _ h => h, ?_⟩
          · have hrem_len : rem.val.length = remRest.length + 1 := by
              have := congrArg List.length hrem_rev
              simp at this; exact this
            simp only [hdone2_val, hrem1_val, List.length_append, List.length_singleton,
              List.length_reverse]
            scalar_tac
          · intro y hy
            exact hrem_ok y (by rw [horig_eq]; exact List.mem_cons_of_mem next hy)
          · have happ : (origDone ++ [origCur]) ++ next :: remRest =
                origDone ++ origCur :: origRem := by
              rw [horig_eq, List.append_assoc]; rfl
            simpa [happ] using hsv_rest
private theorem escape_error_loop0_spec (env : RgEnv) (B : Nat) (hB : B ≤ Usize.max)
    (h_rep : ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (P_root : IgnoreErr → Prop)
    (m : Nat) :
    ∀ (cur : IgnoreErr) (stack : alloc.vec.Vec messages.escape_error.Frame),
      errWeight cur + stackWeight stack.val ≤ m →
      stack.val.length + errTreeMaxStack cur ≤ B →
      errTreePathsFit env cur →
      StackValid env B stack.val.length stack.val.reverse (escapeErrorTreeRel env cur) P_root →
      messages.escape_error_loop0 cur stack ⦃ (res : IgnoreErr) => P_root res ⦄ := by
  induction m with
  | zero =>
    intro cur stack hm _ _ _
    have hpos := errWeight_pos cur
    scalar_tac
  | succ m ih =>
    intro cur stack hm hstack hfit hsv
    have hstack_le_B : stack.val.length ≤ B := by scalar_tac
    unfold messages.escape_error_loop0
    rw [loop]
    cases cur with
    | Partial errs =>
      have hbody : messages.escape_error_loop0.body (.Partial errs) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          match cf with
          | .done res => P_root res
          | .cont (cur1, stack1) =>
            errWeight cur1 + stackWeight stack1.val ≤ m ∧
            stack1.val.length + errTreeMaxStack cur1 ≤ B ∧
            errTreePathsFit env cur1 ∧
            StackValid env B stack1.val.length stack1.val.reverse
              (escapeErrorTreeRel env cur1) P_root ⦄ := by
        unfold messages.escape_error_loop0.body
        have his_emp : alloc.vec.Vec.is_empty errs ⦃ (b : Bool) => b = errs.val.isEmpty ⦄ := by
          unfold alloc.vec.Vec.is_empty
          cases hval : errs.val with
          | nil => simp [alloc.vec.Vec.length, hval]
          | cons _ _ => simp [alloc.vec.Vec.length, hval]
        apply WP.spec_bind his_emp
        intro b hb; rw [hb]
        cases hval : errs.val with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          have hrel_self : escapeErrorTreeRel env (.Partial errs) (.Partial errs) :=
            partial_rel_of_forall2 env errs errs (by rw [hval]; exact List.Forall₂.nil)
          have hunw := unwind_loop_spec env B hB h_pop P_root stack.val.length
            stack (.Partial errs) (escapeErrorTreeRel env (.Partial errs))
            rfl hstack_le_B hrel_self hsv
          apply WP.spec_bind hunw
          rintro ⟨stack1, cur1, desc⟩ hdesc
          cases desc with
          | false => exact (WP.spec_ok _).mpr hdesc
          | true =>
            rcases hdesc with ⟨hb1, hf1, hw1, hsv1⟩
            apply (WP.spec_ok _).mpr
            have hpos := errWeight_pos (.Partial errs)
            exact ⟨by scalar_tac, hb1, hf1, hsv1⟩
        | cons x rest =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hderef : lift (alloc.vec.Vec.deref_mut errs) ⦃
              (p : Slice IgnoreErr × (Slice IgnoreErr → alloc.vec.Vec IgnoreErr)) =>
              p = (errs.slice, fun s => { slice := s }) ⦄ := (WP.spec_ok _).mpr rfl
          apply WP.spec_bind hderef
          rintro ⟨s, back⟩ hdm
          injection hdm with hs_eq hback_eq
          rw [hs_eq, hback_eq]
          have hrev_spec : lift (core.slice.Slice.reverse errs.slice) ⦃
              (s1 : Slice IgnoreErr) => s1.val = errs.val.reverse ⦄ := by
            apply (WP.spec_ok _).mpr
            simp [core.slice.Slice.reverse]; rfl
          apply WP.spec_bind hrev_spec
          intro s1 hs1_val
          dsimp only
          apply WP.spec_bind (h_pop { slice := s1 })
          rintro ⟨o, errs2⟩ ho
          have hrev_s1 : ({ slice := s1 } : alloc.vec.Vec IgnoreErr).val.reverse = x :: rest := by
            change s1.val.reverse = x :: rest
            rw [hs1_val, List.reverse_reverse, hval]
          rw [hrev_s1] at ho
          rcases ho with ⟨rfl, herrs2_val⟩
          have hunwrap : core.option.Option.unwrap (some x) ⦃ (nx : IgnoreErr) => nx = x ⦄ := by
            unfold core.option.Option.unwrap; exact (WP.spec_ok _).mpr rfl
          apply WP.spec_bind hunwrap
          intro next hnext; rw [hnext]
          have herrs2_len : errs2.length + 1 = errs.val.length := by
            simp only [alloc.vec.Vec.length, herrs2_val, List.length_reverse, hval, List.length_cons]
          have hadd_le : errs2.len.val + 1 ≤ Usize.max := by
            have hbound := errs.slice.bound
            have hlen_eq : errs.val.length = errs.slice.leng := listN_length_eq errs.slice.list
            have hlen2 : errs2.len.val = errs2.length := rfl
            scalar_tac
          have hadd : (errs2.len + 1#usize) ⦃ (i1 : Usize) => i1.val = errs2.len.val + 1 ⦄ := by
            step*
          apply WP.spec_bind hadd
          intro i1 _
          have hall_ms : ∀ e ∈ errs.val, errTreeMaxStack e + 1 ≤ errTreeMaxStack (.Partial errs) := by
            rcases errs with ⟨⟨n, l, hb_e⟩⟩
            exact partial_max_stack_all hb_e l
          have hall_fit : ∀ e ∈ errs.val, errTreePathsFit env e := by
            rcases errs with ⟨⟨n, l, hb_e⟩⟩
            exact partial_paths_fit_all env hb_e l hfit
          have hx_ms : errTreeMaxStack x + 1 ≤ errTreeMaxStack (.Partial errs) :=
            hall_ms x (by rw [hval]; exact List.mem_cons_self)
          have hstack_lt : stack.length < Usize.max := by
            simp only [alloc.vec.Vec.length]; scalar_tac
          let v := alloc.vec.Vec.with_capacity IgnoreErr i1
          have hpush : alloc.vec.Vec.push stack (.Partial v errs2) ⦃
              (stack1 : alloc.vec.Vec messages.escape_error.Frame) =>
              stack1.val = stack.val ++ [.Partial v errs2] ⦄ := by step*
          apply WP.spec_bind hpush
          intro stack1 hstack1
          apply (WP.spec_ok _).mpr
          have hw_errs : errWeight (.Partial errs) =
              2 + (errWeight x + 2) + (rest.map (fun e => errWeight e + 2)).sum := by
            rcases errs with ⟨⟨n, l, hb_e⟩⟩
            change 2 + errListWeight l = _
            rw [errListWeight_eq_sum]
            change 2 + (({ slice := ⟨n, l, hb_e⟩ } : alloc.vec.Vec IgnoreErr).val.map _).sum = _
            rw [hval]
            simp [Nat.add_assoc]
          have hw_errs2 : (errs2.val.map (fun e => errWeight e + 2)).sum =
              (rest.map (fun e => errWeight e + 2)).sum := by
            rw [herrs2_val]
            exact errWeight_list_sum_reverse (fun e => errWeight e + 2) rest
          have hw_s1 : stackWeight stack1.val =
              stackWeight stack.val + 1 + (rest.map (fun e => errWeight e + 2)).sum := by
            rw [hstack1, stackWeight_append]
            simp only [stackWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              frameWeight, hw_errs2]
            scalar_tac
          have hs1_len : stack1.val.length = stack.val.length + 1 := by
            simp [hstack1]
          have hs1_rev : stack1.val.reverse = .Partial v errs2 :: stack.val.reverse := by
            simp [hstack1, List.reverse_append]
          refine ⟨by scalar_tac, by rw [hs1_len]; scalar_tac,
            hall_fit x (by rw [hval]; exact List.mem_cons_self), ?_⟩
          rw [hs1_len, hs1_rev]
          unfold StackValid
          refine ⟨[], x, rest, ?_, herrs2_val, List.Forall₂.nil, ?_, fun _ h => h, ?_⟩
          · have hv_nil : v.val = [] := rfl
            have hbound := errs.slice.bound
            have hlen_eq : errs.val.length = errs.slice.leng := listN_length_eq errs.slice.list
            simp only [hv_nil, List.length_nil, herrs2_val, List.length_reverse]
            simp only [hval, List.length_cons] at hlen_eq
            scalar_tac
          · intro y hy
            have hy_mem : y ∈ errs.val := by rw [hval]; exact List.mem_cons_of_mem x hy
            have hy_ms := hall_ms y hy_mem
            exact ⟨hall_fit y hy_mem, by scalar_tac⟩
          · have hmono : ∀ z, (∃ ys : alloc.vec.Vec IgnoreErr, z = .Partial ys ∧
                List.Forall₂ (escapeErrorTreeRel env) ([] ++ x :: rest) ys.val) →
                escapeErrorTreeRel env (.Partial errs) z := by
              rintro z ⟨ys, rfl, hys⟩
              apply partial_rel_of_forall2 env errs ys
              rw [hval]; exact hys
            -- transfer StackValid via monotonicity
            have htransfer : ∀ (d : Nat) (fs : List messages.escape_error.Frame)
                (P1 P2 : IgnoreErr → Prop),
                (∀ z, P1 z → P2 z) →
                StackValid env B d fs P2 P_root →
                StackValid env B d fs P1 P_root := by
              intro d
              induction d with
              | zero =>
                intro fs P1 P2 himp h2
                cases fs with
                | nil => intro z hz; exact h2 z (himp z hz)
                | cons _ _ => exact False.elim h2
              | succ d' ihd =>
                intro fs P1 P2 himp h2
                cases fs with
                | nil => exact False.elim h2
                | cons f rest' =>
                  cases f with
                  | Line ln =>
                    exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
                  | Path pb =>
                    exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
                  | Depth dp =>
                    exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
                  | Partial dn rm =>
                    rcases h2 with ⟨od, oc, or_, h1, h2', h3, h4, h5, h6⟩
                    exact ⟨od, oc, or_, h1, h2', h3, h4, fun z hz => h5 z (himp z hz), h6⟩
            exact htransfer stack.val.length stack.val.reverse _ _ hmono hsv
      apply WP.spec_bind hbody
      intro cf hcf
      cases cf with
      | done res => exact (WP.spec_ok _).mpr hcf
      | cont st =>
        rcases st with ⟨cur1, stack1⟩
        rcases hcf with ⟨hm1, hs1, hf1, hsv1⟩
        exact ih cur1 stack1 hm1 hs1 hf1 hsv1
    | WithLineNumber line err =>
      have hstack_lt : stack.length < Usize.max := by
        simp only [alloc.vec.Vec.length]
        have : errTreeMaxStack (.WithLineNumber line err) = 1 + errTreeMaxStack err := rfl
        scalar_tac
      have hbody : messages.escape_error_loop0.body (.WithLineNumber line err) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          ∃ stack1 : alloc.vec.Vec messages.escape_error.Frame,
            stack1.val = stack.val ++ [.Line line] ∧ cf = .cont (err, stack1) ⦄ := by
        unfold messages.escape_error_loop0.body
        have hpush : alloc.vec.Vec.push stack (.Line line) ⦃
            (s1 : alloc.vec.Vec messages.escape_error.Frame) =>
            s1.val = stack.val ++ [.Line line] ⦄ := by step*
        apply WP.spec_bind hpush
        intro s1 hs1
        exact (WP.spec_ok _).mpr ⟨s1, hs1, rfl⟩
      apply WP.spec_bind hbody
      intro cf hcf
      rcases hcf with ⟨stack1, hs1_val, rfl⟩
      have hw1 : errWeight err + stackWeight stack1.val ≤ m := by
        rw [hs1_val, stackWeight_append]
        have hw0 : errWeight (.WithLineNumber line err) = 2 + errWeight err := rfl
        unfold stackWeight at hm ⊢
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frameWeight]
        scalar_tac
      have hlen1 : stack1.val.length = stack.val.length + 1 := by simp [hs1_val]
      have hrev1 : stack1.val.reverse = .Line line :: stack.val.reverse := by
        simp [hs1_val, List.reverse_append]
      have hst1 : stack1.val.length + errTreeMaxStack err ≤ B := by
        rw [hlen1]
        have : errTreeMaxStack (.WithLineNumber line err) = 1 + errTreeMaxStack err := rfl
        scalar_tac
      have hsv1 : StackValid env B stack1.val.length stack1.val.reverse
          (escapeErrorTreeRel env err) P_root := by
        rw [hlen1, hrev1]
        unfold StackValid
        have hmono : ∀ y, (∃ x, escapeErrorTreeRel env err x ∧ y = .WithLineNumber line x) →
            escapeErrorTreeRel env (.WithLineNumber line err) y := by
          rintro y ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
        have htransfer : ∀ (d : Nat) (fs : List messages.escape_error.Frame)
            (P1 P2 : IgnoreErr → Prop),
            (∀ z, P1 z → P2 z) →
            StackValid env B d fs P2 P_root →
            StackValid env B d fs P1 P_root := by
          intro d
          induction d with
          | zero =>
            intro fs P1 P2 himp h2
            cases fs with
            | nil => intro z hz; exact h2 z (himp z hz)
            | cons _ _ => exact False.elim h2
          | succ d' ihd =>
            intro fs P1 P2 himp h2
            cases fs with
            | nil => exact False.elim h2
            | cons f rest' =>
              cases f with
              | Line ln => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Path pb => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Depth dp => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Partial dn rm =>
                rcases h2 with ⟨od, oc, or_, h1, h2', h3, h4, h5, h6⟩
                exact ⟨od, oc, or_, h1, h2', h3, h4, fun z hz => h5 z (himp z hz), h6⟩
        exact htransfer stack.val.length stack.val.reverse _ _ hmono hsv
      exact ih err stack1 hw1 hst1 hfit hsv1
    | WithPath path err =>
      have hstack_lt : stack.length < Usize.max := by
        simp only [alloc.vec.Vec.length]
        have : errTreeMaxStack (.WithPath path err) = 1 + errTreeMaxStack err := rfl
        scalar_tac
      have hbody : messages.escape_error_loop0.body (.WithPath path err) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          ∃ (pb : FsPathBuf) (stack1 : alloc.vec.Vec messages.escape_error.Frame),
            env.pathBufBytes pb = escapePathExpectedBytes env.platform (env.pathBufBytes path) ∧
            stack1.val = stack.val ++ [.Path pb] ∧ cf = .cont (err, stack1) ⦄ := by
        unfold messages.escape_error_loop0.body
        apply escape_path_into_owned_bind env path (h_rep path) hfit.1 h_path h_lossy h_ctrl
        intro pb hpb
        have hpush : alloc.vec.Vec.push stack (.Path pb) ⦃
            (s1 : alloc.vec.Vec messages.escape_error.Frame) =>
            s1.val = stack.val ++ [.Path pb] ⦄ := by step*
        apply WP.spec_bind hpush
        intro s1 hs1
        exact (WP.spec_ok _).mpr ⟨pb, s1, hpb, hs1, rfl⟩
      apply WP.spec_bind hbody
      intro cf hcf
      rcases hcf with ⟨pb, stack1, hpb, hs1_val, rfl⟩
      have hw1 : errWeight err + stackWeight stack1.val ≤ m := by
        rw [hs1_val, stackWeight_append]
        have hw0 : errWeight (.WithPath path err) = 2 + errWeight err := rfl
        unfold stackWeight at hm ⊢
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frameWeight]
        scalar_tac
      have hlen1 : stack1.val.length = stack.val.length + 1 := by simp [hs1_val]
      have hrev1 : stack1.val.reverse = .Path pb :: stack.val.reverse := by
        simp [hs1_val, List.reverse_append]
      have hst1 : stack1.val.length + errTreeMaxStack err ≤ B := by
        rw [hlen1]
        have : errTreeMaxStack (.WithPath path err) = 1 + errTreeMaxStack err := rfl
        scalar_tac
      have hsv1 : StackValid env B stack1.val.length stack1.val.reverse
          (escapeErrorTreeRel env err) P_root := by
        rw [hlen1, hrev1]
        unfold StackValid
        have hmono : ∀ y, (∃ x, escapeErrorTreeRel env err x ∧ y = .WithPath pb x) →
            escapeErrorTreeRel env (.WithPath path err) y := by
          rintro y ⟨x, hx, rfl⟩; exact ⟨hpb, hx⟩
        have htransfer : ∀ (d : Nat) (fs : List messages.escape_error.Frame)
            (P1 P2 : IgnoreErr → Prop),
            (∀ z, P1 z → P2 z) →
            StackValid env B d fs P2 P_root →
            StackValid env B d fs P1 P_root := by
          intro d
          induction d with
          | zero =>
            intro fs P1 P2 himp h2
            cases fs with
            | nil => intro z hz; exact h2 z (himp z hz)
            | cons _ _ => exact False.elim h2
          | succ d' ihd =>
            intro fs P1 P2 himp h2
            cases fs with
            | nil => exact False.elim h2
            | cons f rest' =>
              cases f with
              | Line ln => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Path pb' => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Depth dp => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Partial dn rm =>
                rcases h2 with ⟨od, oc, or_, h1, h2', h3, h4, h5, h6⟩
                exact ⟨od, oc, or_, h1, h2', h3, h4, fun z hz => h5 z (himp z hz), h6⟩
        exact htransfer stack.val.length stack.val.reverse _ _ hmono hsv
      exact ih err stack1 hw1 hst1 hfit.2 hsv1
    | WithDepth depth err =>
      have hstack_lt : stack.length < Usize.max := by
        simp only [alloc.vec.Vec.length]
        have : errTreeMaxStack (.WithDepth depth err) = 1 + errTreeMaxStack err := rfl
        scalar_tac
      have hbody : messages.escape_error_loop0.body (.WithDepth depth err) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          ∃ stack1 : alloc.vec.Vec messages.escape_error.Frame,
            stack1.val = stack.val ++ [.Depth depth] ∧ cf = .cont (err, stack1) ⦄ := by
        unfold messages.escape_error_loop0.body
        have hpush : alloc.vec.Vec.push stack (.Depth depth) ⦃
            (s1 : alloc.vec.Vec messages.escape_error.Frame) =>
            s1.val = stack.val ++ [.Depth depth] ⦄ := by step*
        apply WP.spec_bind hpush
        intro s1 hs1
        exact (WP.spec_ok _).mpr ⟨s1, hs1, rfl⟩
      apply WP.spec_bind hbody
      intro cf hcf
      rcases hcf with ⟨stack1, hs1_val, rfl⟩
      have hw1 : errWeight err + stackWeight stack1.val ≤ m := by
        rw [hs1_val, stackWeight_append]
        have hw0 : errWeight (.WithDepth depth err) = 2 + errWeight err := rfl
        unfold stackWeight at hm ⊢
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frameWeight]
        scalar_tac
      have hlen1 : stack1.val.length = stack.val.length + 1 := by simp [hs1_val]
      have hrev1 : stack1.val.reverse = .Depth depth :: stack.val.reverse := by
        simp [hs1_val, List.reverse_append]
      have hst1 : stack1.val.length + errTreeMaxStack err ≤ B := by
        rw [hlen1]
        have : errTreeMaxStack (.WithDepth depth err) = 1 + errTreeMaxStack err := rfl
        scalar_tac
      have hsv1 : StackValid env B stack1.val.length stack1.val.reverse
          (escapeErrorTreeRel env err) P_root := by
        rw [hlen1, hrev1]
        unfold StackValid
        have hmono : ∀ y, (∃ x, escapeErrorTreeRel env err x ∧ y = .WithDepth depth x) →
            escapeErrorTreeRel env (.WithDepth depth err) y := by
          rintro y ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
        have htransfer : ∀ (d : Nat) (fs : List messages.escape_error.Frame)
            (P1 P2 : IgnoreErr → Prop),
            (∀ z, P1 z → P2 z) →
            StackValid env B d fs P2 P_root →
            StackValid env B d fs P1 P_root := by
          intro d
          induction d with
          | zero =>
            intro fs P1 P2 himp h2
            cases fs with
            | nil => intro z hz; exact h2 z (himp z hz)
            | cons _ _ => exact False.elim h2
          | succ d' ihd =>
            intro fs P1 P2 himp h2
            cases fs with
            | nil => exact False.elim h2
            | cons f rest' =>
              cases f with
              | Line ln => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Path pb' => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Depth dp => exact ihd rest' _ _ (fun y ⟨z, hz, hy⟩ => ⟨z, himp z hz, hy⟩) h2
              | Partial dn rm =>
                rcases h2 with ⟨od, oc, or_, h1, h2', h3, h4, h5, h6⟩
                exact ⟨od, oc, or_, h1, h2', h3, h4, fun z hz => h5 z (himp z hz), h6⟩
        exact htransfer stack.val.length stack.val.reverse _ _ hmono hsv
      exact ih err stack1 hw1 hst1 hfit hsv1
    | Loop ancestor child =>
      have hbody : messages.escape_error_loop0.body (.Loop ancestor child) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          match cf with
          | .done res => P_root res
          | .cont (cur1, stack1) =>
            errWeight cur1 + stackWeight stack1.val ≤ m ∧
            stack1.val.length + errTreeMaxStack cur1 ≤ B ∧
            errTreePathsFit env cur1 ∧
            StackValid env B stack1.val.length stack1.val.reverse
              (escapeErrorTreeRel env cur1) P_root ⦄ := by
        unfold messages.escape_error_loop0.body
        apply escape_path_into_owned_bind env ancestor (h_rep ancestor) hfit.1 h_path h_lossy h_ctrl
        intro pb hpb
        apply escape_path_into_owned_bind env child (h_rep child) hfit.2 h_path h_lossy h_ctrl
        intro pb1 hpb1
        rw [unwind_loop_eq_1]
        have hunw := unwind_loop_spec env B hB h_pop P_root stack.val.length
          stack (.Loop pb pb1) (escapeErrorTreeRel env (.Loop ancestor child))
          rfl hstack_le_B ⟨hpb, hpb1⟩ hsv
        apply WP.spec_bind hunw
        rintro ⟨stack1, cur1, desc⟩ hdesc
        cases desc with
        | false => exact (WP.spec_ok _).mpr hdesc
        | true =>
          rcases hdesc with ⟨hb1, hf1, hw1, hsv1⟩
          apply (WP.spec_ok _).mpr
          have hpos := errWeight_pos (.Loop ancestor child)
          exact ⟨by scalar_tac, hb1, hf1, hsv1⟩
      apply WP.spec_bind hbody
      intro cf hcf
      cases cf with
      | done res => exact (WP.spec_ok _).mpr hcf
      | cont st =>
        rcases st with ⟨cur1, stack1⟩
        rcases hcf with ⟨hm1, hs1, hf1, hsv1⟩
        exact ih cur1 stack1 hm1 hs1 hf1 hsv1
    | Io ioe =>
      have hbody : messages.escape_error_loop0.body (.Io ioe) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          match cf with
          | .done res => P_root res
          | .cont (cur1, stack1) =>
            errWeight cur1 + stackWeight stack1.val ≤ m ∧
            stack1.val.length + errTreeMaxStack cur1 ≤ B ∧
            errTreePathsFit env cur1 ∧
            StackValid env B stack1.val.length stack1.val.reverse
              (escapeErrorTreeRel env cur1) P_root ⦄ := by
        unfold messages.escape_error_loop0.body
        rw [unwind_loop_eq_2]
        have hunw := unwind_loop_spec env B hB h_pop P_root stack.val.length
          stack (.Io ioe) (escapeErrorTreeRel env (.Io ioe))
          rfl hstack_le_B rfl hsv
        apply WP.spec_bind hunw
        rintro ⟨stack1, cur1, desc⟩ hdesc
        cases desc with
        | false => exact (WP.spec_ok _).mpr hdesc
        | true =>
          rcases hdesc with ⟨hb1, hf1, hw1, hsv1⟩
          apply (WP.spec_ok _).mpr
          have hpos := errWeight_pos (.Io ioe)
          exact ⟨by scalar_tac, hb1, hf1, hsv1⟩
      apply WP.spec_bind hbody
      intro cf hcf
      cases cf with
      | done res => exact (WP.spec_ok _).mpr hcf
      | cont st =>
        rcases st with ⟨cur1, stack1⟩
        rcases hcf with ⟨hm1, hs1, hf1, hsv1⟩
        exact ih cur1 stack1 hm1 hs1 hf1 hsv1
    | Glob g msg =>
      have hbody : messages.escape_error_loop0.body (.Glob g msg) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          match cf with
          | .done res => P_root res
          | .cont (cur1, stack1) =>
            errWeight cur1 + stackWeight stack1.val ≤ m ∧
            stack1.val.length + errTreeMaxStack cur1 ≤ B ∧
            errTreePathsFit env cur1 ∧
            StackValid env B stack1.val.length stack1.val.reverse
              (escapeErrorTreeRel env cur1) P_root ⦄ := by
        unfold messages.escape_error_loop0.body
        rw [unwind_loop_eq_3]
        have hunw := unwind_loop_spec env B hB h_pop P_root stack.val.length
          stack (.Glob g msg) (escapeErrorTreeRel env (.Glob g msg))
          rfl hstack_le_B ⟨rfl, rfl⟩ hsv
        apply WP.spec_bind hunw
        rintro ⟨stack1, cur1, desc⟩ hdesc
        cases desc with
        | false => exact (WP.spec_ok _).mpr hdesc
        | true =>
          rcases hdesc with ⟨hb1, hf1, hw1, hsv1⟩
          apply (WP.spec_ok _).mpr
          have hpos := errWeight_pos (.Glob g msg)
          exact ⟨by scalar_tac, hb1, hf1, hsv1⟩
      apply WP.spec_bind hbody
      intro cf hcf
      cases cf with
      | done res => exact (WP.spec_ok _).mpr hcf
      | cont st =>
        rcases st with ⟨cur1, stack1⟩
        rcases hcf with ⟨hm1, hs1, hf1, hsv1⟩
        exact ih cur1 stack1 hm1 hs1 hf1 hsv1
    | UnrecognizedFileType ty =>
      have hbody : messages.escape_error_loop0.body (.UnrecognizedFileType ty) stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          match cf with
          | .done res => P_root res
          | .cont (cur1, stack1) =>
            errWeight cur1 + stackWeight stack1.val ≤ m ∧
            stack1.val.length + errTreeMaxStack cur1 ≤ B ∧
            errTreePathsFit env cur1 ∧
            StackValid env B stack1.val.length stack1.val.reverse
              (escapeErrorTreeRel env cur1) P_root ⦄ := by
        unfold messages.escape_error_loop0.body
        rw [unwind_loop_eq_4]
        have hunw := unwind_loop_spec env B hB h_pop P_root stack.val.length
          stack (.UnrecognizedFileType ty) (escapeErrorTreeRel env (.UnrecognizedFileType ty))
          rfl hstack_le_B rfl hsv
        apply WP.spec_bind hunw
        rintro ⟨stack1, cur1, desc⟩ hdesc
        cases desc with
        | false => exact (WP.spec_ok _).mpr hdesc
        | true =>
          rcases hdesc with ⟨hb1, hf1, hw1, hsv1⟩
          apply (WP.spec_ok _).mpr
          have hpos := errWeight_pos (.UnrecognizedFileType ty)
          exact ⟨by scalar_tac, hb1, hf1, hsv1⟩
      apply WP.spec_bind hbody
      intro cf hcf
      cases cf with
      | done res => exact (WP.spec_ok _).mpr hcf
      | cont st =>
        rcases st with ⟨cur1, stack1⟩
        rcases hcf with ⟨hm1, hs1, hf1, hsv1⟩
        exact ih cur1 stack1 hm1 hs1 hf1 hsv1
    | InvalidDefinition =>
      have hbody : messages.escape_error_loop0.body .InvalidDefinition stack ⦃
          (cf : ControlFlow _ IgnoreErr) =>
          match cf with
          | .done res => P_root res
          | .cont (cur1, stack1) =>
            errWeight cur1 + stackWeight stack1.val ≤ m ∧
            stack1.val.length + errTreeMaxStack cur1 ≤ B ∧
            errTreePathsFit env cur1 ∧
            StackValid env B stack1.val.length stack1.val.reverse
              (escapeErrorTreeRel env cur1) P_root ⦄ := by
        unfold messages.escape_error_loop0.body
        rw [unwind_loop_eq_5]
        have hunw := unwind_loop_spec env B hB h_pop P_root stack.val.length
          stack .InvalidDefinition (escapeErrorTreeRel env .InvalidDefinition)
          rfl hstack_le_B trivial hsv
        apply WP.spec_bind hunw
        rintro ⟨stack1, cur1, desc⟩ hdesc
        cases desc with
        | false => exact (WP.spec_ok _).mpr hdesc
        | true =>
          rcases hdesc with ⟨hb1, hf1, hw1, hsv1⟩
          apply (WP.spec_ok _).mpr
          have hpos := errWeight_pos .InvalidDefinition
          exact ⟨by scalar_tac, hb1, hf1, hsv1⟩
      apply WP.spec_bind hbody
      intro cf hcf
      cases cf with
      | done res => exact (WP.spec_ok _).mpr hcf
      | cont st =>
        rcases st with ⟨cur1, stack1⟩
        rcases hcf with ⟨hm1, hs1, hf1, hsv1⟩
        exact ih cur1 stack1 hm1 hs1 hf1 hsv1

/-- **Spec theorem for `rg::messages::escape_error`**

Certifies the **extracted patched iterative traversal** (`0052-rg-core-messages.patch`)
on an `ignore::Error` tree whose exact maximum live `Frame` stack satisfies
amortized heap growth `NativeGrowFitsIsize (errTreeMaxStack err) 64` and whose
embedded paths satisfy representability (`h_rep`) and control-branch growth
(`h_paths`), returning an error tree related to `err` by `escapeErrorTreeRel env`
(preserving tree shape, child order, and non-path payloads while transforming
every embedded `PathBuf` via `escapePathExpectedBytes`). Native call-stack
safety of the unpatched recursive Rust source additionally requires a native
thread-stack depth assumption outside this heap-vector bound.
Claim: `conditional` on `h_depth`, `h_rep`, `h_paths`, `h_path`
(`RgPathModel env`), `h_lossy` (`RgPathLossyModel env`), `h_pop`
(`VecPopModel`), and `h_ctrl` (`ReplaceControlsModel rgReplaceControls`). -/
@[step]
theorem escape_error_spec (env : RgEnv) (err : IgnoreErr)
    (h_depth : NativeGrowFitsIsize (errTreeMaxStack err) 64)
    (h_rep : ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_paths : errTreePathsFit env err)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls) :
    escape_error err ⦃ (result : IgnoreErr) =>
      escapeErrorTreeRel env err result ⦄ := by
  unfold escape_error
  have hB : errTreeMaxStack err ≤ Usize.max := nativeGrowFitsIsize_le_usize h_depth
  let emptyStack := alloc.vec.Vec.new messages.escape_error.Frame
  have hempty : emptyStack.val = [] := rfl
  exact escape_error_loop0_spec env (errTreeMaxStack err) hB h_rep h_path h_lossy h_pop h_ctrl
    (escapeErrorTreeRel env err) (errWeight err) err emptyStack
    (by simp [hempty, stackWeight])
    (by simp [hempty])
    h_paths
    (by simp only [hempty, List.length_nil, List.reverse_nil]; exact fun _ h => h)

private theorem vec_push_full_fail {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hfull : v.val.length = Usize.max) :
    alloc.vec.Vec.push v x = fail .maximumSizeExceeded := by
  unfold alloc.vec.Vec.push
  have h1 : ¬ (v.val.length + 1 ≤ U32.max) := by scalar_tac
  have h2 : ¬ (v.val.length + 1 ≤ Usize.max) := by scalar_tac
  simp [h1, h2]
private theorem vec_push_ok_eq {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlt : v.val.length < Usize.max) :
    ∃ v1 : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok v1 ∧ v1.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have hle : v.val.length + 1 ≤ Usize.max := by scalar_tac
  simp [hle]
private theorem escape_error_deep_overflow (k : Nat) :
    ∀ (stack : alloc.vec.Vec messages.escape_error.Frame),
      stack.val.length + k = Usize.max →
      messages.escape_error_loop0 (mkDeepDepthErr (k + 1)) stack = fail .maximumSizeExceeded := by
  induction k with
  | zero =>
    intro stack hlen
    unfold messages.escape_error_loop0
    rw [loop]
    unfold messages.escape_error_loop0.body mkDeepDepthErr
    dsimp only
    rw [vec_push_full_fail stack (.Depth 0#usize) (by scalar_tac), bind_fail, bind_fail]
  | succ k ih =>
    intro stack hlen
    unfold messages.escape_error_loop0
    rw [loop]
    unfold messages.escape_error_loop0.body
    have hmk : mkDeepDepthErr (k + 1 + 1) = .WithDepth 0#usize (mkDeepDepthErr (k + 1)) := rfl
    rw [hmk]
    dsimp only
    obtain ⟨s1, hs1_eq, hs1_val⟩ := vec_push_ok_eq stack (.Depth 0#usize) (by scalar_tac)
    rw [hs1_eq, bind_ok, bind_ok]
    exact ih s1 (by simp [hs1_val]; scalar_tac)

/-- **Extracted vector-limit failure companion for `rg::messages::escape_error`**

Accounts for inputs exceeding the extracted Aeneas `Vec<Frame>` length bound
(separate from native Rust allocation failure or unpatched call-stack
exhaustion): `mkDeepDepthErr (Usize.max + 1)` pushes `Usize.max` `Frame::Depth`
entries without invoking any path conversion, then fails on the `(Usize.max +
1)`-th push with the exact Aeneas error `Error.maximumSizeExceeded`.
Claim: `exact`. -/
theorem escape_error_stack_overflow_spec :
    escape_error (mkDeepDepthErr (Usize.max + 1)) = fail .maximumSizeExceeded := by
  unfold escape_error
  exact escape_error_deep_overflow Usize.max (alloc.vec.Vec.new messages.escape_error.Frame)
    (by
      have h : (alloc.vec.Vec.new messages.escape_error.Frame).val = [] := rfl
      simp [h])

/-- **Spec theorem for `rg::messages::stderr_error`**

When `stderr().is_terminal()` is true (`env.stderrIsTerm = true`), escapes all
embedded paths via the patched iterative `escape_error` traversal under its
live-frame and path-capacity bounds (delineated from unpatched native recursive
call-stack limits as in `escape_error_spec`); when stderr is not a terminal,
returns `err` unchanged without requiring traversal or growth bounds.
Claim: `conditional` on `h_depth`, `h_rep`, `h_paths`, `h_path`
(`RgPathModel env`), `h_lossy` (`RgPathLossyModel env`), `h_pop`
(`VecPopModel`), `h_ctrl` (`ReplaceControlsModel rgReplaceControls`), and
`h_fs` (`RgFsEnvSortModel env`). -/
@[step]
theorem stderr_error_spec (env : RgEnv) (err : IgnoreErr)
    (h_depth : env.stderrIsTerm = true →
      NativeGrowFitsIsize (errTreeMaxStack err) 64)
    (h_rep : env.stderrIsTerm = true → ∀ pb : FsPathBuf,
      (platformLossyBytes env.platform (env.pathBufBytes pb)).length ≤ Usize.max)
    (h_paths : env.stderrIsTerm = true → errTreePathsFit env err)
    (h_path : RgPathModel env)
    (h_lossy : RgPathLossyModel env)
    (h_pop : VecPopModel (@rgVecPop))
    (h_ctrl : ReplaceControlsModel rgReplaceControls)
    (h_fs : RgFsEnvSortModel env) :
    stderr_error err ⦃ (result : IgnoreErr) =>
      if env.stderrIsTerm then
        escapeErrorTreeRel env err result
      else
        result = err ⦄ := by
  unfold stderr_error
  apply WP.spec_bind h_fs.2.2.2.2.2.2.2
  intro s hs
  apply WP.spec_bind hs
  intro b hb
  rw [hb]
  cases ht : env.stderrIsTerm with
  | true =>
    simp only [↓reduceIte]
    exact escape_error_spec env err (h_depth ht) (h_rep ht) (h_paths ht) h_path h_lossy h_pop h_ctrl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl

end rg.messages
