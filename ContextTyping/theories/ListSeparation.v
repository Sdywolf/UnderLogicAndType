From ContextTyping Require Export CompletedChecking.
From ContextTyping Require Import IntegerChecking IterationContracts PublicResultTyping.
From CoreLang Require Import ListEmission BitOperations PackedList IndexedList RegisterIteration NatIteration
 IntegerExpressions LocallyNamelessProps InstantiationProps Instantiation Sugar.
From ContextAlgebra Require Import ResourceInterfaceFacts.
From ContextStore Require Import StoreInterface.
From Denotation Require Import Notation Context ResultSeparation.
From ContextTypeLanguage Require Import Syntax.
From ContextBasicDenotation Require Import TermEval.
From ContextTyping Require Import ObservationTyping.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith.
Import ListNotations ListEmission.ListEmission PackedList.PackedList.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Definition cons_slot (head tail : value) := vlam TNat
  (tlete (tprim op_eq0 (vbvar 0)) (tmatch (vbvar 0) (tret head)
    (tlete (tprim op_minus1 (vbvar 1)) (tapp tail (vbvar 0))))).
Definition seed_slot input := cons_slot (vnat 0) (cons_slot input (list_reader [0])).
Definition observe_walk step seed count := tlete (tapp (iterate RegisterIteration.registers seed step) count)
  (tapp (vbvar 0) (vnat 0)).
Definition list_loop step input count := observe_walk step (seed_slot input) count.
Lemma walk_completed step seed n w : lc_value seed -> lc_value step ->
  (steps (observe_walk step seed (vnat n)) (tret w) <->
    exists s, iterates step seed n s /\ steps (tapp s (vnat 0)) (tret w)).
Proof.
  intros S F. unfold observe_walk. rewrite reduction_lete_iff.
  2: { exists ∅; intros x _. change (lc_tm (tapp (vfvar x) (vnat 0))); repeat constructor. }
  split; intros [u [U W]]; exists u; split; [apply (proj1 (iterate_completions _ _ _ _ _ S F) U)|exact W|apply (proj2 (iterate_completions _ _ _ _ _ S F) U)|exact W].
Qed.
Lemma loop_substitution (σ : env) step input count : fv_value step = ∅ ->
  msubst σ (list_loop step input count) = list_loop step (msubst σ input) (msubst σ count).
Proof.
  intros C. unfold list_loop,observe_walk. rewrite msubst_lete,!msubst_tapp,instantiate_iteration.
  rewrite (msubst_fresh σ step) by (change (dom σ ∩ fv_value step = ∅); rewrite C; set_solver).
  rewrite (msubst_fresh σ (vbvar 0)),(msubst_fresh σ (vnat 0)) by (change (dom σ ∩ ∅ = ∅); set_solver).
  assert (seed : msubst σ (seed_slot input) = seed_slot (msubst σ input)).
  { pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
    - reflexivity.
    - intros x v r Hfresh Hfold IH. rewrite !Hfold. exact (f_equal (value_subst x v) IH). }
  now rewrite seed.
Qed.

(** Replay one complete run on a different private input, matching the
    entire accumulated list at each step. Every cons uses the same left
    prefix witness, so all components come from one execution. *)
Lemma match_iteration p q f {full : FullDraw f} n out a b a' b' w :
  iterates (emit_step p q f) (state out a b) n w ->
  exists z i j i' j', w = state z i j /\
    iterates (emit_step p q f) (state out a' b') n (state z i' j').
Proof.
  intro R. induction R as [|n u v P IH S].
  - exists out,a,b,a',b'; split; [reflexivity|constructor].
  - destruct IH as [z [i [j [i' [j' [-> left]]]]]].
    pose proof (emit_outcomes p q f z i j (fun n => n) v (draw_uniform _ ) draw_scoped) as rule.
    apply (proj1 rule) in S as [head ->].
    exists (cons_code head z),(field_value p z i j),(field_value q z i j),(field_value p z i' j'),(field_value q z i' j').
    split; [reflexivity|]. econstructor; [exact left|].
    apply (proj2 (emit_outcomes p q f z i' j' (fun n => n) _ (draw_uniform _) draw_scoped)); eauto.
Qed.
Lemma match_walk p q f {full : FullDraw f} n a b w :
  steps (list_loop (emit_step p q f) (vnat a) (vnat n)) (tret w) ->
  (exists z, w = vnat z) /\ steps (list_loop (emit_step p q f) (vnat b) (vnat n)) (tret w).
Proof.
  unfold list_loop. change (seed_slot (vnat a)) with (state 0 a 0).
  change (seed_slot (vnat b)) with (state 0 b 0).
  rewrite !walk_completed by (apply list_reader_lc || now apply emit_scope,draw_scoped).
  intros [v [R V]]. destruct (match_iteration p q f n 0 a 0 b 0 v R) as [z [i [j [i' [j' [-> left]]]]]].
  apply (proj1 (read_list [z;i;j] 0 w)) in V. subst w. split; [exists z; reflexivity|].
  eexists; split; [exact left|apply (proj2 (read_list [z;i';j'] 0 _)); reflexivity].
Qed.
Theorem list_fiber_typing Γ p q f {full : FullDraw f} hi count L X :
  let e := list_loop (emit_step p q f) (vfvar hi) (vfvar count) in
  context_typing_wf ∅ Γ e (CTDot L (CTResultSep X (CTOver TNat qual_top))) ->
  fv_value (emit_step p q f) = ∅ ->
  integer_env (ctx_erasure_under ∅ Γ) -> hi ∈ dom (ctx_erasure_under ∅ Γ) -> count ∈ dom (ctx_erasure_under ∅ Γ) ->
  count ∈ lvars_fv L -> completed_fiber_separation Γ e L X.
Proof.
  intros e wf C G Hhi Hcount public. split; [exact wf|]. intros m W key fiber B.
  set (run := fun (r : atom -> Z) w => steps (list_loop (emit_step p q f) (int_value (r hi)) (int_value (r count))) (tret w)).
  assert (sem : forall s, (m : WorldT) s -> forall w, tm_eval_in_store s e w <-> run (read_integer s) w).
  {
    eapply (lift_integer_rows Γ e _ run wf G); [|exact W].
    intros σ r D closed local rows w. unfold e,run. rewrite loop_substitution by exact C.
    now rewrite !(msubst_fvar_lookup_closed _ _ _ closed (rows hi Hhi)),(msubst_fvar_lookup_closed _ _ _ closed (rows count Hcount)). }
  pose proof (res_fiber_from_projection_store_source m fiber (lvars_fv L) key) as member.
  split.
  - apply completed_separation_mix. intros a b u v [s [Hs [Hkey _]]] [t [Ht [_ Hv]]].
    exists s; split; [exact Hs|]. split; [exact Hkey|].
    apply (proj2 (sem s (member s B Hs) v)). apply (proj1 (sem t (member t B Ht) v)) in Hv.
    assert (E : read_integer s count = read_integer t count).
    { apply (read_integer_agrees s t (lvars_fv L)); [|exact public].
      transitivity key; [|symmetry]; eapply res_fiber_from_projection_store_restrict_input; eauto. }
    unfold run in *. rewrite E. exact (proj2 (match_walk p q f _ _ (encode_nat (read_integer s hi)) _ Hv)).
  - intros s v Hs Hv. apply (proj1 (sem s (member s B Hs) v)) in Hv.
    exact (proj1 (match_walk p q f _ _ 0 _ Hv)).
Qed.
#[export] Hint Extern 0 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTDot ?L (CTResultSep ?X _) =>
   let p := open_constr:(_ : field_expr) in let q := open_constr:(_ : field_expr) in
   let f := open_constr:(_ : value) in let h := open_constr:(_ : atom) in let n := open_constr:(_ : atom) in
   unify e (list_loop (emit_step p q f) (vfvar h) (vfvar n));
   let evidence := constr:(_ : FullDraw f) in
   apply verified_answer,CheckedCompletedFiber,(@list_fiber_typing G p q f evidence h n L X);
   [integer_typing_wf|reflexivity|numeric_environment|apply (bool_decide_unpack _); vm_compute; reflexivity
   |apply (bool_decide_unpack _); vm_compute; reflexivity|apply (bool_decide_unpack _); vm_compute; reflexivity]
   end) : typeclass_instances.
