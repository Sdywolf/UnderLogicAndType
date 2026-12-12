From ContextTyping Require Export QuantifiedChecking.
From CoreLang Require Import IntegerExpressions Sugar.
From ContextTypeLanguage Require Import Syntax.
From Denotation Require Import Context Notation.
From ContextStore Require Import StoreInterface.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith.
Import QuantifiedVC.QuantifiedVC.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** Existential projection onto declared support. Both copies refer to the
    same input in a unary refinement. Adding support alone confers no
    cross-row equality. The result occupies the native bound column zero. *)
Definition result_columns D : lvset := {[LVBound 0]} ∪ lvars_of_atoms D.
Definition symbolic_qual D F : type_qualifier := tqual (result_columns D)
  (fun row => exists r v, (forall x, x ∈ D ->
    (lso_store row : gmap logic_var value) !! LVFree x = Some (int_value (r x))) /\
    (lso_store row : gmap logic_var value) !! LVBound 0 = Some (int_value v) /\ holds (rows r r v v) F).
Definition result_map D (s : StoreT) v := <[LVBound 0 := v]> (atom_store_to_lvar_store (store_restrict s D) : gmap logic_var value).
Lemma result_map_dom D s v : D ⊆ dom s -> dom (result_map D s v) = result_columns D.
Proof. intro H. unfold result_map,result_columns. rewrite dom_insert_L,atom_store_to_lvar_store_dom,storeA_restrict_dom.
  f_equal. f_equal. change (dom (s : gmap atom value) ∩ D = D). change (D ⊆ dom (s : gmap atom value)) in H. set_solver. Qed.
Lemma result_map_free D s v x : x ∈ D -> result_map D s v !! LVFree x = s !! x.
Proof. intro inside. unfold result_map. rewrite lookup_insert_ne by discriminate.
  rewrite atom_store_to_lvar_store_lookup_free,storeA_restrict_lookup. now rewrite decide_True. Qed.
Lemma symbolic_row D s r z F :
  (forall x, x ∈ D -> s !! x = Some (int_value (r x))) -> holds (rows r r z z) F ->
  exists row, result_row_agrees (symbolic_qual D F) row s (int_value z) /\ qual_prop (symbolic_qual D F) row.
Proof.
  intros input Q. assert (Dsub : D ⊆ dom (s : gmap atom value)) by (intros x H; apply elem_of_dom; eauto).
  set (row := {| storeAO_store := result_map D s (int_value z); storeAO_dom := result_map_dom _ _ _ Dsub |}).
  exists row. assert (out : result_map D s (int_value z) !! LVBound 0 = Some (int_value z)) by apply lookup_insert_eq.
  split.
  - intros k K. change (k ∈ result_columns D) in K. unfold result_columns in K.
    apply elem_of_union in K as [K|K]; [apply elem_of_singleton in K as ->; exact out|].
    apply elem_of_map in K as [x [-> inside]]. apply result_map_free; exact inside.
  - exists r,z. split; [intros x K; change (result_map D s (int_value z) !! LVFree x = Some (int_value (r x))); now rewrite result_map_free,input|auto].
Qed.
Definition synthesized_choice Γ p := CTOver TNat (symbolic_qual (dom (ctx_erasure_under ∅ Γ)) (runs false false p)).
Lemma synth_choice_over Γ p :
  context_typing_wf ∅ Γ (choice_term p) (synthesized_choice Γ p) ->
  integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  completed_nat_over Γ (choice_term p) (symbolic_qual (dom (ctx_erasure_under ∅ Γ)) (runs false false p)).
Proof.
  intros wf G S. split; [exact wf|]. intros m W s w Hs R.
  apply (proj1 (choice_world_results Γ p _ wf G S m W s Hs w)) in R. destruct (choice_is_integer _ _ _ R) as [z ->].
  split; [eexists; reflexivity|]. apply (symbolic_row _ _ (read_integer s)).
  - exact (integer_input_lookup _ _ W G s Hs).
  - apply (proj2 (runs_correct (rows (read_integer s) (read_integer s) z z) false false p)); exact R.
Qed.
(** Reflexive use and implication-based weakening retain the same support
    row. There is no need to decide equality of arbitrary native predicates. *)
Lemma symbolic_entailment D F G : valid (Implies F G) -> forall row,
  qual_prop (symbolic_qual D F) row -> qual_prop (symbolic_qual D G) row.
Proof. intros V row [r [z [H [K F1]]]]. exists r,z. split; [exact H|]. split; [exact K|apply (V (rows r r z z)); exact F1]. Qed.
Lemma subtype_completed_over Γ e D F G :
  context_typing_wf ∅ Γ e (CTOver TNat (symbolic_qual D G)) ->
  completed_nat_over Γ e (symbolic_qual D F) -> valid (Implies F G) ->
  completed_nat_over Γ e (symbolic_qual D G).
Proof.
  intros wf [_ derive] entail. split; [exact wf|]. intros m W s w Hs R.
  destruct (derive _ W _ _ Hs R) as [numeric [row [matches good]]]; split; [exact numeric|].
  exists row; split; [exact matches|apply (symbolic_entailment _ _ _ entail row good)].
Qed.
Lemma check_choice_qual Γ p G :
  let D := dom (ctx_erasure_under ∅ Γ) in
  context_typing_wf ∅ Γ (choice_term p) (CTOver TNat (symbolic_qual D G)) ->
  integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped D p ->
  valid (Implies (runs false false p) G) -> completed_nat_over Γ (choice_term p) (symbolic_qual D G).
Proof.
  intros D wf env_ok scope implication. assert (infer_wf : context_typing_wf ∅ Γ (choice_term p) (synthesized_choice Γ p)) by exact wf.
  exact (subtype_completed_over Γ _ D _ G wf (synth_choice_over _ _ infer_wf env_ok scope) implication).
Qed.
#[export] Hint Extern 1 (ModeChecking CompletedExecutions ?Γ ?e ?T) =>
  (lazymatch eval hnf in T with CTOver TNat (symbolic_qual _ ?F) =>
   let p := open_constr:(_ : integer_choice) in unify e (choice_term p);
   apply verified_answer,CheckedCompletedOver,(check_choice_qual Γ p F);
   [integer_typing_wf|numeric_environment|choice_scope|lazymatch goal with |- valid ?f => checked_certificate f end] end) : typeclass_instances.
