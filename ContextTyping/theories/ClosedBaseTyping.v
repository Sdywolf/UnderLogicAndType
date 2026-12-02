From ContextTyping Require Export PrimOpConcreteContext.
From CoreLang Require Import Sugar LocallyNamelessExtra.
From ContextTypeLanguage Require Import WF.
From ContextAlgebra Require Import ResourceInterface.
From ContextLogic Require Import FormulaSemantics FormulaConnectives.
From ContextQualifier Require Import Qualifier.
From ContextStore Require Import Store.
From CoreLang Require Import InstantiationProps StrongNormalization.
From ContextBasicDenotation Require Import Notation TermEval TermOpen TermTLet TermSyntax BasicTypingFormula RelevantEnv.
From Denotation Require Import TypeDenote TypeEquivCore ConstDenoteBase.

Definition output_qual (P : constant -> Prop) : type_qualifier :=
  tqual {[LVBound 0]} (fun s => exists c, P c /\ lso_store s !! LVBound 0 = Some (vconst c)).
Definition closed_base_type b P := precise_ty b (output_qual P).

Lemma output_type_wf b P D : basic_context_ty D (closed_base_type b P).
Proof.
  unfold basic_context_ty, closed_base_type, precise_ty, over_ty, under_ty.
  cbn [wf_context_ty_at erase_ty]. repeat split; try reflexivity;
    intros z Hz; change (z ∈ ({[LVBound 0]} : lvset)) in Hz;
    apply elem_of_singleton in Hz as ->; cbn; lia.
Qed.

Lemma instantiate_no_vars e σ (E : tm_lvars e = ∅) : lstore_instantiate_tm σ e = e.
Proof.
  rewrite <- (lstore_instantiate_tm_restrict_lvars e σ ∅) by (rewrite E; reflexivity).
  rewrite storeA_restrict_empty_set.
  replace (∅ : gmap logic_var value) with (lstore_lift_free (∅ : gmap atom value))
    by (unfold lstore_lift_free,atom_store_to_lvar_store; apply kmap_empty).
  rewrite lstore_instantiate_tm_no_bvars; [|apply lc_lstore_lift_free|].
  - rewrite lstore_free_part_lift_free,subst_map_tm_eq_msubst,msubst_empty. reflexivity.
  - rewrite lstore_free_part_lift_free. apply map_Forall_lookup_2. intros x v Hx.
    rewrite lookup_empty in Hx. discriminate.
Qed.

Lemma closed_base_denote Δ e b P (m : WfWorld (V:=value))
  (closed : tm_lvars e = ∅) (basic : tm_has_type ∅ e (TBase b))
  (total : must_terminating e)
  (results : forall v, steps e (tret v) <-> exists c, P c /\ v = vconst c) :
  res_models m (ty_denote Δ (closed_base_type b P) e).
Proof.
  assert (Eq : output_qual P = expr_result_qual e (LVBound 0)).
  { apply qual_ext.
    - change ({[LVBound 0]} = tm_lvars e ∪ {[LVBound 0]}). now rewrite closed,union_empty_l_L.
    - intros s t E. change ((exists c, P c /\ lso_store s !! LVBound 0 = Some (vconst c)) <->
          expr_result_at_store e (LVBound 0) (lso_store t)).
      unfold expr_result_at_store,expr_eval_in_store. rewrite E,closed,instantiate_no_vars by exact closed.
      split.
      + intros [c [Hp Hv]]. split; [set_solver|]. exists (vconst c); split; [exact Hv|apply results; eauto].
      + intros [_ [v [Hv Hr]]]. apply results in Hr as [c [Hp ->]]. eauto. }
  unfold closed_base_type,ty_denote. rewrite Eq. apply ty_denote_gas_precise_self_result_qual.
  apply ty_denote_gas_zero_of_guard_formula. rewrite <- Eq.
  assert (D : relevant_env (atom_env_to_lty_env Δ) (closed_base_type b P) e = ∅).
  { unfold relevant_env,relevant_lvars,closed_base_type,precise_ty,over_ty,under_ty,output_qual.
    cbn [context_ty_lvars context_ty_lvars_at qual_vars qual_lvars].
    rewrite lvars_at_depth_singleton_bound0_succ, closed, !union_empty_l_L.
    apply storeA_restrict_empty_set. }
  change (res_models m (ty_guard_formula (relevant_env (atom_env_to_lty_env Δ)
    (closed_base_type b P) e) (closed_base_type b P) e)). rewrite D.
  unfold ty_guard_formula. repeat rewrite res_models_and_iff. split.
  - apply context_ty_wf_formula_models_iff. rewrite dom_empty_L,lvars_fv_empty.
    split; [intros z Hz; set_solver|]. split; [set_solver|].
    pose proof (basic_context_ty_to_lvars ∅ _ (output_type_wf b P ∅)) as H.
    now rewrite lvars_of_atoms_empty in H.
  - split; [apply basic_world_formula_empty|]. split.
    + apply expr_basic_typing_formula_models_iff. rewrite dom_empty_L,lvars_fv_empty.
      split; [intros z Hz; set_solver|]. split; [set_solver|].
      exact (basic_tm_has_ltype_of_atom_env_typing ∅ e (TBase b) basic).
    + apply expr_total_atom_world_to_formula. split; [rewrite closed; set_solver|].
      intros σ _. now rewrite instantiate_no_vars by exact closed.
Qed.
