From ContextTyping Require Import ProgramInference.
From Denotation Require Import Context.
From ContextAlgebra Require Import ResourceInterfaceFacts.
From ContextLogic Require Import FormulaConnectives.

Module ServiceTyping.

Definition arg := CTOver TNat qual_top.
Definition result := low_context_ty TBool.
Definition callback := CTArrow arg result.
Definition service_ctx := CtxComma (CtxComma
  (CtxBind 1%positive callback) (CtxBind 2%positive callback))
  (CtxComma (CtxBind 3%positive arg) (CtxBind 4%positive arg)).
Definition use_callback f h := tapp (vfvar f) (vfvar h).
Definition body := tlete (use_callback 1%positive 3%positive) (use_callback 2%positive 4%positive).
Local Ltac wf_types :=
  cbn [basic_context_ty wf_context_ty_at callback arg result low_context_ty];
  repeat split; apply qual_top_lvars_wf_at; lia.
Lemma ctx_wf : basic_ctx ∅ service_ctx.
Proof. unfold service_ctx. cbn [basic_ctx ctx_dom]. repeat split; try wf_types; set_solver. Qed.
Lemma extend_wf x : x ∉ ctx_dom service_ctx ->
  basic_ctx ∅ (CtxComma service_ctx (CtxBind x result)).
Proof. intro H. cbn [basic_ctx]. split; [apply ctx_wf|]. split.
  - split; [set_solver|wf_types].
  - cbn [ctx_dom]; set_solver.
Qed.

Lemma apply_callback Γ f h :
  basic_ctx ∅ Γ -> f <> h -> binding f callback Γ -> binding h arg Γ ->
  erase_ctx Γ !! f = Some (erase_ty callback) ->
  erase_ctx Γ !! h = Some (erase_ty arg) ->
  has_context_type concrete_Φ ∅ Γ (use_callback f h) result.
Proof.
  intros Hctx Hne Bf Bh Lf Lh.
  assert (W : wf_context_ty_at 0 ∅ result) by wf_types.
  assert (F : fv_cty result = ∅) by (pose proof (wf_context_ty_at_fv_subset _ _ _ W); set_solver).
  assert (E : cty_open 0 h result = result).
  { apply (cty_open_above_lc_fresh 0); [lia|eapply wf_context_ty_at_lc; exact W|rewrite F; set_solver]. }
  unfold use_callback. rewrite <- E. apply (CT_AppFun concrete_Φ ∅ Γ arg result (vfvar f) h).
  - change (context_typing_wf ∅ Γ (tapp (vfvar f) (vfvar h)) (cty_open 0 h result)).
    rewrite E. split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [wf_types|].
    eapply TT_App with (s1 := TBase TNat); apply VT_FVar; [exact Lf|exact Lh].
  - cbn [fv_value]. unfold arg. rewrite top_over_no_free_vars,F. set_solver.
  - eapply read_binding; [exact Hctx|wf_types|exact Bf|exact Lf].
  - eapply read_binding; [exact Hctx|wf_types|exact Bh|exact Lh].
Qed.

Theorem pure_body_context_type : has_context_type concrete_Φ ∅ service_ctx body result.
Proof.
  unfold body. apply CT_Let with (τ1 := result) (L := ctx_dom service_ctx).
  - split; [unfold wf_ctx_under; rewrite dom_empty_L; apply ctx_wf|].
    split; [wf_types|]. eapply TT_Let with (T1 := TBase TBool) (L := ctx_dom service_ctx).
    + eapply TT_App with (s1 := TBase TNat); apply VT_FVar; reflexivity.
    + intros x Hfresh. change (tm_has_type (<[x := TBase TBool]> (erase_ctx service_ctx))
        (use_callback 2%positive 4%positive) (TBase TBool)).
      assert (Hx : x <> 2%positive /\ x <> 4%positive).
      { unfold service_ctx in Hfresh. cbn [ctx_dom] in Hfresh. set_solver. }
      eapply TT_App with (s1 := TBase TNat); apply VT_FVar.
      * transitivity (erase_ctx service_ctx !! 2%positive); [apply lookup_insert_ne; tauto|reflexivity].
      * transitivity (erase_ctx service_ctx !! 4%positive); [apply lookup_insert_ne; tauto|reflexivity].
  - apply apply_callback; [apply ctx_wf|discriminate|unfold service_ctx; eauto using binding|
      unfold service_ctx; eauto using binding|reflexivity|reflexivity].
  - intros x Hx. change (has_context_type concrete_Φ ∅ (CtxComma service_ctx (CtxBind x result))
       (use_callback 2%positive 4%positive) result).
    apply apply_callback; [now apply extend_wf|discriminate|unfold service_ctx; eauto using binding|
      unfold service_ctx; eauto using binding| |].
    all: cbn [erase_ctx]; apply lookup_union_Some_l; reflexivity.
Qed.
Example pure_body_inferred : infer_context_type service_ctx body = Some result.
Proof. reflexivity. Qed.
Theorem pure_body_inferred_typing : has_context_type concrete_Φ ∅ service_ctx body result.
Proof. apply (infer_context_type_sound service_ctx body). exact pure_body_inferred. Qed.

Lemma pure_sequence_results first second v (H : lc_tm second) :
  steps (tlete first second) (tret v) <->
  (exists w, steps first (tret w)) /\ steps second (tret v).
Proof. rewrite reduction_lete_iff by (now apply lc_implies_body_tm).
  setoid_rewrite (open_rec_lc_tm second H 0). firstorder. Qed.

Definition nat_to_nat := TArrow (TBase TNat) (TBase TNat).
Example higher_order_identity_inferred :
  infer_context_type CtxEmpty (tret (vlam nat_to_nat (tret (vbvar 0)))) =
    Some (CTArrow (lift_ty nat_to_nat) (lift_ty nat_to_nat)).
Proof. reflexivity. Qed.
Example higher_order_apply_inferred :
  infer_context_type CtxEmpty
    (tret (vlam nat_to_nat (tret (vlam (TBase TNat) (tapp (vbvar 1) (vbvar 0)))))) =
    Some (CTArrow (lift_ty nat_to_nat) (lift_ty nat_to_nat)).
Proof. reflexivity. Qed.

(** The expected domain is available in the body of an introduced lambda. *)
Definition identity_at_nat := tret (vlam (TBase TNat) (tret (vbvar 0))).
Example identity_default :
  infer_context_type CtxEmpty identity_at_nat = Some (CTArrow arg arg).
Proof. reflexivity. Qed.
Example identity_checked_at_refinement :
  let A := const_precise_ty (cnat 7) in
  check_context_type CtxEmpty identity_at_nat (CTArrow A A) = true.
Proof. reflexivity. Qed.
Example identity_rejects_other_result :
  check_context_type CtxEmpty identity_at_nat
    (CTArrow (const_precise_ty (cnat 7)) (const_precise_ty (cnat 8))) = false.
Proof. reflexivity. Qed.

Lemma identity_checks_closed_contract (A : context_ty)
    (HA : basic_context_ty ∅ A) (Harrow : basic_context_ty ∅ (CTArrow A A)) :
  check_context_type CtxEmpty (tret (vlam (erase_ty A) (tret (vbvar 0))))
    (CTArrow A A) = true.
Proof. reflexivity. Qed.
End ServiceTyping.
