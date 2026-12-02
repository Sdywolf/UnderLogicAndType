From ContextTyping Require Export ObservationContexts.
From Denotation Require Import Context.
From ContextAlgebra Require Import ResourceInterfaceFacts.
From ContextLogic Require Import FormulaConnectives.

Inductive binding (x : atom) (t : context_ty) : ctx -> Prop :=
| here : binding x t (CtxBind x t)
| left_binding l r : binding x t l -> binding x t (CtxComma l r)
| right_binding l r : binding x t r -> binding x t (CtxComma l r).

Lemma binding_model x t ctx0 env m :
  fv_cty t = ∅ -> binding x t ctx0 -> res_models m (ctx_denote_under env ctx0) ->
  res_models m (ctx_denote (CtxBind x t)).
Proof.
  intros Hclosed Hb. induction Hb in env |- *; intro Hctx.
  - rewrite ctx_denote_under_minimal in Hctx. cbn [ctx_fv] in Hctx.
    rewrite Hclosed, storeA_restrict_empty_set in Hctx. exact Hctx.
  - eapply IHHb,ctx_denote_under_comma_left; exact Hctx.
  - cbn [ctx_denote_under] in Hctx. apply res_models_and_iff in Hctx as [_ Hctx].
    apply res_models_and_iff in Hctx as [_ Hr]. eapply IHHb; exact Hr.
Qed.

Lemma read_binding Γ x t :
  basic_ctx ∅ Γ -> basic_context_ty ∅ t -> binding x t Γ ->
  erase_ctx Γ !! x = Some (erase_ty t) ->
  has_context_type concrete_Φ ∅ Γ (tret (vfvar x)) t.
Proof.
  intros Hctx Hty Hb Hlook.
  assert (Hfv : fv_cty t = ∅) by (pose proof (wf_context_ty_at_fv_subset _ _ _ Hty); set_solver).
  assert (Hsingle : wf_ctx_under ∅ (CtxBind x t)).
  { unfold wf_ctx_under. rewrite dom_empty_L. split; [set_solver|exact Hty]. }
  eapply CT_CtxSub with (Γ2 := CtxBind x t).
  - split; [unfold wf_ctx_under; now rewrite dom_empty_L|].
    split; [eapply wf_context_ty_at_mono_env; [|exact Hty]; set_solver|].
    apply TT_Ret,VT_FVar; exact Hlook.
  - apply CT_Var. split; [exact Hsingle|]. split.
    + eapply wf_context_ty_at_mono_env; [|exact Hty]; set_solver.
    + apply TT_Ret,VT_FVar, lookup_singleton_eq.
  - unfold ctx_sub_under. split; [unfold wf_ctx_under; now rewrite dom_empty_L|].
    split; [exact Hsingle|]. split.
    + intros y Hy. cbn [fv_tm fv_value] in Hy. rewrite Hfv in Hy.
      assert (y = x) as -> by set_solver.
      change (erase_ctx Γ !! x = ({[x := erase_ty t]} : gmap atom ty) !! x).
      transitivity (Some (erase_ty t)); [exact Hlook|symmetry; apply lookup_singleton_eq].
    + intros m Hm. exists m. split; [apply res_restrict_le|eapply binding_model; eauto].
Qed.

Fixpoint lookup_binding (Γ : ctx) (x : atom) : option context_ty :=
  match Γ with
  | CtxBind y τ => match decide (x = y) with left _ => Some τ | right _ => None end
  | CtxComma l r => match lookup_binding l x with Some τ => Some τ | None => lookup_binding r x end
  | _ => None
  end.
Lemma lookup_binding_sound Γ x τ : lookup_binding Γ x = Some τ -> binding x τ Γ.
Proof.
  induction Γ; cbn; try discriminate.
  - destruct decide; [intros E; inversion E; subst; constructor|discriminate].
  - destruct (lookup_binding Γ1 x) eqn:E; intros H; [apply left_binding,IHΓ1|apply right_binding,IHΓ2]; auto.
Qed.
