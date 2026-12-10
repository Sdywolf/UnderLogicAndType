From ContextTyping Require Import Typing TypingRegular ContextSynthesis.
From CoreLang Require Import Sugar BasicTypingProps ErasedInference.
From Denotation Require Import Notation Context TypeEquivTermBase.
From ContextBasicDenotation Require Import StoreTyping BasicTypingFormula.
From ContextBase Require Import BaseTactics.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Inductive argument_binding := ordinary_argument | independent_argument.
Definition function_target kind :=
  match kind with ordinary_argument => CTArrow | independent_argument => CTWand end.
Definition argument_context kind Γ x A :=
  match kind with
  | ordinary_argument => CtxComma Γ (CtxBind x A)
  | independent_argument => CtxStar Γ (CtxBind x A)
  end.
Definition argument_name Γ A B body :=
  fresh_for (ctx_dom Γ ∪ fv_cty A ∪ fv_cty B ∪ fv_tm body).
Definition applied_term A body x := tapp_tm (tret (vlam (erase_ty A) body)) (vfvar x).

(** The fresh column ranges over every admissible argument world. The wand
    uses the same separating context as the native lambda rule. The bridge
    relates each original application to the opened body at every result.
    It makes no termination or totality assumption. *)
Definition application_certificate kind Γ A B body :=
  context_typing_wf ∅ Γ (tret (vlam (erase_ty A) body)) (function_target kind A B) /\
  let x := argument_name Γ A B body in
  forall m : WfWorldT, m ⊨ ctx_denote_under ∅ (argument_context kind Γ x A) ->
    tm_equiv_on m (applied_term A body x) (open_tm 0 (vfvar x) body).

Lemma application_certificate_intro kind Γ A B body :
  let x := argument_name Γ A B body in
  let G := argument_context kind Γ x A in
  context_typing_wf ∅ Γ (tret (vlam (erase_ty A) body)) (function_target kind A B) ->
  tm_has_type (erase_ctx G) (applied_term A body x) (erase_ty B) ->
  tm_has_type (erase_ctx G) (open_tm 0 (vfvar x) body) (erase_ty B) ->
  application_certificate kind Γ A B body.
Proof.
  intros x G wf app opened. split; [exact wf|]. cbv zeta. fold x G. intros m Hctx.
  pose proof (ctx_denote_under_basic_world ∅ G m Hctx) as Hb.
  pose proof (basic_typing_contains_fv_tm _ _ _ app) as Ha.
  pose proof (basic_typing_contains_fv_tm _ _ _ opened) as Ho.
  pose proof (ctx_erasure_under_erase_ctx_dom_subset ∅ G) as HG.
  assert (Harg : x ∈ fv_tm (applied_term A body x)).
  { unfold applied_term, tapp_tm. cbn [fv_tm fv_value value_shift]. set_solver. }
  apply tm_equiv_lam_app_body.
  - eapply basic_world_formula_wfworld_closed_on_atoms; [|exact Hb].
    rewrite atom_store_to_lvar_store_dom. unfold lvars_of_atoms. apply set_map_mono; [reflexivity|]. change (fv_tm (applied_term A body x) ∪ fv_tm (open_tm 0 (vfvar x) body) ⊆ dom (ctx_erasure_under ∅ G)). set_solver.
  - apply lc_lam_iff_body with (s := erase_ty A).
    apply lc_ret_iff_value, (context_typing_wf_lc_tm _ _ _ _ wf).
  - unfold x,argument_name. pose proof (fresh_for_not_in (ctx_dom Γ ∪ fv_cty A ∪ fv_cty B ∪ fv_tm body)). set_solver.
  - apply (basic_world_formula_atom_env_dom_subset _ _ Hb), HG, Ha, Harg.
Qed.

Definition certificate_application kind Γ A B body : option (application_certificate kind Γ A B body).
Proof.
  set (x := argument_name Γ A B body). set (G := argument_context kind Γ x A).
  destruct (context_wf_dec ∅ Γ) as [wf|]; [|exact None].
  destruct (type_wf_dec 0 (dom (erase_ctx Γ)) (function_target kind A B)) as [well|]; [|exact None].
  destruct (decide (erased_term 128 (erase_ctx Γ) [] (tret (vlam (erase_ty A) body)) =
    Some (erase_ty (function_target kind A B)))) as [Ef|]; [|exact None].
  destruct (decide (erased_term 128 (erase_ctx G) [] (applied_term A body x) = Some (erase_ty B))) as [Ea|]; [|exact None].
  destruct (decide (erased_term 128 (erase_ctx G) [] (open_tm 0 (vfvar x) body) = Some (erase_ty B))) as [Eb|]; [|exact None].
  apply Some, application_certificate_intro.
  - split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [exact well|].
    exact (proj2 (erased_inference_sound 128) _ _ _ Ef).
  - exact (proj2 (erased_inference_sound 128) _ _ _ Ea).
  - exact (proj2 (erased_inference_sound 128) _ _ _ Eb).
Defined.
