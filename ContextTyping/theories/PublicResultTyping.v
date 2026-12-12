From Denotation Require Import Notation Context.
From ContextTyping Require Import Typing TypingRegular SymbolicResults.
From ContextBasicDenotation Require Import StoreTyping BasicTypingFormula TermEval.
From CoreLang Require Import BasicTypingProps.
From ContextBase Require Import BaseTactics.
Local Remove Hints store_lookup store_insert store_singleton store_empty : typeclass_instances.

(** Completed scalar NI compares each pair of runs in the same public
    fiber. Having no completed run is permitted in this judgment. *)
Definition completed_nat_agreement Γ e X :=
  context_typing_wf ∅ Γ e (CTDot X (CTPersist (CTOver TNat qual_top))) /\
  forall m : WfWorldT, m ⊨ ctx_denote_under ∅ Γ ->
    (forall s v, (m : WorldT) s -> tm_eval_in_store s e v -> exists n, v = vconst (cnat n)) /\
    forall s t u v, (m : WorldT) s -> (m : WorldT) t ->
      store_restrict s (lvars_fv X) = store_restrict t (lvars_fv X) ->
      tm_eval_in_store s e u -> tm_eval_in_store t e v -> u = v.

Lemma symbolic_public_agreement fuel Γ e X x :
  context_typing_wf ∅ Γ e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  erase_ctx Γ !! x = Some (TBase TNat) -> x ∈ lvars_fv X ->
  symbolic_result fuel e = Some (vfvar x) -> completed_nat_agreement Γ e X.
Proof.
  intros Hwf Htype Hkey E. split; [exact Hwf|]. intros m Hctx.
  pose proof (ctx_denote_under_basic_world ∅ Γ m Hctx) as Hworld.
  set (D := dom (ctx_erasure_under ∅ Γ)).
  assert (Hfv : fv_tm e ⊆ D).
  { etransitivity; [exact (context_typing_wf_fv_tm_subset _ _ _ _ Hwf)|].
    apply ctx_erasure_under_erase_ctx_dom_subset. }
  assert (Hxt : ctx_erasure_under ∅ Γ !! x = Some (TBase TNat)).
  { rewrite <- (erase_ctx_lookup_ctx_erasure_under_of_basic_ctx _ _ _ (proj1 Hwf));
      [exact Htype|apply elem_of_dom; eauto]. }
  assert (Hx : x ∈ D) by (apply elem_of_dom; eauto).
  assert (closed : wfworld_closed_on D m).
  { eapply basic_world_formula_wfworld_closed_on_atoms; [|exact Hworld].
    rewrite atom_store_to_lvar_store_dom. reflexivity. }
  pose proof (basic_world_formula_atom_env_dom_subset _ _ Hworld) as Hdom.
  apply basic_world_formula_models_iff in Hworld as [_ [_ Hstores]].
  assert (run : forall s v, (m : WorldT) s -> tm_eval_in_store s e v ->
      s !! x = Some v /\ value_has_type ∅ v (TBase TNat)).
  { intros s v Hs Hv.
    assert (Hbound : x ∈ dom s) by (rewrite (wfworld_store_dom m s Hs); exact (Hdom x Hx)).
    apply elem_of_dom in Hbound as [u Hu].
    pose proof (closed s Hs) as [HC HL].
    pose proof (symbolic_input_result fuel e x (store_restrict s D) u E
      (context_typing_wf_lc_tm _ _ _ _ Hwf) HC HL (storeA_restrict_lookup_some_2 _ _ _ _ Hu Hx) v) as exact_v.
    apply (proj2 (tm_eval_in_store_restrict_fv_subset s e v D Hfv)) in Hv.
    apply exact_v in Hv. subst u. split; [exact Hu|].
    assert (Hin : (res_lift_free m : LWorldT) (lstore_lift_free s)) by (exists s; auto).
    destruct Hstores as [_ Hstores]. specialize (Hstores _ Hin (LVFree x) (TBase TNat) v).
    apply Hstores; [now rewrite atom_store_to_lvar_store_lookup_free|now rewrite lstore_lift_free_lookup_free]. }
  split.
  - intros s v Hs Hv. apply basic_typing_nat_canonical_form, (proj2 (run s v Hs Hv)).
  - intros s t u v Hs Ht Hsame Hu Hv.
    pose proof (storeA_restrict_lookup_some_2 s (lvars_fv X) x u (proj1 (run s u Hs Hu)) Hkey) as Eu.
    pose proof (storeA_restrict_lookup_some_2 t (lvars_fv X) x v (proj1 (run t v Ht Hv)) Hkey) as Ev.
    rewrite Hsame in Eu. congruence.
Qed.
