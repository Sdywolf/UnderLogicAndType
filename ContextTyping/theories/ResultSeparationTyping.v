From ContextTyping Require Import Typing TypingRegular.
From Denotation Require Import Notation Context IndexedTypeLaws TypeDenote TypeDenoteRegular.
From ContextBasicDenotation Require Import BasicTypingFormula.

(** A client may forget separation evidence after a modular application. *)
Lemma result_separation_subtype Σ Γ X τ :
  wf_ctx_under Σ Γ ->
  wf_context_ty_at 0 (dom (erase_ctx Γ)) (CTResultSep X τ) ->
  sub_type_under Σ Γ (CTResultSep X τ) τ.
Proof.
  intros HΓ Hsep. pose proof (proj2 Hsep) as Hτ.
  split; [exact HΓ|]. split; [exact Hsep|]. split; [exact Hτ|]. split; [reflexivity|].
  intros e Hbasic m Hctx.
  pose proof (ctx_denote_under_basic_world Σ Γ m Hctx) as Hworld.
  pose proof (basic_world_formula_atom_env_dom_subset _ _ Hworld) as Hdom.
  assert (Hscope : dom (erase_ctx Γ) ⊆ world_dom (m : WorldT)).
  { etransitivity; [apply ctx_erasure_under_erase_ctx_dom_subset|exact Hdom]. }
  pose proof (basic_typing_contains_fv_tm _ _ _ Hbasic) as Hterm.
  pose proof (wf_context_ty_at_fv_subset _ _ _ Hsep) as Hsource.
  pose proof (wf_context_ty_at_fv_subset _ _ _ Hτ) as Htarget.
  apply res_models_impl_intro_scoped.
  - unfold formula_scoped_in_world, ty_denote. etransitivity; [apply ty_denote_gas_fv_subset|].
    set_solver.
  - unfold formula_scoped_in_world, ty_denote. etransitivity; [apply ty_denote_gas_fv_subset|].
    set_solver.
  - intro H. apply result_sep_denote_iff in H. exact (proj1 (proj2 H)).
Qed.

Lemma forget_result_separation Φ Σ Γ e X τ :
  has_context_type Φ Σ Γ e (CTResultSep X τ) -> has_context_type Φ Σ Γ e τ.
Proof.
  intro H. destruct (typing_wf_under _ _ _ _ _ H) as [HΓ [Hsep He]].
  eapply CT_Sub; [|exact H|].
  - split; [exact HΓ|]. split; [exact (proj2 Hsep)|exact He].
  - apply result_separation_subtype; assumption.
Qed.
