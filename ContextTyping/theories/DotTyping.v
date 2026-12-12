From ContextTyping Require Import Typing TypingRegular SoundnessLam.
From Denotation Require Import Notation Context IndexedTypeLaws TypeDenote TypeDenoteRegular
  TypeEquivCore TypeEquiv.
From ContextBasicDenotation Require Import BasicTypingFormula.

(** The empty projection has one fiber. Its outer guard follows from the
    static typing judgment and the totality already required by the inner type. *)
Lemma empty_dot_subtype Σ Γ τ :
  wf_ctx_under Σ Γ -> wf_context_ty_at 0 (dom (erase_ctx Γ)) τ ->
  sub_type_under Σ Γ τ (CTDot ∅ τ).
Proof.
  intros HΓ Hτ.
  assert (Hdot : wf_context_ty_at 0 (dom (erase_ctx Γ)) (CTDot ∅ τ)).
  { split; [intros z Hz; set_solver|exact Hτ]. }
  split; [exact HΓ|]. split; [exact Hτ|]. split; [exact Hdot|]. split; [reflexivity|].
  intros e He m Hctx.
  pose proof (basic_world_formula_atom_env_dom_subset _ _
    (ctx_denote_under_basic_world Σ Γ m Hctx)) as Hdom.
  assert (Hscope : dom (erase_ctx Γ) ⊆ world_dom (m : WorldT)).
  { etransitivity; [apply ctx_erasure_under_erase_ctx_dom_subset|exact Hdom]. }
  pose proof (basic_typing_contains_fv_tm _ _ _ He).
  pose proof (wf_context_ty_at_fv_subset _ _ _ Hτ).
  pose proof (wf_context_ty_at_fv_subset _ _ _ Hdot).
  apply res_models_impl_intro_scoped.
  1,2: unfold formula_scoped_in_world, ty_denote;
    etransitivity; [apply ty_denote_gas_fv_subset|set_solver].
  intro Hinner. apply dot_empty_denote_iff. split; [|exact Hinner].
  apply ty_denote_gas_zero_of_guard_formula, ty_guard_relevant_of_static_full_total.
  - eapply (context_typing_wf_denot_static_guard_full Σ Γ); [|exact Hctx].
    split; [exact HΓ|]. split; assumption.
  - eapply ty_guard_formula_total, ty_denote_gas_guard_formula. exact Hinner.
Qed.

Lemma introduce_empty_dot Φ Σ Γ e τ :
  has_context_type Φ Σ Γ e τ -> has_context_type Φ Σ Γ e (CTDot ∅ τ).
Proof.
  intro H. destruct (typing_wf_under _ _ _ _ _ H) as [HΓ [Hτ He]].
  eapply CT_Sub; [|exact H|now apply empty_dot_subtype].
  split; [exact HΓ|]. split; [split; [intros z Hz; set_solver|exact Hτ]|exact He].
Qed.
