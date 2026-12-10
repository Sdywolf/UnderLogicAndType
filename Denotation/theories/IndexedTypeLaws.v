From Denotation Require Import Notation TypeDenote TypeEquivCore TypeEquivFiberBaseCore.

(** Erasure allows projecting the outer guard onto the inner type. This
    applies independently of which relational obligation is to be checked. *)
Lemma indexed_inner_guard Σ op X τ e (m : WfWorldT) :
  m ⊨ ty_denote_gas 0 Σ (CTIndexed op X τ) e ->
  m ⊨ ty_denote_gas 0 Σ τ e.
Proof.
  intro H. eapply ty_denote_gas_zero_project_context with (τbig := CTIndexed op X τ).
  - cbn [context_ty_lvars context_ty_lvars_at]. set_solver.
  - reflexivity.
  - exact (ty_denote_gas_zero_shape_ok _ _ _ _ H).
  - exact H.
Qed.

Lemma result_sep_denote_iff n Σ X τ e m :
  m ⊨ ty_denote_gas (S n) Σ (CTResultSep X τ) e <->
    m ⊨ ty_denote_gas 0 Σ (CTResultSep X τ) e /\
    m ⊨ ty_denote_gas n Σ τ e /\
    m ⊨ result_separation_formula (dom (relevant_env Σ (CTResultSep X τ) e)) X e.
Proof.
  cbn [ty_denote_gas]. repeat rewrite res_models_and_iff.
  split; intros H; intuition auto using res_models_true.
Qed.
