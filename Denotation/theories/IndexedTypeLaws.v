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

Lemma dot_denote_iff n Σ X τ e m :
  m ⊨ ty_denote_gas (S n) Σ (CTDot X τ) e <->
    m ⊨ ty_denote_gas 0 Σ (CTDot X τ) e /\
    lc_lvars X /\ X ⊆ lvars_of_atoms (world_dom (m : WorldT)) /\
    (forall σ mfib, res_fiber_from_projection m (lvars_fv X) σ mfib ->
      mfib ⊨ formula_msubst_store σ (ty_denote_gas n Σ τ e)).
Proof.
  cbn [ty_denote_gas]. rewrite !res_models_and_iff, res_models_FFibVars_iff.
  split.
  - intros [Hg [Hscope [Hlc Hall]]]. split; [auto using res_models_true|].
    split; [exact Hlc|]. split; [|exact Hall].
    unfold formula_scoped_in_world in Hscope. rewrite formula_fv_fibvars in Hscope.
    intros z Hz. destruct z as [k|a].
    + exfalso. exact (Hlc _ Hz).
    + apply elem_of_map. exists a. split; [reflexivity|].
      apply Hscope, elem_of_union_l, lvars_fv_elem, Hz.
  - intros [[Hg _] [Hlc [HX Hall]]]. split; [exact Hg|].
    split; [|auto].
    pose proof (ty_denote_gas_scope_from_zero_any (S n) Σ (CTDot X τ) e m
      (ty_denote_gas_zero_of_guard _ _ _ _ Hg)) as Hscope.
    exact (formula_scoped_and_r _ _ _ Hscope).
Qed.

Lemma dot_empty_denote_iff n Σ τ e m :
  m ⊨ ty_denote_gas (S n) Σ (CTDot ∅ τ) e <->
    m ⊨ ty_denote_gas 0 Σ (CTDot ∅ τ) e /\ m ⊨ ty_denote_gas n Σ τ e.
Proof.
  cbn [ty_denote_gas]. rewrite !res_models_and_iff.
  intuition eauto using res_models_true, res_models_fibvars_empty_intro,
    res_models_fibvars_empty_elim.
Qed.

(** Covariance of Dot needs entailment after substituting the fixed
    projection. The inner obligations may be discharged independently on
    each nonempty input fiber. *)
Lemma dot_fiber_transport n Σ X A B src tgt m :
  m ⊨ ty_denote_gas 0 Σ (CTDot X B) tgt ->
  (forall σ mfib, res_fiber_from_projection m (lvars_fv X) σ mfib ->
     mfib ⊨ formula_msubst_store σ (ty_denote_gas n Σ A src) ->
     mfib ⊨ formula_msubst_store σ (ty_denote_gas n Σ B tgt)) ->
  m ⊨ ty_denote_gas (S n) Σ (CTDot X A) src ->
  m ⊨ ty_denote_gas (S n) Σ (CTDot X B) tgt.
Proof.
  intros Hg transport. rewrite !dot_denote_iff.
  intros [_ [Hlc [HX Hall]]]. split; [exact Hg|]. split; [exact Hlc|]. split; [exact HX|].
  intros σ mfib Hfiber. apply transport; [exact Hfiber|now apply Hall].
Qed.

(** The residual obligation for transporting Dot over an operational
    equivalence. The two outer guards already account for their respective
    term supports. Only the input-fiber interpretation of the inner type
    remains to be transported. *)
Lemma dot_congruence_on_fibers n Σ X τ src tgt m :
  m ⊨ ty_denote_gas 0 Σ (CTDot X τ) src ->
  m ⊨ ty_denote_gas 0 Σ (CTDot X τ) tgt ->
  (forall σ mfib, res_fiber_from_projection m (lvars_fv X) σ mfib ->
    (mfib ⊨ formula_msubst_store σ (ty_denote_gas n Σ τ src) <->
     mfib ⊨ formula_msubst_store σ (ty_denote_gas n Σ τ tgt))) ->
  (m ⊨ ty_denote_gas (S n) Σ (CTDot X τ) src <->
   m ⊨ ty_denote_gas (S n) Σ (CTDot X τ) tgt).
Proof.
  intros Hsrc Htgt Hfiber. split; apply dot_fiber_transport; try assumption.
  - intros σ mfib Hproj. exact (proj1 (Hfiber σ mfib Hproj)).
  - intros σ mfib Hproj. exact (proj2 (Hfiber σ mfib Hproj)).
Qed.
