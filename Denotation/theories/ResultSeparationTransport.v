From Denotation Require Import Notation TypeDenote TypeDenoteRegular TypeEquivCore
  TypeEquivTermBase TypeEquivFiberBaseCore TypeEquivFiberBaseProjected ResultFirstOpen.

(** The key and result projection suffice to transfer separation, even if
    the two terms mention different intermediate variables. *)
Theorem result_separation_transport Σ X τ m src tgt :
  let T := CTResultSep X τ in
  typed_fiber_equiv_on Σ T m src tgt ->
  m ⊨ result_separation_formula (dom (relevant_env Σ T src)) X src ->
  m ⊨ result_separation_formula (dom (relevant_env Σ T tgt)) X tgt.
Proof.
  intros T He Hsrc.
  destruct (typed_fiber_equiv_term_lc _ _ _ _ _ He) as [Hlc_src Hlc_tgt].
  destruct (typed_fiber_equiv_result_projected _ _ _ _ _ He) as [_ Hproj].
  destruct He as [_ [Hzs Hzt]].
  pose proof (ty_denote_gas_zero_lc_relevant_env _ _ _ _ Hzs) as HDs.
  pose proof (ty_denote_gas_zero_lc_relevant_env _ _ _ _ Hzt) as HDt.
  pose proof (ty_denote_gas_scope_from_zero_any 1 Σ T tgt m Hzt) as Hscope.
  apply formula_scoped_and_r in Hscope. apply formula_scoped_and_r in Hscope.
  unfold result_separation_formula in *.
  destruct (res_models_forall_rev _ _ Hsrc) as [L Hsource].
  eapply res_models_forall_rev_intro; [exact Hscope|].
  exists (L ∪ world_dom (m : WorldT) ∪ fv_tm src ∪ fv_tm tgt ∪
    lvars_fv (context_ty_lvars T) ∪ lvars_fv (dom (relevant_env Σ T src)) ∪
    lvars_fv (dom (relevant_env Σ T tgt))).
  intros y Hy my Hdom Hrestrict.
  assert (Hopened := formula_scoped_forall_open_res_le m my y _ Hscope
    (res_le_of_projection_eq _ _ Hrestrict) ltac:(rewrite Hdom; set_solver)).
  rewrite formula_open_impl. eapply res_models_impl_intro; [exact Hopened|].
  intro Hrt.
  rewrite formula_open_expr_result_formula_at_shift0 in Hrt
    by (first [assumption | now apply lvars_shift_from_lc | rewrite lvars_shift_from_fv; set_solver | set_solver]).
  rewrite (lvars_shift_from_lc_eq 0 _ HDt),
    (ty_denote_gas_zero_relevant_env_dom_eq _ _ _ _ Hzt) in Hrt.
  destruct (Hproj y my ltac:(set_solver) Hdom Hrestrict Hrt)
    as [ms [Hds [Hrs [Hresult Hsame]]]].
  specialize (Hsource y ltac:(set_solver) ms Hds Hrs).
  rewrite formula_open_impl, formula_open_expr_result_formula_at_shift0 in Hsource
    by (first [assumption | now apply lvars_shift_from_lc | rewrite lvars_shift_from_fv; set_solver | set_solver]).
  rewrite (lvars_shift_from_lc_eq 0 _ HDs),
    (ty_denote_gas_zero_relevant_env_dom_eq _ _ _ _ Hzs) in Hsource.
  pose proof (res_models_impl_elim _ _ _ Hsource Hresult) as Hsep.
  eapply res_models_projection; [|exact Hsep].
  eapply res_restrict_eq_subset; [|exact Hsame].
  etransitivity; [apply formula_open_fv_subset|].
  rewrite formula_fv_star, !formula_fv_over, !formula_fv_atom,
    !qual_vars_top_on, lvars_shift_from_fv, lvars_fv_singleton_bound.
  unfold T, context_ty_lvars. cbn [context_ty_lvars_at].
  rewrite lvars_fv_union, lvars_fv_lvars_at_depth. set_solver.
Qed.
