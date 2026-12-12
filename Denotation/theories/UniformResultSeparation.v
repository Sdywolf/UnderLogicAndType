From Denotation Require Import Notation TypeDenote TypeDenoteRegular TypeEquivCore
  TypeEquivFiberBaseCore ResultFirstOpen.
From ContextLogic Require Import FormulaNoninterference.
From ContextBase Require Import BaseTactics.

Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** A singleton output projection can be split off every other observed
    column. The key projection may contain arbitrarily many stores. *)
Lemma split_fixed_column (m : WfWorldT) (P : FormulaT) y v :
  m ⊨ P -> y ∈ world_dom (m : WorldT) ->
  (forall σ, (m : WorldT) σ -> σ !! y = Some v) ->
  m ⊨ FStar P (FBound y).
Proof.
  intros HP Hy Hlookup.
  set (s := ({[y := v]} : gmap atom value)).
  set (one := (exist _ (singleton_world s) (wf_singleton_world s) : WfWorldT)).
  assert (Hdom : dom s = {[y]}) by apply dom_singleton_L.
  assert (Hproj : res_restrict m {[y]} = one).
  { apply wfworld_eq_by_dom_stores.
    - rewrite res_restrict_dom. change (world_dom (m : WorldT) ∩ {[y]} = dom s).
      rewrite Hdom. set_solver.
    - intro t. change ((exists q, (m : WorldT) q /\ store_restrict q {[y]} = t) <-> t = s).
      assert (Eq : forall q, (m : WorldT) q -> store_restrict q {[y]} = s).
      { intros q Hq. rewrite <- (storeA_restrict_idemp_eq s {[y]} Hdom).
        apply restrict_singleton_lookup. rewrite Hlookup by exact Hq. symmetry. apply lookup_singleton_eq. }
      split.
      + intros [q [Hq <-]]. now apply Eq.
      + intros ->. destruct (world_wf m) as [[q Hq] _]. exists q. auto. }
  pose proof (singleton_projection_compat m {[y]} s Hdom Hproj) as Hc.
  destruct (res_product_comm_eq one m Hc) as [Hc' E].
  eapply res_models_star_intro with (m1 := m) (m2 := one) (Hc := Hc').
  - assert (Hprod : res_product m one Hc' = m).
    { transitivity (res_product one m Hc); [symmetry; exact E|].
      exact (res_product_singleton_projection_eq m {[y]} s Hc Hdom Hproj). }
    rewrite Hprod. reflexivity.
  - exact HP.
  - apply FBound_spec. change (y ∈ dom s). rewrite Hdom. set_solver.
Qed.

Lemma bound_columns_scoped (m : WfWorldT) (X : lvset) :
  lc_lvars X -> formula_scoped_in_world m (FOver (FAtom (qual_top_on X))) ->
  m ⊨ FOver (FAtom (qual_top_on X)).
Proof.
  intros Hlc Hscope. apply res_models_over_FAtom_intro_store_holds; [exact Hscope|].
  intros s Hs. exists Hlc. unfold formula_scoped_in_world in Hscope.
  rewrite formula_fv_over, formula_fv_atom, qual_vars_top_on in Hscope.
  assert (HX : lvars_fv X ⊆ dom s) by (rewrite (wfworld_store_dom m s Hs); exact Hscope).
  exists HX. exact I.
Qed.

(** Every completed result is fixed, independent of both inputs and choices.
    This sufficient rule imposes no restriction on the size of the key. *)
Theorem uniform_result_separates D X e v m :
  lc_lvars D -> lc_lvars X -> lc_tm e -> tm_lvars e ⊆ D ->
  formula_scoped_in_world m (result_separation_formula D X e) ->
  (forall σ w, tm_eval_in_store σ e w -> w = v) ->
  m ⊨ result_separation_formula D X e.
Proof.
  intros HD HX Hlc HeD Hscope Huniform.
  apply res_models_forall_rev_intro; [exact Hscope|].
  exists (lvars_fv D ∪ lvars_fv X ∪ fv_tm e).
  intros y Hy my Hdom Hrestrict.
  pose proof (formula_scoped_forall_open_res_le m my y _ Hscope
    (res_le_of_projection_eq _ _ Hrestrict) ltac:(rewrite Hdom; set_solver)) as Hopen.
  rewrite formula_open_impl in Hopen |- *.
  apply res_models_impl_intro; [exact Hopen|]. intro Hresult.
  rewrite formula_open_expr_result_formula_at_shift0 in Hresult
    by (first [assumption | now apply lvars_shift_from_lc | rewrite lvars_shift_from_fv; set_solver | set_solver]).
  rewrite (lvars_shift_from_lc_eq 0 _ HD) in Hresult.
  pose proof (formula_scoped_impl_r _ _ _ Hopen) as Hstar.
  rewrite formula_open_star, !formula_open_over, !formula_open_atom,
    !qual_open_atom_top_on in Hstar |- *.
  change (lvars_open 0 y {[LVBound 0]}) with (set_swap (LVBound 0) (LVFree y) {[LVBound 0]}) in Hstar |- *.
  rewrite set_swap_singleton, swap_l in Hstar |- *.
  assert (HX0 : lvars_lc_at 0 X).
  { now apply lvars_lc_at_zero_of_lc. }
  assert (HyX : y ∉ lvars_fv X) by (clear -Hy; set_solver).
  rewrite (lvars_open_shift_from_lc_at_fresh 0 y X HX0 HyX) in Hstar |- *.
  eapply split_fixed_column with (v := v).
  - apply bound_columns_scoped; [exact HX|]. exact (formula_scoped_star_l _ _ _ Hstar).
  - rewrite Hdom. set_solver.
  - intros σ Hσ. assert (HyD : LVFree y ∉ D).
    { intro Hin. apply lvars_fv_elem in Hin. set_solver. }
    destruct (expr_result_formula_at_models_elim D e y my HeD HyD Hresult σ Hσ)
      as [_ [w [Hlook Heval]]]. rewrite lstore_lift_free_lookup_free in Hlook.
    specialize (Huniform σ w Heval). now subst w.
Qed.
