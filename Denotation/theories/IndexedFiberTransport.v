From Denotation Require Import Notation TypeDenote TypeEquivCore TypeEquivTermBase
  TypeEquivFiberBaseCore TypeEquivFiberBaseProjected.
From ContextLogic Require Import FormulaConnectives FormulaSyntaxRegular.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** Restrict an exchange witness at a larger key to a smaller observation. *)
Lemma restrict_equal_on_subset (s t : gmap atom value) (A B : aset) :
  B ⊆ A -> store_restrict s A = store_restrict t A ->
  store_restrict s B = store_restrict t B.
Proof.
  intros Hsub E. pose proof (f_equal (fun u => store_restrict u B) E) as Esub.
  cbn in Esub. rewrite !storeA_restrict_restrict in Esub.
  replace (A ∩ B) with B in Esub by set_solver. exact Esub.
Qed.

Lemma fiber_result_localize m mf X k A Y src tgt :
  res_fiber_from_projection m X k mf -> X ⊆ A -> Y ⊆ A ->
  (forall a v, tm_fiber_result_on m A src a v -> tm_fiber_result_on m A tgt a v) ->
  forall b v, tm_fiber_result_on mf Y src b v -> tm_fiber_result_on mf Y tgt b v.
Proof.
  intros Hfiber HXA HYA Hmatch b v [s [Hsf [Hb Hrun]]].
  pose proof (res_fiber_from_projection_store_source _ _ _ _ _ Hfiber Hsf) as Hsm.
  pose proof (res_fiber_from_projection_store_restrict _ _ _ _ _ Hfiber Hsf) as Hsk.
  destruct (Hmatch (store_restrict s A) v ltac:(exists s; auto))
    as [t [Htm [Hta Htrun]]].
  exists t. split.
  - destruct Hfiber as [Hkey E]. destruct mf as [w Hw]. change (w = rawA_fiber (m : WorldT) k) in E. change (w t). rewrite E.
    split; [exact Htm|]. transitivity (store_restrict s (dom k)); [|exact Hsk].
    apply restrict_equal_on_subset with A; [|exact Hta].
    pose proof (wfworld_store_dom (res_restrict m X) k Hkey) as Hdom.
    rewrite Hdom, res_restrict_dom. set_solver.
  - split; [|exact Htrun]. rewrite <- Hb. apply restrict_equal_on_subset with A; assumption.
Qed.

Theorem tm_fiber_equiv_localize m mf X k A Y src tgt :
  res_fiber_from_projection m X k mf -> X ⊆ A -> Y ⊆ A ->
  tm_fiber_equiv_on m A src tgt -> tm_fiber_equiv_on mf Y src tgt.
Proof.
  intros Hf HX HY HE b _ v. split; apply (fiber_result_localize _ _ _ _ A _ _ _ Hf HX HY).
  - intros a w Hr. assert (Ha : (res_restrict m A : WorldT) a).
    { destruct Hr as [s [Hs [Ha _]]]. exists s; auto. } exact (proj1 (HE a Ha w) Hr).
  - intros a w Hr. assert (Ha : (res_restrict m A : WorldT) a).
    { destruct Hr as [s [Hs [Ha _]]]. exists s; auto. } exact (proj2 (HE a Ha w) Hr).
Qed.

Lemma lift_free_agree_on (s t : gmap atom value) D :
  (forall x, x ∈ lvars_fv D -> s !! x = t !! x) ->
  forall z, z ∈ D -> lstore_lift_free s !! z = lstore_lift_free t !! z.
Proof.
  intros H [k|a] Hz.
  - now rewrite !lstore_lift_free_lookup_bound.
  - rewrite !lstore_lift_free_lookup_free. apply H, lvars_fv_elem, Hz.
Qed.

Lemma difference_agree_on (D : lvset) (s t : gmap logic_var value) :
  (forall a, a ∈ D -> s !! a = t !! a) -> D ∖ dom s = D ∖ dom t.
Proof.
  intros H. apply set_eq. intro a. rewrite !elem_of_difference.
  destruct (decide (a ∈ D)) as [Ha|Ha]; [|tauto].
  rewrite !not_elem_of_dom, (H _ Ha). reflexivity.
Qed.

Lemma subst_qual_agree_on (s t : gmap atom value) (q : type_qualifier) :
  (forall x, x ∈ lvars_fv (qual_vars q) -> s !! x = t !! x) ->
  qual_msubst_store s q = qual_msubst_store t q.
Proof.
  destruct q as [D P]. intro H.
  pose proof (lift_free_agree_on _ _ D H) as Hagree. apply qual_ext.
  - apply difference_agree_on. exact Hagree.
  - intros a b Hab. change (P (lstore_on_mlsubst_back D (lstore_lift_free s) a) <->
      P (lstore_on_mlsubst_back D (lstore_lift_free t) b)).
    enough (lstore_on_mlsubst_back D (lstore_lift_free s) a =
      lstore_on_mlsubst_back D (lstore_lift_free t) b) as -> by reflexivity.
    apply lstore_on_ext.
    change ((@union (gmap logic_var value) _ (lso_store a) (store_restrict (lstore_lift_free s) D)) =
      (@union (gmap logic_var value) _ (lso_store b) (store_restrict (lstore_lift_free t) D))).
    rewrite Hab. f_equal. apply storeA_map_eq. intro z.
    rewrite !storeA_restrict_lookup. destruct decide; auto.
Qed.

Lemma subst_formula_agree_on (s t : gmap atom value) (φ : FormulaT) :
  (forall x, x ∈ formula_fv φ -> s !! x = t !! x) ->
  formula_msubst_store s φ = formula_msubst_store t φ.
Proof.
  induction φ; intro H; cbn [formula_msubst_store formula_mlsubst]; f_equal;
    rewrite ?formula_fv_atom, ?formula_fv_and, ?formula_fv_or, ?formula_fv_impl,
      ?formula_fv_star, ?formula_fv_fbwand, ?formula_fv_plus, ?formula_fv_forall,
      ?formula_fv_fibvars, ?formula_lvars_at_fv in H.
  all: try solve [apply subst_qual_agree_on; exact H].
  all: try solve [apply difference_agree_on, lift_free_agree_on; intros; apply H; set_solver].
  all: first [apply IHφ | apply IHφ1 | apply IHφ2]; intros x Hx; apply H; set_solver.
Qed.

Definition fixed_projection (m : WfWorldT) (k : gmap atom value) :=
  forall s, (m : WorldT) s -> store_restrict s (dom k) = k.

Lemma fixed_projection_restrict m k X :
  fixed_projection m k -> fixed_projection m (store_restrict k X).
Proof.
  intros H s Hs. rewrite storeA_restrict_dom.
  rewrite <- storeA_restrict_restrict, H by exact Hs. reflexivity.
Qed.

Lemma fixed_projection_extension m n k :
  m ⊑ n -> fixed_projection m k -> dom k ⊆ world_dom (m : WorldT) ->
  fixed_projection n k.
Proof.
  intros Hle Hfixed Hdom s Hs.
  assert (Hp : (res_restrict n (world_dom (m : WorldT)) : WorldT)
    (store_restrict s (world_dom (m : WorldT)))) by (exists s; auto).
  rewrite (res_restrict_eq_of_le _ _ Hle) in Hp.
  specialize (Hfixed _ Hp). rewrite storeA_restrict_restrict in Hfixed.
  replace (world_dom (m : WorldT) ∩ dom k) with (dom k) in Hfixed by set_solver.
  exact Hfixed.
Qed.

Lemma fixed_fiber_formula m k D (p : FormulaT) :
  fixed_projection m k ->
  (forall x, x ∈ formula_fv p -> x ∈ dom k -> x ∈ lvars_fv D) ->
  (m ⊨ formula_msubst_store k (FFibVars D p) <-> m ⊨ FFibVars D p).
Proof.
  intros Hfixed Hsupport.
  replace (formula_msubst_store k (FFibVars D p))
    with (formula_msubst_store (store_restrict k (lvars_fv D)) (FFibVars D p)).
  - symmetry. apply res_models_fibvars_msubst_store_fixed.
    + change (dom (store_restrict k (lvars_fv D) : gmap atom value) ⊆ lvars_fv D). rewrite storeA_restrict_dom. set_solver.
    + now apply fixed_projection_restrict.
  - apply subst_formula_agree_on. intros x Hx. rewrite formula_fv_fibvars in Hx.
    rewrite storeA_restrict_lookup. destruct decide as [Hin|Hout]; [reflexivity|].
    symmetry. apply not_elem_of_dom. intro Hk. apply Hout, Hsupport; [set_solver|exact Hk].
Qed.

Lemma fixed_guard_formula Σ τ e m k :
  fixed_projection m k ->
  (m ⊨ formula_msubst_store k (ty_guard_formula Σ τ e) <->
   m ⊨ ty_guard_formula Σ τ e).
Proof.
  intro H. assert (atom_fixed : forall (q : type_qualifier),
    m ⊨ formula_mlsubst (lstore_lift_free k) (FFiberAtom q) <-> m ⊨ FFiberAtom q).
  { intro q. apply fixed_fiber_formula; [exact H|]. rewrite formula_fv_atom; auto. }
  unfold ty_guard_formula.
  cbn [formula_msubst_store formula_mlsubst]. repeat rewrite res_models_and_iff.
  unfold context_ty_wf_formula, basic_world_formula, expr_basic_typing_formula,
    expr_total_formula. now rewrite !atom_fixed.
Qed.

Lemma fixed_result_formula m k D e y :
  fixed_projection m k -> y ∉ dom k -> tm_lvars e ⊆ D ->
  (m ⊨ formula_msubst_store k (expr_result_formula_at D e (LVFree y)) <->
   m ⊨ expr_result_formula_at D e (LVFree y)).
Proof.
  intros Hf Hy He. apply fixed_fiber_formula; [exact Hf|].
  rewrite formula_fv_atom. change (forall x, x ∈ lvars_fv (tm_lvars e ∪ {[LVFree y]}) ->
    x ∈ dom k -> x ∈ lvars_fv D).
  rewrite lvars_fv_union, lvars_fv_singleton_free. pose proof (lvars_fv_mono _ _ He). set_solver.
Qed.

Definition result_first (D : lvset) (e : tm) (Q : FormulaT) :=
  FForall (FImpl (expr_result_formula_at (lvars_shift_from 0 D)
    (tm_shift 0 e) (LVBound 0)) Q).

(** Restore the result graph on an extension of a fixed input fiber. No
    restriction is placed on substitution inside the result postcondition. *)
Lemma open_fixed_result m my k Σ T e y :
  fixed_projection m k -> dom k ⊆ world_dom (m : WorldT) ->
  res_restrict my (world_dom (m : WorldT)) = m ->
  y ∉ dom k ∪ lvars_fv (dom (relevant_env Σ T e)) ∪ fv_tm e ->
  m ⊨ ty_denote_gas 0 Σ T e -> lc_tm e ->
  (my ⊨ formula_open 0 y (formula_msubst_store k
    (expr_result_formula_at (lvars_shift_from 0 (dom (relevant_env Σ T e)))
      (tm_shift 0 e) (LVBound 0))) <->
   my ⊨ expr_result_formula_at (context_ty_lvars T ∪ tm_lvars e) e (LVFree y)).
Proof.
  intros Hfixed Hdom Hr Hy Hz Hlc.
  rewrite <- formula_msubst_store_open_fresh by (clear -Hy; set_solver).
  pose proof (ty_denote_gas_zero_lc_relevant_env _ _ _ _ Hz) as HD.
  rewrite formula_open_expr_result_formula_at_shift0
    by (first [exact Hlc | now apply lvars_shift_from_lc |
       rewrite lvars_shift_from_fv; clear -Hy; set_solver | clear -Hy; set_solver]).
  rewrite (lvars_shift_from_lc_eq 0 _ HD).
  rewrite fixed_result_formula.
  - rewrite (ty_denote_gas_zero_relevant_env_dom_eq _ _ _ _ Hz). reflexivity.
  - eapply fixed_projection_extension; [apply res_le_of_projection_eq; exact Hr|exact Hfixed|exact Hdom].
  - clear -Hy; set_solver.
  - exact (ty_denote_gas_zero_tm_lvars_dom _ _ _ _ Hz).
Qed.

Theorem fixed_result_first_transport Σ T m k src tgt Q :
  typed_fiber_equiv_on Σ T m src tgt ->
  fixed_projection m k -> dom k ⊆ world_dom (m : WorldT) ->
  formula_fv Q ⊆ fv_cty T ->
  formula_scoped_in_world m (result_first (dom (relevant_env Σ T tgt)) tgt Q) ->
  m ⊨ formula_msubst_store k (result_first (dom (relevant_env Σ T src)) src Q) ->
  m ⊨ formula_msubst_store k (result_first (dom (relevant_env Σ T tgt)) tgt Q).
Proof.
  intros He Hfixed Hk HQ Hsc Hsrc.
  pose proof (typed_fiber_equiv_result_projected _ _ _ _ _ He) as [_ Hproj].
  destruct (typed_fiber_equiv_term_lc _ _ _ _ _ He) as [Hlcs Hlct].
  destruct He as [_ [Hzs Hzt]].
  assert (Hscope : formula_scoped_in_world m (formula_msubst_store k
    (result_first (dom (relevant_env Σ T tgt)) tgt Q))).
  { unfold formula_scoped_in_world in *. etransitivity; [apply formula_msubst_store_fv_subset|exact Hsc]. }
  destruct (res_models_forall_rev _ _ Hsrc) as [L Hall].
  apply res_models_forall_rev_intro; [exact Hscope|].
  exists (L ∪ world_dom (m : WorldT) ∪ dom k ∪ fv_cty T ∪ fv_tm src ∪ fv_tm tgt ∪
    lvars_fv (dom (relevant_env Σ T src)) ∪ lvars_fv (dom (relevant_env Σ T tgt))).
  intros y myfresh my Hdom Hr.
  pose proof (formula_scoped_forall_open_res_le m my y _ Hscope
    (res_le_of_projection_eq _ _ Hr) ltac:(rewrite Hdom; apply elem_of_union_r; apply elem_of_singleton; reflexivity)) as Hopened.
  cbn [result_first formula_msubst_store formula_mlsubst] in Hopened |- *.
  rewrite formula_open_impl in Hopened |- *. apply res_models_impl_intro; [exact Hopened|].
  intro Hres. apply (proj1 (open_fixed_result m my k Σ T tgt y Hfixed Hk Hr
    ltac:(clear -myfresh; set_solver) Hzt Hlct)) in Hres.
  destruct (Hproj y my ltac:(unfold fv_cty in myfresh; clear -myfresh; set_solver)
    Hdom Hr Hres) as [ms [Hds [Hrs [Hresult Hsame]]]].
  specialize (Hall y ltac:(clear -myfresh; set_solver) ms Hds Hrs).
  cbn [result_first formula_msubst_store formula_mlsubst] in Hall. rewrite formula_open_impl in Hall.
  pose proof (proj2 (open_fixed_result m ms k Σ T src y Hfixed Hk Hrs
    ltac:(clear -myfresh; set_solver) Hzs Hlcs) Hresult) as Hrsrc.
  pose proof (res_models_impl_elim _ _ _ Hall Hrsrc) as Hpost.
  eapply res_models_projection; [|exact Hpost]. eapply res_restrict_eq_subset; [|exact Hsame].
  etransitivity; [apply formula_open_fv_subset|].
  change (formula_fv (formula_msubst_store k Q) ∪ {[y]} ⊆ fv_cty T ∪ {[y]}).
  pose proof (formula_msubst_store_fv_subset k Q). set_solver.
Qed.
