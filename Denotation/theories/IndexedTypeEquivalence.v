From Denotation Require Import Notation TypeDenote TypeDenoteRegular TypeEquivCore
  TypeEquivTermBase TypeEquivFiberBaseCore TypeEquivFiberBaseProjected TypeEquivBody
  IndexedTypeLaws IndexedFiberTransport.
From ContextBase Require Import BaseTactics.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Definition agrees_below_binders (X : aset) (a b : lty_env) :=
  (forall n, a !! LVBound n = b !! LVBound n) /\
  forall x, x ∈ X -> a !! LVFree x = b !! LVFree x.

Lemma relevant_agrees_below_binders Σ T src tgt :
  lty_env_closed (relevant_env Σ T src) -> lty_env_closed (relevant_env Σ T tgt) ->
  agrees_below_binders (fv_cty T) (relevant_env Σ T src) (relevant_env Σ T tgt).
Proof.
  intros Hs Ht. split.
  - intro n. now rewrite !lty_env_closed_lookup_bound_none.
  - intros x Hx. apply lvars_fv_elem in Hx.
    unfold relevant_env, relevant_lvars, lty_env_restrict_lvars.
    rewrite (storeA_restrict_lookup Σ (context_ty_lvars T ∪ tm_lvars src) (LVFree x)),
      (storeA_restrict_lookup Σ (context_ty_lvars T ∪ tm_lvars tgt) (LVFree x)).
    repeat destruct decide; first [reflexivity|set_solver].
Qed.

Lemma bind_agrees_below_binders X a b T :
  agrees_below_binders X a b ->
  agrees_below_binders X (typed_lty_env_bind a T) (typed_lty_env_bind b T).
Proof.
  intros [Hb Hf]. split.
  - intros [|n]; unfold typed_lty_env_bind, lvar_store_bind.
    + rewrite !lookup_insert. repeat destruct decide; congruence.
    + rewrite !lookup_insert_ne by discriminate. unfold lvar_store_shift, lvar_store_shift_from.
      change (LVBound (S n)) with (logic_var_shift_from 0 (LVBound n)).
      transitivity (a !! LVBound n); [apply storeA_rekey_lookup, logic_var_shift_from_inj|].
      transitivity (b !! LVBound n); [apply Hb|symmetry; apply storeA_rekey_lookup, logic_var_shift_from_inj].
  - intros. rewrite !typed_lty_env_bind_lookup_free. auto.
Qed.

Lemma bound_result_denote_agree n a b X T e :
  agrees_below_binders X a b -> fv_tm e ∪ fv_cty T ⊆ X ->
  ty_denote_gas n a T e = ty_denote_gas n b T e.
Proof.
  intros [Hb Hf] Hsub. eapply ty_denote_gas_env_agree_on; [reflexivity|].
  unfold lty_env_restrict_lvars. apply storeA_map_eq. intro z.
  rewrite (storeA_restrict_lookup a (context_ty_lvars T ∪ tm_lvars e) z),
    (storeA_restrict_lookup b (context_ty_lvars T ∪ tm_lvars e) z).
  destruct decide as [Hz|]; [|reflexivity]. destruct z as [k|x]; [apply Hb|].
  apply Hf, Hsub. apply lvars_fv_elem in Hz. rewrite lvars_fv_union, tm_lvars_fv in Hz.
  unfold fv_cty. set_solver.
Qed.

Lemma fixed_projection_subworld m n k : res_subset n m -> fixed_projection m k -> fixed_projection n k.
Proof. intros [_ sub] H s Hs. apply H, sub, Hs. Qed.

Lemma fiber_is_subworld (m f : WfWorldT) X k :
  res_fiber_from_projection m X k f -> res_subset f m.
Proof.
  intro H. split; [exact (res_fiber_from_projection_world_dom _ _ _ _ H)|].
  intros s Hs. exact (res_fiber_from_projection_store_source _ _ _ _ _ H Hs).
Qed.

Lemma indexed_equiv_in_fiber Σ X τ m f Y k src tgt :
  Y ⊆ lvars_fv X -> res_fiber_from_projection m Y k f ->
  typed_fiber_equiv_on Σ (CTDot X τ) m src tgt -> typed_fiber_equiv_on Σ τ f src tgt.
Proof.
  intros HY Hfiber [Hrel [Hs Ht]]. split.
  - eapply tm_fiber_equiv_localize; [exact Hfiber| | |exact Hrel];
      cbn [context_ty_lvars context_ty_lvars_at];
      rewrite lvars_fv_union, lvars_fv_lvars_at_depth; set_solver.
  - split; eapply ty_denote_gas_zero_res_subset; [exact (fiber_is_subworld _ _ _ _ Hfiber)|
      eapply indexed_inner_guard; exact Hs |exact (fiber_is_subworld _ _ _ _ Hfiber)|
      eapply indexed_inner_guard; exact Ht].
Qed.

Lemma fixed_union m (k s : gmap atom value) :
  fixed_projection m k -> fixed_projection m s -> fixed_projection m (k ∪ s).
Proof.
  intros Hk Hs q Hq. rewrite dom_union_L, storeA_restrict_union_same.
  rewrite (Hk q Hq), (Hs q Hq). reflexivity.
Qed.

Lemma fixed_domain (m : WfWorldT) (k : gmap atom value) :
  fixed_projection m k -> dom k ⊆ world_dom (m : WorldT).
Proof.
  intro H. destruct (world_wf m) as [[q Hq] _].
  specialize (H q Hq). apply (f_equal (fun t : gmap atom value => dom t : aset)) in H.
  cbn beta in H. rewrite storeA_restrict_dom in H.
  rewrite <- (wfworld_store_dom m q Hq). set_solver.
Qed.

Lemma fixed_scope m k (p : FormulaT) : formula_scoped_in_world m p ->
  formula_scoped_in_world m (formula_msubst_store k p).
Proof. unfold formula_scoped_in_world. intro H. etransitivity; [apply formula_msubst_store_fv_subset|exact H]. Qed.

Ltac normalize_result_support :=
  rewrite ?fv_tapp_tm, ?tm_shift_fv, ?cty_shift_fv;
  cbn [fv_tm fv_value];
  lazymatch goal with
  | |- ?L ⊆ fv_cty ?T =>
    let d := eval cbv beta delta [fv_cty context_ty_lvars] in (fv_cty T) in
    let d := eval cbn [context_ty_lvars_at] in d in change (L ⊆ d)
  | _ => idtac end;
  rewrite ?lvars_fv_union, ?lvars_fv_lvars_at_depth, ?context_ty_lvars_fv_at,
    ?lvars_fv_difference_singleton_bound; set_solver.

Ltac post_agrees HE :=
  first [reflexivity |
    eapply bound_result_denote_agree; [repeat apply bind_agrees_below_binders; exact HE |
      normalize_result_support] |
    progress f_equal; post_agrees HE].

Ltac post_support :=
  repeat rewrite ?formula_fv_forall, ?formula_lvars_at_fv, ?formula_fv_impl, ?formula_fv_fbwand,
    ?formula_fv_star, ?formula_fv_plus, ?formula_fv_persist,
    ?formula_fv_fibvars, ?formula_fv_over, ?formula_fv_under, ?formula_fv_and,
    ?formula_fv_atom, ?formula_fv_result_basic_typing_formula, ?qual_vars_top_on,
    ?lvars_shift_from_fv, ?lvars_fv_singleton_bound;
  repeat apply union_least;
  first [etransitivity; [apply ty_denote_gas_fv_subset|normalize_result_support] |
    rewrite ?formula_fv_expr_basic_typing_formula, ?typed_lty_env_bind_dom, ?dom_empty_L,
      ?lvars_fv_union, ?lvars_shift_from_fv, ?lvars_fv_empty, ?lvars_fv_singleton_bound;
    normalize_result_support].

Lemma fixed_and m k (p q : FormulaT) :
  m ⊨ formula_msubst_store k (FAnd p q) <->
  m ⊨ formula_msubst_store k p /\ m ⊨ formula_msubst_store k q.
Proof. apply res_models_and_iff. Qed.

Ltac transport_result_post HE Hfixed Hdom Hscope Hsource :=
  lazymatch type of HE with typed_fiber_equiv_on ?S ?T ?m ?src ?tgt =>
  lazymatch goal with |- _ ⊨ formula_msubst_store ?k (FForall (FImpl _ ?Qt)) =>
  lazymatch type of Hsource with _ ⊨ formula_msubst_store _ (FForall (FImpl _ ?Qs)) =>
    let Hs := fresh "Hzero" in let Ht := fresh "Hzero" in
    pose proof (typed_fiber_equiv_zero_src _ _ _ _ _ HE) as Hs;
    pose proof (typed_fiber_equiv_zero_tgt _ _ _ _ _ HE) as Ht;
    let envs := fresh "Henv" in
    pose proof (relevant_agrees_below_binders S T src tgt
      (ty_denote_gas_zero_lc_relevant_env _ _ _ _ Hs)
      (ty_denote_gas_zero_lc_relevant_env _ _ _ _ Ht)) as envs;
    let E := fresh "E" in assert (E : Qs = Qt) by post_agrees envs;
    apply (fixed_result_first_transport S T m k src tgt Qt HE Hfixed Hdom);
    [post_support |exact Hscope| first [exact Hsource | rewrite <- E; exact Hsource]]
  end end end.

Theorem fixed_type_transport n Σ T m k src tgt :
  typed_fiber_equiv_on Σ T m src tgt ->
  fixed_projection m k -> dom k ⊆ world_dom (m : WorldT) ->
  m ⊨ formula_msubst_store k (ty_denote_gas n Σ T src) ->
  m ⊨ formula_msubst_store k (ty_denote_gas n Σ T tgt).
Proof.
  revert T m k. induction n as [|n IH]; intros T m k HE Hfixed Hdom Hsrc.
  - apply fixed_and. split; [|apply res_models_true].
    apply (proj2 (fixed_guard_formula _ _ _ _ _ Hfixed)).
    exact (ty_denote_gas_guard_of_zero _ _ _ _ (typed_fiber_equiv_zero_tgt _ _ _ _ _ HE)).
  - pose proof (typed_fiber_equiv_zero_tgt _ _ _ _ _ HE) as Hzt.
    pose proof (typed_fiber_equiv_zero_src _ _ _ _ _ HE) as Hzs.
    pose proof (ty_denote_gas_scope_from_zero_any (S n) _ _ _ _ Hzt) as Hscope.
    destruct T as [b p|b p|A B|A B|A B|A B|A B|A|op X A];
      cbn [ty_denote_gas] in Hsrc, Hscope |- *; apply fixed_and in Hsrc as [_ Hsrc];
      apply fixed_and.
    all: split; [apply (proj2 (fixed_guard_formula _ _ _ _ _ Hfixed));
        exact (ty_denote_gas_guard_of_zero _ _ _ _ Hzt)|apply formula_scoped_and_r in Hscope].
    + transport_result_post HE Hfixed Hdom Hscope Hsrc.
    + transport_result_post HE Hfixed Hdom Hscope Hsrc.
    + apply fixed_and in Hsrc as [Ha Hb]. apply fixed_and. split.
      * eapply IH; [eapply typed_fiber_equiv_inter_l; [eapply ty_denote_gas_zero_inter_l; exact Hzs|eapply ty_denote_gas_zero_inter_l; exact Hzt|exact HE]|exact Hfixed|exact Hdom|exact Ha].
      * eapply IH; [eapply typed_fiber_equiv_inter_r; [eapply ty_denote_gas_zero_inter_r; exact Hzs|eapply ty_denote_gas_zero_inter_r; exact Hzt|exact HE]|exact Hfixed|exact Hdom|exact Hb].
    + pose proof (ty_denote_gas_scope_from_zero_any (S n) _ _ _ _ Hzs) as Hsc.
      apply formula_scoped_and_r in Hsc.
      apply (res_models_or_iff _ _ _ (fixed_scope _ k _ Hsc)) in Hsrc as [Ha|Hb];
        apply (res_models_or_iff _ _ _ (fixed_scope _ k _ Hscope)).
      * left. eapply IH; [eapply typed_fiber_equiv_union_l; [eapply ty_denote_gas_zero_union_l; exact Hzs|eapply ty_denote_gas_zero_union_l; exact Hzt|exact HE]|exact Hfixed|exact Hdom|exact Ha].
      * right. eapply IH; [eapply typed_fiber_equiv_union_r; [eapply ty_denote_gas_zero_union_r; exact Hzs|eapply ty_denote_gas_zero_union_r; exact Hzt|exact HE]|exact Hfixed|exact Hdom|exact Hb].
    + transport_result_post HE Hfixed Hdom Hscope Hsrc.
    + transport_result_post HE Hfixed Hdom Hscope Hsrc.
    + transport_result_post HE Hfixed Hdom Hscope Hsrc.
    + transport_result_post HE Hfixed Hdom Hscope Hsrc.
    + destruct op.
      * rewrite formula_msubst_store_fibvars in Hsrc |- *.
        apply res_models_FFibVars_iff in Hsrc as [_ [Hlc Hall]].
        apply res_models_FFibVars_iff. split.
        -- rewrite <- formula_msubst_store_fibvars. apply fixed_scope, Hscope.
        -- split; [exact Hlc|]. intros s f Hfiber. specialize (Hall s f Hfiber).
           pose proof (res_fiber_from_projection_store_dom_subset _ _ _ _ Hfiber) as Hds.
           rewrite lvars_fv_difference_atoms in Hds.
           assert (Hdis : dom k ## dom s) by (clear -Hds; set_solver).
           rewrite (formula_msubst_store_merge k s _ Hdis) in Hall.
           rewrite (formula_msubst_store_merge k s _ Hdis).
           assert (Hfix : fixed_projection f (k ∪ s)).
           { apply fixed_union.
             - eapply fixed_projection_subworld; [exact (fiber_is_subworld _ _ _ _ Hfiber)|exact Hfixed].
             - intros q Hq. exact (res_fiber_from_projection_store_restrict _ _ _ _ _ Hfiber Hq). }
           apply (IH A f (k ∪ s)); [|exact Hfix|exact (fixed_domain f _ Hfix)|exact Hall].
           eapply (indexed_equiv_in_fiber Σ X A m f (lvars_fv (X ∖ lvars_of_atoms (dom k))) s src tgt);
             [rewrite lvars_fv_difference_atoms; set_solver|exact Hfiber|exact HE].
      * apply fixed_and in Hsrc as [Ha Hsep]. apply fixed_and. split.
        -- eapply IH; [eapply (typed_fiber_equiv_project Σ A (CTResultSep X A) m src tgt); [cbn [context_ty_lvars context_ty_lvars_at]; set_solver|
             eapply indexed_inner_guard; exact Hzs|eapply indexed_inner_guard; exact Hzt|exact HE]|exact Hfixed|exact Hdom|exact Ha].
        -- apply formula_scoped_and_r in Hscope. unfold result_separation_formula in Hsep |- *.
           transport_result_post HE Hfixed Hdom Hscope Hsep.
Qed.

Corollary type_transport_on_fibers n Σ T m src tgt :
  typed_fiber_equiv_on Σ T m src tgt ->
  m ⊨ ty_denote_gas n Σ T src -> m ⊨ ty_denote_gas n Σ T tgt.
Proof.
  intro H. pose proof (fixed_type_transport n Σ T m (∅ : gmap atom value) src tgt H) as K.
  rewrite !formula_msubst_store_empty in K by apply dom_empty_L.
  apply K.
  - intros s _. rewrite dom_empty_L. apply storeA_restrict_empty_set.
  - rewrite dom_empty_L. set_solver.
Qed.
