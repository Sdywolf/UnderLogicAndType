From CoreLang Require Import StrongNormalization.
From Denotation Require Import ResultSeparation TypeEquivTermResult.
From ContextAlgebra Require Import ResultSeparation.
From Denotation Require Import Notation TypeDenote TypeDenoteRegular TypeEquivCore
  TypeEquivTermBase TypeEquivFiberBaseCore ResultFirstOpen UniformResultSeparation.
From ContextLogic Require Import FormulaNoninterference.
From ContextBase Require Import BaseTactics.

Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** Extra columns may correlate with the key or result. Only the projection
    onto the key and result has to factor as a product. *)
Lemma split_exchange_columns (m : WfWorldT) (X : lvset) y :
  lc_lvars X -> lvars_fv X ⊆ world_dom (m : WorldT) ->
  y ∈ world_dom (m : WorldT) -> y ∉ lvars_fv X ->
  (forall s t, (m : WorldT) s -> (m : WorldT) t -> exists q, (m : WorldT) q /\
    store_restrict q (lvars_fv X) = store_restrict s (lvars_fv X) /\ q !! y = t !! y) ->
  m ⊨ FStar (FOver (FAtom (qual_top_on X))) (FBound y).
Proof.
  intros Hlc HX Hy Hd exchange.
  set (u := res_restrict m (lvars_fv X)). set (v := res_restrict m {[y]}).
  assert (Du : world_dom (u : WorldT) = lvars_fv X).
  { unfold u. rewrite res_restrict_dom. set_solver. }
  assert (Dv : world_dom (v : WorldT) = {[y]}).
  { unfold v. rewrite res_restrict_dom. set_solver. }
  assert (Hc : world_compat u v).
  { apply world_compat_of_disjoint_dom. rewrite Du, Dv. set_solver. }
  apply (res_models_star_intro m u v _ _ Hc).
  - apply res_le_of_projection_eq. rewrite res_product_dom, Du, Dv.
    apply wfworld_eq_by_dom_stores.
    + rewrite res_restrict_dom, res_product_dom, Du, Dv. set_solver.
    + intro r. split.
      * intros [s [Hs <-]]. rewrite storeA_restrict_union_same.
        exists (store_restrict s (lvars_fv X)), (store_restrict s {[y]}).
        assert (Hu : (u : WorldT) (store_restrict s (lvars_fv X))) by (exists s; auto).
        assert (Hv : (v : WorldT) (store_restrict s {[y]})) by (exists s; auto).
        repeat split; auto using Hc.
      * intros [a [b [[s [Hs <-]] [[t [Ht <-]] [_ ->]]]]].
        destruct (exchange s t Hs Ht) as [q [Hq [Hkey Hout]]].
        exists q. split; [exact Hq|]. rewrite storeA_restrict_union_same, Hkey.
        now rewrite (restrict_singleton_lookup q t y Hout).
  - apply bound_columns_scoped; [exact Hlc|].
    unfold formula_scoped_in_world. rewrite formula_fv_over, formula_fv_atom, qual_vars_top_on, Du. reflexivity.
  - apply FBound_spec. rewrite Dv. set_solver.
Qed.

Definition projected_result_row (my : WfWorldT) (X : aset) y a v :=
  exists s, (my : WorldT) s /\ store_restrict s X = a /\ s !! y = Some v.

(** The opened FResult records all possible outputs at each full input.
    Projecting away irrelevant inputs before comparing rows is exact. *)
Lemma result_rows_exact D X e y (m my : WfWorldT) a v :
  tm_lvars e ⊆ D -> LVFree y ∉ D -> X ⊆ lvars_fv D ->
  X ∪ fv_tm e ⊆ world_dom (m : WorldT) ->
  res_restrict my (world_dom (m : WorldT)) = m ->
  my ⊨ expr_result_formula_at D e (LVFree y) ->
  (projected_result_row my X y a v <-> tm_fiber_result_on m X e a v).
Proof.
  intros HeD Hy HX Hdom Hr Hresult.
  assert (Hfv : fv_tm e ⊆ world_dom (m : WorldT)) by (clear -Hdom; set_solver).
  assert (Hkey : X ⊆ world_dom (m : WorldT)) by (clear -Hdom; set_solver).
  split.
  - intros [s [Hs [<- Hout]]].
    exists (store_restrict s (world_dom (m : WorldT))). split.
    + assert (Hin : (res_restrict my (world_dom (m : WorldT)) : WorldT)
          (store_restrict s (world_dom (m : WorldT)))) by (exists s; auto).
      now rewrite Hr in Hin.
    + split; [apply storeA_restrict_twice_subset; exact Hkey|].
      apply (proj2 (tm_eval_in_store_restrict_fv_subset s e v _ Hfv)).
      destruct (expr_result_formula_at_models_elim _ _ _ _ HeD Hy Hresult s Hs)
        as [_ [w [Hw Heval]]]. rewrite lstore_lift_free_lookup_free in Hw.
      change (tm_eval_in_store s e w) in Heval.
      change (s !! y = Some w) in Hw. rewrite Hout in Hw. injection Hw as ->. exact Heval.
  - intros [s [Hs [<- Heval]]].
    destruct (res_le_store_lift m my s (res_le_of_projection_eq _ _ Hr) Hs)
      as [t [Ht Et]].
    assert (Hrun : tm_eval_in_store (store_restrict t (fv_tm e)) e v).
    { apply (proj2 (tm_eval_in_store_restrict_fv_subset t e v (fv_tm e) ltac:(reflexivity))).
      apply (proj1 (tm_eval_in_store_restrict_fv_subset t e v _ Hfv)).
      now rewrite Et. }
    destruct (expr_result_formula_at_fiber_witness _ _ _ _ HeD Hy Hresult t v Ht Hrun)
      as [q [Hq [Eq Eout]]]. exists q. split; [exact Hq|]. split; [|exact Eout].
    rewrite <- (storeA_restrict_twice_subset q _ X HX), Eq,
      (storeA_restrict_twice_subset t _ X HX), <- Et.
    symmetry. apply storeA_restrict_twice_subset. exact Hkey.
Qed.

(** Coverage and upper bounds can supply exchange with any common result set.
    The assertion concerns the original term evaluated in the input world. *)
Theorem result_exchange_separates D X e (m : WfWorldT) :
  lc_lvars D -> lc_lvars X -> lc_tm e -> tm_lvars e ⊆ D ->
  lvars_fv X ⊆ lvars_fv D ->
  lvars_fv X ∪ fv_tm e ⊆ world_dom (m : WorldT) ->
  formula_scoped_in_world m (result_separation_formula D X e) ->
  (forall a b u v, tm_fiber_result_on m (lvars_fv X) e a u ->
    tm_fiber_result_on m (lvars_fv X) e b v -> tm_fiber_result_on m (lvars_fv X) e a v) ->
  m ⊨ result_separation_formula D X e.
Proof.
  intros HD HX Hlc HeD HXD Hbase Hscope exchange.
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
  apply split_exchange_columns; [exact HX|rewrite Hdom; set_solver|rewrite Hdom; set_solver|exact HyX|].
  intros s t Hs Ht.
  assert (HyD : LVFree y ∉ D) by (intro Hz; apply lvars_fv_elem in Hz; set_solver).
  pose proof (result_rows_exact D (lvars_fv X) e y m my) as rows.
  assert (row_of : forall q, (my : WorldT) q -> exists w, q !! y = Some w).
  { intros q Hq. apply elem_of_dom. rewrite (wfworld_store_dom my q Hq), Hdom. set_solver. }
  destruct (row_of s Hs) as [u Hu]. destruct (row_of t Ht) as [v Hv].
  assert (from_store : forall q w, (my : WorldT) q -> q !! y = Some w ->
      tm_fiber_result_on m (lvars_fv X) e (store_restrict q (lvars_fv X)) w).
  { intros q w Hq Hw. apply (proj1 (rows _ _ HeD HyD HXD Hbase Hrestrict Hresult)).
    exists q. auto. }
  pose proof (exchange _ _ _ _ (from_store s u Hs Hu) (from_store t v Ht Hv)) as mixed.
  apply (proj2 (rows _ _ HeD HyD HXD Hbase Hrestrict Hresult)) in mixed as [q [Hq [Hkey Hout]]].
  exists q. split; [exact Hq|]. split; [exact Hkey|congruence].
Qed.

Lemma separated_rows_exchange (my : WfWorldT) X y :
  my ⊨ FStar (FOver (FAtom (qual_top_on X))) (FBound y) ->
  forall a b p q, projected_result_row my (lvars_fv X) y a p ->
    projected_result_row my (lvars_fv X) y b q -> projected_result_row my (lvars_fv X) y a q.
Proof.
  intros Hstar a b p q [s [Hs [<- _]]] [t [Ht [_ Hout]]].
  apply res_models_star_iff in Hstar as [l [r [Hc [Hle [Hl Hr]]]]].
  pose proof (res_models_scoped _ _ Hl) as HX. unfold formula_scoped_in_world in HX.
  rewrite formula_fv_over, formula_fv_atom, qual_vars_top_on in HX.
  apply FBound_spec in Hr.
  set (sl := store_restrict s (world_dom (l : WorldT))).
  set (tr := store_restrict t (world_dom (r : WorldT))).
  assert (Hsl : (l : WorldT) sl) by
    (eapply project_store_of_le; [etransitivity; [exact (res_product_le_l _ _ Hc)|exact Hle]|exact Hs]).
  assert (Htr : (r : WorldT) tr) by
    (eapply project_store_of_le; [etransitivity; [exact (res_product_le_r _ _ Hc)|exact Hle]|exact Ht]).
  assert (Hp : (res_product l r Hc : WorldT) (sl ∪ tr))
    by (exists sl,tr; repeat split; auto using Hc).
  destruct (res_le_store_lift _ _ _ Hle Hp) as [z [Hz E]].
  rewrite res_product_dom in E. exists z. split; [exact Hz|]. split.
  - assert (Hboth : lvars_fv X ⊆ world_dom (l : WorldT) ∪ world_dom (r : WorldT)) by (clear -HX; set_solver).
    rewrite <- (storeA_restrict_twice_subset z _ _ Hboth), E.
    rewrite (storeA_restrict_union_absorb_l_on sl tr _ (Hc _ _ Hsl Htr))
      by (rewrite (wfworld_store_dom l sl Hsl); exact HX).
    apply storeA_restrict_twice_subset, HX.
  - assert (Htr_y : tr !! y = Some q) by (apply storeA_restrict_lookup_some_2; assumption).
    assert (Eq : (sl ∪ tr : gmap atom value) !! y = Some q).
    { destruct (sl !! y) as [v|] eqn:Ev.
      - rewrite (lookup_union_Some_l sl tr y v Ev). f_equal. exact (Hc _ _ Hsl Htr _ _ _ Ev Htr_y).
      - rewrite lookup_union_r by exact Ev. exact Htr_y. }
    rewrite <- E in Eq. apply storeA_restrict_lookup_some in Eq as [_ Eq]. exact Eq.
Qed.

Theorem native_separation_iff_product D X e (m : WfWorldT) :
  lc_lvars D -> lc_lvars X -> lc_tm e -> tm_lvars e ⊆ D ->
  lvars_fv X ⊆ lvars_fv D -> lvars_fv D ⊆ world_dom (m : WorldT) ->
  expr_total_on_atom_world e m -> wfworld_closed_on (fv_tm e) m ->
  formula_scoped_in_world m (result_separation_formula D X e) ->
  (m ⊨ result_separation_formula D X e <->
    result_product (tm_fiber_result_on m (lvars_fv X) e) (input_key m (lvars_fv X))).
Proof.
  intros HD HX Hlc He HXsub HDm Htotal Hclosed Hscope.
  assert (Hfv : fv_tm e ⊆ world_dom (m : WorldT)).
  { rewrite <- tm_lvars_fv. etransitivity; [apply lvars_fv_mono, He|exact HDm]. }
  assert (Hbase : lvars_fv X ∪ fv_tm e ⊆ world_dom (m : WorldT)) by (clear -HXsub HDm Hfv; set_solver).
  assert (Hcomplete : forall a, input_key m (lvars_fv X) a ->
      completed_key (tm_fiber_result_on m (lvars_fv X) e) a).
  { intros a [s [Hs Ha]]. destruct Htotal as [_ Mt].
    destruct (must_terminating_reaches_result _ (Mt (lstore_lift_free s) (ex_intro _ s (conj Hs eq_refl))))
      as [v Hv]. exists v,s. auto. }
  rewrite (total_completed_product _ _ (fiber_input_key m (lvars_fv X) e) Hcomplete),
    completed_product_iff_exchange. split; [|now apply result_exchange_separates].
  intro Hsep. destruct (res_models_forall_rev _ _ Hsep) as [L Hall].
  set (y := fresh_for (L ∪ world_dom (m : WorldT))).
  assert (Hy : y ∉ L ∪ world_dom (m : WorldT)) by apply fresh_for_not_in.
  assert (HyD : y ∉ lvars_fv D) by (clear -Hy HDm; set_solver).
  assert (Hye : y ∉ fv_tm e) by (clear -Hy Hfv; set_solver).
  destruct (expr_result_extension_witness_exists e y Hye) as [F HF].
  pose proof HF as [_ [Hin Hout] _]. unfold ext_in in Hin. unfold ext_out in Hout.
  assert (Happ : extension_applicable F m).
  { constructor; [now rewrite Hin|rewrite Hout; clear -Hy; set_solver]. }
  destruct (res_extend_by_exists m F Happ) as [my Hext].
  pose proof (res_extend_by_restrict_base _ _ _ Hext) as Hr.
  pose proof (res_extend_by_dom _ _ _ Hext) as Hdom. rewrite Hout in Hdom.
  specialize (Hall y ltac:(clear -Hy; set_solver) my Hdom Hr).
  pose proof (expr_result_formula_at_of_result_extends D e y F m my HD Hlc HDm Hfv
    ltac:(clear -HyD Hye; set_solver) HF Hext Htotal Hclosed) as Hresult.
  replace (D ∪ tm_lvars e) with D in Hresult by (apply set_eq; clear -He; set_solver).
  rewrite formula_open_impl, formula_open_expr_result_formula_at_shift0 in Hall
    by (first [assumption|now apply lvars_shift_from_lc|rewrite lvars_shift_from_fv; exact HyD]).
  rewrite (lvars_shift_from_lc_eq 0 _ HD) in Hall.
  pose proof (res_models_impl_elim _ _ _ Hall Hresult) as Hstar.
  rewrite formula_open_star, !formula_open_over, !formula_open_atom, !qual_open_atom_top_on in Hstar.
  change (lvars_open 0 y {[LVBound 0]}) with (set_swap (LVBound 0) (LVFree y) {[LVBound 0]}) in Hstar.
  rewrite set_swap_singleton, swap_l, lvars_open_shift_from_lc_at_fresh in Hstar
    by (first [apply lvars_lc_at_zero_of_lc, HX|clear -HyD HXsub; set_solver]).
  assert (HyD' : LVFree y ∉ D) by (intro H; apply lvars_fv_elem in H; contradiction).
  pose proof (fun a v => result_rows_exact D _ e y m my a v He HyD' HXsub Hbase Hr Hresult) as rows.
  intros a b u v H1 H2. apply (proj1 (rows a v)).
  eapply (separated_rows_exchange my X y Hstar a b u v);
    [apply (proj2 (rows a u)), H1|apply (proj2 (rows b v)), H2].
Qed.
