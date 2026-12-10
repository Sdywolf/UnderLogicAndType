From ContextTyping Require Export ObservationTyping.
From Denotation Require Import Context TypeDenote TypeEquivCore.
From ContextBasicDenotation Require Import StoreTyping.
From ContextAlgebra Require Import ResourceInterface ResourceInterfaceFacts ResultSeparation.
From ContextLogic Require Import FormulaNoninterference.

Local Notation W := (WfWorld (V := value)).
Local Notation SMap := (gmap atom value).
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Definition output_store `{Countable A} (o : atom) (a : A) : SMap :=
  {[o := vconst (literal a)]}.

Definition output_world `{Countable A} (o : atom) (P : A -> Prop) (ne : exists a, P a) : W.
Proof.
  refine (exist _ {| worldA_dom := {[o]};
    worldA_stores := fun s => exists a, P a /\ s = output_store o a |} _).
  split.
  - destruct ne as [a Ha]. exists (output_store o a), a. auto.
  - intros s [a [_ ->]]. apply dom_singleton_L.
Defined.

Lemma output_member `{Countable A} o (P : A -> Prop) ne a :
  (output_world o P ne : World) (output_store o a) <-> P a.
Proof.
  split; [|intro; exists a; auto]. intros [b [Hb E]].
  apply (f_equal (fun s : SMap => s !! o)) in E. unfold output_store in E.
  rewrite !lookup_singleton_eq in E. injection E as E. apply (inj encode_nat) in E. congruence.
Qed.

Lemma output_world_eq `{Countable A} o (P Q : A -> Prop) hp hq :
  output_world o P hp = output_world o Q hq <-> forall a, P a <-> Q a.
Proof.
  split.
  - intros E a. rewrite <- (output_member o P hp a), <- (output_member o Q hq a), E.
    reflexivity.
  - intro Hpq. apply wfworld_eq_by_dom_stores; [reflexivity|].
    intros s. change ((exists a, P a /\ s = output_store o a) <->
                      (exists a, Q a /\ s = output_store o a)). firstorder.
Qed.

Lemma output_basic `{Countable A} o (P : A -> Prop) ne :
  res_models (output_world o P ne) (basic_world_formula (<[LVFree o := TBase TNat]> ∅)).
Proof.
  apply basic_world_formula_models_iff. rewrite dom_insert_L, dom_empty_L, union_empty_r_L.
  split.
  - intros z Hz. apply elem_of_singleton in Hz as ->. exact I.
  - rewrite lvars_fv_singleton_free. split; [reflexivity|].
    split.
    + rewrite dom_insert_L, dom_empty_L, union_empty_r_L.
      change ({[LVFree o]} ⊆ lvars_of_atoms {[o]}).
      unfold lvars_of_atoms. set_solver.
    + intros t [s [[a [_ ->]] ->]] z T v Hz Hv.
      apply lookup_insert_Some in Hz as [[Ez E]|[_ Hz]]; [|rewrite lookup_empty in Hz; discriminate].
      subst z T. rewrite lstore_lift_free_lookup_free in Hv.
      unfold output_store in Hv. rewrite lookup_singleton_eq in Hv. inversion Hv; subst. constructor.
Qed.

Lemma output_over `{Countable A} o (P : A -> Prop) ne :
  res_models (output_world o P ne)
    (ty_denote (<[o := TBase TNat]> ∅) (CTOver TNat qual_top) (tret (vfvar o))).
Proof.
  unfold ty_denote. apply over_top_denotation_gas.
  exact (primop_arg_guard_formula op_eq0 o _ (output_basic o P ne)).
Qed.

Lemma output_binding `{Countable A} o (P : A -> Prop) ne :
  res_models (output_world o P ne) (ctx_denote (CtxBind o (CTOver TNat qual_top))).
Proof.
  eapply ctx_denote_bind_from_arg_denotation with (Σ := <[o := TBase TNat]> ∅).
  - apply over_top_basic.
  - apply lookup_insert_eq.
  - exact (output_over o P ne).
Qed.

Theorem output_persistent_iff `{Countable A} o (P : A -> Prop) ne :
  res_models (output_world o P ne) (ctx_denote (CtxBind o (low_context_ty TNat))) <->
  forall x y, P x -> P y -> x = y.
Proof.
  split.
  - intro Hctx.
    assert (Hb : basic_ctx (dom (∅ : gmap atom ty)) (CtxBind o (low_context_ty TNat))).
    { rewrite dom_empty_L. split; [set_solver|exact (over_top_basic TNat)]. }
    destruct (ctx_bind_persist_singleton_projection ∅ o _ _ Hb Hctx) as [s [_ Es]].
    rewrite top_over_no_free_vars, union_empty_l_L in Es.
    intros x y Hx Hy.
    pose proof (res_restrict_singleton_store_eq _ _ _ _ Es
      (proj2 (output_member o P ne x) Hx)) as Ex.
    pose proof (res_restrict_singleton_store_eq _ _ _ _ Es
      (proj2 (output_member o P ne y) Hy)) as Ey.
    rewrite <- Ex in Ey. apply (f_equal (fun s : SMap => s !! o)) in Ey.
    rewrite !storeA_restrict_lookup in Ey. destruct decide; [|set_solver].
    unfold output_store in Ey. rewrite !lookup_singleton_eq in Ey. injection Ey as E.
    apply (inj encode_nat) in E. congruence.
  - intro Huniq. eapply ctx_denote_bind_from_arg_denotation with (Σ := <[o := TBase TNat]> ∅).
    + exact (over_top_basic TNat).
    + apply lookup_insert_eq.
    + apply low_context_ty_intro; [apply output_over|].
      apply FLow_spec. split; [change (o ∈ ({[o]} : aset)); set_solver|].
      intros s t [x [Hx ->]] [y [Hy ->]]. now rewrite (Huniq x y Hx Hy).
Qed.

(** A fixed public input determines an admissible set D. Only inhabited
    output worlds are passed to the native type denotation. *)
Definition ni_context {I A} `{Countable A} (low : I -> I -> Prop) (p : I -> computation A) :=
  forall (o : atom) (D : I -> Prop)
    (admissible : forall i j, D i -> D j -> low i j)
    (ne : exists a, exists i, D i /\ observable (p i) a),
    res_models (output_world o (fun a => exists i, D i /\ observable (p i) a) ne)
      (ctx_denote (CtxBind o (low_context_ty TNat))).

Lemma ni_context_intro {I A} `{Countable A} low (p : I -> computation A) :
  NI low p -> ni_context low p.
Proof.
  intros Hni o D Hd ne. apply output_persistent_iff. intros x y [i [Hi Hx]] [j [Hj Hy]].
  exact (Hni i j x y (Hd i j Hi Hj) Hx Hy).
Qed.

Lemma ni_context_elim {I A} `{Countable A} low (p : I -> computation A)
    (refl : forall i, low i i) (sym : forall i j, low i j -> low j i) :
  ni_context low p -> NI low p.
Proof.
  intros Hctx i j x y Hij Hx Hy. set (D := fun k => k = i \/ k = j).
  assert (Hd : forall a b, D a -> D b -> low a b).
  { intros a b [Ea|Ea] [Eb|Eb]; subst a b; auto. }
  assert (H1 : exists k, D k /\ observable (p k) x) by (exists i; split; [left; reflexivity|exact Hx]).
  assert (H2 : exists k, D k /\ observable (p k) y) by (exists j; split; [right; reflexivity|exact Hy]).
  exact (proj1 (output_persistent_iff 1%positive _ (ex_intro _ x H1))
    (Hctx _ D Hd _ ) x y H1 H2).
Qed.

Definition gni_context {I A} `{Countable A} (low : I -> I -> Prop) (p : I -> computation A) :=
  forall o i j (Hij : low i j) (hi : exists a, observable (p i) a)
    (hj : exists a, observable (p j) a),
    let wi := output_world o (observable (p i)) hi in
    let wj := output_world o (observable (p j)) hj in
    res_models wi (ctx_denote (CtxBind o (CTOver TNat qual_top))) /\ wi = wj.

Theorem gni_context_iff {I A} `{Countable A} low (p : I -> computation A)
    (sym : forall i j, low i j -> low j i) : gni_context low p <-> GNI low p.
Proof.
  split.
  - intros Hctx i j x y Hij Hx Hy.
    destruct (Hctx 1%positive i j Hij (ex_intro _ x Hx) (ex_intro _ y Hy)) as [_ E].
    exact (proj2 (proj1 (output_world_eq 1%positive (observable (p i)) (observable (p j))
      (ex_intro _ x Hx) (ex_intro _ y Hy)) E y) Hy).
  - intros Hg o i j Hij [x Hx] [y Hy]. split; [apply output_binding|].
    apply output_world_eq. intros a. split; intro Ha.
    + exact (Hg j i y a (sym i j Hij) Hy Ha).
    + exact (Hg i j x a Hij Hx Ha).
Qed.

Lemma ni_context_iff {I A} `{Countable A} low (p : I -> computation A)
    (r : forall i, low i i) (s : forall i j, low i j -> low j i) :
  ni_context low p <-> NI low p.
Proof. split; [apply ni_context_elim; assumption|apply ni_context_intro]. Qed.

Definition mix_spec {I A H} `{Countable A} (low : I -> I -> Prop)
    (high : I -> H) (p : I -> computation A) :=
  forall (D : I -> Prop), (forall i j, D i -> D j -> low i j) ->
  forall i j x y, D i -> D j -> observable (p i) x -> observable (p j) y ->
  exists k, D k /\ high k = high i /\ observable (p k) y.

Theorem gni_context_mix {I A H} `{Countable A} low (high : I -> H) (p : I -> computation A)
    (refl : forall i, low i i) (sym : forall i j, low i j -> low j i)
    (inputs : forall i k, low i k -> high k = high i -> k = i) :
  gni_context low p <-> mix_spec low high p.
Proof.
  rewrite gni_context_iff by exact sym. split.
  - intros Hg D Hd i j x y Hi Hj Hx Hy. exists i. split; [exact Hi|].
    split; [reflexivity|exact (Hg i j x y (Hd _ _ Hi Hj) Hx Hy)].
  - intros Hmix i j x y Hij Hx Hy. set (D := fun k => k = i \/ k = j).
    assert (Hd : forall a b, D a -> D b -> low a b).
    { intros a b [Ea|Ea] [Eb|Eb]; subst a b; auto. }
    destruct (Hmix D Hd i j x y (or_introl eq_refl) (or_intror eq_refl) Hx Hy)
      as [k [Hk [He Hr]]].
    rewrite (inputs i k (Hd _ _ (or_introl eq_refl) Hk) He) in Hr. exact Hr.
Qed.

Section Separation.
Context {K A : Type} `{Countable K} `{Countable A}.
Variables (h o : atom) (different : h <> o) (R : K -> A -> Prop).
Variable inhabited_relation : exists k a, R k a.
Definition row (k : K) (a : A) : SMap := output_store h k ∪ output_store o a.
Definition result_relation : W.
Proof.
  refine (exist _ {| worldA_dom := {[h;o]};
    worldA_stores := fun s => exists k a, R k a /\ s = row k a |} _).
  split.
  - destruct inhabited_relation as [k [a Hr]]. exists (row k a),k,a. auto.
  - intros s [k [a [_ ->]]]. unfold row,output_store. rewrite dom_union_L,!dom_singleton_L. set_solver.
Defined.
Definition separated := CtxStar (CtxBind h (CTOver TNat qual_top)) (CtxBind o (CTOver TNat qual_top)).
Lemma row_high k a : row k a !! h = Some (vconst (literal k)).
Proof. apply lookup_union_Some_l,lookup_singleton_eq. Qed.
Lemma row_out k a : row k a !! o = Some (vconst (literal a)).
Proof. unfold row,output_store. rewrite lookup_union_r; [apply lookup_singleton_eq|].
  apply lookup_singleton_ne. congruence. Qed.

Theorem separated_result_iff : res_models result_relation (ctx_denote separated) <->
  forall k a j b, R k a -> R j b -> R k b.
Proof.
  split.
  - intros Hctx k a j b Hka Hjb.
    destruct (ctx_denote_under_star_elim ∅ (CtxBind h (CTOver TNat qual_top))
      (CtxBind o (CTOver TNat qual_top)) result_relation Hctx) as [u [v [Hc [Hle [Hu Hv]]]]].
    assert (Hh : h ∈ world_dom (u : World)) by
      (exact (ty_denote_gas_ret_fvar_world_dom (cty_depth (CTOver TNat qual_top))
        (atom_env_to_lty_env (<[h := TBase TNat]> (store_restrict ∅ (ctx_fv (CtxBind h (CTOver TNat qual_top))))))
        (CTOver TNat qual_top) h u (ctx_denote_under_bind_inv ∅ h (CTOver TNat qual_top) u Hu))).
    assert (Ho : o ∈ world_dom (v : World)) by
      (exact (ty_denote_gas_ret_fvar_world_dom (cty_depth (CTOver TNat qual_top))
        (atom_env_to_lty_env (<[o := TBase TNat]> (store_restrict ∅ (ctx_fv (CtxBind o (CTOver TNat qual_top))))))
        (CTOver TNat qual_top) o v (ctx_denote_under_bind_inv ∅ o (CTOver TNat qual_top) v Hv))).
    assert (H1 : (result_relation : World) (row k a)) by (exists k,a; auto).
    assert (H2 : (result_relation : World) (row j b)) by (exists j,b; auto).
    assert (Hu' : u ⊑ result_relation) by (etransitivity; [exact (res_product_le_l u v Hc)|exact Hle]).
    assert (Hv' : v ⊑ result_relation) by (etransitivity; [exact (res_product_le_r u v Hc)|exact Hle]).
    pose proof (project_store_of_le _ _ _ Hu' H1) as Hs.
    pose proof (project_store_of_le _ _ _ Hv' H2) as Ht.
    set (s := store_restrict (row k a) (world_dom (u : World))) in *.
    set (t := store_restrict (row j b) (world_dom (v : World))) in *.
    assert (Hs1 : s !! h = Some (vconst (literal k))).
    { unfold s. apply storeA_restrict_lookup_some_2; auto using row_high. }
    assert (Ht2 : t !! o = Some (vconst (literal b))).
    { unfold t. apply storeA_restrict_lookup_some_2; auto using row_out. }
    assert (Hp : (res_product u v Hc : World) (s ∪ t)) by
      (exists s,t; repeat split; auto using Hc).
    destruct (res_le_store_lift _ _ _ Hle Hp) as [r [[k' [b' [Hr ->]]] Er]].
    rewrite res_product_dom in Er.
    assert (Eh : vconst (literal k') = vconst (literal k)).
    { pose proof (storeA_restrict_lookup_some_2 _ _ _ _ (row_high k' b')
        (elem_of_union_l _ _ (world_dom (v : World)) Hh)) as E.
      rewrite Er in E. rewrite (lookup_union_Some_l s t h _ Hs1) in E. congruence. }
    assert (Eo : vconst (literal b') = vconst (literal b)).
    { pose proof (storeA_restrict_lookup_some_2 _ _ _ _ (row_out k' b')
        (elem_of_union_r _ (world_dom (u : World)) _ Ho)) as E. rewrite Er in E.
      destruct (s !! o) as [w|] eqn:Es.
      - pose proof (Hc _ _ Hs Ht _ _ _ Es Ht2) as Ew.
        rewrite (lookup_union_Some_l s t o _ Es) in E. congruence.
      - rewrite lookup_union_r in E by exact Es. congruence. }
    injection Eh as Eh. injection Eo as Eo. apply (inj encode_nat) in Eh,Eo. congruence.
  - intros Hmix.
    destruct inhabited_relation as [k0 [a0 H0r]].
    set (pk := fun k => exists a, R k a). set (pa := fun a => exists k, R k a).
    assert (nk : exists k, pk k) by (exists k0,a0; exact H0r).
    assert (na : exists a, pa a) by (exists a0,k0; exact H0r).
    set (u := output_world h pk nk). set (v := output_world o pa na).
    assert (Hc : world_compat u v).
    { apply world_compat_of_disjoint_dom. change (({[h]} : aset) ## {[o]}). set_solver. }
    assert (E : result_relation = res_product u v Hc).
    { apply wfworld_eq_by_dom_stores.
      - rewrite res_product_dom. change (({[h;o]} : aset) = {[h]} ∪ {[o]}). set_solver.
      - intros s. split.
        + intros [k [a [Hr ->]]]. exists (output_store h k), (output_store o a).
          assert (Hk : (u : World) (output_store h k)) by (apply output_member; exists a; exact Hr).
          assert (Ha : (v : World) (output_store o a)) by (apply output_member; exists k; exact Hr).
          repeat split; auto using Hc.
        + intros [s1 [s2 [[k [[a Hka] ->]] [[b [[j Hjb] ->]] [_ ->]]]]].
          exists k,b. split; [eapply Hmix; eauto|reflexivity]. }
    rewrite E. apply ctx_denote_under_star_intro_product.
    + rewrite dom_empty_L. split; [set_solver|exact (over_top_basic TNat)].
    + apply output_binding.
    + apply output_binding.
Qed.
End Separation.

(** The resource interpretation applies only with evidence of at least one
    completed observation. No empty world is constructed in the bridge. *)
Theorem resource_separated_completed
    {K A : Type} `{Countable K} `{Countable A}
    h o (distinct : h <> o) (R : K -> A -> Prop) (ne : exists k v, R k v) :
  res_models (result_relation h o R ne) (ctx_denote (separated h o)) <->
  result_product R (completed_key R).
Proof.
  rewrite completed_product_iff_exchange.
  rewrite (@separated_result_iff K A _ _ _ _ h o distinct R ne).
  unfold result_exchange. firstorder.
Qed.

Definition separated_GNI {I A} `{Countable I} `{Countable A}
    (low : I -> I -> Prop) (p : I -> computation A) :=
  forall h o (distinct : h <> o) (D : I -> Prop)
    (related : forall i j, D i -> D j -> low i j)
    (ne : exists i a, D i /\ observable (p i) a),
    res_models (result_relation h o (fun i a => D i /\ observable (p i) a) ne)
      (ctx_denote (separated h o)).

Theorem separated_GNI_iff {I A} `{Countable I} `{Countable A} low (p : I -> computation A)
    (r : forall i, low i i) (s : forall i j, low i j -> low j i) :
  separated_GNI low p <-> gni_context low p.
Proof.
  rewrite gni_context_iff by exact s. split.
  - intros Hsep i j x y Hij Hx Hy. set (D := fun k => k = i \/ k = j).
    assert (Hd : forall a b, D a -> D b -> low a b).
    { intros a b [Ea|Ea] [Eb|Eb]; subst a b; auto. }
    assert (ne : exists k a, D k /\ observable (p k) a) by
      (exists i,x; split; [left; reflexivity|exact Hx]).
    assert (Hdif : (1%positive : atom) <> 2%positive) by discriminate.
    pose proof (Hsep 1%positive 2%positive Hdif D Hd ne) as Wsep.
    exact (proj2 (proj1 (@separated_result_iff I A _ _ _ _ 1%positive 2%positive Hdif
      (fun k a => D k /\ observable (p k) a) ne) Wsep i x j y
      (conj (or_introl eq_refl) Hx) (conj (or_intror eq_refl) Hy))).
  - intros Hg h o Hne D Hd ne. apply (proj2 (@separated_result_iff I A _ _ _ _ h o Hne _ ne)).
    intros i x j y [Hi Hx] [Hj Hy]. split; [exact Hi|exact (Hg i j x y (Hd _ _ Hi Hj) Hx Hy)].
Qed.

Ltac derive_ni := apply ni_context_intro; apply ni_rule.
Ltac derive_gni :=
  rewrite separated_GNI_iff by (intros; intuition congruence);
  rewrite gni_context_iff by (intros; intuition congruence); apply gni_rule.
Ltac refute_ni := rewrite ni_context_iff by (intros; intuition congruence); rewrite ni_rule.
Ltac refute_gni :=
  rewrite separated_GNI_iff by (intros; intuition congruence);
  rewrite gni_context_iff by (intros; intuition congruence); rewrite gni_rule.
