From ContextTyping Require Import NumericInputWorld.
From Denotation Require Import Notation Context.
From ContextAlgebra Require Import ResourceInterfaceFacts.
From ContextBase Require Import BaseTactics.

Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Definition varies_only (m : WfWorldT) (x : atom) := forall s t,
  (m : WorldT) s -> (m : WorldT) t -> forall y, y <> x -> s !! y = t !! y.

Lemma fixed_projection m x D s t : varies_only m x -> x ∉ D ->
    (m : WorldT) s -> (m : WorldT) t -> store_restrict s D = store_restrict t D.
Proof.
  intros varies Hx Hs Ht. apply map_eq. intro y. rewrite !storeA_restrict_lookup.
  destruct decide; [apply (varies s t Hs Ht); set_solver|reflexivity].
Qed.

Lemma split_single_variation m x (D E : aset) :
  varies_only m x -> D ## E -> D ∪ E ⊆ world_dom (m : WorldT) ->
  exists C : world_compat (res_restrict m D) (res_restrict m E),
    res_product (res_restrict m D) (res_restrict m E) C ⊑ m.
Proof.
  intros varies disj within.
  assert (Du : world_dom (res_restrict m D : WorldT) = D) by (rewrite res_restrict_dom; set_solver).
  assert (Dv : world_dom (res_restrict m E : WorldT) = E) by (rewrite res_restrict_dom; set_solver).
  assert (C : world_compat (res_restrict m D) (res_restrict m E)).
  { apply world_compat_of_disjoint_dom. now rewrite Du,Dv. }
  exists C. apply res_le_of_projection_eq. rewrite res_product_dom,Du,Dv.
  apply wfworld_eq_by_dom_stores.
  - rewrite res_restrict_dom,res_product_dom,Du,Dv. set_solver.
  - intro r. split.
    + intros [s [Hs <-]]. rewrite storeA_restrict_union_same.
      exists (store_restrict s D),(store_restrict s E).
      assert (HD : (res_restrict m D : WorldT) (store_restrict s D)) by (exists s; auto).
      assert (HE : (res_restrict m E : WorldT) (store_restrict s E)) by (exists s; auto).
      repeat split; auto using C.
    + intros [a [b [[s [Hs <-]] [[t [Ht <-]] [_ ->]]]]].
      destruct (decide (x ∈ D)).
      * exists s; split; [exact Hs|]. rewrite storeA_restrict_union_same.
        now rewrite (fixed_projection _ _ E s t varies ltac:(set_solver) Hs Ht).
      * exists t; split; [exact Ht|]. rewrite storeA_restrict_union_same.
        now rewrite (fixed_projection _ _ D t s varies ltac:(set_solver) Ht Hs).
Qed.

Lemma restrict_numeric_rows m D : numeric_rows m -> numeric_rows (res_restrict m D).
Proof.
  intros rows r [s [Hs <-]] y v Hv. apply storeA_restrict_lookup_some in Hv as [_ Hv].
  exact (rows s Hs y v Hv).
Qed.
Lemma restrict_varies_only m x D : varies_only m x -> varies_only (res_restrict m D) x.
Proof.
  intros varies a b [s [Hs <-]] [t [Ht <-]] y Hy. rewrite !storeA_restrict_lookup.
  destruct decide; [apply varies; assumption|reflexivity].
Qed.

Inductive probe_context : ctx -> Prop :=
| ProbeOrdinary Γ : numeric_context Γ -> probe_context Γ
| ProbeComma Γ Δ : probe_context Γ -> probe_context Δ -> probe_context (CtxComma Γ Δ)
| ProbeStar Γ Δ : probe_context Γ -> probe_context Δ -> probe_context (CtxStar Γ Δ).

Lemma probe_context_admits Γ : probe_context Γ -> forall Σ (m : WfWorldT) x,
  numeric_rows m -> varies_only m x -> basic_ctx (dom Σ) Γ ->
  ctx_dom Γ ⊆ world_dom (m : WorldT) -> m ⊨ ctx_denote_under Σ Γ.
Proof.
  induction 1 as [Γ flat|Γ Δ _ IH _ JH|Γ Δ _ IH _ JH]; intros Σ m x rows varies wf HD.
  - apply numeric_rows_admit; assumption.
  - destruct wf as [Hg [Hd _]]. cbn [ctx_dom] in HD. apply ctx_denote_under_comma_intro; [exact Hg| |].
    + apply (IH _ _ x); auto; set_solver.
    + apply (JH _ _ x); auto; [|set_solver].
      change (basic_ctx (dom ((Σ : gmap atom ty) ∪ erase_ctx Γ : gmap atom ty)) Δ).
      rewrite dom_union_L, (basic_ctx_erase_dom _ _ Hg). exact Hd.
  - destruct wf as [Hg [Hd disj]]. cbn [ctx_dom] in HD.
    destruct (split_single_variation _ x _ _ varies disj HD) as [C HC].
    eapply res_models_kripke; [exact HC|].
    apply ctx_denote_under_star_intro_product; [exact Hg| |].
    + apply (IH _ _ x); auto using restrict_numeric_rows,restrict_varies_only.
      rewrite res_restrict_dom. set_solver.
    + apply (JH _ _ x); auto using restrict_numeric_rows,restrict_varies_only.
      rewrite res_restrict_dom. set_solver.
Qed.
