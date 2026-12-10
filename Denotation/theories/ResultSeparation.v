From ContextAlgebra Require Import ResultSeparation.
From Denotation Require Import Notation TypeEquivTermBase.
From CoreLang Require Import StrongNormalization.

(** The input is always the original term and world. [tm_fiber_result_on]
    retains the association between projected inputs and their results. *)
Section CoreResults.
  Context (m : WfWorldT) (X : aset) (e : tm).
  Local Notation F := (tm_fiber_result_on m X e).

  Definition input_key (a : StoreT) : Prop :=
    exists s, worldA_stores (m : WorldT) s /\ store_restrict s X = a.

  Definition total_result_separation :=
    (forall s, worldA_stores (m : WorldT) s ->
       must_terminating (lstore_instantiate_tm (lstore_lift_free s) e)) /\
    result_product F input_key.

  Definition completed_result_separation := result_product F (completed_key F).

  Lemma fiber_input_key a v : F a v -> input_key a.
  Proof. intros [s [Hs [Ha _]]]. now exists s. Qed.

  Lemma total_input_key_completes
      (total : forall s, worldA_stores (m : WorldT) s ->
         must_terminating (lstore_instantiate_tm (lstore_lift_free s) e)) a :
    input_key a -> completed_key F a.
  Proof.
    intros [s [Hs Ha]]. destruct (must_terminating_reaches_result _ (total s Hs))
      as [v Hv]. exists v, s. auto.
  Qed.

  Theorem total_separation_iff :
    total_result_separation <->
    (forall s, worldA_stores (m : WorldT) s ->
       must_terminating (lstore_instantiate_tm (lstore_lift_free s) e)) /\
    completed_result_separation.
  Proof.
    unfold total_result_separation, completed_result_separation.
    split; intros [Ht Hp]; split; try assumption.
    - apply (proj1 (total_completed_product F input_key fiber_input_key
                      (total_input_key_completes Ht))), Hp.
    - apply (proj2 (total_completed_product F input_key fiber_input_key
                      (total_input_key_completes Ht))), Hp.
  Qed.

  Theorem completed_separation_mix :
    completed_result_separation <->
    forall a b x y, F a x -> F b y -> F a y.
  Proof. apply completed_product_iff_exchange. Qed.

  Theorem completed_separation_singleton :
    singleton_result_capabilities F <->
    (exists a, completed_key F a) /\ completed_result_separation.
  Proof. apply singleton_capabilities_iff. Qed.
End CoreResults.

(** A returned secret has a unique value in each key containing that
    variable. Two admissible stores with distinct values give two completed
    executions, and inversion excludes every matching execution at the first
    key. The other variables and the size of the world are unrestricted. *)
Theorem returned_key_refutes_separation (m : WfWorldT) (X : aset) x
    (s t : StoreT) u v :
  x ∈ X ->
  (forall q, worldA_stores (m : WorldT) q -> store_closed q) ->
  worldA_stores (m : WorldT) s -> worldA_stores (m : WorldT) t ->
  s !! x = Some u -> t !! x = Some v -> u <> v ->
  ~ completed_result_separation m X (tret (vfvar x)).
Proof.
  intros Hx Hclosed Hs Ht Hsu Htv Hneq.
  eapply unmatched_result_refutes with
    (a := store_restrict s X) (b := store_restrict t X) (x := u) (y := v).
  - exists s. split; [exact Hs|]. split; [reflexivity|].
    apply tm_eval_in_store_ret_fvar_lookup; auto.
  - exists t. split; [exact Ht|]. split; [reflexivity|].
    apply tm_eval_in_store_ret_fvar_lookup; auto.
  - intros [q [Hq [Hkey Hrun]]].
    assert (Hqu : q !! x = Some u).
    { apply (storeA_restrict_lookup_some q X x u). change
        ((store_restrict q X : StoreT) !! x = Some u).
      rewrite Hkey. apply storeA_restrict_lookup_some_2; assumption. }
    assert (Hxq : x ∈ dom q) by (apply elem_of_dom; eauto).
    pose proof (tm_eval_in_store_ret_fvar_inv q x v (Hclosed q Hq) Hxq Hrun) as Hqv.
    apply Hneq. apply (inj Some). transitivity (q !! x); [symmetry; exact Hqu|exact Hqv].
Qed.
