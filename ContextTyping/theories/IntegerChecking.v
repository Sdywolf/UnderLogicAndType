From ContextTyping Require Export CompletedChecking.
From ContextTyping Require Import PublicResultTyping TypingRegular.
From ContextBasicDenotation Require Import StoreTyping BasicTypingFormula TermEval.
From CoreLang Require Export IntegerExpressions.
From CoreLang Require Import NatIteration ErasedInference BasicTypingProps.
From Denotation Require Import Notation Context.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith Lia.
Local Remove Hints store_lookup store_insert store_singleton store_empty : typeclass_instances.

Definition read_integer (s : StoreT) x :=
  match s !! x with Some (vconst (cnat n)) => signed_of_nat n | _ => 0%Z end.

Lemma read_integer_some (s : StoreT) x n : s !! x = Some (vconst (cnat n)) ->
  int_value (read_integer s x) = vnat n.
Proof. intro H. unfold read_integer. rewrite H. apply int_value_of_nat. Qed.

Lemma read_integer_agrees (s t : StoreT) (X : aset) :
  store_restrict s X = store_restrict t X ->
  forall x, x ∈ X -> read_integer s x = read_integer t x.
Proof.
  intros E x Hx. unfold read_integer.
  assert (same : forall (r : StoreT), (store_restrict r X : StoreT) !! x = r !! x).
  { intro r. destruct (r !! x) as [u|] eqn:H.
    - now apply storeA_restrict_lookup_some_2.
    - now apply storeA_restrict_lookup_none_l. }
  now rewrite <- (same s), E, (same t).
Qed.

Definition integer_env (G : gmap atom ty) := map_Forall (fun _ A => A = TBase TNat) G.

Theorem integer_world_result Γ p T :
  context_typing_wf ∅ Γ (integer_term p) T ->
  let G := ctx_erasure_under ∅ Γ in
  integer_env G -> integer_scoped (dom G) p ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ ->
  forall s, (m : WorldT) s -> forall v,
  tm_eval_in_store s (integer_term p) v <-> v = int_value (integer_denote (read_integer s) p).
Proof.
  intros Hwf G HG HS m Hctx s Hs v. set (D := dom G).
  assert (Hfv : fv_tm (integer_term p) ⊆ D).
  { etransitivity; [exact (context_typing_wf_fv_tm_subset _ _ _ _ Hwf)|].
    apply ctx_erasure_under_erase_ctx_dom_subset. }
  pose proof (ctx_denote_under_basic_world ∅ Γ m Hctx) as Hworld.
  assert (closed : wfworld_closed_on D m).
  { eapply basic_world_formula_wfworld_closed_on_atoms; [|exact Hworld].
    rewrite atom_store_to_lvar_store_dom. reflexivity. }
  destruct (closed s Hs) as [HC HL].
  pose proof (basic_world_formula_atom_env_dom_subset _ _ Hworld) as Hd.
  apply basic_world_formula_models_iff in Hworld as [_ [_ [_ Hstores]]].
  assert (row : represents_integers D (store_restrict s D) (read_integer s)).
  { intros x Hx.
    assert (Hsdom : x ∈ dom s) by (rewrite (wfworld_store_dom m s Hs); apply Hd; exact Hx).
    apply elem_of_dom in Hsdom as [u Hu].
    assert (Hin : (res_lift_free m : LWorldT) (lstore_lift_free s)) by (exists s; auto).
    assert (Htype : G !! x = Some (TBase TNat)).
    { destruct (proj1 (elem_of_dom (D := gset atom) G x) Hx) as [A E].
      rewrite <- (map_Forall_lookup_1 _ _ _ _ HG E). exact E. }
    assert (HuTy : value_has_type ∅ u (TBase TNat)).
    { eapply (Hstores _ Hin (LVFree x)); [now rewrite atom_store_to_lvar_store_lookup_free|
        now rewrite lstore_lift_free_lookup_free]. }
    destruct (basic_typing_nat_canonical_form _ HuTy) as [n ->].
    rewrite (read_integer_some s x n Hu). eapply storeA_restrict_lookup_some_2; eauto. }
  rewrite <- (tm_eval_in_store_restrict_fv_subset s _ _ D Hfv).
  unfold tm_eval_in_store. rewrite expr_eval_in_store_no_bvars_iff by
    (first [apply lc_lstore_lift_free|now rewrite lstore_free_part_lift_free]).
  rewrite lstore_free_part_lift_free, subst_map_tm_eq_msubst.
  apply (integer_term_runs D p _ _ HS); auto.
  intros x Hx. apply elem_of_dom in Hx as [u Hu]. apply storeA_restrict_lookup_some in Hu. tauto.
Qed.

Definition integer_agreement_vc X p := forall r t : atom -> Z,
  (forall x, x ∈ (X : aset) -> r x = t x) -> integer_denote r p = integer_denote t p.
Theorem integer_public_result Γ p X :
  context_typing_wf ∅ Γ (integer_term p) (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  integer_env (ctx_erasure_under ∅ Γ) -> integer_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  integer_agreement_vc (lvars_fv X) p -> completed_nat_agreement Γ (integer_term p) X.
Proof.
  intros Hwf G S VC. split; [exact Hwf|]. intros m Hctx.
  pose proof (integer_world_result Γ p _ Hwf G S m Hctx) as run. split.
  - intros s v Hs Hv. apply (run s Hs) in Hv. subst. eexists; reflexivity.
  - intros s t u v Hs Ht E Hu Hv. apply (run s Hs) in Hu. apply (run t Ht) in Hv.
    rewrite Hu, Hv. f_equal. apply VC. now apply read_integer_agrees.
Qed.

(** Reconstruct equalities only for publicly visible variables. Branch facts
    stay in the context across lets; [lia] handles each feasible path. *)
Ltac integer_syntax p :=
  let c := eval hnf in p in
  lazymatch c with
  | ILet ?x ?a ?b => let a := integer_syntax a in let b := integer_syntax b in constr:(ILet x a b)
  | IIfLess ?a ?b ?t ?f => let t := integer_syntax t in let f := integer_syntax f in constr:(IIfLess a b t f)
  | _ => c
  end.

Ltac reduce_integer_paths :=
  repeat match goal with |- context [integer_denote ?r ?p] =>
    let tree := integer_syntax p in progress change (integer_denote r p) with (integer_denote r tree)
  end;
  cbn [integer_denote operand_denote]; unfold bind_integer;
  repeat first [rewrite decide_True by reflexivity | rewrite decide_False by discriminate].

Ltac solve_integer_vc :=
  let r := fresh "r" in let t := fresh "t" in let agree := fresh "agree" in
  unfold integer_agreement_vc; intros r t agree; reduce_integer_paths;
  repeat multimatch goal with
  | |- context [t ?x] =>
      let E := fresh "public_eq" in
      assert (E : r x = t x) by (apply agree; apply (bool_decide_unpack _); vm_compute; reflexivity);
      rewrite <- E; clear E
  end;
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end;
  lia.

Ltac integer_local_closure :=
  match goal with |- lc_tm ?e =>
    apply (basic_typing_regular_tm (gset_to_gmap (TBase TNat) (fv_tm e)) e (TBase TNat)),
      (proj2 (erased_inference_sound 128)); vm_compute; reflexivity
  end.
Ltac solve_integer_scope :=
  cbn [integer_scoped operand_bound]; repeat split;
  first [integer_local_closure | apply (bool_decide_unpack _); vm_compute; reflexivity].

Definition check_integer_public Γ p X
    (G : integer_env (ctx_erasure_under ∅ Γ))
    (scope : integer_scoped (dom (ctx_erasure_under ∅ Γ)) p)
    (vc : integer_agreement_vc (lvars_fv X) p)
    `{ErasedCheck Γ (integer_term p) (TBase TNat)} :
    ModeChecking CompletedExecutions Γ (integer_term p) (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof.
  destruct (context_wf_dec ∅ Γ) as [HC|]; [|apply unknown_answer].
  destruct (type_wf_dec 0 (dom (erase_ctx Γ)) (CTDot X (CTPersist (CTOver TNat qual_top)))) as [HT|]; [|apply unknown_answer].
  destruct erased_ok eqn:E; [|apply unknown_answer].
  apply verified_answer, CheckedCompletedLow, integer_public_result; auto.
  split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [exact HT|exact (erased_proof E)].
Defined.

#[export] Hint Extern 0 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with
   | CTDot ?X _ =>
       let p := open_constr:(_ : int_expr) in unify e (integer_term p);
       refine (check_integer_public G p X _ _ _);
       [apply map_Forall_to_list; vm_compute; repeat constructor
       |solve_integer_scope |solve_integer_vc]
   end) : typeclass_instances.
