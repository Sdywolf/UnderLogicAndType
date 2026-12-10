From ContextTyping Require Export CompletedChecking.
From ContextTyping Require Import PublicResultTyping TypingRegular AgreementWitness NumericInputWorld.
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

Lemma read_integer_encoded (s : StoreT) x z : s !! x = Some (int_value z) -> read_integer s x = z.
Proof. intros E. unfold read_integer. rewrite E. change (default 0%Z (decode_nat (encode_nat z)) = z). rewrite (decode_encode_nat z). reflexivity. Qed.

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

Lemma integer_input_lookup Γ (m : WfWorldT) : m ⊨ ctx_denote_under ∅ Γ ->
  let G := ctx_erasure_under ∅ Γ in integer_env G ->
  forall s, (m : WorldT) s -> forall x, x ∈ dom G -> s !! x = Some (int_value (read_integer s x)).
Proof.
  intros Hctx G HG s Hs x Hx. pose proof (ctx_denote_under_basic_world ∅ Γ m Hctx) as Hworld.
  pose proof (basic_world_formula_atom_env_dom_subset _ _ Hworld) as Hd.
  apply basic_world_formula_models_iff in Hworld as [_ [_ [_ Hstores]]].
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
  rewrite (read_integer_some s x n Hu). exact Hu.
Qed.

Lemma lift_integer_rows Γ e T (P : (atom -> Z) -> value -> Prop) :
  context_typing_wf ∅ Γ e T -> let G := ctx_erasure_under ∅ Γ in integer_env G ->
  (forall σ ρ, dom σ ⊆ dom G -> closed_env σ -> lc_env σ -> represents_integers (dom G) σ ρ ->
    forall v, steps (msubst σ e) (tret v) <-> P ρ v) ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ -> forall s, (m : WorldT) s ->
    forall v, tm_eval_in_store s e v <-> P (read_integer s) v.
Proof.
  intros Hwf G HG exact_rows m Hctx s Hs v. set (D := dom G).
  assert (Hfv : fv_tm e ⊆ D).
  { etransitivity; [exact (context_typing_wf_fv_tm_subset _ _ _ _ Hwf)|].
    apply ctx_erasure_under_erase_ctx_dom_subset. }
  pose proof (ctx_denote_under_basic_world ∅ Γ m Hctx) as Hworld.
  assert (closed : wfworld_closed_on D m).
  { eapply basic_world_formula_wfworld_closed_on_atoms; [|exact Hworld].
    rewrite atom_store_to_lvar_store_dom. reflexivity. }
  destruct (closed s Hs) as [HC HL].
  assert (row : represents_integers D (store_restrict s D) (read_integer s)).
  { intros x Hx. eapply storeA_restrict_lookup_some_2; [|exact Hx].
    exact (integer_input_lookup Γ m Hctx HG s Hs x Hx). }
  rewrite <- (tm_eval_in_store_restrict_fv_subset s _ _ D Hfv).
  unfold tm_eval_in_store. rewrite expr_eval_in_store_no_bvars_iff by
    (first [apply lc_lstore_lift_free|now rewrite lstore_free_part_lift_free]).
  rewrite lstore_free_part_lift_free, subst_map_tm_eq_msubst.
  apply exact_rows; auto.
  intros x Hx. apply elem_of_dom in Hx as [u Hu]. apply storeA_restrict_lookup_some in Hu. tauto.
Qed.

Theorem integer_world_result Γ p T :
  context_typing_wf ∅ Γ (integer_term p) T ->
  let G := ctx_erasure_under ∅ Γ in
  integer_env G -> integer_scoped (dom G) p ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ ->
  forall s, (m : WorldT) s -> forall v,
  tm_eval_in_store s (integer_term p) v <-> v = int_value (integer_denote (read_integer s) p).
Proof.
  intros wf G HG S. apply (lift_integer_rows Γ (integer_term p) T (fun r v => v = int_value (integer_denote r p)) wf HG).
  intros σ ρ D C L row. exact (integer_term_runs _ _ σ ρ S D C L row).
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

Fixpoint persistent_columns (Σ : gmap atom ty) (Γ : ctx) : aset :=
  match Γ with
  | CtxBind x (CTPersist A) =>
      match context_wf_dec (dom Σ) (CtxBind x (CTPersist A)) with left _ => {[x]} | right _ => ∅ end
  | CtxComma L R =>
      let Σ' := store_restrict Σ (ctx_fv Γ) in
      persistent_columns Σ' L ∪ persistent_columns (Σ' ∪ erase_ctx L) R
  | _ => ∅
  end.

Lemma persistent_columns_agree Σ Γ (m : WfWorldT) : m ⊨ ctx_denote_under Σ Γ ->
  forall s t, (m : WorldT) s -> (m : WorldT) t ->
  forall x, x ∈ persistent_columns Σ Γ -> read_integer s x = read_integer t x.
Proof.
  induction Γ as [|y A|L IHL R IHR| |] in Σ |- *; intros Hctx s t Hs Ht x Hx;
    cbn [persistent_columns] in Hx; try solve [set_solver].
  - destruct A; try solve [set_solver]. destruct context_wf_dec as [G|]; [|set_solver].
    assert (x = y) by set_solver. subst x.
    destruct (ctx_bind_persist_singleton_projection Σ y A m G Hctx) as [u [_ one]].
    eapply read_integer_agrees.
    + transitivity u; [|symmetry]; eapply res_restrict_singleton_store_eq; eauto.
    + apply elem_of_union_r, elem_of_singleton_2. reflexivity.
  - cbn [ctx_denote_under] in Hctx. apply res_models_and_iff in Hctx as [_ Hctx].
    apply res_models_and_iff in Hctx as [HL HR]. apply elem_of_union in Hx as [Hx|Hx].
    + exact (IHL _ HL s t Hs Ht x Hx).
    + exact (IHR _ HR s t Hs Ht x Hx).
Qed.

Theorem integer_low_result Γ p :
  context_typing_wf ∅ Γ (integer_term p) (CTPersist (CTOver TNat qual_top)) ->
  integer_env (ctx_erasure_under ∅ Γ) -> integer_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  integer_agreement_vc (persistent_columns ∅ Γ) p -> completed_nat_persistent Γ (integer_term p).
Proof.
  intros Hwf G S VC. split; [exact Hwf|]. intros m Hctx.
  pose proof (integer_world_result Γ p _ Hwf G S m Hctx) as run. split.
  - intros s v Hs Hv. apply (run s Hs) in Hv. subst. eexists; reflexivity.
  - intros s t u v Hs Ht Hu Hv. apply (run s Hs) in Hu. apply (run t Ht) in Hv.
    rewrite Hu, Hv. f_equal. apply VC. exact (persistent_columns_agree _ _ m Hctx s t Hs Ht).
Qed.

Definition affine_qual x (a b : Z) : type_qualifier :=
  tqual ({[LVBound 0; LVFree x]})
    (fun row => exists z, (lso_store row : gmap logic_var value) !! LVFree x = Some (int_value z) /\
      (lso_store row : gmap logic_var value) !! LVBound 0 = Some (int_value (a*z+b)%Z)).

Definition affine_row x (u v : value) : LStoreOn (V := value) {[LVBound 0; LVFree x]}.
Proof.
  refine {| storeAO_store := <[LVBound 0 := v]> ({[LVFree x := u]} : gmap logic_var value) |}.
  rewrite dom_insert_L, dom_singleton_L. reflexivity.
Defined.

Lemma affine_observation s x z a b : (s : StoreT) !! x = Some (int_value z) ->
  exists row, result_row_agrees (affine_qual x a b) row s (int_value (a*z+b)%Z) /\
    qual_prop (affine_qual x a b) row.
Proof.
  intro H. exists (affine_row x (int_value z) (int_value (a*z+b)%Z)).
  assert (out : (lso_store (affine_row x (int_value z) (int_value (a*z+b)%Z)) : gmap logic_var value)
    !! LVBound 0 = Some (int_value (a*z+b)%Z)) by apply lookup_insert_eq.
  assert (arg : (lso_store (affine_row x (int_value z) (int_value (a*z+b)%Z)) : gmap logic_var value)
    !! LVFree x = Some (int_value z)).
  { change ((<[LVBound 0 := int_value (a*z+b)%Z]> ({[LVFree x := int_value z]} : gmap logic_var value)) !! LVFree x = Some (int_value z)).
    rewrite lookup_insert_ne by discriminate. apply lookup_singleton_eq. }
  split.
  - intros k Hk. change (k ∈ ({[LVBound 0; LVFree x]} : lvset)) in Hk.
    assert (k = LVBound 0 \/ k = LVFree x) as Ek by set_solver. destruct Ek as [Ek|Ek]; subst k; [exact out|now rewrite H].
  - exists z. auto.
Qed.

Theorem integer_affine_result Γ p x a b :
  context_typing_wf ∅ Γ (integer_term p) (CTOver TNat (affine_qual x a b)) ->
  integer_env (ctx_erasure_under ∅ Γ) -> integer_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  x ∈ dom (ctx_erasure_under ∅ Γ) ->
  (forall r, integer_denote r p = (a*r x+b)%Z) ->
  completed_nat_over Γ (integer_term p) (affine_qual x a b).
Proof.
  intros wf G S Hx VC. split; [exact wf|]. intros m Hctx s v Hs Hv.
  apply (integer_world_result Γ p _ wf G S m Hctx s Hs) in Hv. rewrite Hv, VC.
  split; [eexists; reflexivity|]. apply affine_observation. exact (integer_input_lookup Γ m Hctx G s Hs x Hx).
Qed.

Definition answer_integer Γ p T (HT : erase_ty T = TBase TNat)
    (rule : context_typing_wf ∅ Γ (integer_term p) T -> checked_judgment Γ (integer_term p) CompletedExecutions T)
    `{ErasedCheck Γ (integer_term p) (TBase TNat)} : ModeChecking CompletedExecutions Γ (integer_term p) T.
Proof.
  destruct (context_wf_dec ∅ Γ) as [HC|]; [|apply unknown_answer].
  destruct (type_wf_dec 0 (dom (erase_ctx Γ)) T) as [HW|]; [|apply unknown_answer].
  destruct erased_ok eqn:E; [|apply unknown_answer]. apply verified_answer, rule.
  split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [exact HW|rewrite HT; exact (erased_proof E)].
Defined.

Ltac numeric_environment := apply map_Forall_to_list; vm_compute; repeat constructor.
Ltac solve_affine_vc :=
  intro; reduce_integer_paths;
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end; lia.

#[export] Hint Extern 0 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with
   | CTPersist _ =>
       let p := open_constr:(_ : int_expr) in unify e (integer_term p);
       refine (answer_integer G p T eq_refl _); intro wf;
       apply CheckedCompletedPersist, integer_low_result;
       [assumption|numeric_environment|solve_integer_scope|solve_integer_vc]
   | CTOver TNat (affine_qual ?x ?a ?b) =>
       let p := open_constr:(_ : int_expr) in unify e (integer_term p);
       refine (answer_integer G p T eq_refl _); intro wf;
       apply CheckedCompletedOver, integer_affine_result;
       [assumption|numeric_environment|solve_integer_scope|
        apply (bool_decide_unpack _); vm_compute; reflexivity|solve_affine_vc]
   end) : typeclass_instances.

(** An optional pair of input rows proposes a witness. Domain membership,
    public equality, both completions and the differing observation must
    all be reconstructed before the checker can report a refutation. *)
Class IntegerProbe (Γ : ctx) (X : lvset) := {
  probe_integer_left : gmap atom Z; probe_integer_right : gmap atom Z
}.
Definition integer_store (s : gmap atom Z) : gmap atom value := int_value <$> s.
Lemma integer_store_numeric s : numeric_store (integer_store s).
Proof.
  intros x u. unfold integer_store. rewrite lookup_fmap. destruct (s !! x); simpl; [|discriminate].
  intros [= <-]. eexists; reflexivity.
Qed.

Definition integer_refutation Γ p X s t :
  context_typing_wf ∅ Γ (integer_term p) (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  numeric_context Γ -> integer_env (ctx_erasure_under ∅ Γ) ->
  integer_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  dom s = ctx_dom Γ -> dom t = ctx_dom Γ ->
  store_restrict (integer_store s) (lvars_fv X) = store_restrict (integer_store t) (lvars_fv X) ->
  int_value (integer_denote (read_integer (integer_store s)) p) <>
    int_value (integer_denote (read_integer (integer_store t)) p) ->
  agreement_witness Γ (integer_term p) X.
Proof.
  intros wf flat G S Ds Dt pub bad. set (m := numeric_world (ctx_dom Γ)).
  assert (Hctx : m ⊨ ctx_denote_under ∅ Γ).
  { apply numeric_context_admits; [exact flat|exact (proj1 wf)|reflexivity]. }
  assert (member : forall row, dom row = ctx_dom Γ -> (m : WorldT) (integer_store row)).
  { intros row D. split; [unfold integer_store; now rewrite dom_fmap_L|apply integer_store_numeric]. }
  refine {| witness_world := m; witness_left := integer_store s; witness_right := integer_store t;
    witness_admissible := Hctx; left_member := member s Ds; right_member := member t Dt;
    public_inputs_agree := pub; observations_differ := bad |}.
  all: apply (integer_world_result Γ p _ wf G S m Hctx); auto.
Defined.

Ltac integer_typing_wf :=
  split; [unfold wf_ctx_under; rewrite dom_empty_L; apply ctx_wf_checked; vm_compute; reflexivity|];
  split; [apply (@bool_decide_unpack _ (type_wf_dec 0 _ _)); vm_compute; reflexivity|
    apply (proj2 (erased_inference_sound 128)); vm_compute; reflexivity].

#[export] Hint Extern 1 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTDot ?X _ =>
    let p := open_constr:(_ : int_expr) in unify e (integer_term p);
    let rows := constr:(_ : IntegerProbe G X) in
    let s := constr:(@probe_integer_left G X rows) in let t := constr:(@probe_integer_right G X rows) in
    let W := fresh "witness" in
    assert (W : agreement_witness G e X) by
      (eapply (integer_refutation G p X s t);
       [integer_typing_wf
       |repeat constructor|numeric_environment|solve_integer_scope|vm_compute; reflexivity|vm_compute; reflexivity|
        vm_compute; reflexivity|vm_compute; discriminate]);
    exact {| check_mode_status := Refuted; check_mode_evidence := fun F => ltac:(discriminate);
             check_mode_counterexample := fun _ => CounterexampleNI G e X W |}
  end) : typeclass_instances.
