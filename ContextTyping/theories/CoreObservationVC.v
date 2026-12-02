From ContextTyping Require Export ObservationContexts.

(** Backward propagation of a successful-observation obligation through an
    actual CoreLang redex. Local closure is exactly the SmallStep premise. *)
Definition head_vc (e : tm) (post : tm -> Prop) : Prop :=
  lc_tm e /\
  match e with
  | tlete (tret w) body => post (open_tm 0 w body)
  | tprim op (vconst c) =>
      exists d, prim_step op c d /\ post (tret (vconst d))
  | tapp (vlam _ body) arg => post (open_tm 0 arg body)
  | tapp (vfix t f) arg => post (tapp (open_value 0 arg f) (vfix t f))
  | tmatch (vconst (cbool b)) t f => post (if b then t else f)
  | _ => False
  end.

Lemma head_vc_exact e post :
  head_vc e post <-> exists d, head_step e d /\ post d.
Proof.
  split.
  - intros [Hlc H]. destruct e as [v|e b|op v|f a|v t f]; cbn in H; try contradiction.
    + destruct e; try contradiction. eexists; split; [apply HS_Ret|]; assumption.
    + destruct v; try contradiction. destruct H as [d [Hop Hd]].
      eexists; split; [apply HS_Op|]; eauto.
    + destruct f; try contradiction.
      all: eexists; split; [first [apply HS_Beta|apply HS_Fix]|]; assumption.
    + destruct v; try contradiction. destruct c; try contradiction. destruct b.
      all: eexists; split; [first [apply HS_MatchTrue|apply HS_MatchFalse]|]; assumption.
  - intros [d [H Hd]]. destruct H; split; cbn; eauto.
Qed.

Fixpoint next_vc (e : tm) (post : tm -> Prop) :=
  head_vc e post \/
  match e with
  | tlete e1 body => lc_tm e /\ next_vc e1 (fun d => post (tlete d body))
  | _ => False
  end.

Lemma next_vc_exact e post : next_vc e post <-> exists d, step e d /\ post d.
Proof.
  induction e as [v|e IH b IHb|op a|f a|a t IHt f IHf] in post |- *;
    cbn [next_vc]; rewrite head_vc_exact.
  all: try solve [split; [intros [[d [Hd Hp]]|[]]; eauto using Step_head|
    intros [d [Hd Hp]]; inversion Hd; subst; left; eauto]].
  rewrite IH. split.
  - intros [[d [Hd Hp]]|[Hlc [d [Hd Hp]]]]; eauto using Step_head, Step_let.
  - intros [d [Hd Hp]]. inversion Hd; subst; [left|right]; eauto.
Qed.

Fixpoint infer (depth : nat) (e : tm) (v : value) : Prop :=
  match depth with
  | O => e = tret v /\ lc_value v
  | S n => (e = tret v /\ lc_value v) \/ next_vc e (fun d => infer n d v)
  end.

Theorem infer_sound n e v : infer n e v -> steps e (tret v).
Proof.
  induction n in e |- *; cbn [infer].
  - intros [-> H]. apply value_reduction_any_ctx; auto.
  - intros [[-> H]|H]; [apply value_reduction_any_ctx; auto|].
    apply next_vc_exact in H as [d [Hd H]]. eapply Steps_step; eauto.
Qed.
Theorem infer_complete e v : steps e (tret v) -> exists n, infer n e v.
Proof.
  intro H. remember (tret v) as r eqn:Er. induction H.
  - subst. exists 0. split; [reflexivity|now apply lc_ret_iff_value in H].
  - destruct (IHsteps Er) as [n Hn]. exists (S n); right.
    apply next_vc_exact. eauto.
Qed.
Theorem infer_exact e v : (exists n, infer n e v) <-> steps e (tret v).
Proof. split; [intros [n H]; eapply infer_sound; eauto|apply infer_complete]. Qed.

Definition inferred_image `{Countable A} (p : computation A) (a : A) :=
  exists tape n, infer n (residual p tape emit_value) (vconst (literal a)).

Theorem inferred_observable `{Countable A} (p : computation A) a :
  inferred_image p a <-> observable p a.
Proof.
  unfold inferred_image, observable. split.
  - intros [t [n Hn]]. exists t. split; [eapply infer_sound; exact Hn|apply literal_context_type].
  - intros [t [Hr _]]. exists t. now apply infer_complete.
Qed.

Corollary infer_NI {I A} `{Countable A} low (p : I -> computation A)
    (r : forall i, low i i) (s : forall i j, low i j -> low j i) :
  ni_context low p <-> forall i j x y, low i j ->
    inferred_image (p i) x -> inferred_image (p j) y -> x = y.
Proof.
  setoid_rewrite inferred_observable. split; [apply ni_context_elim; assumption|apply ni_context_intro].
Qed.
Corollary infer_GNI {I A} `{Countable A} low (p : I -> computation A)
    (s : forall i j, low i j -> low j i) :
  gni_context low p <-> forall i j x y, low i j ->
    inferred_image (p i) x -> inferred_image (p j) y -> inferred_image (p i) y.
Proof. setoid_rewrite inferred_observable. apply gni_context_iff; assumption. Qed.

Corollary infer_separated_GNI {I A} `{Countable I} `{Countable A} low (p : I -> computation A)
    (r : forall i, low i i) (s : forall i j, low i j -> low j i) :
  separated_GNI low p <-> forall i j x y, low i j ->
    inferred_image (p i) x -> inferred_image (p j) y -> inferred_image (p i) y.
Proof. rewrite separated_GNI_iff by assumption. apply infer_GNI; assumption. Qed.
