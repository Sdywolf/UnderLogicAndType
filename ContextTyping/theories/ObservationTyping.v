From CoreLang Require Export Sugar LocallyNamelessExtra.
From ContextTyping Require Export LowContextType Typing PrimOpConcreteContext.
From Denotation Require Import ConstDenoteBase.
From ContextBasicDenotation Require Import BasicTypingFormula.
From ContextTypeLanguage Require Import WF.

(** Residual CoreLang programs are indexed by the finite list of unbounded
    choices. Boolean choices remain nondeterministic inside CoreLang. *)
Inductive computation (A : Type) : Type :=
| finish (a : A)
| diverge
| branch (b : bool) (p q : computation A)
| choose (p q : computation A)
| draw (next : nat -> computation A)
| call (p : computation A).
Arguments finish {A}.
Arguments diverge {A}.
Arguments branch {A}.
Arguments choose {A}.
Arguments draw {A}.
Arguments call {A}.

Fixpoint bind {A B} (p : computation A) (f : A -> computation B) : computation B :=
  match p with
  | finish a => f a
  | diverge => diverge
  | branch b p q => branch b (bind p f) (bind q f)
  | choose p q => choose (bind p f) (bind q f)
  | draw k => draw (fun n => bind (k n) f)
  | call p => call (bind p f)
  end.

Fixpoint image {A} (p : computation A) (a : A) : Prop :=
  match p with
  | finish x => x = a
  | diverge => False
  | branch b p q => if b then image p a else image q a
  | choose p q => image p a \/ image q a
  | draw k => exists n, image (k n) a
  | call p => image p a
  end.

Lemma image_bind {A B} (p : computation A) (k : A -> computation B) b :
  image (bind p k) b <-> exists a, image p a /\ image (k a) b.
Proof.
  induction p; cbn.
  - split; [intros H; eexists; split; [reflexivity|exact H]|intros [? [<- H]]; exact H].
  - firstorder.
  - destruct b0; assumption.
  - rewrite IHp1, IHp2. firstorder.
  - setoid_rewrite H. firstorder.
  - exact IHp.
Qed.

Definition loop_value :=
  vfix (TArrow TUnit TNat)
    (vlam (TArrow TUnit TNat) (tapp (vbvar 0) (vconst cunit))).
Definition bottom := tapp loop_value (vconst cunit).
Definition loop_unfolded :=
  tapp (vlam (TArrow TUnit TNat) (tapp (vbvar 0) (vconst cunit))) loop_value.

Lemma bottom_lc : lc_tm bottom.
Proof. unfold bottom, loop_value. repeat first [apply LC_fix with (L := ∅) |
  apply LC_lam with (L := ∅) | constructor | progress intros | progress cbn]. Qed.

Lemma bottom_empty v : ~ steps bottom (tret v).
Proof.
  intros H. remember bottom as e eqn:He. remember (tret v) as r eqn:Hr.
  assert (Hw : e = bottom \/ e = loop_unfolded) by auto.
  clear He. induction H; subst.
  - destruct Hw; discriminate.
  - apply IHsteps; auto. destruct Hw as [E|E]; rewrite E in H; inversion H; subst;
      match goal with Hs : head_step _ _ |- _ => inversion Hs; subst end;
      [right|left]; reflexivity.
Qed.

(** The callee is a CoreLang value passed to a higher-order client. *)
Definition invoke (p : tm) :=
  tapp (vlam (TArrow TUnit TNat) (tapp (vbvar 0) (vconst cunit))) (vlam TUnit p).
Definition coin (p q : tm) :=
  tlete (tprim op_boolGen (vconst cunit)) (tmatch (vbvar 0) p q).

Lemma invoke_spec p (Hp : lc_tm p) v :
  steps (invoke p) (tret v) <-> steps p (tret v).
Proof.
  assert (Hlam : lc_value (vlam TUnit p)) by
    (apply lc_lam_iff_body, lc_implies_body_tm; exact Hp).
  unfold invoke. rewrite reduction_beta_iff.
  - change (steps (tapp (vlam TUnit p) (vconst cunit)) (tret v) <-> steps p (tret v)).
    rewrite reduction_beta_iff by auto using lc_implies_body_tm.
    rewrite open_rec_lc_tm by assumption. reflexivity.
  - exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (vconst cunit))). auto.
  - exact Hlam.
Qed.

Lemma coin_body p q : lc_tm p -> lc_tm q -> body_tm (tmatch (vbvar 0) p q).
Proof.
  intros Hp Hq. exists ∅. intros x _. change (lc_tm (tmatch (vfvar x)
    (open_tm 0 (vfvar x) p) (open_tm 0 (vfvar x) q))).
  rewrite !open_rec_lc_tm by assumption. auto.
Qed.

Lemma coin_spec p q (Hp : lc_tm p) (Hq : lc_tm q) v :
  steps (coin p q) (tret v) <-> steps p (tret v) \/ steps q (tret v).
Proof.
  unfold coin. rewrite reduction_lete_iff by (apply coin_body; assumption).
  split.
  - intros [w [Hw Hnext]]. apply reduction_prim_const in Hw as [c [Hc ->]].
    inversion Hc; subst. cbn in Hnext. rewrite !open_rec_lc_tm in Hnext by assumption.
    destruct b; [left; eapply reduction_match_true|right; eapply reduction_match_false]; eauto.
  - intros [H|H]; [exists (vconst (cbool true))|exists (vconst (cbool false))];
      split; try (apply reduction_prim_intro; constructor);
      cbn; rewrite !open_rec_lc_tm by assumption;
      [apply reduction_match_true_intro|apply reduction_match_false_intro]; assumption.
Qed.

Fixpoint residual {A} (p : computation A) (tape : list nat) (emit : A -> tm) : tm :=
  match p with
  | finish a => emit a
  | diverge => bottom
  | branch b p q => tmatch (vconst (cbool b)) (residual p tape emit) (residual q tape emit)
  | choose p q => coin (residual p tape emit) (residual q tape emit)
  | draw k => match tape with [] => bottom | n :: rest => residual (k n) rest emit end
  | call p => invoke (residual p tape emit)
  end.

Lemma residual_lc {A} (p : computation A) tape emit :
  (forall a, lc_tm (emit a)) -> lc_tm (residual p tape emit).
Proof.
  intros Hlc. induction p in tape |- *; cbn; auto using bottom_lc.
  - unfold coin. apply lc_lete_iff_body. split; auto using coin_body.
  - destruct tape; auto using bottom_lc.
  - unfold invoke. apply lc_app_iff_values. split; apply lc_lam_iff_body.
    + exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (vconst cunit))). auto.
    + apply lc_implies_body_tm. auto.
Qed.

Fixpoint tape_image {A} (p : computation A) (tape : list nat) (a : A) : Prop :=
  match p with
  | finish x => x = a
  | diverge => False
  | branch b p q => if b then tape_image p tape a else tape_image q tape a
  | choose p q => tape_image p tape a \/ tape_image q tape a
  | draw k => match tape with [] => False | n :: rest => tape_image (k n) rest a end
  | call p => tape_image p tape a
  end.

Lemma residual_exact {A} (p : computation A) tape emit v :
  (forall a, lc_tm (emit a)) ->
  (steps (residual p tape emit) (tret v) <->
   exists a, tape_image p tape a /\ steps (emit a) (tret v)).
Proof.
  intros Hlc. induction p in tape |- *; cbn.
  - split; [intro H; eexists; split; [reflexivity|exact H]|intros [? [<- H]]; auto].
  - split; [intros H; exfalso; exact (bottom_empty _ H)|firstorder].
  - destruct b; [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff];
      auto using residual_lc.
  - rewrite coin_spec by (apply residual_lc; auto).
    rewrite IHp1, IHp2. firstorder.
  - destruct tape; cbn; [|apply H].
    split; [intros Hs; exfalso; exact (bottom_empty _ Hs)|firstorder].
  - rewrite invoke_spec by (apply residual_lc; auto). auto.
Qed.

Lemma hide_tape {A} (p : computation A) a :
  image p a <-> exists tape, tape_image p tape a.
Proof.
  induction p; cbn.
  - split; [intro; exists []; auto|firstorder].
  - firstorder.
  - destruct b; auto.
  - rewrite IHp1, IHp2. firstorder.
  - split.
    + intros [n Hn]. apply H in Hn as [t Ht]. exists (n :: t). exact Ht.
    + intros [[|n t] Ht]; [contradiction|exists n; apply H; eauto].
  - auto.
Qed.

Definition literal `{Countable A} (a : A) := cnat (encode_nat a).
Definition emit_value `{Countable A} (a : A) := tret (vconst (literal a)).

Lemma bottom_typed Γ : tm_has_type Γ bottom (TBase TNat).
Proof.
  unfold bottom,loop_value. eapply TT_App with (s1 := TBase TUnit); [|constructor].
  eapply VT_Fix with (L := ∅). intros x _. eapply VT_Lam with (L := ∅).
  intros y _. change (tm_has_type (<[y := TArrow TUnit TNat]> (<[x := TBase TUnit]> Γ))
    (tapp (vfvar y) (vconst cunit)) (TBase TNat)).
  eapply TT_App with (s1 := TBase TUnit); [apply VT_FVar,lookup_insert_eq|constructor].
Qed.

Lemma residual_typed `{Countable A} (p : computation A) t Γ :
  tm_has_type Γ (residual p t emit_value) (TBase TNat).
Proof.
  induction p in t,Γ |- *; cbn [residual].
  - repeat constructor.
  - apply bottom_typed.
  - apply TT_Match; [constructor|apply IHp1|apply IHp2].
  - unfold coin. apply TT_Let with (T1 := TBase TBool) (L := ∅).
    + eapply TT_Op; [reflexivity|constructor].
    + intros x _. change (tm_has_type (<[x := TBase TBool]> Γ)
        (tmatch (vfvar x) (open_tm 0 (vfvar x) (residual p1 t emit_value))
                          (open_tm 0 (vfvar x) (residual p2 t emit_value))) (TBase TNat)).
      rewrite !open_rec_lc_tm by (apply residual_lc; intros; repeat constructor).
      apply TT_Match; [apply VT_FVar,lookup_insert_eq|apply IHp1|apply IHp2].
  - destruct t; [apply bottom_typed|auto].
  - unfold invoke. apply TT_App with (s1 := TArrow TUnit TNat).
    + eapply VT_Lam with (L := ∅). intros x _.
      change (tm_has_type (<[x := TArrow TUnit TNat]> Γ) (tapp (vfvar x) (vconst cunit)) (TBase TNat)).
      eapply TT_App with (s1 := TBase TUnit); [apply VT_FVar,lookup_insert_eq|constructor].
    + eapply VT_Lam with (L := ∅). intros x _.
      change (tm_has_type (<[x := TBase TUnit]> Γ)
        (open_tm 0 (vfvar x) (residual p t emit_value)) (TBase TNat)).
      rewrite open_rec_lc_tm by (apply residual_lc; intros; repeat constructor). apply IHp.
Qed.

Lemma literal_context_type c :
  has_context_type concrete_Φ ∅ CtxEmpty (tret (vconst c)) (const_precise_ty c).
Proof.
  apply CT_Const. split; [exact I|]. split.
  - cbn [const_precise_ty precise_ty over_ty under_ty wf_context_ty_at].
    unfold mk_q_eq. cbn [qual_vars qual_lvars lvar_value_keys].
    split; [|split; [|reflexivity]]; intros z Hz;
      assert (z = LVBound 0) by set_solver; subst; simpl; lia.
  - constructor. constructor.
Qed.

(** A result carries the precise native context type of its constant. *)
Definition observable `{Countable A} (p : computation A) (a : A) : Prop :=
  exists tape, steps (residual p tape emit_value) (emit_value a) /\
    has_context_type concrete_Φ ∅ CtxEmpty (emit_value a) (const_precise_ty (literal a)).

Theorem observable_exact `{Countable A} (p : computation A) a :
  observable p a <-> image p a.
Proof.
  unfold observable. rewrite hide_tape. split.
  - intros [t [Hs _]]. apply residual_exact in Hs as [x [Hx Hr]]; [|intros; repeat constructor].
    apply value_steps_self in Hr. injection Hr as He.
    apply (inj encode_nat) in He. subst. eauto.
  - intros [t Ht]. exists t. split; [|apply literal_context_type].
    apply residual_exact; [intros; repeat constructor|].
    exists a. split; [exact Ht|apply value_reduction_any_ctx; constructor].
Qed.

Definition NI {I A} `{Countable A} (low : I -> I -> Prop) (p : I -> computation A) :=
  forall i j x y, low i j -> observable (p i) x -> observable (p j) y -> x = y.

(** Both secrets are drawn from completed runs, as in the benchmark Mix. *)
Definition GNI {I A} `{Countable A} (low : I -> I -> Prop) (p : I -> computation A) :=
  forall i j x y, low i j -> observable (p i) x -> observable (p j) y -> observable (p i) y.

Lemma ni_rule {I A} `{Countable A} low (p : I -> computation A) :
  NI low p <-> forall i j x y, low i j -> image (p i) x -> image (p j) y -> x = y.
Proof. unfold NI. setoid_rewrite observable_exact. reflexivity. Qed.

Lemma gni_rule {I A} `{Countable A} low (p : I -> computation A) :
  GNI low p <-> forall i j x y, low i j -> image (p i) x -> image (p j) y -> image (p i) y.
Proof. unfold GNI. setoid_rewrite observable_exact. reflexivity. Qed.
