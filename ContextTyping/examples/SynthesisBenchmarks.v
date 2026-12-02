From ContextTyping Require Import SynthesisObservations.
From ContextTypeLanguage Require Import Syntax.
From ContextTypingExamples Require Import FirstOrderNI HigherOrderNI H8StatePassing.
From Stdlib Require Import List ZArith.
Import ListNotations.

Definition inferred_whole {A} `{Countable A} (p : computation A) t :=
  whole_type p t = Some (whole_contract p t) /\
  whole_check p t (outputs (residual_numeric p t)) = true.
Lemma inferred_whole_iff {A} `{Countable A} (p : computation A) t :
  inferred_whole p t <-> totalb (residual_numeric p t) = true.
Proof. unfold inferred_whole. rewrite whole_type_exact,whole_check_own.
  destruct (totalb _); intuition discriminate. Qed.

(** Termination of all paths without assumptions about the choice tape. *)
Fixpoint every_tape {A} (p : computation A) : Prop :=
  match p with
  | finish _ => True | diverge | draw _ => False
  | branch b p q => if b then every_tape p else every_tape q
  | ObservationTyping.choose p q => every_tape p /\ every_tape q | call p => every_tape p
  end.
Lemma every_tape_exact {A} `{Countable A} (p : computation A) :
  every_tape p <-> forall t, inferred_whole p t.
Proof.
  setoid_rewrite inferred_whole_iff. split.
  - induction p; cbn [every_tape residual_numeric totalb]; intros Hp t; try contradiction;
      try reflexivity; try (destruct b; auto; fail); try tauto; auto.
    rewrite Bool.andb_true_iff. intuition.
  - intros Ht. specialize (Ht []). induction p; cbn [every_tape residual_numeric totalb] in *;
      try discriminate; try tauto; try (destruct b; auto; fail).
    apply Bool.andb_true_iff in Ht. tauto.
Qed.
Lemma every_bind {A B} (p : computation A) (k : A -> computation B) :
  every_tape p -> (forall x, every_tape (k x)) -> every_tape (bind p k).
Proof. induction p; cbn [bind every_tape]; try tauto; try (destruct b; auto; fail); intuition. Qed.
Ltac from_every := apply every_tape_exact.

Lemma iter_returns {X S} (f : X -> S -> computation (S * option nat))
    (F : forall x s, every_tape (f x s)) xs s : every_tape (Iteration.iter f xs s).
Proof. induction xs as [|x xs IH] in s |- *; [exact I|]. cbn [Iteration.iter].
  apply every_bind; [apply F|]. intros [s' [k|]]; [exact I|].
  apply every_bind; [apply IH|]. intros [[n e] u]; exact I. Qed.
Theorem H1_type {X S} f (public : S -> nat) (xs : list X) s
    (F : forall x u, every_tape (f x u)) t :
  inferred_whole (Iteration.visible f public (xs,s)) t.
Proof. apply every_tape_exact. apply every_bind; [now apply iter_returns|]. intros [[n e] u]; exact I. Qed.
Theorem H2_type {X} (xs : list X) t : inferred_whole (Iteration.length_program xs) t.
Proof. from_every. apply every_bind; [apply iter_returns; intros; exact I|intros; exact I]. Qed.
Theorem H3_type {S} (public : S -> nat) worker r h s t (F : every_tape (worker r s)) :
  inferred_whole (report_program public worker (r,h,s)) t.
Proof. from_every. apply every_bind; [exact F|intros; exact I]. Qed.
Theorem H4_type f h t (F : every_tape (f (true,h))) : inferred_whole (ValDep.program f h) t.
Proof. from_every. apply every_bind; [exact F|]. intros [[] z]; exact I. Qed.
Lemma requests_return {S} (f : Z -> S -> computation (Z * S))
    (F : forall x s, every_tape (f x s)) qs k a s : every_tape (Memo.requests f qs k a s).
Proof. induction qs as [|x xs IH] in k,a,s |- *; [exact I|]. cbn [Memo.requests].
  apply every_bind; [destruct (Z.eqb x k); [exact I|apply F]|]. intros [b u].
  apply every_bind; [apply IH|intros; exact I]. Qed.
Theorem H5_type {S} (f : Z -> S -> computation (Z * S)) qs s t
    (F : forall x u, every_tape (f x u)) : inferred_whole (Memo.program f qs s) t.
Proof. from_every. apply every_bind; [apply F|]. intros [a u]. now apply requests_return. Qed.
Theorem H6_type f h t (F : every_tape (f 1%Z)) : inferred_whole (overwrite f h) t.
Proof. from_every. exact F. Qed.
Theorem H7_type h t : inferred_whole (Reentry.program h) t.
Proof. from_every. split; exact I. Qed.
Theorem H7_result h t : whole_type (Reentry.program h) t =
  Some (range_type (listed [encode_nat 1%Z; encode_nat h])).
Proof. exact (proj1 (H7_type h t)). Qed.
Theorem H8_type :
  let Γ := H8StatePassing.environment H8StatePassing.data in
  let e := H8StatePassing.body in
  infer_context_type Γ e = Some H8StatePassing.data /\
  check_context_type Γ e H8StatePassing.data = true /\
  has_context_type concrete_Φ ∅ Γ e H8StatePassing.data.
Proof. repeat split; try reflexivity. exact H8StatePassing.state_client_typed. Qed.
Theorem H9_type {S} (public : S -> nat) f g (h : bool) s t
    (F : every_tape ((if h then f else g) s)) : inferred_whole (select public f g (h,s)) t.
Proof. from_every. apply every_bind; [destruct h; exact F|]. intros; exact I. Qed.

Theorem G1_type h t : inferred_whole (g1 h) t <-> t <> [].
Proof. rewrite inferred_whole_iff. destruct t; cbn; intuition discriminate. Qed.
Theorem G1_empty_has_no_type h τ :
  ~has_context_type concrete_Φ ∅ CtxEmpty (residual (g1 h) [] emit_value) τ.
Proof. apply whole_type_none. rewrite whole_type_exact. reflexivity. Qed.
Theorem G2_type h t : inferred_whole (g2 h) t <-> exists n tail, t = n::tail /\ n <= 9.
Proof. rewrite inferred_whole_iff. destruct t as [|n tail]; cbn [g2 integer residual_numeric totalb].
  - split; [discriminate|intros [? [? [E _]]]; discriminate].
  - destruct (Z.leb_spec (Z.of_nat n) 9), (Z.leb_spec (- Z.of_nat n) 9); simpl; try lia;
    split; try discriminate; intros Hn; try (exists n,tail; split; [reflexivity|lia]);
    destruct Hn as [k [l [E Hk]]]; injection E as -> ->; lia.
Qed.
Theorem G3_type l h t : inferred_whole (g3 (l,h)) t <-> t <> [].
Proof. rewrite inferred_whole_iff. destruct t as [|n t]; cbn [g3 residual_numeric totalb];
  destruct (Z.ltb (Z.of_nat l) h); try destruct (Nat.leb n l); intuition discriminate. Qed.
Example G2_mixed_whole : whole_type (g2 0%Z) [10] = None.
Proof. rewrite whole_type_exact. reflexivity. Qed.
Example G2_mixed_result n :
  synthesized_output (residual (g2 0%Z) [10] emit_value) n <-> n = encode_nat (-10)%Z.
Proof. rewrite residual_term,synthesized_output_exact,outputs_exact.
  change ((exists k, In k [encode_nat (-10)%Z] /\ vconst (cnat n) = vconst (cnat k)) <-> n = encode_nat (-10)%Z).
  cbn [In]. split.
  - intros [k [[E|F] H]]; [injection H as ->; symmetry; exact E|contradiction].
  - intros ->. eexists. split; [left|]; reflexivity.
Qed.
Theorem G4_type l h t : inferred_whole (g4 (l,h)) t.
Proof. from_every. split; exact I. Qed.
Theorem G5_type i t : inferred_whole (g5 i) t.
Proof. from_every. split; exact I. Qed.
Theorem G6_type h t : inferred_whole (g6 h) t.
Proof. from_every. unfold g6. destruct (Z.ltb 0 h); split; exact I. Qed.
Lemma visit_total xs s acc t :
  totalb (residual_numeric (MaskedList.visit xs s acc) t) = true <-> length xs <= length t.
Proof. induction xs as [|x xs IH] in s,acc,t |- *; [cbn; intuition lia|].
  destruct t as [|n t]; cbn [MaskedList.visit integer residual_numeric totalb length];
    [intuition discriminate || lia|]. rewrite Bool.andb_true_iff,!IH. lia.
Qed.
Theorem G7_type xs t : inferred_whole (MaskedList.program xs) t <-> length xs <= length t.
Proof. rewrite inferred_whole_iff. apply visit_total. Qed.
Theorem N1_type l h t : inferred_whole (n1 (l,h)) t.
Proof. from_every. unfold n1. apply every_bind; [destruct (Z.ltb 0 h); exact I|].
  intros c; destruct (Z.leb h 0); exact I. Qed.
Theorem N1_checks_public_result l h t :
  whole_check (n1 (l,h)) t (listed [encode_nat (2*l)%Z]) = true.
Proof.
  rewrite whole_check_exact. unfold n1. cbn [bind residual_numeric].
  unfold check_exact. rewrite check_upper_spec.
  cbn [totalb outputs]. destruct (Z.ltb_spec 0 h), (Z.leb_spec h 0); try lia;
    replace (l+l)%Z with (2*l)%Z by lia; now rewrite included_refl.
Qed.
Lemma loop_returns n i w x h : every_tape (counter_loop n i w x h).
Proof. induction n in i,w,x |- *; [exact I|]. cbn [counter_loop every_tape].
  destruct (Nat.ltb i x); auto. Qed.
Theorem N2_type h t : inferred_whole (n2 h) t.
Proof. from_every. apply loop_returns. Qed.
Theorem N3_type a b c h t : inferred_whole (n3 (a,b,c,h)) t.
Proof. from_every. exact I. Qed.
Theorem N4_type {A} `{Countable A} (initial : A) i t : inferred_whole (Array.program initial i) t.
Proof. from_every. exact I. Qed.
Theorem N5_type xs t : inferred_whole (Reviews.notify (fun a b => Reviews.public_le (snd a) (snd b)) xs) t.
Proof. from_every. exact I. Qed.
Theorem N6_type xs t : inferred_whole (Reviews.notify Reviews.secret_le xs) t.
Proof. from_every. exact I. Qed.
