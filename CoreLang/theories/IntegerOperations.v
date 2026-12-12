From CoreLang Require Import Sugar NatIteration ErasedInference BasicTypingProps.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith Lia.

Definition bool_value b := vconst (cbool b).
Definition boolean_not := vlam TBool
  (tmatch (vbvar 0) (tret (bool_value false)) (tret (bool_value true))).
Definition predecessor := vlam TNat (tprim op_minus1 (vbvar 0)).
Definition successor := vlam TNat (tprim op_plus1 (vbvar 0)).

Lemma runs_scoped e v : runs_to e v -> lc_tm e.
Proof. intro R. apply (steps_regular1 _ _ (proj2 (R v) eq_refl)). Qed.
Local Ltac closed_code :=
  first [apply (basic_typing_regular_tm ∅ _ (TBase TNat)), (proj2 (erased_inference_sound 64)); reflexivity
    | eapply (basic_typing_regular_value ∅), (proj1 (erased_inference_sound 64)); reflexivity
    | repeat constructor].
Local Lemma prefix_run n e v : advance n e = Some (tret v) -> lc_tm e -> runs_to e v.
Proof.
  intros E Hlc. destruct (advance_exact _ _ _ E Hlc) as [Hret Hrun].
  intro w. rewrite Hrun. apply ret_runs_to. now apply lc_ret_iff_value in Hret.
Qed.

Lemma not_run b : runs_to (tapp boolean_not (bool_value b)) (bool_value (negb b)).
Proof. destruct b; apply (prefix_run 2); try reflexivity; apply LC_app; closed_code. Qed.
Lemma pred_run n : runs_to (tapp predecessor (vnat n)) (vnat (Nat.pred n)).
Proof. apply (prefix_run 2); [reflexivity|]. apply LC_app; closed_code. Qed.
Lemma succ_run n : runs_to (tapp successor (vnat n)) (vnat (S n)).
Proof. apply (prefix_run 2); [reflexivity|]. apply LC_app; closed_code. Qed.
Lemma eq_zero_run n : runs_to (tprim op_eq0 (vnat n)) (bool_value (Nat.eqb n 0)).
Proof. apply (prefix_run 1); [reflexivity|repeat constructor]. Qed.

Definition if_term condition yes no := tlete condition (tmatch (vbvar 0) yes no).

Lemma if_term_runs condition b yes no y n : runs_to condition (bool_value b) ->
  runs_to yes y -> runs_to no n -> runs_to (if_term condition yes no) (if b then y else n).
Proof.
  intros guard Hy Hn. pose proof (runs_scoped _ _ Hy) as Lyc. pose proof (runs_scoped _ _ Hn) as Lnc.
  unfold if_term. eapply let_runs_to with (u := bool_value b).
  - exists ∅. intros x _. change (lc_tm (tmatch (vfvar x) (open_tm 0 (vfvar x) yes) (open_tm 0 (vfvar x) no))).
    rewrite !open_rec_lc_tm by assumption. auto.
  - exact guard.
  - cbn [open_tm open_value]. rewrite !open_rec_lc_tm by assumption. destruct b; intro w.
    + rewrite reduction_match_true_iff by assumption. apply Hy.
    + rewrite reduction_match_false_iff by assumption. apply Hn.
Qed.

Definition odd_code a := tapp (iterate TBool (bool_value false) boolean_not) a.
Definition sub_nat a b := tapp (iterate TNat a predecessor) b.
Definition add_nat a b := tapp (iterate TNat a successor) b.

Lemma parity_run n : runs_to (odd_code (vnat n)) (bool_value (Nat.odd n)).
Proof.
  replace (Nat.odd n) with (Nat.iter n negb false).
  - apply iterate_correct; auto using not_run; closed_code.
  - induction n as [|n IH]; [reflexivity|]. change (negb (Nat.iter n negb false) = Nat.odd (S n)). rewrite IH, Nat.odd_succ, Nat.negb_odd. reflexivity.
Qed.
Lemma sub_nat_run a b : runs_to (sub_nat (vnat a) (vnat b)) (vnat (a-b)).
Proof.
  replace (a-b) with (Nat.iter b Nat.pred a).
  - apply iterate_correct; auto using pred_run; closed_code.
  - induction b as [|b IH]; [change (a = a-0); lia|]. change (Nat.pred (Nat.iter b Nat.pred a) = a-S b). rewrite IH. lia.
Qed.
Lemma add_nat_run a b : runs_to (add_nat (vnat a) (vnat b)) (vnat (a+b)).
Proof.
  replace (a+b) with (Nat.iter b S a).
  - apply iterate_correct; auto using succ_run; closed_code.
  - induction b as [|b IH]; [change (a = a+0); lia|]. change (S (Nat.iter b S a) = a+S b). rewrite IH. lia.
Qed.

(** b-a is nonzero precisely when a is strictly smaller than b. *)
Definition less_nat a b :=
  tlete (sub_nat b a) (tlete (tprim op_eq0 (vbvar 0)) (tapp boolean_not (vbvar 0))).
Lemma less_nat_run a b : runs_to (less_nat (vnat a) (vnat b)) (bool_value (Nat.ltb a b)).
Proof.
  replace (Nat.ltb a b) with (negb (Nat.eqb (b-a) 0)) by
    (destruct (Nat.ltb_spec a b), (Nat.eqb_spec (b-a) 0); cbn; congruence || lia).
  unfold less_nat. eapply let_runs_to; [|apply sub_nat_run|].
  - exists ∅. intros x _.
    change (lc_tm (tlete (tprim op_eq0 (vfvar x)) (tapp boolean_not (vbvar 0)))).
    apply LC_lete with (L := ∅); [repeat constructor|]. intros y _.
    change (lc_tm (tapp boolean_not (vfvar y))). apply LC_app; [closed_code|constructor].
  - cbn [open_tm open_value]. eapply let_runs_to; [|apply eq_zero_run|].
    + exists ∅. intros. apply LC_app; [closed_code|constructor].
    + apply not_run.
Qed.

(** The repository encodes zero by 0, positives by odd numbers and
    negatives by positive even numbers. Within the negative region the
    magnitude ordering is reversed. *)
Definition less_integer a b :=
  if_term (odd_code a)
    (if_term (odd_code b) (less_nat a b) (tret (bool_value false)))
    (if_term (odd_code b) (tret (bool_value true)) (less_nat b a)).

Lemma signed_code_positive p : encode_nat (Zpos p) = 2 * Pos.to_nat p - 1.
Proof. unfold encode_nat. change (Nat.pred (Pos.to_nat (xO p)) = 2 * Pos.to_nat p - 1). rewrite Pos2Nat.inj_xO. lia. Qed.
Lemma signed_code_negative p : encode_nat (Zneg p) = 2 * Pos.to_nat p.
Proof. unfold encode_nat. change (Nat.pred (Pos.to_nat (xI p)) = 2 * Pos.to_nat p). rewrite Pos2Nat.inj_xI. lia. Qed.

Lemma odd_signed_code z : Nat.odd (encode_nat z) = Z.ltb 0 z.
Proof.
  destruct z as [|p|p]; [reflexivity| |].
  - rewrite signed_code_positive. replace (2 * Pos.to_nat p - 1) with (S (2 * (Pos.to_nat p - 1)))
      by (pose proof (Pos2Nat.is_pos p); lia).
    rewrite Nat.odd_succ, Nat.even_mul. reflexivity.
  - rewrite signed_code_negative, Nat.odd_mul. reflexivity.
Qed.

Lemma compare_signed_codes a b :
  (if Nat.odd (encode_nat a) then
    (if Nat.odd (encode_nat b) then Nat.ltb (encode_nat a) (encode_nat b) else false)
   else (if Nat.odd (encode_nat b) then true else Nat.ltb (encode_nat b) (encode_nat a))) =
  Z.ltb a b.
Proof.
  rewrite !odd_signed_code. destruct a as [|p|p], b as [|q|q]; cbn [Z.ltb Z.compare]; try reflexivity;
    rewrite ?signed_code_positive, ?signed_code_negative; change (encode_nat 0%Z) with 0.
  all: try pose proof (Pos2Nat.is_pos p); try pose proof (Pos2Nat.is_pos q).
  all: repeat match goal with |- context [Nat.ltb ?m ?n] => destruct (Nat.ltb_spec m n) end;
    repeat match goal with |- context [Z.ltb ?m ?n] => destruct (Z.ltb_spec m n) end;
    try reflexivity; lia.
Qed.

Theorem less_integer_run a b :
  runs_to (less_integer (vnat (encode_nat a)) (vnat (encode_nat b))) (bool_value (Z.ltb a b)).
Proof.
  unfold less_integer.
  pose proof (if_term_runs _ _ _ _ _ _ (parity_run (encode_nat a))
    (if_term_runs _ _ _ _ _ _ (parity_run (encode_nat b)) (less_nat_run (encode_nat a) (encode_nat b))
      (ret_runs_to _ (LC_const (cbool false))))
    (if_term_runs _ _ _ _ _ _ (parity_run (encode_nat b)) (ret_runs_to _ (LC_const (cbool true)))
      (less_nat_run (encode_nat b) (encode_nat a)))) as H.
  rewrite <- compare_signed_codes. destruct (Nat.odd (encode_nat a)), (Nat.odd (encode_nat b)); exact H.
Qed.

(** Mixed signs subtract magnitudes. Odd encodings have their positive
    magnitude offset by one, so the negative/zero branch removes that
    offset after subtraction. *)
Definition post_primitive op t := tlete t (tprim op (vbvar 0)).
Definition mixed_add positive nonpositive :=
  if_term (less_nat positive nonpositive)
    (post_primitive op_minus1 (sub_nat nonpositive positive)) (sub_nat positive nonpositive).
Definition add_integer a b :=
  if_term (odd_code a)
    (if_term (odd_code b) (post_primitive op_plus1 (add_nat a b)) (mixed_add a b))
    (if_term (odd_code b) (mixed_add b a) (add_nat a b)).

Lemma post_primitive_run e n op c : runs_to e (vnat n) -> prim_step op (cnat n) c ->
  (forall d, prim_step op (cnat n) d -> d = c) ->
  runs_to (post_primitive op e) (vconst c).
Proof.
  intros Hrun Hone Hdet. eapply let_runs_to with (u := vnat n); [|exact Hrun|].
  - exists ∅. intros. repeat constructor.
  - intro w. change (steps (tprim op (vnat n)) (tret w) <-> w = vconst c).
    split; [intros E; apply reduction_prim_const in E as [d [Hd ->]]; now rewrite (Hdet d Hd)|].
    intros ->. apply reduction_prim_intro, Hone.
Qed.
Definition mixed_code x y := if Nat.ltb x y then Nat.pred (y-x) else x-y.
Lemma mixed_add_run x y : runs_to (mixed_add (vnat x) (vnat y)) (vnat (mixed_code x y)).
Proof.
  assert (M : runs_to (post_primitive op_minus1 (sub_nat (vnat y) (vnat x))) (vnat (Nat.pred (y-x)))).
  { eapply post_primitive_run; [apply sub_nat_run|constructor|]. intros d H; now inversion H. }
  pose proof (if_term_runs _ _ _ _ _ _ (less_nat_run x y) M (sub_nat_run x y)) as run.
  unfold mixed_add,mixed_code. destruct (Nat.ltb x y); exact run.
Qed.

Lemma signed_code_Z z : Z.of_nat (encode_nat z) = (if Z.ltb 0 z then 2*z-1 else -(2*z))%Z.
Proof.
  destruct z as [|p|p]; [reflexivity| |]; pose proof (positive_nat_Z p) as Ep.
  - rewrite signed_code_positive. change (Z.of_nat (2 * Pos.to_nat p - 1) = 2 * Z.pos p - 1)%Z.
    pose proof (Pos2Nat.is_pos p); lia.
  - rewrite signed_code_negative. change (Z.of_nat (2 * Pos.to_nat p) = -(2 * -Z.pos p))%Z. lia.
Qed.

Definition addition_code a b :=
  if Nat.odd a then (if Nat.odd b then S (a+b) else mixed_code a b)
  else (if Nat.odd b then mixed_code b a else a+b).

Lemma addition_code_correct a b : addition_code (encode_nat a) (encode_nat b) = encode_nat (a+b)%Z.
Proof.
  unfold addition_code,mixed_code. rewrite !odd_signed_code.
  pose proof (signed_code_Z a) as Ha. pose proof (signed_code_Z b) as Hb.
  pose proof (signed_code_Z (a+b)%Z) as Hsum.
  destruct (Z.ltb_spec 0 a), (Z.ltb_spec 0 b), (Z.ltb_spec 0 (a+b));
    repeat match goal with |- context [Nat.ltb ?x ?y] => destruct (Nat.ltb_spec x y) end; lia.
Qed.

Theorem add_integer_run a b :
  runs_to (add_integer (vnat (encode_nat a)) (vnat (encode_nat b))) (vnat (encode_nat (a+b)%Z)).
Proof.
  set (x := encode_nat a). set (y := encode_nat b).
  assert (P : runs_to (post_primitive op_plus1 (add_nat (vnat x) (vnat y))) (vnat (S (x+y)))).
  { eapply post_primitive_run; [apply add_nat_run|constructor|]. intros d H; now inversion H. }
  pose proof (if_term_runs _ _ _ _ _ _ (parity_run x)
    (if_term_runs _ _ _ _ _ _ (parity_run y) P (mixed_add_run x y))
    (if_term_runs _ _ _ _ _ _ (parity_run y) (mixed_add_run y x) (add_nat_run x y))) as R.
  rewrite <- addition_code_correct. fold x y. unfold add_integer, addition_code.
  destruct (Nat.odd x), (Nat.odd y); exact R.
Qed.

(** Convert an unsigned natural code to the signed representation of the
    same nonnegative magnitude before mixing natural and signed inputs. *)
Definition natural_integer n := if_term (tprim op_eq0 n) (tret (vnat 0))
    (post_primitive op_minus1 (add_nat n n)).
Lemma natural_integer_run n : runs_to (natural_integer (vnat n)) (vnat (encode_nat (Z.of_nat n))).
Proof.
  unfold natural_integer.
  pose proof (if_term_runs _ _ _ _ _ _ (eq_zero_run n) (ret_runs_to (vnat 0) (LC_const _))
    (post_primitive_run _ _ op_minus1 (cnat (Nat.pred (n+n))) (add_nat_run n n)
      (Prim_minus1 _) ltac:(intros ? H; inversion H; reflexivity))) as E.
  destruct n as [|n]; [exact E|].
  assert (K : encode_nat (Z.of_nat (S n)) = Nat.pred (S n + S n)).
  { apply Nat2Z.inj. rewrite signed_code_Z. destruct (Z.ltb_spec 0 (Z.of_nat (S n))); lia. }
  rewrite K. exact E.
Qed.
