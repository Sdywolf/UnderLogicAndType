From CoreLang Require Import RecursiveExpressions RecordOperations StateExpressions RegisterIteration
  IntegerExpressions IntegerOperations IndexedList NatIteration ErasedInference BasicTypingProps Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import StateExpressions ListNotations.
Module BitOperations.
Definition recname := 71%positive.
Definition at_zero e := Primitive op_eq0 e.
Definition prev e := Primitive op_minus1 e.
Definition next e := Primitive op_plus1 e.
Definition zero := Given (vnat 0).
Definition half_body f := Choose (at_zero Current) zero
  (Choose (at_zero (prev Current)) zero (next (Apply (Given f) (prev (prev Current))))).
Definition half := recursive_reader TNat TNat recname (half_body (vfvar recname)).
Lemma half_body_scope f : lc_value f -> scoped (half_body f).
Proof. cbn; intuition; constructor. Qed.
Lemma half_scope : lc_value half.
Proof. apply recursive_scope,half_body_scope; constructor. Qed.
Lemma half_run n : runs_to (tapp half (vnat n)) (vnat (Nat.div2 n)).
Proof.
  induction n as [n IH] using lt_wf_ind. intro w. unfold half at 1.
  rewrite recursive_unfold by (first [apply half_body_scope; constructor|constructor]).
  change (outputs (vnat n) (half_body half) w <-> w = vnat (Nat.div2 n)).
  unfold half_body. rewrite (choosing _ _ _ _ _ _ (zero_returns _ _ _ (current_returns (vnat n)))).
  destruct n as [|[|n]]; [reflexivity| |].
  all: cbn [Nat.eqb].
  all: rewrite (choosing _ _ _ _ _ _ (zero_returns _ _ _ (pred_returns _ _ _ (current_returns _)))).
  - reflexivity.
  - apply (plus_one_returns _ _ (Nat.div2 n)). eapply app_returns; [apply given_returns|apply pred_returns,pred_returns,current_returns|].
    apply IH; lia.
Qed.

Definition natural_code := named recname TNat (natural_integer (vfvar recname)).
Definition parity := named recname TNat (odd_code (vfvar recname)).
Definition twice_nat := named recname TNat (add_nat (vfvar recname) (vfvar recname)).
Local Ltac typed T := apply (basic_typing_regular_value ∅ _ T),(proj1 (erased_inference_sound 128)); reflexivity.
Lemma natural_scope : lc_value natural_code.
Proof. typed (TArrow TNat TNat). Qed.
Lemma parity_scope : lc_value parity.
Proof. typed (TArrow TNat TBool). Qed.
Lemma twice_scope : lc_value twice_nat.
Proof. typed (TArrow TNat TNat). Qed.
Lemma natural_run x : runs_to (tapp natural_code (vnat x)) (int_value (Z.of_nat x)).
Proof. intro w. rewrite (proj2 (advance_exact 1 (tapp natural_code (vnat x)) (natural_integer (vnat x)) eq_refl (LC_app _ _ natural_scope (LC_const (cnat x)))) w). apply natural_integer_run. Qed.
Lemma odd_run x : runs_to (tapp parity (vnat x)) (bool_value (Nat.odd x)).
Proof. intro w. rewrite (proj2 (advance_exact 1 (tapp parity (vnat x)) (odd_code (vnat x)) eq_refl (LC_app _ _ parity_scope (LC_const (cnat x)))) w). apply parity_run. Qed.
Lemma twice_run x : runs_to (tapp twice_nat (vnat x)) (vnat (2*x)).
Proof. replace (2*x) with (x+x) by lia. intro w. rewrite (proj2 (advance_exact 1 (tapp twice_nat (vnat x)) (add_nat (vnat x) (vnat x)) eq_refl (LC_app _ _ twice_scope (LC_const (cnat x)))) w). apply add_nat_run. Qed.

Definition unary f e := Apply (Given f) e.
Definition magnitude e := unary half (next e).
Definition low_bit e := unary parity (magnitude e).
Definition negative e := app2 (Given RegisterIteration.comparison) e zero.
Definition shift e := Choose (negative e)
  (unary twice_nat (unary half (next (magnitude e))))
  (unary natural_code (unary half (magnitude e))).
Lemma magnitude_correct z : Z.of_nat (Nat.div2 (S (encode_nat z))) = Z.abs z.
Proof.
  pose proof (signed_code_Z z). pose proof (Nat.div2_odd (S (encode_nat z))).
  destruct (Nat.odd _) eqn:?, (Z.ltb_spec 0 z); cbn [Nat.b2n] in *; lia.
Qed.
Lemma bit_correct z : Nat.odd (Nat.div2 (S (encode_nat z))) = Z.odd z.
Proof.
  pose proof (magnitude_correct z).
  pose proof (Nat.div2_odd (Nat.div2 (S (encode_nat z)))). pose proof (Z.div2_odd z).
  destruct (Nat.odd _), (Z.odd z); cbn [Nat.b2n Z.b2z] in *; try reflexivity; lia.
Qed.
Lemma shift_correct z : let m := Nat.div2 (S (encode_nat z)) in
  (if Z.ltb z 0 then 2 * Nat.div2 (S m) else encode_nat (Z.of_nat (Nat.div2 m))) = encode_nat (Z.div2 z).
Proof.
  cbn zeta. set (m := Nat.div2 (S (encode_nat z))).
  pose proof (magnitude_correct z) as M; fold m in M.
  pose proof (Nat.div2_odd m) as P. pose proof (Nat.div2_odd (S m)) as Q.
  pose proof (Z.div2_odd z) as D. destruct (Z.ltb_spec z 0) as [N|N].
  - pose proof (signed_code_Z (Z.div2 z)). destruct (Z.ltb_spec 0 (Z.div2 z)),
      (Z.odd z),(Nat.odd (S m)); cbn [Nat.b2n Z.b2z] in *; lia.
  - f_equal. destruct (Z.odd z),(Nat.odd m); cbn [Nat.b2n Z.b2z] in *; lia.
Qed.
Lemma unary_returns s e f v r : returns s e v -> runs_to (tapp f v) r -> returns s (unary f e) r.
Proof. intros E R; eapply app_returns; [apply given_returns|exact E|exact R]. Qed.
Lemma magnitude_returns s e z : returns s e (int_value z) -> returns s (magnitude e) (vnat (Nat.div2 (S (encode_nat z)))).
Proof. intro E. apply unary_returns with (v:=vnat (S (encode_nat z))); [now apply plus_one_returns|apply half_run]. Qed.
Lemma bit_returns s e z : returns s e (int_value z) -> returns s (low_bit e) (bool_value (Z.odd z)).
Proof. intro E. rewrite <- bit_correct. eapply unary_returns; [apply (magnitude_returns _ _ z E)|apply odd_run]. Qed.
Lemma binary_returns s op a b v u r : returns s a v -> returns s b u -> lc_value u ->
  runs_to (RegisterIteration.invoke2 op v u) r -> returns s (app2 (Given op) a b) r.
Proof. intros A B U R w. rewrite (app2_outputs _ _ _ _ _ _ _ _ (given_returns _ _) A B U). apply R. Qed.
Lemma negative_returns s e z : returns s e (int_value z) -> returns s (negative e) (bool_value (Z.ltb z 0)).
Proof. intro E; eapply binary_returns; [exact E|exact (given_returns _ (int_value 0))|constructor|apply RegisterIteration.comparison_run]. Qed.
Lemma shift_returns s e z : returns s e (int_value z) -> returns s (shift e) (int_value (Z.div2 z)).
Proof.
  intros E w. unfold shift. rewrite (choosing _ _ _ _ _ _ (negative_returns _ _ _ E)).
  unfold int_value. rewrite <- shift_correct. destruct (Z.ltb z 0).
  - eapply unary_returns; [eapply unary_returns; [apply plus_one_returns,(magnitude_returns _ _ _ E)|apply half_run]|apply twice_run].
  - eapply unary_returns; [eapply unary_returns; [apply (magnitude_returns _ _ _ E)|apply half_run]|apply natural_run].
Qed.

Definition different_bits a b := Choose a (unary boolean_not b) b.
Definition row a b := prefix_values [a;b] (Given nil_reader).
Definition plus a b := app2 (Given RegisterIteration.addition) a b.
Definition twice_signed := reader TNat (plus Current Current).
Definition bits_body self :=
  let a := peek Current 0 in let b := peek Current 1 in
  let high := unary twice_signed (unary self (row (shift a) (shift b))) in
  Choose (at_zero a) b (Choose (at_zero b) a
    (Choose (app2 (Given equal_integers) a b) zero
      (plus high (Choose (different_bits (low_bit a) (low_bit b))
                         (Given (int_value 1)) zero)))).
Definition xor_pair := recursive_reader RegisterIteration.registers TNat recname (bits_body (vfvar recname)).
Local Ltac shape := cbn [bits_body row shift plus unary different_bits low_bit magnitude negative next at_zero zero peek app2 prefix_values scoped];
  repeat split; first [assumption|apply RegisterIteration.addition_scoped|apply RegisterIteration.comparison_scoped
    |apply RegisterIteration.prepend_scoped|apply equal_scope|apply twice_scope|apply natural_scope
    |apply half_scope|apply parity_scope|exact (list_reader_lc [])|typed (TArrow TBool TBool)|constructor].
Lemma twice_signed_scope : lc_value twice_signed.
Proof. apply reader_scoped; shape. Qed.
Lemma bits_body_scope f : lc_value f -> scoped (bits_body f).
Proof. intros H; pose proof twice_signed_scope; shape. Qed.
Lemma xor_scope : lc_value xor_pair.
Proof. apply recursive_scope,bits_body_scope; constructor. Qed.
Lemma plus_returns s e d x y : returns s e (int_value x) -> returns s d (int_value y) ->
  returns s (plus e d) (int_value (x+y)).
Proof. intros E D; eapply binary_returns; [exact E|exact D|constructor|apply RegisterIteration.addition_run]. Qed.
Lemma twice_signed_run x : runs_to (tapp twice_signed (int_value x)) (int_value (x+x)).
Proof. intro w. unfold twice_signed. rewrite reader_exact by (solve [constructor|shape]).
  apply plus_returns; apply current_returns. Qed.
Lemma diff_returns s e d x y : returns s e (bool_value x) -> returns s d (bool_value y) ->
  returns s (different_bits e d) (bool_value (xorb x y)).
Proof. intros E D w. unfold different_bits. rewrite (choosing _ _ _ _ _ w E). destruct x,y; cbn [xorb];
  first [apply (unary_returns _ _ _ _ _ D (not_run _))|apply D]. Qed.
Lemma row_returns s e d a b : returns s e (vnat a) -> returns s d (vnat b) ->
  returns s (row e d) (list_reader [a;b]).
Proof. intros E D. apply prefix_cons_returns; [exact E|apply prefix_cons_returns; [exact D|apply given_returns]]. Qed.
Lemma xor_bits a b : Z.lxor a b =
  (2 * Z.lxor (Z.div2 a) (Z.div2 b) + Z.b2z (xorb (Z.odd a) (Z.odd b)))%Z.
Proof.
  pose proof (Z.div2_odd (Z.lxor a b)) as H. rewrite !Z.div2_spec.
  rewrite Z.div2_spec,Z.shiftr_lxor, <- Z.bit0_odd,Z.lxor_spec,!Z.bit0_odd in H. exact H.
Qed.
Definition weight (a b : Z) := Z.to_nat (Z.abs a + Z.abs b).
Lemma shift_decreases a b : a <> 0%Z -> b <> 0%Z -> a <> b ->
  weight (Z.div2 a) (Z.div2 b) < weight a b.
Proof.
  intros. unfold weight. apply Z2Nat.inj_lt; try lia.
  pose proof (Z.div2_odd a). pose proof (Z.div2_odd b).
  destruct (Z.odd a), (Z.odd b); cbn [Z.b2z] in *; lia.
Qed.
Lemma xor_run a b : runs_to (tapp xor_pair (RegisterIteration.record_value [a;b])) (int_value (Z.lxor a b)).
Proof.
  remember (weight a b) as n eqn:N. revert a b N. induction n as [n IH] using lt_wf_ind; intros a b N.
  set (s := RegisterIteration.record_value [a;b]).
  assert (A : returns s (peek Current 0) (int_value a)) by (apply (peek_returns _ _ [encode_nat a;encode_nat b] 0),current_returns).
  assert (B : returns s (peek Current 1) (int_value b)) by (apply (peek_returns _ _ [encode_nat a;encode_nat b] 1),current_returns).
  intro w. unfold xor_pair at 1. rewrite recursive_unfold by (first [apply bits_body_scope; constructor|apply list_reader_lc]).
  change (outputs s (bits_body xor_pair) w <-> w = int_value (Z.lxor a b)). unfold bits_body.
  rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _ A)). destruct (Nat.eqb_spec (encode_nat a) 0) as [Az|Az].
  { assert (U : a = 0%Z) by (apply (inj encode_nat); exact Az). subst a. rewrite Z.lxor_0_l. apply B. }
  rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _ B)). destruct (Nat.eqb_spec (encode_nat b) 0) as [Bz|Bz].
  { assert (U : b = 0%Z) by (apply (inj encode_nat); exact Bz). subst b. rewrite Z.lxor_0_r. apply A. }
  rewrite (choosing _ _ _ _ _ w (binary_returns _ _ _ _ _ _ _ A B (LC_const _) (equal_integers_run a b))).
  destruct (Z.eqb_spec a b) as [->|D]; [rewrite Z.lxor_nilpotent; reflexivity|].
  set (h := Z.lxor (Z.div2 a) (Z.div2 b)).
  assert (R : runs_to (tapp xor_pair (RegisterIteration.record_value [Z.div2 a;Z.div2 b])) (int_value h)).
  { apply (IH (weight (Z.div2 a) (Z.div2 b))); [subst n; apply shift_decreases|reflexivity].
    - intros ->; apply Az; reflexivity.
    - intros ->; apply Bz; reflexivity.
    - exact D. }
  rewrite xor_bits. fold h. replace (2*h)%Z with (h+h)%Z by lia.
  apply plus_returns.
  - eapply unary_returns; [eapply unary_returns; [apply row_returns; [apply (shift_returns _ _ _ A)|apply (shift_returns _ _ _ B)]|exact R]|apply twice_signed_run].
  - intro v. rewrite (choosing _ _ _ _ _ v (diff_returns _ _ _ _ _ (bit_returns _ _ _ A) (bit_returns _ _ _ B))).
    destruct (xorb _ _); reflexivity.
Qed.
End BitOperations.
