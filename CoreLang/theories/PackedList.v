From CoreLang Require Import BitOperations RecursiveExpressions RecordOperations StateExpressions RegisterIteration
 IntegerExpressions IntegerOperations IndexedList NatIteration ErasedInference BasicTypingProps Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import StateExpressions BitOperations.BitOperations ListNotations.
Module PackedList.
(** Zero is nil. A cons has an odd part 2*t+1 and h factors of two.
    The tail is the code of the previously allocated immutable list. *)
Fixpoint cons_code h t := match h with 0 => S (2*t) | S h => 2*cons_code h t end.
Fixpoint list_code xs := match xs with [] => 0 | h::t => cons_code h (list_code t) end.
Lemma cons_pos h t : 0 < cons_code h t.
Proof. induction h; cbn [cons_code]; lia. Qed.
Lemma cons_injective h t i r : cons_code h t = cons_code i r -> h=i /\ t=r.
Proof. induction h in i |- *; destruct i; cbn [cons_code]; intros; try lia.
  assert (E : cons_code h t = cons_code i r) by lia. destruct (IHh _ E); auto. Qed.
Lemma list_code_injective xs ys : list_code xs = list_code ys -> xs=ys.
Proof.
  induction xs in ys |- *; destruct ys; cbn [list_code]; intro E; auto.
  - pose proof (cons_pos n (list_code ys)); lia.
  - pose proof (cons_pos a (list_code xs)); lia.
  - apply cons_injective in E as [-> E]. f_equal; auto.
Qed.
Definition pack_body self := let h := peek Current 0 in let t := peek Current 1 in
  Choose (at_zero h) (next (unary twice_nat t))
    (unary twice_nat (unary self (row (prev h) t))).
Definition pack := recursive_reader RegisterIteration.registers TNat recname (pack_body (vfvar recname)).
Lemma pack_body_scope f : lc_value f -> scoped (pack_body f).
Proof. cbn [pack_body peek at_zero next unary row prev prefix_values app2 scoped]; intros;
  repeat split; first [assumption|apply twice_scope|apply RegisterIteration.prepend_scoped|exact (list_reader_lc [])|constructor]. Qed.
Lemma pack_scope : lc_value pack.
Proof. apply recursive_scope,pack_body_scope; constructor. Qed.
Lemma pack_run h t : runs_to (tapp pack (list_reader [h;t])) (vnat (cons_code h t)).
Proof.
  induction h as [|h IH]; intro w; unfold pack at 1;
    rewrite recursive_unfold by (first [apply pack_body_scope; constructor|apply list_reader_lc]).
  all: match goal with |- outputs ?s _ _ <-> ?P =>
    change (outputs s (pack_body pack) w <-> P) end.
  all: unfold pack_body; rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _
    (peek_returns _ _ _ 0 (current_returns _)))).
  - apply (plus_one_returns _ _ (2*t)). eapply unary_returns; [apply (peek_returns _ _ [0;t] 1),current_returns|apply twice_run].
  - eapply unary_returns; [eapply unary_returns; [apply row_returns; [eapply pred_returns; apply (peek_returns _ _ (S h::t::nil) 0),current_returns|apply (peek_returns _ _ (S h::t::nil) 1),current_returns]|exact IH]|apply twice_run].
Qed.
Fixpoint peel fuel n := match fuel with 0 => (0,0) | S k =>
  if Nat.eqb n 0 then (0,0) else if Nat.odd n then (0,Nat.div2 n)
  else let '(h,t) := peel k (Nat.div2 n) in (S h,t) end.
Definition uncons n := peel n n.
Lemma peel_enough n i j : n <= i -> n <= j -> peel i n = peel j n.
Proof.
  revert i j. induction n as [n IH] using lt_wf_ind; intros i j A B.
  destruct n as [|n]. { destruct i,j; reflexivity. }
  destruct i as [|i],j as [|j]; try lia. cbn [peel Nat.eqb]. destruct (Nat.odd (S n)); [reflexivity|].
  rewrite (IH (Nat.div2 (S n)) (Nat.lt_div2 (S n) ltac:(lia)) i j); [reflexivity| |]; pose proof (Nat.lt_div2 (S n) ltac:(lia)); lia.
Qed.
Lemma uncons_equation n : uncons n =
  if Nat.eqb n 0 then (0,0) else if Nat.odd n then (0,Nat.div2 n)
  else let '(h,t) := uncons (Nat.div2 n) in (S h,t).
Proof. destruct n as [|n]; [reflexivity|]. unfold uncons at 1; cbn [peel Nat.eqb]. destruct (Nat.odd _); [reflexivity|].
  unfold uncons. rewrite (peel_enough _ n (Nat.div2 (S n))); [reflexivity|pose proof (Nat.lt_div2 (S n) ltac:(lia)); lia|lia]. Qed.
Lemma uncons_cons h t : uncons (cons_code h t) = (h,t).
Proof.
  induction h as [|h IH]; rewrite uncons_equation; cbn [cons_code].
  - rewrite Nat.odd_succ,Nat.even_mul. rewrite Nat.div2_succ_double. reflexivity.
  - set (k := cons_code h t) in *. assert (K : 0 < k) by apply cons_pos.
    destruct (Nat.eqb_spec (2*k) 0); [lia|]. rewrite Nat.odd_mul,Nat.div2_double. cbn. now rewrite IH.
Qed.
Definition project_body (first : bool) self :=
  let q := unary half Current in
  Choose (at_zero Current) zero (Choose (unary parity Current)
    (if first then zero else q) (if first then next (unary self q) else unary self q)).
Definition project first := recursive_reader TNat TNat recname (project_body first (vfvar recname)).
Lemma project_body_scope b f : lc_value f -> scoped (project_body b f).
Proof. destruct b; cbn [project_body at_zero zero unary next scoped]; intros;
  repeat split; first [assumption|apply half_scope|apply parity_scope|constructor]. Qed.
Lemma project_scope b : lc_value (project b).
Proof. apply recursive_scope,project_body_scope; constructor. Qed.
Lemma project_run b n : runs_to (tapp (project b) (vnat n)) (vnat ((if b then fst else snd) (uncons n))).
Proof.
  induction n as [n IH] using lt_wf_ind. intro w. unfold project at 1.
  rewrite recursive_unfold by (first [apply project_body_scope; constructor|constructor]).
  rewrite uncons_equation. destruct b.
  all: unfold project_body; cbn [map_values]; rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _ (current_returns _))).
  all: destruct (Nat.eqb_spec n 0) as [->|N]; [reflexivity|];
    rewrite (choosing _ _ _ _ _ w (unary_returns _ _ _ _ _ (current_returns _) (odd_run n)));
    destruct (Nat.odd n); try reflexivity; try solve [apply (unary_returns _ _ _ _ _ (current_returns _) (half_run n))].
  all: specialize (IH _ (Nat.lt_div2_diag_l _ N)); destruct (uncons (Nat.div2 n)) as [h t]; cbn [fst snd] in *.
  - apply plus_one_returns. eapply unary_returns; [exact (unary_returns _ _ _ _ _ (current_returns _) (half_run n))|exact IH].
  - eapply unary_returns; [exact (unary_returns _ _ _ _ _ (current_returns _) (half_run n))|exact IH].
Qed.
End PackedList.
