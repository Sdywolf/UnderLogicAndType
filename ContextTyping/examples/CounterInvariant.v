From ContextTyping Require Import RegisterChecking ObservationTyping.
From ContextTypingExamples Require Import FirstOrderNI.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import RegisterIteration NatIteration Sugar InstantiationProps Instantiation.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import ListNotations RegisterIteration.

Module CounterInvariant.
Definition i := Register 0.
Definition w := Register 1.
Definition x := Register 2.
Definition active next old := IfLess i x next old.
Definition body := [active (Plus i (Literal 2)) i;
  active (IfLess x (Literal 1) Capture w) w; active (Plus x (Literal 1)) x].
Definition initial := [0%Z;2%Z;100%Z].
Definition high := 1%positive.
Definition field := 2%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind high number) (CtxBind field number).
Definition public : lvset := {[LVFree field]}.
Definition target := CTDot public (CTPersist number).
Definition program := loop body initial 100 (vfvar high) (vfvar field).
#[local] Instance annotation : RegisterBounds body initial := [None;None;Some 1%Z].
Example counter_checked : check_security_type CompletedExecutions environment program target = Verified.
Proof. reflexivity. Qed.
Example total_result : check_security_type TotalCorrectness environment program target = Unknown.
Proof. reflexivity. Qed.

Module BadBound.
Definition seed := [0%Z;2%Z;99%Z].
#[local] Instance too_strong : RegisterBounds body seed := [None;None;Some 100%Z].
Example invalid_initial_bound : check_security_type CompletedExecutions environment
  (loop body seed 99 (vfvar high) (vfvar field)) target = Unknown.
Proof. reflexivity. Qed.
End BadBound.

Definition registers_of (o : nat * Z * nat) :=
  let '(j,v,y) := o in [Z.of_nat j; v; Z.of_nat y].
Lemma update_semantics (j : nat) (v : Z) (y : nat) h :
  transition body h (registers_of (j,v,y)) =
    if Nat.ltb j y then registers_of (j+2,if Nat.leb y 0 then h else v, S y) else registers_of (j,v,y).
Proof.
  cbn [transition body active i x w registers_of map meaning nth].
  destruct (Nat.ltb_spec j y); destruct (Z.ltb_spec (Z.of_nat j) (Z.of_nat y)); try lia; [|reflexivity].
  destruct (Nat.leb_spec y 0); destruct (Z.ltb_spec (Z.of_nat y) 1); try lia;
    unfold registers_of; f_equal; [lia|f_equal; f_equal; lia].
Qed.
Lemma fixed_state n (es : list expression) (h : Z) xs : transition es h xs = xs ->
  final_registers es xs n h = xs.
Proof. intros F; induction n; [reflexivity|]. change (transition es h (final_registers es xs n h) = xs). now rewrite IHn. Qed.
Lemma advance_first n es h xs :
  final_registers es xs (S n) h = final_registers es (transition es h xs) n h.
Proof.
  induction n as [|n IH]; [reflexivity|]. change (transition es h (final_registers es xs (S n) h) =
    transition es h (final_registers es (transition es h xs) n h)). now rewrite IH.
Qed.
Lemma register_source n j v y h o :
  image (counter_loop n j v y h) o <->
  final_registers body (registers_of (j,v,y)) n h = registers_of o.
Proof.
  induction n as [|n IH] in j,v,y,o |- *; cbn [counter_loop].
  - destruct o as [[j' v'] y']. change ((j,v,y) = (j',v',y') <-> [Z.of_nat j;v;Z.of_nat y] = [Z.of_nat j';v';Z.of_nat y']).
    split; intro eq; inversion eq; subst; f_equal; [f_equal|]; lia.
  - rewrite advance_first,update_semantics. destruct (Nat.ltb j y) eqn:test.
    + apply IH.
    + rewrite fixed_state by (rewrite update_semantics,test; reflexivity).
      destruct o as [[j' v'] y']. change ((j,v,y) = (j',v',y') <-> [Z.of_nat j;v;Z.of_nat y] = [Z.of_nat j';v';Z.of_nat y']).
      split; intro eq; inversion eq; subst; f_equal; [f_equal|]; lia.
Qed.
Lemma counter_inhabited n j v y h : exists o, image (counter_loop n j v y h) o.
Proof.
  induction n in j,v,y |- *; [eexists; reflexivity|]. cbn [counter_loop]. destruct (Nat.ltb j y);
    [apply IHn|eexists; reflexivity].
Qed.
Definition row h k : env := <[high := int_value h]> {[field := vnat k]}.
Lemma row_run h k : runs_to (msubst (row h k) program) (int_value (nth k (final_registers body initial 100 h) 0%Z)).
Proof.
  assert (C : closed_env (row h k)).
  { unfold row,closed_env. repeat apply map_Forall_insert_2; first [reflexivity|apply map_Forall_empty]. }
  unfold program. rewrite instantiate_loop, (msubst_fvar_lookup_closed _ high _ C eq_refl),
    (msubst_fvar_lookup_closed _ field _ C eq_refl). apply loop_run.
Qed.
Definition observe k o := nth k (registers_of o) 0%Z.
Lemma all_components p q : (forall k, observe k p = observe k q) <-> p = q.
Proof.
  destruct p as [[j v] y],q as [[j' v'] y']; split; [|intros -> k; reflexivity].
  intro H. pose proof (H 0) as I. pose proof (H 1) as V. pose proof (H 2) as Y.
  cbn [observe registers_of nth] in I,V,Y. f_equal; [f_equal|]; lia.
Qed.
Lemma source_observations h k z : steps (msubst (row h k) program) (tret z) <->
  exists o, image (n2 h) o /\ z = int_value (observe k o).
Proof.
  rewrite (row_run h k z). unfold n2. split.
  - intros ->. destruct (counter_inhabited 100 0 2%Z 100 h) as [o R]. exists o; split; [exact R|].
    apply register_source in R. change (final_registers body initial 100 h = registers_of o) in R.
    now rewrite R.
  - intros [o [R ->]]. apply register_source in R. change (final_registers body initial 100 h = registers_of o) in R.
    now rewrite R.
Qed.
Lemma while_observations h k z : steps (msubst (row h k) program) (tret z) <->
  exists o, while_counter h 0 2%Z 100 o /\ z = int_value (observe k o).
Proof.
  rewrite source_observations. split.
  - intros [o [run out]]. exists o. split; [exact (proj1 (N2_while 100 0 2%Z 100 h o eq_refl) run)|exact out].
  - intros [o [run out]]. exists o. split; [exact (proj2 (N2_while 100 0 2%Z 100 h o eq_refl) run)|exact out].
Qed.
End CounterInvariant.
