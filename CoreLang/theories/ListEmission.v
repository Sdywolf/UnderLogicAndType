From CoreLang Require Import BitOperations PackedList RecursiveExpressions RecordOperations StateExpressions RegisterIteration
 IntegerExpressions IntegerOperations IndexedList NatIteration ErasedInference BasicTypingProps Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import StateExpressions BitOperations.BitOperations PackedList.PackedList ListNotations.
Module ListEmission.

(** Lift one nondeterministic subexpression through a context that consumes
    its value once. Other operands retain their ordinary evaluation rules. *)
Definition family {A} s e (r : A -> value) := forall w, outputs s e w <-> exists a, w = r a.
Lemma under_app {A} s f e (r : A -> value) : family s e r -> forall w,
  outputs s (Apply f e) w <-> exists a, outputs s (Apply f (Given (r a))) w.
Proof.
  intros E w; cbn [outputs]. split.
  - intros [g [v [F [V R]]]]. apply E in V as [a ->]. exists a,g,(r a); intuition.
  - intros [a [g [v [F [-> R]]]]]. exists g,(r a). split; [exact F|]. split; [apply E; eauto|exact R].
Qed.
Lemma prefix_family {A} s item tail (h : A -> nat) xs :
  family s item (fun a => vnat (h a)) -> returns s tail (list_reader xs) ->
  family s (app2 (Given prepend_reader) item tail) (fun a => list_reader (h a::xs)).
Proof.
  intros H T w; cbn [app2 outputs]. split.
  - intros [fn [v [[g [z [-> [Z R]]]] [V W]]]]. apply H in Z as [a ->]; apply T in V; subst v.
    exists a. apply (proj1 (prefix_cons_returns s (Given (vnat (h a))) tail (h a) xs (given_returns _ _) T w)).
    exists fn,(list_reader xs); split; [exists prepend_reader,(vnat (h a)); cbn [outputs]; auto|split; [apply T; reflexivity|exact W]].
  - intros [a ->]. destruct (proj2 (prefix_cons_returns s (Given (vnat (h a))) tail (h a) xs (given_returns _ _) T _) eq_refl)
      as [fn [v [[g [z [-> [-> R]]]] [V W]]]]. exists fn,v. split; [exists prepend_reader,(vnat (h a)); split; [reflexivity|split; [apply H; eauto|exact R]]|auto].
Qed.
Lemma image_function {A} s f e (r q : A -> value) :
  family s e r -> (forall a, runs_to (tapp f (r a)) (q a)) -> family s (unary f e) q.
Proof.
  intros E R w. unfold unary. rewrite (under_app _ _ _ _ E). split; intros [a H]; exists a.
  - apply (proj1 (unary_returns s _ _ _ _ (given_returns s (r a)) (R a) w)); exact H.
  - apply (proj2 (unary_returns s _ _ _ _ (given_returns s (r a)) (R a) w)); exact H.
Qed.
Definition draw := Primitive op_natGen (Given (vconst cunit)).
Lemma draw_codes s : family s draw (fun z : Z => int_value z).
Proof.
  intros w. cbn [draw outputs]. split.
  - intros [u [U [d [P ->]]]]. inversion P; subst. eexists; symmetry; apply int_value_of_nat.
  - intros [z ->]. exists cunit; split; [reflexivity|exists (cnat (encode_nat z)); split; [constructor|reflexivity]].
Qed.
Definition xor_draw := reader TNat (unary xor_pair (row draw Current)).
Lemma xor_draw_scoped : lc_value xor_draw.
Proof. apply reader_scoped. cbn [draw row unary prefix_values app2 scoped];
  repeat split; first [apply xor_scope|apply RegisterIteration.prepend_scoped|exact (list_reader_lc [])|constructor]. Qed.
Lemma xor_draw_run z w : steps (tapp xor_draw (int_value z)) (tret w) <->
  exists k, w = int_value (Z.lxor k z).
Proof.
  unfold xor_draw. rewrite reader_exact by (first [exact (LC_const _)|
    solve [cbn [draw row unary prefix_values app2 scoped]; repeat split; first [apply xor_scope|apply RegisterIteration.prepend_scoped|exact (list_reader_lc [])|constructor]]]).
  apply (image_function _ _ _ (fun k : Z => RegisterIteration.record_value [k;z])).
  - apply (prefix_family _ _ _ (fun k : Z => encode_nat k) [encode_nat z]); [apply draw_codes|].
    apply prefix_cons_returns; [apply current_returns|apply given_returns].
  - intro k; apply xor_run.
Qed.
Class FullDraw (f : value) := {
  draw_closed : fv_value f = ∅;
  draw_scoped : lc_value f;
  draw_uniform : forall key w, steps (tapp f (vnat key)) (tret w) <-> exists n, w = vnat n
}.
#[export] Instance xor_full : FullDraw xor_draw.
Proof.
  constructor; [reflexivity|apply xor_draw_scoped|]. intros key w.
  rewrite <- (int_value_of_nat key),xor_draw_run. split.
  - intros [k ->]; eexists; reflexivity.
  - intros [n ->]. exists (Z.lxor (signed_of_nat n) (signed_of_nat key)).
    rewrite Z.lxor_assoc,Z.lxor_nilpotent,Z.lxor_0_r,int_value_of_nat. reflexivity.
Qed.
Definition state out a b := list_reader [out;a;b].
Inductive field_expr := Field (index : nat) | Part (head : bool) (e : field_expr) | Add (a b : field_expr).
Fixpoint compile e := match e with Field k => peek Current k
  | Part b x => unary (project b) (compile x)
  | Add x y => plus (compile x) (compile y) end.
Fixpoint field_value e out a b := match e with Field k => nth k [out;a;b] 0
  | Part h e => (if h then fst else snd) (uncons (field_value e out a b))
  | Add x y => encode_nat (signed_of_nat (field_value x out a b) + signed_of_nat (field_value y out a b))%Z end.
Lemma field_scope e : scoped (compile e).
Proof. induction e; cbn [compile peek unary plus app2 scoped]; repeat split; auto using project_scope,RegisterIteration.addition_scoped; constructor. Qed.
Lemma field_run e out a b : returns (state out a b) (compile e) (vnat (field_value e out a b)).
Proof.
  induction e; cbn [field_value compile].
  - apply (peek_returns _ _ [out;a;b] index),current_returns.
  - eapply unary_returns; [exact IHe|apply project_run].
  - apply plus_returns; now rewrite int_value_of_nat.
Qed.
Definition emit_step nextA nextB f := reader RegisterIteration.registers
  (let a := compile nextA in let b := compile nextB in
   let item := unary f b in
   let cell := unary pack (row item (peek Current 0)) in
   prefix_values [cell;a;b] (Given nil_reader)).
Lemma emit_scope p q f : lc_value f -> lc_value (emit_step p q f).
Proof.
  intro F; apply reader_scoped. pose proof (field_scope p); pose proof (field_scope q).
  cbn [prefix_values row unary peek app2 scoped]; repeat split; first [assumption|apply pack_scope|apply RegisterIteration.prepend_scoped|exact (list_reader_lc [])|constructor].
Qed.
Lemma emit_outcomes {A} p q f out a b (heads : A -> nat) w :
  (forall u, steps (tapp f (vnat (field_value q out a b))) (tret u) <-> exists k, u = vnat (heads k)) ->
  lc_value f -> (steps (tapp (emit_step p q f) (state out a b)) (tret w) <->
  exists k, w = state (cons_code (heads k) out) (field_value p out a b) (field_value q out a b)).
Proof.
  intros draw_ok F. set (s := state out a b).
  assert (E : family s (unary f (compile q)) (fun k => vnat (heads k))).
  { intro u. unfold s,unary. rewrite (applying _ _ _ _ _ _ (given_returns _ _) (field_run q out a b)); apply draw_ok. }
  unfold emit_step. rewrite reader_exact by (first [apply list_reader_lc|
    solve [pose proof (field_scope p); pose proof (field_scope q); cbn [row prefix_values peek unary app2 scoped];
      repeat split; first [assumption|apply pack_scope|apply RegisterIteration.prepend_scoped|exact (list_reader_lc [])|constructor]]]).
  apply (prefix_family _ _ _ (fun k => cons_code (heads k) out) [field_value p out a b;field_value q out a b]).
  - apply (image_function _ _ _ (fun k => list_reader [heads k;out])).
    + apply (prefix_family _ _ _ heads [out] E); apply prefix_cons_returns; [apply (peek_returns _ _ [out;a;b] 0),current_returns|apply given_returns].
    + intro k; apply pack_run.
  - apply prefix_cons_returns; [apply field_run|apply prefix_cons_returns; [apply field_run|apply given_returns]].
Qed.
End ListEmission.
