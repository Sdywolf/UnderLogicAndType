From CoreLang Require Import StateExpressions RegisterIteration IntegerOperations IntegerExpressions NatIteration IndexedList
  BranchSteps LocallyNamelessExtra InstantiationProps ErasedInference BasicTypingProps Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith List.
Import ListNotations StateExpressions.

Definition peek a k := Apply a (Given (vnat k)).
Fixpoint prefix_values es tail := match es with [] => tail | e::rest =>
  app2 (Given prepend_reader) e (prefix_values rest tail) end.
Lemma peek_returns s a xs k : returns s a (list_reader xs) -> returns s (peek a k) (vnat (nth k xs 0)).
Proof. intro R. eapply app_returns; [exact R|apply given_returns|apply read_list]. Qed.
Lemma prepend_values n xs : runs_to (RegisterIteration.invoke2 prepend_reader (vnat n) (list_reader xs)) (list_reader (n::xs)).
Proof.
  assert (K : advance 3 (RegisterIteration.invoke2 prepend_reader (vnat n) (list_reader xs)) = Some (tret (list_reader (n::xs)))).
  { cbn [advance RegisterIteration.invoke2 successors prepend_reader under_let option_map open_tm open_value].
    rewrite open_rec_lc_value by apply list_reader_lc; reflexivity. }
  intro w. rewrite (proj2 (advance_exact _ _ _ K (RegisterIteration.invoke_scope _ _ _ RegisterIteration.prepend_scoped (LC_const _) (list_reader_lc _))) w).
  apply ret_runs_to,list_reader_lc.
Qed.
Lemma prefix_cons_returns s e rest n xs : returns s e (vnat n) -> returns s rest (list_reader xs) ->
  returns s (app2 (Given prepend_reader) e rest) (list_reader (n::xs)).
Proof. intros E R w. rewrite (app2_outputs _ _ _ _ _ _ _ w (given_returns _ _) E R (list_reader_lc _)). apply prepend_values. Qed.
Lemma plus_one_returns s e n : returns s e (vnat n) -> returns s (Primitive op_plus1 e) (vnat (S n)).
Proof. intros E. eapply primitive_returns; [exact E|constructor|intros d H; now inversion H]. Qed.
Lemma pred_returns s e n : returns s e (vnat n) -> returns s (Primitive op_minus1 e) (vnat (Nat.pred n)).
Proof. intros E. eapply primitive_returns; [exact E|constructor|intros d H; now inversion H]. Qed.
Lemma zero_returns s e n : returns s e (vnat n) -> returns s (Primitive op_eq0 e) (bool_value (Nat.eqb n 0)).
Proof. intros E. eapply primitive_returns; [exact E|constructor|intros d H; now inversion H]. Qed.

Definition equal_term a b := if_term (less_integer a b) (tret (bool_value false))
  (if_term (less_integer b a) (tret (bool_value false)) (tret (bool_value true))).
Definition equal_integers := RegisterIteration.arithmetic_op equal_term.
Lemma equal_scope : lc_value equal_integers.
Proof. apply (basic_typing_regular_value ∅ _ (TArrow TNat (TArrow TNat TBool))), (proj1 (erased_inference_sound 128)); reflexivity. Qed.
Lemma equal_integers_run x y : runs_to (RegisterIteration.invoke2 equal_integers (int_value x) (int_value y))
  (bool_value (Z.eqb x y)).
Proof.
  assert (K : advance 3 (RegisterIteration.invoke2 equal_integers (int_value x) (int_value y)) = Some (equal_term (int_value x) (int_value y))) by reflexivity.
  pose proof (ret_runs_to _ (LC_const (cbool false))) as F. pose proof (ret_runs_to _ (LC_const (cbool true))) as T.
  pose proof (if_term_runs _ _ _ _ _ _ (less_integer_run x y) F (if_term_runs _ _ _ _ _ _ (less_integer_run y x) F T)) as run.
  intro w. rewrite (proj2 (advance_exact _ _ _ K (RegisterIteration.invoke_scope _ _ _ equal_scope (LC_const _) (LC_const _))) w).
  unfold equal_term. rewrite (run w).
  destruct (Z.ltb_spec x y),(Z.ltb_spec y x),(Z.eqb_spec x y); try lia; reflexivity.
Qed.

Lemma record_field_scope k : lc_value (RegisterIteration.field k).
Proof. apply RegisterIteration.field_scope. Qed.
Lemma record_field_run k xs : runs_to (tapp (RegisterIteration.field k) (list_reader xs)) (vnat (nth k xs 0)).
Proof.
  assert (K : advance 1 (tapp (RegisterIteration.field k) (list_reader xs)) = Some (tapp (list_reader xs) (vnat k))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ K (LC_app _ _ (record_field_scope _) (list_reader_lc _))) w). apply read_list.
Qed.
