From CoreLang Require Import BitOperations PackedList RecursiveExpressions RecordOperations StateExpressions RegisterIteration
 IntegerExpressions IntegerOperations IndexedList NatIteration ErasedInference BasicTypingProps Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import StateExpressions BitOperations.BitOperations PackedList.PackedList ListNotations.
Module PackedComparisons.
Definition arg1 := peek Current 0.
Definition arg2 := peek Current 1.
Definition car e := unary (project true) e.
Definition cdr e := unary (project false) e.
Definition cell a b := unary pack (row a b).
Definition pair_call f a b := unary f (row a b).
Definition flag b := Given (bool_value b).
Definition nat_order := RegisterIteration.arithmetic_op less_nat.
Lemma nat_order_scope : lc_value nat_order.
Proof. apply (basic_typing_regular_value ∅ _ (TArrow TNat (TArrow TNat TBool))), (proj1 (erased_inference_sound 128)); reflexivity. Qed.
Lemma nat_order_run n m : runs_to (RegisterIteration.invoke2 nat_order (vnat n) (vnat m)) (bool_value (Nat.ltb n m)).
Proof.
  assert (E : advance 3 (RegisterIteration.invoke2 nat_order (vnat n) (vnat m)) = Some (less_nat (vnat n) (vnat m))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ E (RegisterIteration.invoke_scope _ _ _ nat_order_scope (LC_const _) (LC_const _))) w).
  apply less_nat_run.
Qed.
Lemma arg1_run x y : returns (list_reader [x;y]) arg1 (vnat x).
Proof. apply (peek_returns _ _ [x;y] 0),current_returns. Qed.
Lemma arg2_run x y : returns (list_reader [x;y]) arg2 (vnat y).
Proof. apply (peek_returns _ _ [x;y] 1),current_returns. Qed.
Lemma car_run s e h t : returns s e (vnat (cons_code h t)) -> returns s (car e) (vnat h).
Proof. intros E. eapply unary_returns; [exact E|]. pose proof (project_run true (cons_code h t)) as R. now rewrite uncons_cons in R. Qed.
Lemma cdr_run s e h t : returns s e (vnat (cons_code h t)) -> returns s (cdr e) (vnat t).
Proof. intros E. eapply unary_returns; [exact E|]. pose proof (project_run false (cons_code h t)) as R. now rewrite uncons_cons in R. Qed.
Lemma cell_run s a b x y : returns s a (vnat x) -> returns s b (vnat y) -> returns s (cell a b) (vnat (cons_code x y)).
Proof. intros A B; eapply unary_returns; [apply row_returns; eassumption|apply pack_run]. Qed.
Lemma pair_call_run s f e d x y w : returns s e (vnat x) -> returns s d (vnat y) ->
  runs_to (tapp f (list_reader [x;y])) w -> returns s (pair_call f e d) w.
Proof. intros E D R. eapply unary_returns; [apply row_returns; eassumption|exact R]. Qed.
Definition ordered op x y tie :=
  Choose (app2 (Given op) x y) (flag true)
    (Choose (app2 (Given op) y x) (flag false) tie).
Lemma ordered_eval s op x y tie u v a b w :
  returns s x (vnat u) -> returns s y (vnat v) ->
  runs_to (RegisterIteration.invoke2 op (vnat u) (vnat v)) (bool_value a) ->
  runs_to (RegisterIteration.invoke2 op (vnat v) (vnat u)) (bool_value b) ->
  (outputs s (ordered op x y tie) w <-> if a then w = bool_value true else if b then w = bool_value false else outputs s tie w).
Proof.
  intros X Y A B. unfold ordered. rewrite (choosing _ _ _ _ _ _ (binary_returns _ _ _ _ _ _ _ X Y (LC_const _) A)).
  destruct a; [reflexivity|]. rewrite (choosing _ _ _ _ _ _ (binary_returns _ _ _ _ _ _ _ Y X (LC_const _) B)).
  destruct b; reflexivity.
Qed.

Definition lex_body self := Choose (at_zero arg1) (flag true)
  (Choose (at_zero arg2) (flag false)
    (ordered nat_order (car arg1) (car arg2) (pair_call self (cdr arg1) (cdr arg2)))).
Definition lex := recursive_reader RegisterIteration.registers TBool recname (lex_body (vfvar recname)).
Fixpoint lex_le (xs ys : list nat) := match xs,ys with
  | [],_ => true | _::_,[] => false | x::xs,y::ys =>
    if Nat.ltb x y then true else if Nat.ltb y x then false else lex_le xs ys end.
Ltac expr_scope := cbn [lex_body ordered pair_call arg1 arg2 car cdr cell row prefix_values app2 at_zero unary flag peek scoped];
  repeat split; first [assumption|apply nat_order_scope|apply RegisterIteration.comparison_scoped|apply RegisterIteration.prepend_scoped
    |apply project_scope|apply pack_scope|exact (list_reader_lc [])|constructor].
Lemma lex_body_scoped f : lc_value f -> scoped (lex_body f).
Proof. intros; expr_scope. Qed.
Lemma lex_scope : lc_value lex.
Proof. apply recursive_scope,lex_body_scoped; constructor. Qed.
Lemma lex_run xs ys : runs_to (tapp lex (list_reader [list_code xs;list_code ys])) (bool_value (lex_le xs ys)).
Proof.
  induction xs as [|x xs IH] in ys |- *; intro w; unfold lex at 1;
    rewrite recursive_unfold by (first [apply lex_body_scoped; constructor|apply list_reader_lc]).
  all: match goal with |- outputs ?s _ ?v <-> ?P => change (outputs s (lex_body lex) v <-> P) end.
  all: unfold lex_body; rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _ (arg1_run _ _))).
  - reflexivity.
  - assert (N : Nat.eqb (list_code (x::xs)) 0 = false) by (apply Nat.eqb_neq; pose proof (cons_pos x (list_code xs)); cbn [list_code]; lia).
    rewrite N,(choosing _ _ _ _ _ w (zero_returns _ _ _ (arg2_run _ _))). destruct ys as [|y ys]; [reflexivity|].
    assert (M : Nat.eqb (list_code (y::ys)) 0 = false) by (apply Nat.eqb_neq; pose proof (cons_pos y (list_code ys)); cbn [list_code]; lia).
    rewrite M. set (i := cons_code x (list_code xs)). set (j := cons_code y (list_code ys)).
    change (list_code (x::xs)) with i. change (list_code (y::ys)) with j.
    rewrite (ordered_eval _ _ _ _ _ _ _ _ _ _ (car_run _ _ x _ (arg1_run i j)) (car_run _ _ y _ (arg2_run i j)) (nat_order_run x y) (nat_order_run y x)).
    cbn [lex_le]. destruct (Nat.ltb x y),(Nat.ltb y x); try reflexivity.
    eapply pair_call_run; [apply (cdr_run _ _ x _ (arg1_run i j))|apply (cdr_run _ _ y _ (arg2_run i j))|apply IH].
Qed.

(** A signed key decides the order; only equal keys evaluate the tie breaker
    on the remaining record components. *)
Definition compare_fields tie := reader RegisterIteration.registers
  (ordered RegisterIteration.comparison (car arg1) (car arg2) (pair_call tie (cdr arg1) (cdr arg2))).
Definition signed_order (x y : Z) b := if Z.ltb x y then true else if Z.ltb y x then false else b.
Lemma fields_scope tie : lc_value tie -> lc_value (compare_fields tie).
Proof. intros. apply reader_scoped; expr_scope. Qed.
Definition by_payload cmp := reader RegisterIteration.registers (pair_call cmp (cdr arg1) (cdr arg2)).
Lemma by_payload_scope cmp : lc_value cmp -> lc_value (by_payload cmp).
Proof. intros. apply reader_scoped; expr_scope. Qed.
End PackedComparisons.
