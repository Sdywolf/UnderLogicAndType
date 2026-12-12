From CoreLang Require Import PackedComparisons BitOperations PackedList RecursiveExpressions RecordOperations StateExpressions
  RegisterIteration IntegerExpressions IntegerOperations IndexedList NatIteration ErasedInference BasicTypingProps Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import StateExpressions BitOperations.BitOperations PackedList.PackedList PackedComparisons.PackedComparisons ListNotations.
Module StableListSort.
(** Every scalar has a canonical list interpretation. Requests of different
    lengths can therefore use an ordinary pair of open numeric bindings. *)
Lemma reconstruct_pair n : n <> 0 -> cons_code (fst (uncons n)) (snd (uncons n)) = n.
Proof.
  induction n as [n IH] using lt_wf_ind. intros N; rewrite uncons_equation.
  destruct (Nat.eqb_spec n 0); [contradiction|]. pose proof (Nat.div2_odd n) as D.
  destruct (Nat.odd n) eqn:bit; cbn [Nat.b2n] in D.
  - cbn [fst snd cons_code]; lia.
  - assert (H := IH _ (Nat.lt_div2_diag_l _ N) ltac:(lia)). destruct (uncons (Nat.div2 n)) as [h t].
    cbn [fst snd cons_code] in *; lia.
Qed.
Lemma tail_smaller h t : t < cons_code h t.
Proof. induction h; cbn [cons_code]; lia. Qed.
Lemma tail_decreases n : n <> 0 -> snd (uncons n) < n.
Proof. intro N. rewrite <- (reconstruct_pair n N) at 2; apply tail_smaller. Qed.
Fixpoint unpack fuel n := match fuel with 0 => [] | S k => if Nat.eqb n 0 then []
  else fst (uncons n) :: unpack k (snd (uncons n)) end.
Definition items n := unpack n n.
Lemma unpack_correct n k : n <= k -> list_code (unpack k n) = n.
Proof.
  induction k as [|k IH] in n |- *; intro bound; [assert (n=0) by lia; now subst|].
  cbn [unpack]. destruct (Nat.eqb_spec n 0); [now subst|]. cbn [list_code]. rewrite IH, reconstruct_pair by (try assumption; pose proof (tail_decreases n n0); lia).
  reflexivity.
Qed.
Lemma items_code n : list_code (items n) = n.
Proof. apply unpack_correct; lia. Qed.
Lemma code_items xs : items (list_code xs) = xs.
Proof. apply list_code_injective,items_code. Qed.
Definition head0 n := fst (uncons n).
Definition tail0 n := snd (uncons n).
Definition le_function (f : value) (le : nat -> nat -> bool) :=
  forall x y, runs_to (tapp f (list_reader [x;y])) (bool_value (le x y)).
Fixpoint insert (le : nat -> nat -> bool) x xs :=
  match xs with [] => [x] | y::ys => if le x y then x::xs else y::insert le x ys end.
Fixpoint sort le xs := match xs with [] => [] | x::ys => insert le x (sort le ys) end.
Definition insert_body cmp self := let h := car arg2 in let t := cdr arg2 in
  Choose (at_zero arg2) (cell arg1 zero) (Choose (pair_call cmp arg1 h)
    (cell arg1 arg2) (cell h (pair_call self arg1 t))).
Definition ins cmp := recursive_reader RegisterIteration.registers TNat recname (insert_body cmp (vfvar recname)).
Ltac shape := cbn [insert_body pair_call arg1 arg2 car cdr cell row prefix_values app2 at_zero unary zero flag peek scoped];
  repeat split; first [assumption|apply RegisterIteration.prepend_scoped|apply project_scope|apply pack_scope|exact (list_reader_lc [])|constructor].
Lemma ins_body_scope cmp f : lc_value cmp -> lc_value f -> scoped (insert_body cmp f).
Proof. intros; shape. Qed.
Lemma ins_scope cmp : lc_value cmp -> lc_value (ins cmp).
Proof. intro C. apply recursive_scope,ins_body_scope; auto. Qed.
Lemma ins_run cmp le : lc_value cmp -> fv_value cmp = ∅ -> le_function cmp le ->
  forall x xs, runs_to (tapp (ins cmp) (list_reader [x;list_code xs])) (vnat (list_code (insert le x xs))).
Proof.
  intros C Fc cmp_ok x xs; induction xs as [|y ys IH]; intro w; unfold ins at 1;
    rewrite recursive_unfold by (first [apply ins_body_scope; auto |apply list_reader_lc]).
  all: match goal with |- outputs ?s _ _ <-> ?P =>
    change (outputs s (insert_body (value_subst recname (ins cmp) cmp) (ins cmp)) w <-> P) end.
  all: rewrite (subst_fresh_value_proven recname (ins cmp) cmp) by (rewrite Fc; set_solver);
    unfold insert_body; rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _ (arg2_run _ _))).
  - apply cell_run; [apply arg1_run|apply given_returns].
  - set (l := list_code (y::ys)). assert (N : Nat.eqb l 0=false) by (apply Nat.eqb_neq; pose proof (cons_pos y (list_code ys)); unfold l; cbn [list_code]; lia).
    rewrite N. assert (H := car_run _ _ y (list_code ys) (arg2_run x l)).
    rewrite (choosing _ _ _ _ _ w (pair_call_run _ _ _ _ _ _ _ (arg1_run x l) H (cmp_ok x y))).
    cbn [insert]. destruct (le x y).
    + apply cell_run; [apply arg1_run|apply arg2_run].
    + apply cell_run; [exact H|eapply pair_call_run; [apply arg1_run|apply (cdr_run _ _ y _ (arg2_run x l))|exact IH]].
Qed.

(** Zip one private identifier to each public record. Exhausted identifier
    lists contribute zero. Source rows always provide one per record. *)
Fixpoint attach (ps : list nat) ids := match ps with [] => [] | p::qs =>
  cons_code (head0 ids) p :: attach qs (tail0 ids) end.
Definition sort_body insert_fn self :=
  let priv := car arg2 in let pub := car arg1 in
  Choose (at_zero arg1) zero
    (pair_call insert_fn (cell priv pub) (pair_call self (cdr arg1) (cdr arg2))).
Definition sort_rows cmp := recursive_reader RegisterIteration.registers TNat recname (sort_body (ins cmp) (vfvar recname)).
Lemma sort_body_scope i f : lc_value i -> lc_value f -> scoped (sort_body i f).
Proof. intros; unfold sort_body; shape. Qed.
Lemma sort_scope cmp : lc_value cmp -> lc_value (sort_rows cmp).
Proof. intro C; apply recursive_scope,sort_body_scope; auto using ins_scope. Qed.
Lemma sort_run cmp le : lc_value cmp -> fv_value (ins cmp) = ∅ -> fv_value cmp = ∅ -> le_function cmp le ->
  forall ps ids, runs_to (tapp (sort_rows cmp) (list_reader [list_code ps;ids])) (vnat (list_code (sort le (attach ps ids)))).
Proof.
  intros C Fi Fc ok ps. induction ps as [|p ps IH]; intros ids w; unfold sort_rows at 1;
    rewrite recursive_unfold by (first [apply sort_body_scope; auto using ins_scope|apply list_reader_lc]).
  all: match goal with |- outputs ?s _ _ <-> ?P =>
    change (outputs s (sort_body (value_subst recname (sort_rows cmp) (ins cmp)) (sort_rows cmp)) w <-> P) end.
  all: rewrite (subst_fresh_value_proven recname (sort_rows cmp) (ins cmp)) by (rewrite Fi; set_solver);
    unfold sort_body; rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _ (arg1_run _ _))).
  - reflexivity.
  - set (l := list_code (p::ps)). assert (N : Nat.eqb l 0=false) by (apply Nat.eqb_neq; pose proof (cons_pos p (list_code ps)); unfold l; cbn [list_code]; lia).
    rewrite N; cbn [attach sort]. apply (pair_call_run _ _ _ _ (cons_code (head0 ids) p) (list_code (sort le (attach ps (tail0 ids))))).
    + apply cell_run; [eapply unary_returns; [apply arg2_run|apply (project_run true ids)]|apply (car_run _ _ p _ (arg1_run l ids))].
    + eapply pair_call_run; [apply (cdr_run _ _ p _ (arg1_run l ids))|eapply unary_returns; [apply arg2_run|apply (project_run false ids)]|apply IH].
    + now apply ins_run.
Qed.
Definition payload_body self := Choose (at_zero Current) zero
  (cell (cdr (car Current)) (unary self (cdr Current))).
Definition payloads := recursive_reader TNat TNat recname (payload_body (vfvar recname)).
Lemma payload_body_scope f : lc_value f -> scoped (payload_body f).
Proof. intros. unfold payload_body; shape. Qed.
Lemma payload_scope : lc_value payloads.
Proof. apply recursive_scope,payload_body_scope; constructor. Qed.
Lemma payload_run xs : runs_to (tapp payloads (vnat (list_code xs))) (vnat (list_code (map tail0 xs))).
Proof.
  induction xs as [|x xs IH]; intro w; unfold payloads at 1;
    rewrite recursive_unfold by (first [apply payload_body_scope; constructor|constructor]).
  all: match goal with |- outputs ?s _ _ <-> ?P => change (outputs s (payload_body payloads) w <-> P) end;
    unfold payload_body; rewrite (choosing _ _ _ _ _ w (zero_returns _ _ _ (current_returns _))).
  - reflexivity.
  - set (l := list_code (x::xs)). assert (N : Nat.eqb l 0=false) by (apply Nat.eqb_neq; pose proof (cons_pos x (list_code xs)); unfold l; cbn [list_code]; lia).
    rewrite N. apply cell_run.
    + eapply unary_returns; [apply (car_run _ _ x _ (current_returns (vnat l)))|apply (project_run false x)].
    + eapply unary_returns; [apply (cdr_run _ _ x _ (current_returns (vnat l)))|exact IH].
Qed.

Class OrderContract (cmp : value) := {
  order : nat -> nat -> bool;
  order_scope : lc_value cmp;
  order_correct : le_function cmp order
}.
#[export] Instance lexical_order : OrderContract lex.
Proof.
  refine {| order := fun x y => lex_le (items x) (items y); order_scope := lex_scope |}.
  intros x y. pose proof (lex_run (items x) (items y)) as H. now rewrite !items_code in H.
Defined.
Lemma head_eval s e n : returns s e (vnat n) -> returns s (car e) (vnat (head0 n)).
Proof. intro E; exact (unary_returns _ _ _ _ _ E (project_run true n)). Qed.
Lemma tail_eval s e n : returns s e (vnat n) -> returns s (cdr e) (vnat (tail0 n)).
Proof. intro E; exact (unary_returns _ _ _ _ _ E (project_run false n)). Qed.
#[export] Instance ordered_fields cmp {C : OrderContract cmp} : OrderContract (compare_fields cmp).
Proof.
  refine {| order := fun x y => signed_order (signed_of_nat (head0 x)) (signed_of_nat (head0 y)) (order (tail0 x) (tail0 y));
    order_scope := fields_scope _ order_scope |}. intros x y w.
  unfold compare_fields; rewrite reader_exact by (solve [apply list_reader_lc|pose proof (@order_scope _ C); expr_scope]).
  pose proof (RegisterIteration.comparison_run (signed_of_nat (head0 x)) (signed_of_nat (head0 y))) as L.
  pose proof (RegisterIteration.comparison_run (signed_of_nat (head0 y)) (signed_of_nat (head0 x))) as R.
  rewrite !int_value_of_nat in L,R. rewrite (ordered_eval _ _ _ _ _ _ _ _ _ _ (head_eval _ _ _ (arg1_run x y)) (head_eval _ _ _ (arg2_run x y)) L R).
  unfold signed_order; destruct (Z.ltb _ _), (Z.ltb _ _); try reflexivity.
  eapply pair_call_run; [apply tail_eval,arg1_run|apply tail_eval,arg2_run|apply order_correct].
Defined.
#[export] Instance projected_order cmp {C : OrderContract cmp} : OrderContract (by_payload cmp).
Proof.
  refine {| order := fun x y => order (tail0 x) (tail0 y); order_scope := by_payload_scope _ order_scope |}.
  intros x y w. unfold by_payload. rewrite reader_exact by (solve [apply list_reader_lc|pose proof (@order_scope _ C); expr_scope]).
  eapply pair_call_run; [apply tail_eval,arg1_run|apply tail_eval,arg2_run|apply order_correct].
Defined.
Definition notifications cmp := reader RegisterIteration.registers (unary payloads (unary (sort_rows cmp) Current)).
Definition result le public private := list_code (map tail0 (sort le (attach (items public) private))).
Lemma notifications_run cmp {C : OrderContract cmp} : fv_value (ins cmp) = ∅ -> fv_value cmp = ∅ ->
  forall public private, runs_to (tapp (notifications cmp) (list_reader [public;private])) (vnat (result order public private)).
Proof.
  intros Fi Fc p h w. unfold notifications; rewrite reader_exact by (solve [apply list_reader_lc|
    cbn [unary scoped]; repeat split; auto using payload_scope,sort_scope,order_scope]).
  pose proof (sort_run _ _ order_scope Fi Fc order_correct (items p) h) as R. rewrite items_code in R.
  eapply unary_returns; [eapply unary_returns; [apply current_returns|exact R]|apply payload_run].
Qed.
Lemma insert_projection (le : nat -> nat -> bool) x xs :
  map tail0 (insert (fun a b => le (tail0 a) (tail0 b)) x xs) = insert le (tail0 x) (map tail0 xs).
Proof. induction xs as [|a xs IH]; cbn; auto. destruct (le (tail0 x) (tail0 a)); cbn; congruence. Qed.
Lemma sorted_projection le xs : map tail0 (sort (fun a b => le (tail0 a) (tail0 b)) xs) = sort le (map tail0 xs).
Proof. induction xs; cbn; [reflexivity|now rewrite insert_projection,IHxs]. Qed.
Lemma attach_projection xs h : map tail0 (attach xs h) = xs.
Proof. induction xs in h |- *; cbn; [reflexivity|]. unfold tail0 at 1. now rewrite uncons_cons,IHxs. Qed.
Lemma notify_projection cmp {C : OrderContract cmp} p h :
  result (@order _ (projected_order cmp)) p h = list_code (sort order (items p)).
Proof. unfold result. change (@order _ (projected_order cmp)) with (fun a b => order (tail0 a) (tail0 b)).
  now rewrite sorted_projection,attach_projection. Qed.
End StableListSort.
