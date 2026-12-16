From ContextTyping Require Import IntegerChoices.
From CoreLang Require Import IntegerExpressions PackedList Sugar.
From ContextTypeLanguage Require Import Syntax.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith List Lia.
Import ListNotations.

(** Named columns distinguish the two executions, their draw binders and
    their observations. Binding an input leaves both observations unchanged. *)
Module QuantifiedVC.
Inductive column := Input (side : bool) (name : atom) | Output (side : bool).
Record assignment := rows { left : atom -> Z; right : atom -> Z; first : Z; second : Z }.
Definition inputs s b := if b : bool then right s else left s.
Definition observed s b := if b : bool then second s else first s.
Definition lookup s k := match k with Input b x => inputs s b x | Output b => observed s b end.
Definition put s k z := match k with
 | Input false x => rows (bind_integer (left s) x z) (right s) (first s) (second s)
 | Input true x => rows (left s) (bind_integer (right s) x z) (first s) (second s)
 | Output false => rows (left s) (right s) z (second s)
 | Output true => rows (left s) (right s) (first s) z end.
Lemma put_inputs s b x z : inputs (put s (Input b x) z) b = bind_integer (inputs s b) x z.
Proof. destruct b; reflexivity. Qed.
Lemma put_observed s b x z k : observed (put s (Input b x) z) k = observed s k.
Proof. destruct b,k; reflexivity. Qed.

Inductive term :=
| Const (z : Z) | Var (k : column) | Plus (x y : term) | Scale (c : Z) (x : term)
| IteLt (a b x y : term) | LetTerm (k : column) (x body : term)
| NatCode (x : term) | Field (head : bool) (x : term).
Fixpoint eval s e : Z := match e with
 | Const z => z | Var k => lookup s k | Plus a b => (eval s a + eval s b)%Z
 | Scale c a => (c * eval s a)%Z | IteLt a b x y => if Z.ltb (eval s a) (eval s b) then eval s x else eval s y
 | LetTerm k x body => eval (put s k (eval s x)) body
 | NatCode x => Z.of_nat (encode_nat (eval s x))
 | Field b x => let p := PackedList.uncons (Z.to_nat (eval s x)) in Z.of_nat (if b then fst p else snd p) end.
Inductive formula := Top | Bot | Equal (a b : term) | Less (a b : term) | And (p q : formula)
| Or (p q : formula) | Implies (p q : formula) | Not (p : formula)
| IfLt (a b : term) (p q : formula) | All (k : column) (p : formula)
| Ex (k : column) (p : formula) | LetF (k : column) (v : term) (p : formula).
Fixpoint holds s f : Prop := match f with
 | Top => True | Bot => False | Equal x y => eval s x = eval s y | Less x y => (eval s x < eval s y)%Z
 | And p q => holds s p /\ holds s q | Or p q => holds s p \/ holds s q | Not p => ~ holds s p
 | Implies p q => holds s p -> holds s q | IfLt x y p q => if Z.ltb (eval s x) (eval s y) then holds s p else holds s q
 | All k p => forall z, holds (put s k z) p | Ex k p => exists z, holds (put s k z) p
 | LetF k v p => holds (put s k (eval s v)) p end.
Definition valid f := forall s, holds s f.
Class Certificate (f : formula) := certify : valid f.

Definition operand side a := match a with IVar x => Var (Input side x) | ILit z => Const z end.
Fixpoint expression side p := match p with
 | IReturn a => operand side a | IAdd a b => Plus (operand side a) (operand side b)
 | IIfLess a b p q => IteLt (operand side a) (operand side b) (expression side p) (expression side q)
 | ILet x p q => LetTerm (Input side x) (expression side p) (expression side q) end.
Lemma operand_correct s side a : eval s (operand side a) = operand_denote (inputs s side) a.
Proof. destruct a; reflexivity. Qed.
Lemma expression_correct s side p : eval s (expression side p) = integer_denote (inputs s side) p.
Proof.
  induction p in s |- *; cbn [expression eval integer_denote]; rewrite ?operand_correct; auto.
  - now rewrite IHp1,IHp2.
  - now rewrite IHp2,put_inputs,IHp1.
Qed.
Fixpoint runs side dest p := match p with
 | Emit e => Equal (Var (Output dest)) (expression side e)
 | Block => Bot
 | WhenLess a b p q => IfLt (operand side a) (operand side b) (runs side dest p) (runs side dest q)
 | BindChoice x src p => let k := Input side x in let next := runs side dest p in
   match src with SignedDraw => Ex k next
   | NaturalDraw => Ex k (And (Not (Less (Var k) (Const 0))) next)
   | NaturalInput a => LetF k (NatCode (operand side a)) next end end.
Lemma runs_correct s side dest p :
  holds s (runs side dest p) <-> choice_outputs (inputs s side) p (int_value (observed s dest)).
Proof.
  induction p as [e| |a b p IHp q IHq|x src p IH] in s |- *.
  - cbn [runs holds choice_outputs eval lookup]. rewrite expression_correct. split; [intros ->; reflexivity|apply int_value_inj].
  - reflexivity.
  - cbn [runs holds choice_outputs]. rewrite !operand_correct. destruct (Z.ltb _ _); [apply IHp|apply IHq].
  - destruct src; cbn [runs holds choice_outputs source_continues eval lookup].
    + split; intros [z H]; exists z; specialize (IH (put s (Input side x) z)); rewrite put_inputs,put_observed in IH; apply IH; exact H.
    + split; intros [z [H R]]; exists z; specialize (IH (put s (Input side x) z)); rewrite put_inputs,put_observed in *;
        unfold bind_integer in H |- *; rewrite ?decide_True in * by reflexivity. all: split; [lia|apply IH; exact R].
    + specialize (IH (put s (Input side x) (Z.of_nat (encode_nat (operand_denote (inputs s side) input))))).
      now rewrite put_inputs,put_observed in IH; rewrite operand_correct.
Qed.
Fixpoint shared (xs : list atom) := match xs with [] => Top | x::ys =>
  And (Equal (Var (Input false x)) (Var (Input true x))) (shared ys) end.
Lemma shared_correct s xs : holds s (shared xs) <-> forall x, In x xs -> left s x = right s x.
Proof. induction xs as [|x xs IH]; cbn [shared holds eval inputs lookup In]; [tauto|].
  rewrite IH; split; [intros [E H] y [<-|inside]; auto|intros H; split; [apply H; left; reflexivity|intros y inside; apply H; auto]]. Qed.

(** Both entries in the matching premise have completed. The reconstructed
    run reuses the left input and the right observation, with fresh draws. *)
Definition mix keys p := Implies (And (shared keys) (And (runs false false p) (runs true true p))) (runs false true p).
Definition agreement keys p := Implies (And (shared keys) (And (runs false false p) (runs true true p)))
  (Equal (Var (Output false)) (Var (Output true))).
(** A checked local image characterizes each copy of the formula used in
    symbolic synthesis. The same evidence suffices for the mixing VC
    emitted by [inspect] when the image is stable on the public columns. *)
Lemma checked_runs s side dest p Q :
  ChoiceRanges.checks (inputs s side) p Q ->
  (holds s (runs side dest p) <-> Q (observed s dest)).
Proof. intro H. rewrite runs_correct. apply ChoiceRanges.checks_exact, H. Qed.

Lemma checked_mix keys p image :
  (forall r, ChoiceRanges.checks r p (image r)) ->
  ChoiceRanges.stable_on (list_to_set keys) image ->
  valid (mix keys p).
Proof.
  intros derive stable s. cbn [mix holds].
  rewrite shared_correct, (checked_runs s true true p _ (derive _)),
    (checked_runs s false true p _ (derive _)).
  intros [agree [_ member]]. apply (stable (left s) (right s)); [|exact member].
  intros x H. apply agree, list_elem_of_In. now apply elem_of_list_to_set in H.
Qed.

Lemma mix_sound keys p : valid (mix keys p) -> forall r t a b,
  (forall k, In k keys -> r k = t k) -> choice_outputs r p (int_value a) -> choice_outputs t p (int_value b) -> choice_outputs r p (int_value b).
Proof. intros V r t a b K A B. specialize (V (rows r t a b)). cbn [mix holds] in V.
  rewrite shared_correct,!runs_correct in V. apply V; auto. Qed.
Lemma agreement_sound keys p : valid (agreement keys p) -> forall r t a b,
  (forall k, In k keys -> r k = t k) -> choice_outputs r p (int_value a) -> choice_outputs t p (int_value b) -> a = b.
Proof. intros V r t a b K A B. specialize (V (rows r t a b)). cbn [agreement holds] in V.
  rewrite shared_correct,!runs_correct in V. apply V; auto. Qed.
End QuantifiedVC.
