From ContextTyping Require Export QuantifiedVC.
From ContextTyping Require Import IntegerChoices.
From CoreLang Require Import Sugar.
From ContextBase Require Import BaseTactics.
From CoreLang Require Import IntegerExpressions.
From Stdlib Require Import Strings.String Numbers.DecimalString ZArith Lia.
Import QuantifiedVC.QuantifiedVC.
Local Open Scope string_scope.
Module VCExport.
Definition symbol k := match k with
  | Input b x => (if b then "r" else "l") ++ NilZero.string_of_uint (Nat.to_uint (Pos.to_nat x))
  | Output b => if b then "outR" else "outL" end.
Definition numeral z := if Z.ltb z 0 then "(- " ++ NilZero.string_of_int (Z.to_int (-z)) ++ ")"
  else NilZero.string_of_int (Z.to_int z).
Definition binary op x y := "(" ++ op ++ " " ++ x ++ " " ++ y ++ ")".
Definition conditional p x y := "(ite " ++ p ++ " " ++ x ++ " " ++ y ++ ")".
Definition binding k x e := "(let ((" ++ symbol k ++ " " ++ x ++ ")) " ++ e ++ ")".
Fixpoint render_term e := match e with
  | Const z => numeral z | Var k => symbol k | Plus a b => binary "+" (render_term a) (render_term b)
  | Scale c a => binary "*" (numeral c) (render_term a)
  | IteLt a b x y => conditional (binary "<" (render_term a) (render_term b)) (render_term x) (render_term y)
  | LetTerm k a b => binding k (render_term a) (render_term b)
  | NatCode x => "(signedCode " ++ render_term x ++ ")"
  | Field b x => "(" ++ (if b then "headCode" else "tailCode") ++ " " ++ render_term x ++ ")" end.
Definition quantified tag k p := "(" ++ tag ++ " ((" ++ symbol k ++ " Int)) " ++ p ++ ")".
Fixpoint render f := match f with
  | Top => "true" | Bot => "false" | Equal a b => binary "=" (render_term a) (render_term b)
  | Less a b => binary "<" (render_term a) (render_term b)
  | And p q => binary "and" (render p) (render q) | Or p q => binary "or" (render p) (render q)
  | Implies p q => binary "=>" (render p) (render q) | Not p => "(not " ++ render p ++ ")"
  | IfLt a b p q => conditional (binary "<" (render_term a) (render_term b)) (render p) (render q)
  | All k p => quantified "forall" k (render p) | Ex k p => quantified "exists" k (render p)
  | LetF k x p => binding k (render_term x) (render p) end.
End VCExport.

(** Rebuild evidence for the original formula. Existential candidates are
    checked by arithmetic under the actual path constraints. *)
Ltac vc_simpl :=
  cbn [holds eval lookup inputs observed put left right first second] in *;
  unfold bind_integer in *;
  repeat first [progress rewrite decide_True in * by reflexivity | progress rewrite decide_False in * by discriminate].
Ltac vc_arithmetic :=
  vc_simpl;
  repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  | H : context [Z.ltb ?a ?b] |- _ => destruct (Z.ltb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  end; first [assumption | solve [intuition lia]].
Ltac vc_witness :=
  first [solve [vc_arithmetic]|
    lazymatch goal with |- ex ?P =>
      let zero := eval cbv beta in (P 0%Z) in
      multimatch zero with context [?lhs = ?rhs] =>
        first [exists (lhs - rhs)%Z; solve [vc_arithmetic] | exists (rhs - lhs)%Z; solve [vc_arithmetic]
              |exists lhs; solve [vc_arithmetic]|exists rhs; solve [vc_arithmetic]] end end].
Ltac reconstruct_vc :=
  lazymatch goal with |- Certificate ?f =>
    let tree := eval vm_compute in f in change (valid tree)
  | |- valid ?f => let tree := eval vm_compute in f in change (valid tree) end;
  unfold valid; intro; vc_simpl; intros;
  repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
  reduce_name_tests;
  repeat match goal with
  | H : context [Z.ltb ?a ?b] |- _ => destruct (Z.ltb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  end; first [contradiction | solve [vc_witness] | solve [firstorder vc_witness]].
