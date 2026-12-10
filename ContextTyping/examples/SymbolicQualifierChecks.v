From ContextTyping Require Import SymbolicQualifiers VCExport ObservationTyping.
From Denotation Require Import Context.
From CoreLang Require Import IntegerExpressions Sugar.
From ContextBase Require Import BaseTactics.
From ContextTypeLanguage Require Import Syntax.
From Stdlib Require Import ZArith.
Import QuantifiedVC.QuantifiedVC.
Module SymbolicQualifierChecks.
Definition x := 1%positive.
Definition context := CtxBind x (CTOver TNat qual_top).
Definition double := Emit (IAdd (IVar x) (IVar x)).
Definition even := Ex (Input false 3%positive) (Equal (Var (Output false)) (Scale 2 (Var (Input false 3%positive)))).
Definition target := CTOver TNat (symbolic_qual (dom (ctx_erasure_under ∅ context)) even).
#[local] Instance even_implication : Certificate (Implies (runs false false double) even).
Proof. unfold Certificate,valid; intro s. cbn [runs double expression operand holds eval lookup even observed inputs].
  intro E. exists (left s x). cbn [put inputs left observed first bind_integer]. unfold bind_integer. rewrite decide_True by reflexivity. lia.
Qed.
Example weakened_refinement : check_security_type CompletedExecutions context (choice_term double) target = Verified.
Proof. reflexivity. Qed.
Definition impossible := CTOver TNat (symbolic_qual (dom (ctx_erasure_under ∅ context)) Bot).
Example no_entailment : check_security_type CompletedExecutions context (choice_term double) impossible = Unknown.
Proof. reflexivity. Qed.
End SymbolicQualifierChecks.
