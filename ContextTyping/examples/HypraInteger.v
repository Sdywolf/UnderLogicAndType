From ContextTyping Require Import IntegerChecking.
From CoreLang Require Import IntegerExpressions.
From ContextTypeLanguage Require Import Syntax.
From ContextTypingExamples Require Import FirstOrderNI.
From Stdlib Require Import ZArith Lia.

Module HypraInteger.
Definition high := 1%positive.
Definition low := 2%positive.
Definition intermediate := 3%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind high number) (CtxBind low number).
Definition public : gset logic_var := {[LVFree low]}.
Definition target := CTDot public (CTPersist number).

Definition first := IIfLess (ILit 0) (IVar high)
    (IAdd (IVar low) (IVar low)) (IReturn (IVar low)).
Definition expression := ILet intermediate first
    (IIfLess (ILit 0) (IVar high) (IReturn (IVar intermediate))
      (IAdd (IVar intermediate) (IVar low))).
Definition program := integer_term expression.

Example dot_result : check_security_type CompletedExecutions environment program target = Verified.
Proof. reflexivity. Qed.
End HypraInteger.
