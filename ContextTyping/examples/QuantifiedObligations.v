From ContextTyping Require Import QuantifiedChecking VCExport ObservationTyping.
From CoreLang Require Import IntegerExpressions Sugar.
From ContextTypeLanguage Require Import Syntax.
From Stdlib Require Import List ZArith.
Import ListNotations QuantifiedVC.QuantifiedVC.
Module QuantifiedObligations.
Definition h := 1%positive.
Definition d := 2%positive.
Definition fragment := WhenLess (IVar h) (ILit 0) Block
  (DrawInteger d (Emit (IAdd (IVar h) (IVar d)))).
Definition obligation := mix [] fragment.
Definition number := CTOver TNat qual_top.
Definition environment := CtxBind h number.
Definition target := CTResultSep {[LVFree h]} number.
Definition program := choice_term fragment.
Example before_certificate : check_security_type CompletedExecutions environment program target = Unknown.
Proof. reflexivity. Qed.
#[local] Instance reconstructed : Certificate obligation.
Proof. reconstruct_vc. Qed.
Example partial_shift_verified : check_security_type CompletedExecutions environment program target = Verified.
Proof. reflexivity. Qed.
Definition invalid := All (Output false) (Less (Var (Output false)) (Const 0)).
Definition parity_partition := let x := Var (Output false) in let q := Var (Output true) in
  All (Output false) (Ex (Output true) (Or (Equal (Scale 2 q) x) (Equal (Plus (Scale 2 q) (Const 1)) x))).
End QuantifiedObligations.
