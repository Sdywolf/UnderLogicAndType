From ContextTyping Require Import IntegerChecking ObservationTyping.
From Denotation Require Import Context Notation.
From ContextBase Require Import BaseTactics.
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
Definition low_environment := CtxComma (CtxBind high number) (CtxBind low (CTPersist number)).
Definition precise_target := CTOver TNat (affine_qual low 2 0).
Example low_to_low : check_security_type CompletedExecutions low_environment program (CTPersist number) = Verified.
Proof. reflexivity. Qed.
Example exact_refinement : check_security_type CompletedExecutions environment program precise_target = Verified.
Proof. reflexivity. Qed.
Example incorrect_refinement : check_security_type CompletedExecutions environment program
    (CTOver TNat (affine_qual low 3 0)) = Unknown.
Proof. reflexivity. Qed.
Example total_mode_result : check_security_type TotalCorrectness environment program target = Unknown.
Proof. reflexivity. Qed.

#[local] Instance input_pair : IntegerProbe environment public :=
  {| probe_integer_left := <[high := 0%Z]> {[low := 1%Z]};
     probe_integer_right := <[high := 1%Z]> {[low := 1%Z]} |}.
Example first_if_refuted : check_security_type CompletedExecutions environment (integer_term first) target = Refuted.
Proof. reflexivity. Qed.
Theorem first_if_rows :
  let w := counterexample_rows _ _ _ (check_security_type_refutation _ _ _ _ first_if_refuted) in
  first_result w = int_value 1 /\ second_result w = int_value 2.
Proof. vm_compute. auto. Qed.

Theorem source_observations (m : WfWorldT) (s : StoreT) (l h : Z) w :
  m ⊨ ctx_denote_under ∅ environment -> (m : WorldT) s ->
  s !! low = Some (int_value l) -> s !! high = Some (int_value h) ->
  (tm_eval_in_store s program w <-> exists o, image (n1 (l,h)) o /\ w = int_value o).
Proof.
  intros Hctx Hs Hl Hh.
  assert (wf : context_typing_wf ∅ environment program target) by integer_typing_wf.
  assert (G : integer_env (ctx_erasure_under ∅ environment)) by numeric_environment.
  assert (S : integer_scoped (dom (ctx_erasure_under ∅ environment)) expression) by solve_integer_scope.
  assert (A : forall r, integer_denote r expression = (2*r low+0)%Z) by solve_affine_vc.
  assert (L : read_integer s low = l).
  { now apply read_integer_encoded. }
  unfold program. rewrite (integer_world_result _ _ _ wf G S m Hctx s Hs), A, L, Z.add_0_r.
  split; [intro E; exists (2*l)%Z; split; [apply N1_cell|]; reflexivity || exact E|].
  intros [o [H ->]]. apply N1_cell in H. now rewrite H.
Qed.
End HypraInteger.
