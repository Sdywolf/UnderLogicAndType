From ContextTyping Require Import SecurityChecker CompletedChecking.
From ContextTypingExamples Require Import UnboundedInteger PublicMinimum.
From ContextTypeLanguage Require Import Syntax.
From Stdlib Require Import List ZArith.
Import ListNotations QuantifiedVC.QuantifiedVC.

Module ChoiceRangeComposition.
Module G1 := UnboundedInteger.UnboundedInteger.
Module G3 := PublicMinimum.PublicMinimum.
Module API := SecurityChecker.SecurityChecker.

(** Check both components of the actual reports. Requiring exactly one
    formula prevents a vacuous success when recognition fails. *)
Definition shift_report :=
  API.inspect CompletedExecutions G1.environment (choice_term G1.shift) G1.target.
Definition minimum_report :=
  API.inspect CompletedExecutions G3.environment G3.program G3.target.

Example shift_synthesis :
  option_map (@proj1_sig _ _) (API.intermediate _ _ _ _ shift_report) =
    Some (synthesized_choice G1.environment G1.shift).
Proof. reflexivity. Qed.

Example minimum_synthesis :
  option_map (@proj1_sig _ _) (API.intermediate _ _ _ _ minimum_report) =
    Some (synthesized_choice G3.environment G3.expression).
Proof. reflexivity. Qed.

Example shift_obligation :
  API.obligations _ _ _ _ shift_report = [mix [] G1.shift] /\ valid (mix [] G1.shift).
Proof.
  split; [reflexivity|]. apply (checked_mix _ _ (fun _ _ => True) G1.shift_image).
  intros r t z agree member. exact member.
Qed.

Example minimum_obligation :
  API.obligations _ _ _ _ minimum_report = [mix [G3.low] G3.expression] /\
  valid (mix [G3.low] G3.expression).
Proof.
  split; [reflexivity|].
  apply (checked_mix _ _ (fun r z => (Z.of_nat (encode_nat (r G3.low)) <= z)%Z)
    G3.minimum_image).
  intros r t z agree member. rewrite (agree G3.low); [exact member|].
  apply elem_of_list_to_set, list_elem_of_In. left. reflexivity.
Qed.

(** Reuse the rules under a fresh secret branch, with the operands
    commuted on one side. No instance or whole-program lemma is needed. *)
Example secret_branch :
  choice_coverage_vc (WhenLess (IVar G1.high) (ILit 0) G1.shift
    (DrawInteger G1.draw (Emit (IAdd (IVar G1.draw) (IVar G1.high))))).
Proof. check_choice_image. Qed.
End ChoiceRangeComposition.
