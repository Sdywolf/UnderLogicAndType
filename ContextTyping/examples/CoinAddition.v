From ContextTypeLanguage Require Import Syntax.
From ContextTyping Require Import CompletedChecking CompletedApplication ObservationTyping SeparationWitness.
From ContextTypingExamples Require Import FirstOrderNI.
From CoreLang Require Import IntegerOperations NatIteration Sugar ErasedInference BasicTypingProps.
From Stdlib Require Import ZArith List.
Import ListNotations.

Module CoinAddition.
Definition number := CTOver TNat qual_top.
Definition target := CTArrow number (CTWand number (CTResultSep {[LVBound 1]} number)).
Definition body l h := coin (add_integer h l) (tret l).
Definition high := 1%positive.
Definition low := 2%positive.
Definition function := vlam TNat (close_tm high 0 (tret
  (vlam TNat (close_tm low 0 (body (vfvar low) (vfvar high)))))).
Definition program := tret function.

(** The input hint selects 0 and 1 in the secret index of the type. All
    other input columns are fixed at zero. Only the original coin is forced
    on these two individual traces. The exclusion is checked separately. *)
#[local] Instance schedule_arguments Γ e X : SeparationHint Γ e X :=
  {| schedule_candidate := hint_on_key X (encode_nat 0%Z) (encode_nat 1%Z) [false] [true] |}.
Example complete_function_refuted : check_security_type CompletedExecutions CtxEmpty program target = Refuted.
Proof. vm_compute. reflexivity. Qed.
Definition validated_witness : security_counterexample CtxEmpty program target :=
  check_security_type_refutation _ _ _ _ complete_function_refuted.

Example secret_and_public_replay :
  let r := counterexample_rows _ _ _ validated_witness in
  first_input r !! high = Some (vnat (encode_nat 0%Z)) /\
  second_input r !! high = Some (vnat (encode_nat 1%Z)) /\
  first_input r !! low = Some (vnat (encode_nat 0%Z)) /\
  second_input r !! low = Some (vnat (encode_nat 0%Z)) /\
  second_result r = vnat (encode_nat 1%Z).
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition call (l h : Z) := tapp_tm (tapp function (vnat (encode_nat h))) (vnat (encode_nat l)).
Lemma call_scoped l h : lc_tm (call l h).
Proof.
  apply (basic_typing_regular_tm ∅ _ (TBase TNat)), (proj2 (erased_inference_sound 128)). reflexivity.
Qed.
Theorem source_observations (l h : Z) w : steps (call l h) (tret w) <->
    exists o, image (g5 (l,h)) o /\ w = vconst (literal o).
Proof.
  assert (prefix : advance 3 (call l h) =
    Some (body (vnat (encode_nat l)) (vnat (encode_nat h)))) by reflexivity.
  rewrite (proj2 (advance_exact _ _ _ prefix (call_scoped l h)) w).
  unfold body. rewrite coin_spec by (first [apply (runs_scoped _ _ (add_integer_run h l)) | repeat constructor]).
  rewrite (add_integer_run h l w), (ret_runs_to (vnat (encode_nat l)) (LC_const (cnat (encode_nat l))) w).
  change ((w = vnat (encode_nat (h+l)%Z) \/ w = vnat (encode_nat l)) <->
    exists o, ((h+l)%Z = o \/ l = o) /\ w = vconst (literal o)).
  split; [intros [-> | ->]; [exists (h+l)%Z|exists l]; auto|intros [o [[<- | <-] ->]]; auto].
Qed.
Example total_mode_result : check_security_type TotalCorrectness CtxEmpty program target = Refuted.
Proof. vm_compute. reflexivity. Qed.
End CoinAddition.
