From ContextTypeLanguage Require Import Syntax.
From ContextTyping Require Import PreciseCoverage CompletedChecking CompletedApplication ObservationTyping.
From ContextTypingExamples Require Import FirstOrderNI.
From CoreLang Require Import IntegerOperations NatIteration Sugar ErasedInference BasicTypingProps.
From ContextQualifier Require Import SupportPadding.
From Stdlib Require Import ZArith List.
Import ListNotations.

Module FlipBit.
Definition number := CTOver TNat qual_top.
Definition target := CTArrow number (CTWand number (CTResultSep {[LVBound 1]} number)).
Definition bit_value l h := if_term (less_integer l h) (tret (bool_value false)) (tret (bool_value true)).
Definition choose_results b :=
  if b : bool then coin (tret (vnat 0)) (tret (vnat 1))
              else coin (tret (vnat 1)) (tret (vnat 0)).
Definition body l h := if_term (bit_value l h) (choose_results true) (choose_results false).
Definition high := 1%positive.
Definition low := 2%positive.
Definition function := vlam TNat (close_tm high 0 (tret
  (vlam TNat (close_tm low 0 (body (vfvar low) (vfvar high)))))).
Definition program := tret function.
Example complete_function_checked : check_security_type CompletedExecutions CtxEmpty program target = Verified.
Proof. vm_compute. reflexivity. Qed.
Theorem function_derivation : checked_judgment CtxEmpty program CompletedExecutions target.
Proof. exact (check_security_type_sound _ _ _ _ complete_function_checked). Qed.

Definition call (l h : Z) := tapp_tm (tapp function (vnat (encode_nat h))) (vnat (encode_nat l)).
Lemma call_scoped l h : lc_tm (call l h).
Proof.
  apply (basic_typing_regular_tm ∅ _ (TBase TNat)), (proj2 (erased_inference_sound 128)). reflexivity.
Qed.

Lemma bit_exact l h : runs_to (bit_value (vnat (encode_nat l)) (vnat (encode_nat h)))
  (bool_value (negb (Z.ltb l h))).
Proof.
  unfold bit_value. pose proof (if_term_runs _ _ _ _ _ _ (less_integer_run l h)
    (ret_runs_to _ (LC_const (cbool false))) (ret_runs_to _ (LC_const (cbool true)))) as E.
  destruct (Z.ltb l h); exact E.
Qed.

Lemma choice_runs b w : steps (choose_results b) (tret w) <->
  w = vnat (if b then 0 else 1) \/ w = vnat (if b then 1 else 0).
Proof.
  destruct b; unfold choose_results; rewrite coin_spec by (apply LC_ret, LC_const).
  all: rewrite (ret_runs_to (vnat 0) (LC_const (cnat 0)) w), (ret_runs_to (vnat 1) (LC_const (cnat 1)) w);
    reflexivity.
Qed.

Theorem source_observations (l h : Z) w : steps (call l h) (tret w) <->
    exists o, image (g4 (l,h)) o /\ w = vconst (literal o).
Proof.
  assert (prefix : advance 3 (call l h) =
    Some (body (vnat (encode_nat l)) (vnat (encode_nat h)))) by reflexivity.
  destruct (advance_exact _ _ _ prefix (call_scoped l h)) as [Hlc E]. rewrite E.
  unfold body, if_term in Hlc |- *. apply lc_lete_iff_body in Hlc as [_ Hb].
  rewrite reduction_lete_iff by exact Hb.
  set (test := Z.ltb l h). pose proof (bit_exact l h) as bit.
  assert (Lc : forall b, lc_tm (choose_results b)).
  { intro b. eapply steps_regular1. apply (proj2 (choice_runs b (vnat (if b then 0 else 1)))). now left. }
  split.
  - intros [x [Hx H]]. apply bit in Hx. subst x.
    change (steps (tmatch (bool_value (negb test))
      (open_tm 0 (bool_value (negb test)) (choose_results true))
      (open_tm 0 (bool_value (negb test)) (choose_results false))) (tret w)) in H.
    rewrite !open_rec_lc_tm in H by apply Lc.
    change (exists o, (1 - (if test then 0 else 1) = o \/ (if test then 0 else 1) = o)%Z /\ w = vconst (literal o)).
    destruct test; [apply reduction_match_false in H|apply reduction_match_true in H];
      apply choice_runs in H as [-> | ->]; first [exists 0%Z; intuition reflexivity|exists 1%Z; intuition reflexivity].
  - intros [o [Ho ->]]. change ((1 - (if test then 0 else 1) = o \/ (if test then 0 else 1) = o)%Z) in Ho. exists (bool_value (negb test)). split; [apply bit; reflexivity|].
    change (steps (tmatch (bool_value (negb test))
      (open_tm 0 (bool_value (negb test)) (choose_results true))
      (open_tm 0 (bool_value (negb test)) (choose_results false))) (tret (vconst (literal o)))).
    rewrite !open_rec_lc_tm by apply Lc. destruct test;
      [apply reduction_match_false_intro|apply reduction_match_true_intro]; try apply Lc;
      apply choice_runs; destruct Ho as [<- | <-]; cbn; auto.
Qed.
Example total_mode_result : check_security_type TotalCorrectness CtxEmpty program target = Unknown.
Proof. vm_compute. reflexivity. Qed.
(** Bound column zero denotes the result. The two arguments are one
    and two positions outside it in both halves of the intersection. *)
Definition supported_range r := precise_ty TNat
  (qual_pad {[LVBound 1; LVBound 2]} (output_qual (inferred_range r))).
Definition precise_target := CTArrow number (CTWand number (supported_range (listed [0;1]))).
Example precise_checked : check_security_type CompletedExecutions CtxEmpty program precise_target = Verified.
Proof. vm_compute. reflexivity. Qed.
Example precise_total : check_security_type TotalCorrectness CtxEmpty program precise_target = Unknown.
Proof. vm_compute. reflexivity. Qed.
Example missing_two : check_security_type CompletedExecutions CtxEmpty program
  (CTArrow number (CTWand number (supported_range (listed [0;1;2])))) = Unknown.
Proof. vm_compute. reflexivity. Qed.
(** Each of the next two inputs supplies an output missing at the
    other input. Their union would pass an unsound pooled check. *)
Definition split_body l h :=
  if_term (less_integer l h) (tret (vnat 0)) (tret (vnat 1)).
Definition split_results := tret (vlam TNat (tret (vlam TNat
  (split_body (vbvar 0) (vbvar 1))))).
Lemma split_exact l h :
  runs_to (split_body (vnat (encode_nat l)) (vnat (encode_nat h)))
    (vnat (if Z.ltb l h then 0 else 1)).
Proof.
  pose proof (if_term_runs _ _ _ _ _ _ (less_integer_run l h)
    (ret_runs_to _ (LC_const (cnat 0))) (ret_runs_to _ (LC_const (cnat 1)))) as E.
  destruct (Z.ltb l h); exact E.
Qed.
Example pooled_only :
  runs_to (split_body (vnat (encode_nat 0)) (vnat (encode_nat 1))) (vnat 0) /\
  runs_to (split_body (vnat (encode_nat 0)) (vnat (encode_nat 0))) (vnat 1).
Proof. split; [exact (split_exact 0 1)|exact (split_exact 0 0)]. Qed.
Example pooling_rejected :
  check_security_type CompletedExecutions CtxEmpty split_results precise_target = Unknown.
Proof. vm_compute. reflexivity. Qed.
Example divergent_prefix :
  check_security_type CompletedExecutions CtxEmpty
    (tlete ObservationTyping.bottom (choose_results true))
    (precise_ty TNat (output_qual (inferred_range (listed [0;1])))) = Unknown.
Proof. vm_compute. reflexivity. Qed.
Definition explicit_target := CTArrow number (CTWand number (precise_ty TNat
  (qual_pad {[LVBound 1; LVBound 2]} (output_qual (fun c => c = cnat 0 \/ c = cnat 1))))).
Example disjunctive_target :
  check_security_type CompletedExecutions CtxEmpty program explicit_target = Verified.
Proof. vm_compute. reflexivity. Qed.
End FlipBit.
