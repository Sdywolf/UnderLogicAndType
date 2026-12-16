From ContextTyping Require Import IntegerChoices ObservationTyping.
From Denotation Require Import Context Notation.
From ContextTypeLanguage Require Import Syntax.
From ContextTypingExamples Require Import FirstOrderNI.
From Stdlib Require Import ZArith Lia.

Module UnboundedInteger.
Definition high := 1%positive.
Definition draw := 2%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxBind high number.
Definition target := CTResultSep {[LVFree high]} number.
Definition addition := Emit (IAdd (IVar high) (IVar draw)).
Definition shift := DrawInteger draw addition.
Definition bounded := DrawInteger draw (WhenLess (ILit 9) (IVar draw) Block addition).

(** Build the local derivation and lift it without invoking ModeChecking. *)
Example shift_image r : ChoiceRanges.checks r shift (fun _ => True).
Proof. derive_choice_range. Qed.

Example shift_separation :
  completed_nat_separation environment (choice_term shift) {[LVFree high]}.
Proof. check_choice_separation. Qed.

Example shift_verified : check_security_type CompletedExecutions environment (choice_term shift) target = Verified.
Proof. reflexivity. Qed.
#[local] Instance upper_bound_probe : DrawProbe environment {[LVFree high]} :=
  {| first_draw_inputs := {[high := 10%Z]}; second_draw_inputs := {[high := 11%Z]};
     first_draws := [9%Z]; second_draws := [9%Z] |}.
Example bounded_refuted : check_security_type CompletedExecutions environment (choice_term bounded) target = Refuted.
Proof. reflexivity. Qed.
Example shifted_total : check_security_type TotalCorrectness environment (choice_term shift) target = Unknown.
Proof. reflexivity. Qed.
Example bounded_total : check_security_type TotalCorrectness environment (choice_term bounded) target = Refuted.
Proof. reflexivity. Qed.
Theorem bounded_counterexample :
  let w := counterexample_rows _ _ _ (check_security_type_refutation _ _ _ _ bounded_refuted) in
  first_input w !! high = Some (int_value 10) /\ second_input w !! high = Some (int_value 11) /\
  first_result w = int_value 19 /\ second_result w = int_value 20.
Proof. vm_compute. auto. Qed.

(** Independent source correspondence. The checking rules consume neither
    of the source benchmark's separation or nonseparation proofs. *)
Theorem shift_observations (m : WfWorldT) (s : StoreT) h w :
  m ⊨ ctx_denote_under ∅ environment -> (m : WorldT) s -> s !! high = Some (int_value h) ->
  (tm_eval_in_store s (choice_term shift) w <-> exists o, image (g1 h) o /\ w = int_value o).
Proof.
  intros C Hs Hh.
  assert (wf : context_typing_wf ∅ environment (choice_term shift) target) by integer_typing_wf.
  assert (G : integer_env (ctx_erasure_under ∅ environment)) by numeric_environment.
  assert (S : choice_scoped (dom (ctx_erasure_under ∅ environment)) shift) by choice_scope.
  rewrite (choice_world_results _ _ _ wf G S m C s Hs). unfold shift, addition.
  change ((exists z, w = int_value (read_integer s high + z)%Z) <-> exists o, image (g1 h) o /\ w = int_value o).
  rewrite (read_integer_encoded s high h Hh). split.
  - intros [z E]. exists (h+z)%Z. split; [apply G1_exact|assumption].
  - intros [o [_ ->]]. exists (o-h)%Z. f_equal. lia.
Qed.

Theorem bounded_observations (m : WfWorldT) (s : StoreT) h w :
  m ⊨ ctx_denote_under ∅ environment -> (m : WorldT) s -> s !! high = Some (int_value h) ->
  (tm_eval_in_store s (choice_term bounded) w <-> exists o, image (g2 h) o /\ w = int_value o).
Proof.
  intros C Hs Hh.
  assert (wf : context_typing_wf ∅ environment (choice_term bounded) target) by integer_typing_wf.
  assert (G : integer_env (ctx_erasure_under ∅ environment)) by numeric_environment.
  assert (S : choice_scoped (dom (ctx_erasure_under ∅ environment)) bounded) by choice_scope.
  rewrite (choice_world_results _ _ _ wf G S m C s Hs). unfold bounded, addition.
  change ((exists z, match Z.ltb 9 z with true => False | false => w = int_value (read_integer s high + z)%Z end) <-> exists o, image (g2 h) o /\ w = int_value o).
  rewrite (read_integer_encoded s high h Hh). split.
  - intros [z Hz]. destruct (Z.ltb_spec 9 z); [contradiction|].
    exists (h+z)%Z. split; [apply G2_exact; lia|exact Hz].
  - intros [o [Ho ->]]. apply G2_exact in Ho. exists (o-h)%Z.
    destruct (Z.ltb_spec 9 (o-h)); [lia|f_equal; lia].
Qed.
End UnboundedInteger.
