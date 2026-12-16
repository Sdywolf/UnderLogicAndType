From ContextTyping Require Import IntegerChoices ObservationTyping.
From ContextTypeLanguage Require Import Syntax.
From ContextTypingExamples Require Import FirstOrderNI.
From Denotation Require Import Context Notation.
From Stdlib Require Import ZArith Lia.

Module PublicMinimum.
Definition low := 1%positive.
Definition high := 2%positive.
Definition minimum := 3%positive.
Definition draw := 4%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind low number) (CtxBind high number).
Definition target := CTDot {[LVFree low]} (CTResultSep {[LVFree high]} number).
Definition expression := BindChoice minimum (NaturalInput (IVar low))
  (WhenLess (IVar minimum) (IVar high)
    (BindChoice draw NaturalDraw (Emit (IAdd (IVar minimum) (IVar draw))))
    (BindChoice draw NaturalDraw (WhenLess (IVar minimum) (IVar draw)
      (Emit (IReturn (IVar draw))) (Emit (IReturn (IVar minimum)))))).
Definition program := choice_term expression.

(** Both branches must cover the same interval in each public fiber. *)
Example minimum_image r : ChoiceRanges.checks r expression
  (fun z => (Z.of_nat (encode_nat (r low)) <= z)%Z).
Proof. derive_choice_range. Qed.

Example minimum_separation :
  completed_fiber_separation environment program {[LVFree low]} {[LVFree high]}.
Proof. check_choice_separation. Qed.

(** A public guard may instead select two different singleton images. *)
Example public_choice :
  fiber_coverage_vc {[low]} (WhenLess (IVar low) (ILit 0)
    (Emit (IReturn (ILit 1))) (Emit (IReturn (ILit 2)))).
Proof. check_choice_image. Qed.

Example conditional_separation : check_security_type CompletedExecutions environment program target = Verified.
Proof. reflexivity. Qed.
Example total_mode_result : check_security_type TotalCorrectness environment program target = Unknown.
Proof. reflexivity. Qed.

Theorem source_observations (m : WfWorldT) (s : StoreT) (l : nat) (h : Z) w :
  m ⊨ ctx_denote_under ∅ environment -> (m : WorldT) s ->
  s !! low = Some (vnat l) -> s !! high = Some (int_value h) ->
  (tm_eval_in_store s program w <-> exists o, image (g3 (l,h)) o /\ w = int_value (Z.of_nat o)).
Proof.
  intros C Hs L H.
  assert (wf : context_typing_wf ∅ environment program target) by integer_typing_wf.
  assert (G : integer_env (ctx_erasure_under ∅ environment)) by numeric_environment.
  assert (S : choice_scoped (dom (ctx_erasure_under ∅ environment)) expression) by choice_scope.
  pose proof (read_integer_some s low l L) as code. injection code as code.
  unfold program. rewrite (choice_world_results _ _ _ wf G S m C s Hs).
  set (k := Z.of_nat (encode_nat (read_integer s low))).
  change (match Z.ltb k (read_integer s high) with
    | true => exists z, (0 <= z)%Z /\ w = int_value (k+z)%Z
    | false => exists z, (0 <= z)%Z /\
        match Z.ltb k z with true => w = int_value z | false => w = int_value k end end
    <-> exists o, image (g3 (l,h)) o /\ w = int_value (Z.of_nat o)).
  unfold k. rewrite code, (read_integer_encoded s high h H).
  destruct (Z.ltb_spec (Z.of_nat l) h); split.
  - intros [z [Hz ->]]. exists (l+Z.to_nat z)%nat. split; [apply G3_exact; lia|f_equal; lia].
  - intros [o [Ho ->]]. apply G3_exact in Ho. exists (Z.of_nat o-Z.of_nat l)%Z. split; [lia|f_equal; lia].
  - intros [z [Hz E]]. destruct (Z.ltb_spec (Z.of_nat l) z).
    + exists (Z.to_nat z). split; [apply G3_exact; lia|now rewrite Z2Nat.id by lia].
    + exists l. split; [apply G3_exact; lia|exact E].
  - intros [o [Ho ->]]. apply G3_exact in Ho. exists (Z.of_nat o). split; [lia|].
    destruct (Z.ltb_spec (Z.of_nat l) (Z.of_nat o)); [reflexivity|f_equal; lia].
Qed.
End PublicMinimum.
