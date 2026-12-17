From ContextTyping Require Import IntegerChoices.
From ContextTypingExamples Require Import PublicMinimum UnboundedInteger.
From ContextTypeLanguage Require Import Syntax.
From Stdlib Require Import ZArith Lia.

Module ChoiceRangeControls.
Module G1 := UnboundedInteger.UnboundedInteger.
Module G3 := PublicMinimum.PublicMinimum.

(** Restricting G1's draw to naturals leaves exactly the outputs at least [h]. *)
Definition natural_shift := BindChoice G1.draw NaturalDraw G1.addition.

Lemma natural_shift_exact r z :
  choice_outputs r natural_shift (int_value z) <-> (r G1.high <= z)%Z.
Proof.
  change ((exists d, (0 <= d)%Z /\ int_value z = int_value (r G1.high + d)) <-> (r G1.high <= z)%Z).
  split.
  - intros [d [Hd E]]. apply int_value_inj in E. lia.
  - intros H. exists (z - r G1.high)%Z. split; [lia|f_equal; lia].
Qed.

Example natural_shift_loses_coverage : ~ choice_coverage_vc natural_shift.
Proof.
  intro H. specialize (H (fun _ => 1%Z) (fun _ => 0%Z) 0%Z).
  rewrite !natural_shift_exact in H. lia.
Qed.

Example natural_shift_checker : check_security_type CompletedExecutions G1.environment
    (choice_term natural_shift) G1.target <> Verified.
Proof. discriminate. Qed.

(** Vary only the draw in the addition branch. With [NaturalDraw] the
    expression reduces to the original open program. *)
Definition minimum_with_add_draw src :=
  BindChoice G3.minimum (NaturalInput (IVar G3.low))
    (WhenLess (IVar G3.minimum) (IVar G3.high)
      (BindChoice G3.draw src (Emit (IAdd (IVar G3.minimum) (IVar G3.draw))))
      (BindChoice G3.draw NaturalDraw (WhenLess (IVar G3.minimum) (IVar G3.draw)
        (Emit (IReturn (IVar G3.draw))) (Emit (IReturn (IVar G3.minimum)))))).

Lemma original_add_draw : minimum_with_add_draw NaturalDraw = G3.expression.
Proof. reflexivity. Qed.

Lemma minimum_range r src z :
  let m := Z.of_nat (encode_nat (r G3.low)) in
  choice_outputs r (minimum_with_add_draw src) (int_value z) <->
  match Z.ltb m (r G3.high) with
  | true => source_allows (bind_integer r G3.minimum m) src (z - m)%Z
  | false => (m <= z)%Z end.
Proof.
  intros m. change (choice_outputs r (minimum_with_add_draw src) (int_value z)) with
    (match Z.ltb m (r G3.high) with
     | true => source_continues (bind_integer r G3.minimum m) src
         (fun d => int_value z = int_value (m + d))
     | false => exists d, (0 <= d)%Z /\
       (match Z.ltb m d with true => int_value z = int_value d | false => int_value z = int_value m end) end).
  destruct (Z.ltb m (r G3.high)).
  - rewrite source_continues_iff. split.
    + intros [d [allowed E]]. apply int_value_inj in E.
      replace (z - m)%Z with d by lia. exact allowed.
    + intros allowed. exists (z - m)%Z. split; [exact allowed|f_equal; lia].
  - assert (0 <= m)%Z by (unfold m; lia). split.
    + intros [d [Hd E]]. destruct (Z.ltb_spec m d); apply int_value_inj in E; lia.
    + intros Hz. exists z. split; [lia|]. destruct (Z.ltb_spec m z); [reflexivity|f_equal; lia].
Qed.

(** With no public agreement, two rows can have different minima. This
    disproves the sufficient coverage VC for the original program. *)
Example empty_public_coverage_fails : ~ fiber_coverage_vc ∅ G3.expression.
Proof.
  intro H. specialize (H (bind_integer (fun _ => 0%Z) G3.low 1%Z)
    (fun _ => 0%Z) 0%Z ltac:(set_solver)).
  rewrite <- original_add_draw in H. rewrite !minimum_range in H. vm_compute in H. intuition discriminate.
Qed.

Example empty_public_checker : check_security_type CompletedExecutions G3.environment
    G3.program (CTDot ∅ (CTResultSep {[LVFree G3.high]} G3.number)) <> Verified.
Proof. discriminate. Qed.

(** The minimum is zero in both rows. Only the row taking the addition
    branch can return -1. *)
Example signed_addition_coverage_fails :
  ~ fiber_coverage_vc (lvars_fv {[LVFree G3.low]}) (minimum_with_add_draw SignedDraw).
Proof.
  intro H. specialize (H (fun _ => 0%Z) (bind_integer (fun _ => 0%Z) G3.high 1%Z) (-1)%Z).
  assert (agree : forall x, x ∈ lvars_fv {[LVFree G3.low]} ->
      0%Z = bind_integer (fun _ => 0%Z) G3.high 1%Z x).
  { intros x Hx. rewrite lvars_fv_singleton_free in Hx. apply elem_of_singleton in Hx.
    subst x. reflexivity. }
  specialize (H agree). rewrite !minimum_range in H. vm_compute in H. intuition discriminate.
Qed.

Example signed_addition_checker : check_security_type CompletedExecutions G3.environment
    (choice_term (minimum_with_add_draw SignedDraw)) G3.target <> Verified.
Proof. discriminate. Qed.
End ChoiceRangeControls.
