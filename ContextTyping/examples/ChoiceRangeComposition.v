From ContextTyping Require Import SecurityChecker CompletedChecking.
From ContextTypingExamples Require Import UnboundedInteger PublicMinimum.
From ContextTypeLanguage Require Import Syntax.
From Stdlib Require Import List ZArith Lia.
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

(** The draw is unused. Each row's only output is the returned input. *)
Definition discard_draw src returned :=
  BindChoice G3.draw src (Emit (IReturn (IVar returned))).

Example discarded_signed_image r :
  ChoiceRanges.checks r (discard_draw SignedDraw G3.low) (fun z => z = r G3.low).
Proof. derive_choice_range. Qed.

Example discarded_signed_verified :
  API.verdict CompletedExecutions G3.environment
    (choice_term (discard_draw SignedDraw G3.low)) G3.target = Verified.
Proof. reflexivity. Qed.

Example discarded_natural_verified :
  API.verdict CompletedExecutions G3.environment
    (choice_term (discard_draw NaturalDraw G3.low)) G3.target = Verified.
Proof. reflexivity. Qed.

(** Occurrence in a guard alone need not change the output. *)
Definition same_result := Emit (IReturn (IVar G3.low)).
Example redundant_draw_guard :
  API.verdict CompletedExecutions G3.environment
    (choice_term (DrawInteger G3.draw
      (WhenLess (ILit 2) (IVar G3.draw) same_result same_result))) G3.target = Verified.
Proof. reflexivity. Qed.

Example discarded_secret_result :
  API.verdict CompletedExecutions G3.environment
    (choice_term (discard_draw SignedDraw G3.high)) G3.target <> Verified.
Proof. discriminate. Qed.

(** The guard selects between all integers and the singleton {1}. *)
Definition guarded_shift guard :=
  WhenLess (IVar guard) (ILit 0)
    (DrawInteger G3.draw (Emit (IAdd (IVar G3.high) (IVar G3.draw))))
    (Emit (IReturn (ILit 1))).

Example public_guard_image r :
  ChoiceRanges.checks r (guarded_shift G3.low)
    (fun z => if Z.ltb (r G3.low) 0 then True else z = 1%Z).
Proof. derive_choice_range. Qed.

Example public_guard_verified :
  API.verdict CompletedExecutions G3.environment
    (choice_term (guarded_shift G3.low)) G3.target = Verified.
Proof. reflexivity. Qed.

Example secret_guard_different_ranges :
  API.verdict CompletedExecutions G3.environment
    (choice_term (guarded_shift G3.high)) G3.target <> Verified.
Proof. discriminate. Qed.

(** Every output of min(draw, 9) can be reproduced by drawing that output. *)
Definition clipped_draw := DrawInteger G1.draw
  (WhenLess (ILit 9) (IVar G1.draw)
    (Emit (IReturn (ILit 9))) (Emit (IReturn (IVar G1.draw)))).

Example clipped_draw_image r :
  ChoiceRanges.checks r clipped_draw (fun z => (z <= 9)%Z).
Proof. derive_choice_range. Qed.

Example clipped_draw_coverage : choice_coverage_vc clipped_draw.
Proof. check_choice_image. Qed.

Example clipped_draw_verified :
  API.verdict CompletedExecutions G1.environment (choice_term clipped_draw) G1.target = Verified.
Proof. reflexivity. Qed.

(** For max(draw, k), agreement on k fixes the lower endpoint. *)
Definition floored_draw k := DrawInteger G3.draw
  (WhenLess (IVar k) (IVar G3.draw)
    (Emit (IReturn (IVar G3.draw))) (Emit (IReturn (IVar k)))).

Example public_floor_image r :
  ChoiceRanges.checks r (floored_draw G3.low) (fun z => (r G3.low <= z)%Z).
Proof. derive_choice_range. Qed.

Example public_floor_coverage : fiber_coverage_vc {[G3.low]} (floored_draw G3.low).
Proof. check_choice_image. Qed.

Example public_floor_verified :
  API.verdict CompletedExecutions G3.environment
    (choice_term (floored_draw G3.low)) G3.target = Verified.
Proof. reflexivity. Qed.

Example secret_floor_image r :
  ChoiceRanges.checks r (floored_draw G3.high) (fun z => (r G3.high <= z)%Z).
Proof. derive_choice_range. Qed.

Example secret_floor_unstable : ~ fiber_coverage_vc {[G3.low]} (floored_draw G3.high).
Proof.
  intro cover. specialize (cover (bind_integer (fun _ => 0%Z) G3.high 1%Z)
    (fun _ => 0%Z) 0%Z ltac:(intros x Hx; apply elem_of_singleton in Hx; subst; reflexivity)).
  rewrite (ChoiceRanges.checks_exact _ _ _ (secret_floor_image _) _),
          (ChoiceRanges.checks_exact _ _ _ (secret_floor_image _) _) in cover.
  change ((0 <= 0)%Z -> (1 <= 0)%Z) in cover. lia.
Qed.

Example secret_floor_unknown :
  API.verdict CompletedExecutions G3.environment
    (choice_term (floored_draw G3.high)) G3.target = Unknown.
Proof. reflexivity. Qed.

(** Samples above nine block. Every other integer is its own witness. *)
Definition capped_draw := DrawInteger G1.draw
  (WhenLess (ILit 9) (IVar G1.draw) Block (Emit (IReturn (IVar G1.draw)))).

Example capped_draw_image r :
  ChoiceRanges.checks r capped_draw (fun z => (z <= 9)%Z).
Proof. derive_choice_range. Qed.

Example capped_draw_verified :
  API.verdict CompletedExecutions G1.environment (choice_term capped_draw) G1.target = Verified.
Proof. reflexivity. Qed.

(** The last successful signed sample is nine, which emits ten. *)
Definition capped_successor := DrawInteger G1.draw
  (WhenLess (ILit 9) (IVar G1.draw) Block (Emit (IAdd (IVar G1.draw) (ILit 1)))).

Example capped_successor_image r :
  ChoiceRanges.checks r capped_successor (fun z => (z <= 10)%Z).
Proof. derive_choice_range. Qed.

Example capped_successor_verified :
  API.verdict CompletedExecutions G1.environment (choice_term capped_successor) G1.target = Verified.
Proof. reflexivity. Qed.

(** Zero blocks. Two is the first successful sample and emits five. *)
Definition shifted_naturals := BindChoice G1.draw NaturalDraw
  (WhenLess (ILit 1) (IVar G1.draw) (Emit (IAdd (ILit 3) (IVar G1.draw))) Block).

Example shifted_naturals_image r :
  ChoiceRanges.checks r shifted_naturals (fun z => (5 <= z)%Z).
Proof. derive_choice_range. Qed.

Example shifted_naturals_verified :
  API.verdict CompletedExecutions G1.environment (choice_term shifted_naturals) G1.target = Verified.
Proof. reflexivity. Qed.

(** Both returning paths matter. A proposed inverse that takes the
    other path must still reproduce the requested result. *)
Definition split_shift := DrawInteger G1.draw
  (WhenLess (ILit 9) (IVar G1.draw) Block
    (WhenLess (IVar G1.draw) (ILit 0)
      (Emit (IAdd (ILit (-1)) (IVar G1.draw)))
      (Emit (IAdd (IVar G1.draw) (ILit 1))))).

Example split_shift_image r :
  ChoiceRanges.checks r split_shift (fun z => (z <= -2 \/ 1 <= z <= 10)%Z).
Proof. derive_choice_range. Qed.

(** At threshold k, the left arm reaches every z <= k using d = z-1.
    The right arm reaches every z >= k+2 using d = z-2. *)
Definition piecewise_body threshold :=
  WhenLess (IVar G3.draw) threshold
    (Emit (IAdd (IVar G3.draw) (ILit 1)))
    (Emit (IAdd (IVar G3.draw) (ILit 2))).
Definition piecewise_shift threshold := DrawInteger G3.draw (piecewise_body threshold).

Example piecewise_shift_image r :
  ChoiceRanges.checks r (piecewise_shift (ILit 0)) (fun z => (z <= 0 \/ 2 <= z)%Z).
Proof. derive_choice_range. Qed.

Example piecewise_shift_coverage : fiber_coverage_vc {[G3.low]} (piecewise_shift (ILit 0)).
Proof. check_choice_image. Qed.

Example piecewise_shift_verified :
  API.verdict CompletedExecutions G3.environment
    (choice_term (piecewise_shift (ILit 0))) G3.target = Verified.
Proof. reflexivity. Qed.

Definition wrapped_piecewise_shift := DrawInteger G3.draw
  (WhenLess (ILit 0) (ILit 0) Block (piecewise_body (ILit 0))).

Example wrapped_piecewise_shift_outputs r v :
  choice_outputs r wrapped_piecewise_shift v <-> choice_outputs r (piecewise_shift (ILit 0)) v.
Proof. reflexivity. Qed.

Example wrapped_piecewise_shift_verified :
  API.verdict CompletedExecutions G3.environment (choice_term wrapped_piecewise_shift) G3.target = Verified.
Proof. reflexivity. Qed.

Definition piecewise_shift_expr := DrawInteger G3.draw
  (Emit (IIfLess (IVar G3.draw) (ILit 0)
    (IAdd (IVar G3.draw) (ILit 1)) (IAdd (IVar G3.draw) (ILit 2)))).

Example piecewise_shift_expr_term :
  choice_term piecewise_shift_expr = choice_term (piecewise_shift (ILit 0)).
Proof. reflexivity. Qed.

Example piecewise_shift_expr_verified :
  API.verdict CompletedExecutions G3.environment (choice_term piecewise_shift_expr) G3.target = Verified.
Proof. reflexivity. Qed.

Example public_piecewise_shift_image r :
  ChoiceRanges.checks r (piecewise_shift (IVar G3.low))
    (fun z => (z <= r G3.low \/ r G3.low + 2 <= z)%Z).
Proof. derive_choice_range. Qed.

Example public_piecewise_shift_coverage :
  fiber_coverage_vc {[G3.low]} (piecewise_shift (IVar G3.low)).
Proof. check_choice_image. Qed.

Example public_piecewise_shift_verified :
  API.verdict CompletedExecutions G3.environment
    (choice_term (piecewise_shift (IVar G3.low))) G3.target = Verified.
Proof. reflexivity. Qed.

Example secret_piecewise_shift_image r :
  ChoiceRanges.checks r (piecewise_shift (IVar G3.high))
    (fun z => (z <= r G3.high \/ r G3.high + 2 <= z)%Z).
Proof. derive_choice_range. Qed.

Example secret_piecewise_shift_unstable :
  ~ fiber_coverage_vc {[G3.low]} (piecewise_shift (IVar G3.high)).
Proof.
  intro cover. specialize (cover (fun _ => 0%Z) (bind_integer (fun _ => 0%Z) G3.high 1%Z)
    1%Z ltac:(intros x Hx; apply elem_of_singleton in Hx; subst; reflexivity)).
  rewrite (ChoiceRanges.checks_exact _ _ _ (secret_piecewise_shift_image _) _),
          (ChoiceRanges.checks_exact _ _ _ (secret_piecewise_shift_image _) _) in cover.
  change ((1 <= 1 \/ 1 + 2 <= 1) -> (1 <= 0 \/ 0 + 2 <= 1))%Z in cover. lia.
Qed.

Example secret_piecewise_shift_unknown :
  API.verdict CompletedExecutions G3.environment
    (choice_term (piecewise_shift (IVar G3.high))) G3.target = Unknown.
Proof. reflexivity. Qed.

(** With the same cap, a public translation preserves stability within
    the fiber. A secret translation can change its upper endpoint. *)
Definition shifted_cap k := DrawInteger G3.draw
  (WhenLess (ILit 9) (IVar G3.draw) Block (Emit (IAdd (IVar k) (IVar G3.draw)))).

Example public_shift_verified :
  API.verdict CompletedExecutions G3.environment
    (choice_term (shifted_cap G3.low)) G3.target = Verified.
Proof. reflexivity. Qed.

Example secret_shift_rejected :
  API.verdict CompletedExecutions G3.environment
    (choice_term (shifted_cap G3.high)) G3.target <> Verified.
Proof. discriminate. Qed.

(** Changing only the cap to the secret preserves the row derivation,
    but invalidates the stability premise needed for separation. *)
Definition secret_cap := DrawInteger G1.draw
  (WhenLess (IVar G1.high) (IVar G1.draw) Block (Emit (IReturn (IVar G1.draw)))).

Example secret_cap_image r :
  ChoiceRanges.checks r secret_cap (fun z => (z <= r G1.high)%Z).
Proof. derive_choice_range. Qed.

Example secret_cap_unstable : ~ choice_coverage_vc secret_cap.
Proof.
  intro cover. specialize (cover (fun _ => 0%Z) (fun _ => 1%Z) 1%Z).
  rewrite (ChoiceRanges.checks_exact _ _ _ (secret_cap_image _) _),
          (ChoiceRanges.checks_exact _ _ _ (secret_cap_image _) _) in cover.
  lia.
Qed.

Example secret_cap_rejected :
  API.verdict CompletedExecutions G1.environment (choice_term secret_cap) G1.target <> Verified.
Proof. discriminate. Qed.
End ChoiceRangeComposition.
