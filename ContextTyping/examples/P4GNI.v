From ContextTypeLanguage Require Import Syntax.
From ContextTyping Require Import ObservationTyping ContextSynthesis.
From CoreLang Require Import OperationalProps.
From ContextBasicDenotation Require Import TermEval TermSyntax.
From ContextTyping Require Import CompletedChecking ProgramInference.
From ContextTypingExamples Require Import NativeGenerators SharedClosure FirstOrderNI.
From Stdlib Require Import ZArith.
Import NativeGenerators.NativeGenerators.

Module P4GNI.
Definition secret := 1%positive.
Definition nat_ty := CTOver TNat qual_top.
Definition signed_ty := CTArrow (CTOver TBool qual_top) nat_ty.
Definition environment := CtxBind secret signed_ty.

Definition bool_v b := vconst (cbool b).
Definition is_positive h :=
  tlete (tapp h (bool_v true))
    (tlete (tprim op_eq0 (vbvar 0))
      (tmatch (vbvar 0)
        (tlete (tapp h (bool_v false))
          (tlete (tprim op_eq0 (vbvar 0))
            (tmatch (vbvar 0) (tret (bool_v false)) (tret (bool_v true)))))
        (tret (bool_v false)))).

Definition random_pair x y := coin (tret (vconst (cnat x))) (tret (vconst (cnat y))).
Definition run h := tlete (is_positive h) (tmatch (vbvar 0) (random_pair 1 2) (random_pair 2 1)).
Definition program := run (vfvar secret).
Definition target := CTResultSep {[LVFree secret]} nat_ty.

Example open_program_checked : check_security_type CompletedExecutions environment program target = Verified.
Proof. reflexivity. Qed.
Example total_mode_result : check_security_type TotalCorrectness environment program target = Unknown.
Proof. reflexivity. Qed.

Theorem program_derivation : checked_judgment environment program CompletedExecutions target.
Proof. exact (check_security_type_sound _ _ _ _ open_program_checked). Qed.

Lemma exact_let a body x :
  body_tm body -> (forall w, steps a (tret w) <-> w = x) ->
  forall v, steps (tlete a body) (tret v) <-> steps (open_tm 0 x body) (tret v).
Proof.
  intros Hb exact_a v. rewrite reduction_lete_iff by exact Hb. split.
  - intros [w [Hw Hbody]]. apply exact_a in Hw. now subst w.
  - intro Hv. exists x. split; [apply exact_a; reflexivity|exact Hv].
Qed.

Lemma literal_run c w : steps (tret (vconst c)) (tret w) <-> w = vconst c.
Proof.
  split; [intro Hv; apply value_steps_self in Hv; now injection Hv|].
  intros ->; apply value_reduction_any_ctx; constructor.
Qed.

Lemma signed_field neg n b w :
  steps (tapp (signed_value neg n) (bool_v b)) (tret w) <->
  w = vnat (if b then (if neg then 1 else 0) else n).
Proof.
  unfold signed_value, bool_v. rewrite reduction_beta_iff by (SharedMask.prove_body || constructor).
  cbn [open_tm open_value]. destruct b;
    [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff];
    try solve [repeat constructor].
  all: apply literal_run.
Qed.

Lemma eq0_exact n w : steps (tprim op_eq0 (vnat n)) (tret w) <-> w = bool_v (Nat.eqb n 0).
Proof.
  split; [intro H; apply reduction_prim_const in H as [c [H ->]]; inversion H; reflexivity|
    intros ->; apply reduction_prim_intro; constructor].
Qed.

Lemma positive_run neg n w :
  steps (is_positive (signed_value neg n)) (tret w) <-> w = bool_v (Z.ltb 0 (signed_z neg n)).
Proof.
  unfold is_positive. destruct neg, n;
    repeat first [
      lazymatch goal with |- steps (tlete ?a ?body) (tret _) <-> _ =>
        rewrite (exact_let a body _ ltac:(unfold signed_value, bool_v, vnat; SharedMask.prove_body)
          ltac:(first [apply signed_field|apply eq0_exact])) end |
      progress cbn [open_tm open_value bool_v vnat Nat.eqb] |
      rewrite reduction_match_true_iff by (unfold signed_value, bool_v, vnat; SharedMask.scope_core) |
      rewrite reduction_match_false_iff by (unfold signed_value, bool_v, vnat; SharedMask.scope_core)];
    apply literal_run.
Qed.


Lemma random_pair_lc x y : lc_tm (random_pair x y).
Proof. apply (numeric_lc (alternatives (number x) (number y))). Qed.

Lemma random_pair_results x y w : steps (random_pair x y) (tret w) <->
  w = vnat x \/ w = vnat y.
Proof.
  unfold random_pair. rewrite coin_spec by repeat constructor.
  now rewrite !literal_run.
Qed.

(** The open checker above sees the comparison and the two independent
    choices. The following separate simulation relates the signed-integer
    representation to the source observation for arbitrary integers. *)
Theorem source_observations neg n w :
  steps (run (signed_value neg n)) (tret w) <->
  exists k, image (g6 (signed_z neg n)) k /\ w = vnat k.
Proof.
  unfold run. rewrite (exact_let _ (tmatch (vbvar 0) (random_pair 1 2) (random_pair 2 1)) _
    ltac:(unfold random_pair, coin; SharedMask.prove_body) (positive_run neg n)).
  change (steps (tmatch (bool_v (Z.ltb 0 (signed_z neg n))) (random_pair 1 2) (random_pair 2 1))
    (tret w) <-> exists k, image (g6 (signed_z neg n)) k /\ w = vnat k). unfold g6.
  destruct (Z.ltb 0 (signed_z neg n));
    [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff];
    try apply random_pair_lc.
  all: rewrite random_pair_results; cbn [image]; firstorder congruence.
Qed.

Theorem open_input_observations neg n w :
  tm_eval_in_store ({[secret := signed_value neg n]}) program w <->
    exists k, image (g6 (signed_z neg n)) k /\ w = vnat k.
Proof.
  unfold tm_eval_in_store, expr_eval_in_store, lstore_instantiate_tm, lstore_instantiate_tm_at.
  rewrite lstore_free_part_lift_free, lstore_bound_part_empty_of_lc by apply lc_lstore_lift_free.
  apply source_observations.
Qed.

Lemma each_encoded_input_completes neg n :
  exists w, tm_eval_in_store ({[secret := signed_value neg n]}) program w.
Proof.
  exists (vnat 1). apply open_input_observations. exists 1. split; [|reflexivity].
  unfold g6. destruct (Z.ltb 0 (signed_z neg n)); cbn [image]; auto.
Qed.

Lemma signed_inputs_cover z : exists neg n, signed_z neg n = z.
Proof.
  unfold signed_z. destruct (Z_le_dec 0 z).
  - exists false,(Z.to_nat z). now rewrite Z2Nat.id.
  - exists true,(Z.to_nat (-1-z)). rewrite Z2Nat.id by lia. lia.
Qed.
End P4GNI.
