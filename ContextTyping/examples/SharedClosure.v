From ContextTyping Require Import ObservationContexts.

Module SharedMask.
Definition bv (b : bool) := vconst (cbool b).
Definition mask (h k : bool) := vlam TBool
  (tmatch (vbvar 0) (tret (bv (xorb k h))) (tret (bv k))).
Definition make h := coin (tret (mask h true)) (tret (mask h false)).
Definition once h b := tlete (make h) (tapp (vbvar 0) (bv b)).
Definition pair_body :=
  let row a := tmatch (vbvar 0) (emit_value (a,true)) (emit_value (a,false)) in
  tmatch (vbvar 1) (row true) (row false).
Definition twice h := tlete (make h)
  (tlete (tapp (vbvar 0) (bv false))
    (tlete (tapp (vbvar 1) (bv true)) pair_body)).

Ltac scope_core :=
  repeat first [assumption | apply LC_lam with (L := ∅) |
    apply LC_lete with (L := ∅) | apply LC_ret | apply LC_app | apply LC_match | apply LC_op |
    apply LC_fvar | apply LC_const | progress intros |
    progress cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]
  ].
Ltac prove_body := exists ∅; intros; scope_core.

Lemma mask_lc h k : lc_value (mask h k).
Proof. unfold mask,bv. scope_core. Qed.
Lemma mask_run h k b v : steps (tapp (mask h k) (bv b)) (tret v) <->
  v = bv (if b then xorb k h else k).
Proof.
  unfold mask. rewrite reduction_beta_iff by (prove_body || constructor).
  change (steps (tmatch (bv b) (tret (bv (xorb k h))) (tret (bv k))) (tret v) <->
    v = bv (if b then xorb k h else k)).
  destruct b; [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff];
    try solve [repeat constructor].
  all: split; [intro H; apply value_steps_self in H; congruence|intros ->; apply value_reduction_any_ctx; constructor].
Qed.
Lemma make_run h v : steps (make h) (tret v) <-> exists k, v = mask h k.
Proof.
  unfold make. rewrite coin_spec by (constructor; apply mask_lc).
  split.
  - intros [H|H]; apply value_steps_self in H; [exists true|exists false]; congruence.
  - intros [[] ->]; [left|right]; apply value_reduction_any_ctx,mask_lc.
Qed.
Lemma once_run h b v : steps (once h b) (tret v) <->
  exists k, v = bv (if b then xorb k h else k).
Proof.
  unfold once. rewrite reduction_lete_iff by prove_body. split.
  - intros [w [Hw Hs]]. apply make_run in Hw as [k ->]. exists k. now apply mask_run.
  - intros [k E]. exists (mask h k). split; [apply make_run; eauto|apply mask_run; exact E].
Qed.
Lemma single_call_all h b y : steps (once h b) (tret (bv y)).
Proof. apply once_run. exists (if b then xorb y h else y).
  destruct b; cbn; [rewrite xorb_assoc,xorb_nilpotent,xorb_false_r|]; reflexivity.
Qed.

Lemma two_reads h v : steps (twice h) (tret v) <->
  exists k, v = vconst (literal (k,xorb k h)).
Proof.
  unfold twice. rewrite reduction_lete_iff by (unfold pair_body, emit_value,bv; prove_body).
  split.
  - intros [w [Hw H]]. apply make_run in Hw as [k ->]. exists k.
    change (steps (tlete (tapp (mask h k) (bv false))
      (tlete (tapp (mask h k) (bv true)) pair_body)) (tret v)) in H.
    apply reduction_lete in H as [a [Ha H]]. apply mask_run in Ha. subst a.
    apply reduction_lete in H as [b [Hb H]]. cbn in Hb.
    change (steps (tapp (mask h k) (bv true)) (tret b)) in Hb.
    apply mask_run in Hb. subst b.
    destruct k,h; cbn in H |- *;
      repeat first [apply reduction_match_true in H | apply reduction_match_false in H];
      apply value_steps_self in H; congruence.
  - intros [k ->]. exists (mask h k). split; [apply make_run; eauto|].
    change (steps (tlete (tapp (mask h k) (bv false))
      (tlete (tapp (mask h k) (bv true)) pair_body)) (emit_value (k,xorb k h))).
    eapply reduction_lete_intro with (vx := bv k).
    + exists ∅. intros z _. change (lc_tm (tlete (tapp (open_value 0 (vfvar z) (mask h k)) (bv true))
        (open_tm 1 (vfvar z) pair_body))).
      rewrite open_rec_lc_value by apply mask_lc. unfold pair_body,emit_value,bv. scope_core.
    + apply mask_run. reflexivity.
    + eapply reduction_lete_intro with (vx := bv (xorb k h)).
      * unfold pair_body,emit_value,bv. prove_body.
      * change (steps (tapp (mask h k) (bv true)) (tret (bv (xorb k h)))).
        apply mask_run. reflexivity.
      * destruct k,h; cbn; repeat first [apply reduction_match_true_intro |
          apply reduction_match_false_intro | apply value_reduction_any_ctx | constructor].
Qed.

Definition interaction h := choose (finish (true,xorb true h)) (finish (false,xorb false h)).
Lemma interaction_native h r :
  observable (interaction h) r <-> steps (twice h) (emit_value r).
Proof.
  unfold emit_value. rewrite observable_exact,two_reads. cbn [interaction image].
  split.
  - intros [E|E]; subst; [exists true|exists false]; reflexivity.
  - intros [[] E]; injection E as E; apply (inj encode_nat) in E; auto.
Qed.
Theorem shared_not_GNI : ~ separated_GNI (fun _ _ => True) interaction.
Proof.
  refute_gni. intro H. specialize (H false true (false,false) (false,true) I).
  cbn in H. intuition discriminate.
Qed.
End SharedMask.
