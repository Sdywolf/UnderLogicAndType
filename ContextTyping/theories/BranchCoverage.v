From ContextTyping Require Import ContextSynthesis.
From ContextBasicDenotation Require Import TermSyntax TermEval.
From CoreLang Require Import BasicTypingProps OperationalProps InstantiationProps.
From ContextBase Require Import BaseTactics.
From ContextStore Require Import Store.

(** Read a result range from the syntax. A let prefix may inspect inputs,
    call a function or diverge. A certificate concerns completed executions.
    A symbolic branch needs the same reachable values on both paths. *)
Inductive covers : nat -> tm -> nat_outputs -> Prop :=
| CoversNumeric u r :
    (forall n, contains (outputs u) n <-> contains r n) ->
    covers 0 (term u) r
| CoversLet n e body r :
    covers n body r -> covers (S n) (tlete e body) r
| CoversMatch n k v p q r :
    covers n p r -> covers k q r -> covers (S (Nat.max n k)) (tmatch v p q) r.

Lemma covers_open n e r :
  covers n e r -> forall k w, covers n (open_tm k w e) r.
Proof.
  induction 1; intros; cbn [open_tm].
  - rewrite open_rec_lc_tm by apply numeric_lc. now constructor.
  - constructor. apply IHcovers.
  - constructor; auto.
Qed.

Lemma covers_instantiate n e r :
  covers n e r -> forall d s, covers n (lstore_instantiate_tm_split_at d s ∅ e) r.
Proof.
  induction 1; intros; cbn [lstore_instantiate_tm_split_at].
  - assert (Hfv : fv_tm (term u) ⊆ ∅).
    { rewrite (basic_typing_closed_tm _ _ (numeric_basic u ∅)). reflexivity. }
    rewrite <- (lstore_instantiate_tm_split_restrict_fv d s ∅ (term u) ∅ Hfv),
      storeA_restrict_empty_set, lstore_instantiate_tm_split_empty_bound.
    + change (covers 0 (term u) r). now constructor.
    + unfold Instantiation.closed_env. apply map_Forall_empty.
  - constructor. apply IHcovers.
  - constructor; auto.
Qed.

Lemma completed_match_bool v p q w :
  steps (tmatch v p q) (tret w) -> exists b, v = vconst (cbool b).
Proof.
  intro H. destruct (steps_inv _ _ H) as [[E _]|[d [Hd _]]]; [discriminate|].
  inversion Hd; subst. inversion H0; subst; eauto.
Qed.

Definition range_member r v := exists n, contains r n /\ v = vconst (cnat n).

Lemma covers_steps n e r : covers n e r -> forall u,
  steps e (tret u) -> forall v, steps e (tret v) <-> range_member r v.
Proof.
  revert e r. induction n as [n IH] using lt_wf_ind. intros e r Cov u Hu v.
  inversion Cov; subst.
  - rewrite outputs_exact. unfold range_member. split; intros [k [Hk ->]]; exists k; split; try reflexivity.
    + apply H, Hk.
    + apply H, Hk.
  - pose proof (proj2 (proj1 (lc_lete_iff_body _ _) (steps_regular1 _ _ Hu))) as Hb.
    rewrite reduction_lete_iff in Hu |- * by exact Hb. destruct Hu as [x [Hx Hux]]. split.
    + intros [y [Hy Hyv]]. eapply (proj1 (IH n0 ltac:(lia) _ _ (covers_open _ _ _ H 0 y) v Hyv v)); exact Hyv.
    + intro Hv. exists x. split; [exact Hx|]. apply (proj2 (IH n0 ltac:(lia) _ _ (covers_open _ _ _ H 0 x) u Hux v)), Hv.
  - destruct (completed_match_bool _ _ _ _ Hu) as [[|] ->];
      pose proof (proj1 (lc_match_iff_parts _ _ _) (steps_regular1 _ _ Hu)) as [_ [Hp Hq]].
    + rewrite reduction_match_true_iff in Hu |- * by assumption. eapply IH; [|eassumption|exact Hu]; lia.
    + rewrite reduction_match_false_iff in Hu |- * by assumption. eapply IH; [|eassumption|exact Hu]; lia.
Qed.

Theorem covers_store_results n e r : covers n e r -> forall s u,
  tm_eval_in_store s e u -> forall v, tm_eval_in_store s e v <-> range_member r v.
Proof.
  intros Cov s. unfold tm_eval_in_store, expr_eval_in_store, lstore_instantiate_tm, lstore_instantiate_tm_at.
  rewrite lstore_free_part_lift_free, lstore_bound_part_empty_of_lc by apply lc_lstore_lift_free.
  eapply covers_steps, covers_instantiate, Cov.
Qed.

Lemma covers_equivalent n e r : covers n e r -> forall r',
  (forall k, contains r k <-> contains r' k) -> covers n e r'.
Proof.
  induction 1; intros r' E; constructor; auto.
  intro k. rewrite <- E. auto.
Qed.

Fixpoint infer_coverage e : option nat_outputs :=
  match checked_numeric e with
  | Some u => Some (outputs u)
  | None =>
    match e with
    | tlete _ b => infer_coverage b
    | tmatch _ p q =>
      match infer_coverage p, infer_coverage q with
      | Some r, Some s => if included r s && included s r then Some r else None
      | _, _ => None
      end
    | _ => None
    end
  end.

Theorem infer_coverage_sound e r :
  infer_coverage e = Some r -> exists n, covers n e r.
Proof.
  induction e as [v|a IHa b IHb|op v|f a|v p IHp q IHq] in r |- *;
    cbn [infer_coverage]; destruct (checked_numeric _) as [u|] eqn:Eu.
  all: try solve [intro E; injection E as <-; rewrite <- (checked_numeric_inv _ _ Eu);
    exists 0; constructor; tauto].
  all: try discriminate.
  - intros E. destruct (IHb r E) as [n C]. exists (S n). now constructor.
  - destruct (infer_coverage p) as [rp|] eqn:Ep; [|discriminate].
    destruct (infer_coverage q) as [rq|] eqn:Eq; [|discriminate].
    destruct (included rp rq && included rq rp) eqn:Er; [|discriminate].
    intro E; injection E as <-. apply Bool.andb_true_iff in Er as [Hp Hq].
    destruct (IHp rp eq_refl) as [n Cp]. destruct (IHq rq eq_refl) as [k Cq].
    exists (S (Nat.max n k)). constructor; [exact Cp|].
    eapply covers_equivalent; [exact Cq|]. intro x. split; apply included_sound; assumption.
Qed.
