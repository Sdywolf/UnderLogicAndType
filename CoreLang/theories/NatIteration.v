From CoreLang Require Import Syntax Sugar BranchSteps SmallStep OperationalProps LocallyNamelessProps.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import Lia.

(** Step through a deterministic prefix. For each successful prefix,
    every final observation is preserved in both directions. *)
Fixpoint advance n e : option tm :=
  match n with
  | 0 => Some e
  | S k => match successors e with Some (Next t) => advance k t | _ => None end
  end.

Lemma advance_exact n e t : advance n e = Some t -> lc_tm e ->
  lc_tm t /\ forall w, steps e (tret w) <-> steps t (tret w).
Proof.
  induction n as [|k IH] in e |- *; cbn [advance].
  - intros E Hlc; injection E as <-. intuition.
  - destruct (successors e) as [[u|l r]|] eqn:En; try discriminate. intros E Hlc.
    pose proof (successors_exact e (Next u) En Hlc) as edge.
    assert (Hstep : step e u) by (apply edge; reflexivity).
    destruct (IH _ E (step_regular2 _ _ Hstep)) as [Hu runs]. split; [exact Hu|].
    intro w. rewrite <- runs. split.
    + intro R. destruct (steps_inv _ _ R) as [[Eq _]|[d [Hd Hr]]].
      * subst e; exfalso; eapply val_no_step; eassumption.
      * apply edge in Hd. change (d = u) in Hd. now subst d.
    + eauto using Steps_step.
Qed.

(** The seed and step values are locally closed. Both may mention open
    inputs. Executing the fixed point makes one application per successor. *)
Definition iterate (A : ty) (seed step_function : value) : value :=
  let F := TArrow (TBase TNat) A in
  vfix F (vlam F
    (tlete (tprim op_eq0 (vbvar 1))
      (tmatch (vbvar 0) (tret seed)
        (tlete (tprim op_minus1 (vbvar 2))
          (tlete (tapp (vbvar 2) (vbvar 0)) (tapp step_function (vbvar 0))))))).

Local Ltac scope_iter :=
  repeat first [assumption | apply LC_fix with (L := ∅) | apply LC_lam with (L := ∅)
    | apply LC_lete with (L := ∅) | apply LC_ret | apply LC_app | apply LC_match | apply LC_op
    | apply LC_fvar | apply LC_const | progress intros
    | progress cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]
    | match goal with H : lc_value ?v |- _ => progress rewrite (open_rec_lc_value v H) end].
Lemma iterate_lc A a f : lc_value a -> lc_value f -> lc_value (iterate A a f).
Proof. intros. unfold iterate. scope_iter. Qed.

Local Ltac unroll :=
  repeat first [progress cbn [advance successors primitive_steps under_let option_map open_value open_tm vnat Nat.eqb Nat.pred]
    | match goal with H : lc_value ?v |- _ => progress rewrite (open_rec_lc_value v H) end
    | progress rewrite decide_True by reflexivity | progress rewrite decide_False by discriminate];
  reflexivity.

Lemma iterate_zero A a f : lc_value a -> lc_value f ->
  advance 5 (tapp (iterate A a f) (vnat 0)) = Some (tret a).
Proof. intros. unfold iterate. unroll. Qed.

Lemma iterate_successor A a f k : lc_value a -> lc_value f ->
  advance 7 (tapp (iterate A a f) (vnat (S k))) =
  Some (tlete (tapp (iterate A a f) (vnat k)) (tapp f (vbvar 0))).
Proof. intros. unfold iterate. unroll. Qed.

Definition runs_to e v := forall w, steps e (tret w) <-> w = v.

Lemma ret_runs_to v : lc_value v -> runs_to (tret v) v.
Proof.
  intros Hv w. split; [intro H; apply value_steps_self in H; now injection H|].
  intros ->. apply value_reduction_any_ctx, Hv.
Qed.

Lemma let_runs_to a body u v : body_tm body -> runs_to a u ->
  runs_to (open_tm 0 u body) v -> runs_to (tlete a body) v.
Proof.
  intros Hb Ha Htail w. rewrite reduction_lete_iff by exact Hb. rewrite <- (Htail w).
  split; [intros [x [Hx Hnext]]; apply Ha in Hx; now subst|intro H; exists u; split; [apply Ha|]; auto].
Qed.

Theorem iterate_correct {B} (encode : B -> value) (step : B -> B) A f :
  (forall x, lc_value (encode x)) -> lc_value f ->
  (forall x, runs_to (tapp f (encode x)) (encode (step x))) ->
  forall n seed, runs_to (tapp (iterate A (encode seed) f) (vnat n))
    (encode (Nat.iter n step seed)).
Proof.
  intros values Hf step_runs n seed. induction n as [|n IH].
  all: assert (Hlc : lc_value (iterate A (encode seed) f)) by (apply iterate_lc; auto).
  - intro w. rewrite (proj2 (advance_exact _ _ _ (iterate_zero _ _ _ (values seed) Hf)
      (LC_app _ _ Hlc (LC_const _))) w). apply ret_runs_to, values.
  - destruct (advance_exact _ _ _ (iterate_successor _ _ _ n (values seed) Hf)
      (LC_app _ _ Hlc (LC_const _))) as [Hlet E].
    intro w. rewrite E. eapply let_runs_to.
    + exact (proj2 (proj1 (lc_lete_iff_body _ _) Hlet)).
    + exact IH.
    + cbn [open_tm open_value]. rewrite open_rec_lc_value by exact Hf. apply step_runs.
Qed.
