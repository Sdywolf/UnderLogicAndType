From Denotation Require Import Notation.
From CoreLang Require Import SmallStep.

(** Syntax-directed evidence about completed evaluations. Let-bound effects
    and branch guards may depend on arbitrary inputs. The typing rule
    separately establishes the termination and refinement obligations. *)
Inductive uniform_returns : tm -> constant -> Prop :=
| UniformLiteral c : uniform_returns (tret (vconst c)) c
| UniformLet e body c : uniform_returns body c -> uniform_returns (tlete e body) c
| UniformMatch guard yes no c : uniform_returns yes c -> uniform_returns no c ->
    uniform_returns (tmatch guard yes no) c.

Lemma uniform_open e c :
  uniform_returns e c -> forall k w, uniform_returns (open_tm k w e) c.
Proof. induction 1; intros; cbn [open_tm open_value]; constructor; auto. Qed.

Lemma uniform_instantiate e c :
  uniform_returns e c -> forall d f b,
  uniform_returns (lstore_instantiate_tm_split_at d f b e) c.
Proof.
  induction 1; intros; cbn [lstore_instantiate_tm_split_at lstore_instantiate_value_split_at];
    constructor; auto.
Qed.

Lemma uniform_step e d c :
  step e d -> uniform_returns e c -> uniform_returns d c.
Proof.
  intros Hstep cert. destruct Hstep as [e d Hhead|].
  - destruct Hhead; inversion cert; subst; eauto using uniform_open.
  - inversion cert; subst; constructor; assumption.
Qed.

Theorem uniform_returns_sound e c :
  uniform_returns e c -> forall σ w, tm_eval_in_store σ e w -> w = vconst c.
Proof.
  intros cert σ w run.
  assert (H : uniform_returns (lstore_instantiate_tm (lstore_lift_free σ) e) c).
  { apply uniform_instantiate, cert. }
  unfold tm_eval_in_store, expr_eval_in_store in run.
  assert (preserve : forall a b, steps a b -> uniform_returns a c -> uniform_returns b c).
  { intros a b R. induction R; eauto using uniform_step. }
  pose proof (preserve _ _ run H) as Hret. inversion Hret. reflexivity.
Qed.
