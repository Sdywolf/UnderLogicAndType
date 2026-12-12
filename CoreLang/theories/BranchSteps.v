From CoreLang Require Import SmallStep OperationalProps LocallyNamelessProps.
From ContextBase Require Import BaseTactics.
Import ListNotations.

(** Successor certificates for finite-branching redexes. The unbounded
    natural generator is deliberately left unknown. A branch records the
    actual next terms in the evaluation context, never a set of outputs. *)
Inductive next_steps := Next (t : tm) | Fork (l r : tm).
Definition under_let b children :=
  match children with Next t => Next (tlete t b)
                    | Fork l r => Fork (tlete l b) (tlete r b) end.
Definition allows children t :=
  match children with Next a => t = a | Fork a b => t = a \/ t = b end.
Definition primitive_steps op c : option next_steps :=
  match op,c with
  | op_eq0,cnat n => Some (Next (tret (vconst (cbool (Nat.eqb n 0)))))
  | op_plus1,cnat n => Some (Next (tret (vconst (cnat (S n)))))
  | op_minus1,cnat n => Some (Next (tret (vconst (cnat (Nat.pred n)))))
  | op_boolGen,cunit => Some (Fork (tret (vconst (cbool true))) (tret (vconst (cbool false))))
  | _,_ => None
  end.
Fixpoint successors e : option next_steps :=
  match e with
  | tlete a b => match a with tret v => Some (Next (open_tm 0 v b))
                            | _ => option_map (under_let b) (successors a) end
  | tapp (vlam _ b) a => Some (Next (open_tm 0 a b))
  | tapp (vfix T f) a => Some (Next (tapp (open_value 0 a f) (vfix T f)))
  | tmatch (vconst (cbool b)) p q => Some (Next (if b then p else q))
  | tprim op (vconst c) => primitive_steps op c
  | _ => None
  end.

Lemma primitive_steps_exact op c children : primitive_steps op c = Some children ->
  forall t, allows children t <-> exists d, t = tret (vconst d) /\ prim_step op c d.
Proof.
  destruct op,c; cbn; try discriminate; intros E t; injection E as <-; cbn [allows].
  all: split.
  all: try solve [intros ->; eexists; split; [reflexivity|constructor]].
  all: try solve [intros [d [-> H]]; inversion H; reflexivity].
  - intros [-> | ->]; eexists; split; eauto using Prim_boolGen.
  - intros [d [-> H]]. inversion H; subst. destruct b; auto.
Qed.

Local Lemma step_let_return v b t : lc_tm (tlete (tret v) b) ->
  (step (tlete (tret v) b) t <-> t = open_tm 0 v b).
Proof.
  intro Hlc. split.
  - inversion 1; subst; [inversion H0; reflexivity|exfalso; eapply val_no_step; eassumption].
  - intros ->. constructor. now constructor.
Qed.

Local Lemma step_under_let a b t children :
  (forall v, a <> tret v) -> lc_tm (tlete a b) ->
  (forall u, step a u <-> allows children u) ->
  (step (tlete a b) t <-> allows (under_let b children) t).
Proof.
  intros Hnon Hlc IH. split.
  - inversion 1; subst.
    + inversion H0; subst. exfalso; eapply Hnon; reflexivity.
    + match goal with S : step a _ |- _ => apply IH in S end. destruct children; simpl in *; intuition congruence.
  - destruct children; cbn [under_let allows]; intros E.
    + subst. apply Step_let; [apply IH; reflexivity|exact Hlc].
    + destruct E as [-> | ->]; apply Step_let; try exact Hlc; apply IH; cbn [allows]; auto.
Qed.

Theorem successors_exact e children : successors e = Some children -> lc_tm e ->
  forall t, step e t <-> allows children t.
Proof.
  induction e as [v|a IH b J|op v|f v|v p I q J] in children |- *; cbn [successors].
  - discriminate.
  - destruct a as [v|a b'|op v|f v|v p q].
    1:{ intros E Hlc t; injection E as <-. now apply step_let_return. }
    all: match goal with |- context [option_map _ (successors ?a)] =>
      destruct (successors a) as [choices|] eqn:Ea; [|discriminate];
      intros E Hlc t; injection E as <-; apply step_under_let;
        [discriminate|exact Hlc|apply IH; [reflexivity|apply (proj1 (proj1 (lc_lete_iff_body _ _) Hlc))]]
    end.
  - destruct v as [c|x|i|A b|A f]; try discriminate. intros E Hlc t.
    rewrite (primitive_steps_exact _ _ _ E). split.
    + inversion 1; subst. inversion H0; subst. eauto.
    + intros [d [-> H]]. constructor. now constructor.
  - destruct f as [c|x|i|A b|A g]; try discriminate; intros E Hlc t; injection E as <-; cbn [allows]; split.
    all: try solve [intros S; inversion S; subst; match goal with R : head_step _ _ |- _ => inversion R; subst; reflexivity end].
    all: intros ->; constructor; now constructor.
  - destruct v as [[|[|]|k]|x|i|A b|A f]; try discriminate; intros E Hlc t;
      injection E as <-; cbn [allows]; split.
    all: try solve [intros S; inversion S; subst; match goal with R : head_step _ _ |- _ => inversion R; subst; reflexivity end].
    all: intros ->; constructor; now constructor.
Qed.

(** Replay consumes a scheduling bit only at a nondeterministic choice.
    Exclusion checks one proposed observation against every possible next
    step. An unsupported redex or exhausted fuel cannot prove exclusion. *)
Fixpoint replay_schedule fuel choices e : option value :=
  match e with
  | tret v => Some v
  | _ => match fuel with
    | O => None
    | S n => match successors e with
      | Some (Next t) => replay_schedule n choices t
      | Some (Fork l r) => match choices with
        | b :: rest => replay_schedule n rest (if b : bool then l else r)
        | [] => None end
      | None => None end end
  end.

Fixpoint excludes_result fuel e wanted : bool :=
  match e with
  | tret v => bool_decide (v <> wanted)
  | _ => match fuel with
    | O => false
    | S n => match successors e with
      | Some (Next t) => excludes_result n t wanted
      | Some (Fork l r) => excludes_result n l wanted && excludes_result n r wanted
      | None => false end end
  end.

Lemma replay_schedule_sound fuel choices e v :
  lc_tm e -> replay_schedule fuel choices e = Some v -> steps e (tret v).
Proof.
  revert e choices. induction fuel as [|n IH]; intros e choices Hlc.
  - destruct e; cbn; try discriminate. intros E; injection E as ->. now constructor.
  - destruct e; cbn -[successors]; try solve [intros E; injection E as ->; now constructor].
    all: match goal with |- context [successors ?e] =>
      destruct (successors e) as [[t|l r]|] eqn:E; try discriminate;
      pose proof (successors_exact _ _ E Hlc) as next end.
    all: try solve [intro R; assert (S : step _ t) by (apply next; reflexivity);
        eapply Steps_step; [exact S|eapply IH; [eapply step_regular2; exact S|exact R]]].
    all: destruct choices as [|b choices]; [discriminate|]; destruct b; intros R;
      match goal with R : replay_schedule _ _ ?t = _ |- _ =>
        assert (S : step _ t) by (apply next; cbn [allows]; auto);
        eapply Steps_step; [exact S|eapply IH; [eapply step_regular2; exact S|exact R]] end.
Qed.

Lemma excludes_result_sound fuel e w :
  excludes_result fuel e w = true -> ~ steps e (tret w).
Proof.
  revert e. induction fuel as [|n IH]; intros e.
  all: destruct e; cbn -[successors]; try discriminate;
    try solve [intro E; apply bool_decide_eq_true_1 in E; intro H; apply value_steps_self in H; congruence].
  all: match goal with |- context [successors ?e] =>
    destruct (successors e) as [[t|l r]|] eqn:E; try discriminate; intros Ex Run;
    pose proof (successors_exact _ _ E (steps_regular1 _ _ Run)) as next;
    destruct (steps_inv _ _ Run) as [[Eq _]|[d [Hd Hr]]]; try discriminate; apply next in Hd end.
  all: try solve [cbn [allows] in Hd; subst d; eapply IH; eassumption].
  all: apply Bool.andb_true_iff in Ex as [El Er]; destruct Hd as [Eq|Eq]; subst d; [exact (IH l El Hr)|exact (IH r Er Hr)].
Qed.

Fixpoint terminal_condition (fuel : nat) e (P : value -> Prop) : Prop :=
  match e with
  | tret v => P v
  | _ => match fuel with
    | O => False
    | S n => match successors e with
      | Some (Next t) => terminal_condition n t P
      | Some (Fork l r) => terminal_condition n l P /\ terminal_condition n r P
      | None => False end end
  end.

Lemma terminal_condition_sound fuel e P :
  terminal_condition fuel e P -> forall w, steps e (tret w) -> P w.
Proof.
  revert e. induction fuel as [|n IH]; intros e.
  all: destruct e; cbn -[successors]; try contradiction;
    try solve [intros H w R; apply value_steps_self in R; now injection R as ->].
  all: match goal with |- context [successors ?e] =>
    destruct (successors e) as [[t|l r]|] eqn:E; try contradiction; intros H w Run;
    pose proof (successors_exact _ _ E (steps_regular1 _ _ Run)) as next;
    destruct (steps_inv _ _ Run) as [[Eq _]|[d [Hd Hr]]]; try discriminate; apply next in Hd end.
  all: try solve [cbn [allows] in Hd; subst d; exact (IH t H w Hr)].
  all: destruct H as [Hl Hr']; destruct Hd as [Eq|Eq]; subst d;
    [exact (IH l Hl w Hr)|exact (IH r Hr' w Hr)].
Qed.
