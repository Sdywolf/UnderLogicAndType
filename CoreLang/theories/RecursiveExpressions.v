From CoreLang Require Import StateExpressions NatIteration BranchSteps LocallyNamelessExtra Sugar.
From ContextBase Require Import BaseTactics.
Import StateExpressions.

(** Tie the recursive argument of a curried step function using CoreLang's
    existing fixed point. The state and recursive function are both values. *)
Definition tie A B step := let F := TArrow A B in vfix F (vlam F
  (tlete (tapp step (vbvar 0)) (tapp (vbvar 0) (vbvar 2)))).
Lemma tie_scoped A B step : lc_value step -> lc_value (tie A B step).
Proof.
  intro L. unfold tie. apply LC_fix with (L:=∅); intros x _.
  apply LC_lam with (L:=∅); intros y _. apply LC_lete with (L:=∅).
  - cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value].
    repeat rewrite (open_rec_lc_value step L). change (lc_tm (tapp step (vfvar y))). auto.
  - intros z _. cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]. change (lc_tm (tapp (vfvar z) (vfvar x))). auto.
Qed.
Lemma tie_run A B step s f w : lc_value step -> lc_value s ->
  runs_to (tapp step (tie A B step)) f ->
  (steps (tapp (tie A B step) s) (tret w) <-> steps (tapp f s) (tret w)).
Proof.
  intros L S R. assert (K : advance 2 (tapp (tie A B step) s) =
    Some (tlete (tapp step (tie A B step)) (tapp (vbvar 0) s))).
  { cbn [advance tie successors under_let option_map open_value open_tm].
    repeat rewrite (open_rec_lc_value step L). repeat rewrite (open_rec_lc_value s S). reflexivity. }
  destruct (advance_exact _ _ _ K (LC_app _ _ (tie_scoped _ _ _ L) S)) as [T U].
  rewrite U,reduction_lete_iff by exact (proj2 (proj1 (lc_lete_iff_body _ _) T)).
  split; [intros [g [G W]]; apply R in G; subst g|intro W; exists f; split; [apply R; reflexivity|]];
    cbn [open_tm open_value] in *; now rewrite open_rec_lc_value in * by assumption.
Qed.

Definition recursive_reader A B x body := tie A B (named x (TArrow A B) (tret (reader A body))).
Lemma recursive_scope A B x body : scoped body -> lc_value (recursive_reader A B x body).
Proof. intro E. apply tie_scoped,named_scope,LC_ret,reader_scoped,E. Qed.
Lemma subst_scoped x v e : scoped e -> lc_value v -> scoped (map_values (value_subst x v) e).
Proof. induction e; cbn; intuition auto using subst_lc_value. Qed.
Lemma recursive_unfold A B x body s w : scoped body -> lc_value s ->
 (steps (tapp (recursive_reader A B x body) s) (tret w) <->
  outputs s (map_values (value_subst x (recursive_reader A B x body)) body) w).
Proof.
  intros E S. pose proof (recursive_scope A B x body E) as F.
  pose proof (named_ret_run x (TArrow A B) _ _ (reader_scoped A body E) F) as R.
  rewrite substitute_reader in R. unfold recursive_reader at 1.
  rewrite (tie_run _ _ _ _ _ _ (named_scope x (TArrow A B) _ (LC_ret _ (reader_scoped A _ E))) S R).
  apply reader_exact; auto using subst_scoped.
Qed.
