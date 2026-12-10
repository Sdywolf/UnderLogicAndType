From CoreLang Require Import Syntax Sugar NatIteration BranchSteps LocallyNamelessProps OperationalProps BasicTypingProps ErasedInference.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List.
Import ListNotations.

(** An indexable private list. Each cons inspects the index at runtime and
    either returns its head or applies the tail to the predecessor. *)
Definition nil_reader := vlam TNat (tret (vnat 0)).
Definition cons_reader head tail := vlam TNat
  (tlete (tprim op_eq0 (vbvar 0)) (tmatch (vbvar 0) (tret (vnat head))
    (tlete (tprim op_minus1 (vbvar 1)) (tapp tail (vbvar 0))))).
Fixpoint list_reader xs :=
  match xs with [] => nil_reader | x :: tail => cons_reader x (list_reader tail) end.

Lemma cons_reader_lc x tail : lc_value tail -> lc_value (cons_reader x tail).
Proof.
  intro L. unfold cons_reader.
  repeat first [assumption | apply LC_lam with (L := ∅) | apply LC_lete with (L := ∅) |
    apply LC_match | apply LC_ret | apply LC_app | apply LC_op | apply LC_fvar | apply LC_const |
    progress intros | progress cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value] |
    progress rewrite (open_rec_lc_value _ L)].
Qed.
Lemma list_reader_lc xs : lc_value (list_reader xs).
Proof. induction xs as [|x xs IH]; [apply LC_lam with (L:=∅); repeat constructor|now apply cons_reader_lc]. Qed.
Lemma list_reader_closed xs : fv_value (list_reader xs) = ∅.
Proof. induction xs; cbn [list_reader nil_reader cons_reader fv_tm fv_value]; set_solver. Qed.

Lemma read_list xs i : runs_to (tapp (list_reader xs) (vnat i)) (vnat (nth i xs 0)).
Proof.
  induction xs as [|x xs IH] in i |- *.
  - assert (edge : advance 1 (tapp (list_reader []) (vnat i)) = Some (tret (vnat 0))) by reflexivity.
    intro w. rewrite (proj2 (advance_exact _ _ _ edge (LC_app _ _ (list_reader_lc []) (LC_const _))) w).
    destruct i; apply ret_runs_to, LC_const.
  - set (f := list_reader xs). assert (L : lc_value f) by apply list_reader_lc.
    assert (scoped : lc_tm (tapp (cons_reader x f) (vnat i))) by (apply LC_app; [now apply cons_reader_lc|constructor]).
    change (runs_to (tapp (cons_reader x f) (vnat i)) (vnat (nth i (x :: xs) 0))).
    destruct i as [|i].
    + assert (edge : advance 4 (tapp (cons_reader x f) (vnat 0)) = Some (tret (vnat x))).
      { cbn [advance successors cons_reader open_tm open_value under_let option_map primitive_steps vnat].
        repeat rewrite (open_rec_lc_value _ L). reflexivity. }
      intro w. rewrite (proj2 (advance_exact _ _ _ edge scoped) w). apply ret_runs_to, LC_const.
    + assert (edge : advance 6 (tapp (cons_reader x f) (vnat (S i))) = Some (tapp f (vnat i))).
      { repeat first [progress cbn [advance successors cons_reader open_tm open_value under_let option_map primitive_steps vnat Nat.eqb Nat.pred]
          | progress rewrite (open_rec_lc_value _ L) | progress rewrite decide_True by reflexivity
          | progress rewrite decide_False by discriminate]. reflexivity. }
      intro w. rewrite (proj2 (advance_exact _ _ _ edge scoped) w). apply IH.
Qed.
