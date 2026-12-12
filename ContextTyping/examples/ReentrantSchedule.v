From ContextTypeLanguage Require Import Syntax.
From ContextTyping Require Import CompletedChecking SeparationWitness NumericInputWorld ObservationTyping.
From ContextTypingExamples Require Import HigherOrderNI.
From CoreLang Require Import BranchSteps ErasedInference Sugar BasicTypingProps Instantiation InstantiationProps.
From ContextBasicDenotation Require Import TermEval.
From Stdlib Require Import ZArith List.
Import ListNotations.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Module ReentrantSchedule.
Definition secret := 1%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxBind secret number.
Definition key : lvset := {[LVFree secret]}.
Definition target := CTResultSep key number.

Definition bind x a b := tlete a (close_tm x 0 b).
Definition lam x A b := vlam A (close_tm x 0 b).
Definition state := TBase TNat.
Definition callback := TArrow state state.
Definition hook := TArrow state (TArrow callback state).
Definition read_cell := lam 2%positive state (tret (vfvar 2%positive)).
Definition write_cell := lam 2%positive state (tret (lam 3%positive state (tret (vfvar 3%positive)))).
Definition write old new := tapp_tm (tapp write_cell old) new.

(** At a suspension point the scheduler either lets the parent read the
    shared store now, or resumes the child with exactly that store. *)
Definition schedule (parent_running : bool) :=
  let s := 4%positive in let k := 5%positive in let bit := 6%positive in
  lam s state (tret (lam k callback
    (if parent_running then tapp (vfvar k) (vfvar s)
     else bind bit (tprim op_boolGen (vconst cunit))
       (tmatch (vfvar bit) (tapp read_cell (vfvar s)) (tapp (vfvar k) (vfvar s)))))).
Definition pause h s k := tapp_tm (tapp h s) k.

(** One closure captures v. Both callers execute the same two writes,
    their callback and a read. The hook only exposes scheduling points. *)
Definition awk :=
  let v := 7%positive in let yield := 8%positive in let f := 9%positive in
  let initial := 10%positive in let s1 := 11%positive in let s2 := 12%positive in
  let s3 := 13%positive in let s4 := 14%positive in let s5 := 15%positive in
  lam v state (tret (lam yield hook (tret (lam f callback (tret (lam initial state
    (bind s1 (write (vfvar initial) (vfvar v))
      (pause (vfvar yield) (vfvar s1) (lam s2 state
        (bind s3 (write (vfvar s2) (vconst (literal 1%Z)))
          (pause (vfvar yield) (vfvar s3) (lam s4 state
            (bind s5 (tapp (vfvar f) (vfvar s4)) (tapp read_cell (vfvar s5))))))))))))))).
Definition call a yielding f s := tapp_tm (tapp_tm (tapp a yielding) f) s.
Definition program :=
  let a := 16%positive in let s := 17%positive in let bit := 18%positive in
  let fork_child := lam s state (bind bit (tprim op_boolGen (vconst cunit))
    (tmatch (vfvar bit) (tapp read_cell (vfvar s))
      (call (vfvar a) (schedule false) read_cell (vfvar s)))) in
  bind a (tapp awk (vfvar secret))
    (call (vfvar a) (schedule true) fork_child (vfvar secret)).

#[local] Instance witness_hint : SeparationHint environment program key :=
  {| schedule_candidate := Some {| varied_input := secret;
       missing_code := encode_nat 2%Z; reaching_code := encode_nat 0%Z;
       missing_schedule := [true]; reaching_schedule := [false; true] |} |}.

Example open_program_refuted : check_security_type CompletedExecutions environment program target = Refuted.
Proof. vm_compute. reflexivity. Qed.
Theorem missing_match : ~ completed_nat_separation environment program key.
Proof. exact (refuted_separation_is_false _ _ _ open_program_refuted). Qed.
Example total_mode_result : check_security_type TotalCorrectness environment program target = Refuted.
Proof. vm_compute. reflexivity. Qed.

Definition input (n : nat) : gmap atom value := {[secret := vnat n]}.
Lemma input_numeric h : numeric_store (input h).
Proof. intros x v E. change (({[secret := vnat h]} : gmap atom value) !! x = Some v) in E.
  apply (proj1 (lookup_singleton_Some secret x (vnat h) v)) in E as [_ Ev]. subst v. exists h; reflexivity. Qed.
Lemma program_scoped : lc_tm program.
Proof.
  apply (basic_typing_regular_tm (erase_ctx environment) _ (TBase TNat)), (proj2 (erased_inference_sound 128)).
  vm_compute. reflexivity.
Qed.

Lemma parent_observations h w : tm_eval_in_store (input h) program w <->
  w = vconst (literal 1%Z) \/ w = vnat h.
Proof.
  rewrite (instanced_steps _ _ _ (input_numeric h)).
  set (e := msubst (input h) program).
  assert (Hlc : lc_tm e).
  { apply msubst_lc; [exact (proj2 (numeric_store_closed _ (input_numeric h)))|exact program_scoped]. }
  split.
  - apply (terminal_condition_sound 256 e (fun v => v = vconst (literal 1%Z) \/ v = vnat h)).
    unfold e. vm_compute. intuition.
  - intros [-> | ->].
    + apply (replay_schedule_sound 256 [true] _ _ Hlc). vm_compute. reflexivity.
    + apply (replay_schedule_sound 256 [false;true] _ _ Hlc). vm_compute. reflexivity.
Qed.

(** Source prefixes retain the two ordered writes to the same cell. A
    parent read may take place at any prefix of the child's execution. *)
Theorem source_schedules (h : Z) w :
  tm_eval_in_store (input (encode_nat h)) program w <->
  exists o, Reentry.parent_read h o /\ w = vconst (literal o).
Proof.
  rewrite parent_observations. split.
  - intros [-> | ->]; [exists 1%Z|exists h]; split; try reflexivity;
      apply Reentry.H7_schedule; cbn [Reentry.program image]; auto.
  - intros [o [Ho ->]]. apply Reentry.H7_schedule in Ho.
    change (1%Z = o \/ h = o) in Ho. destruct Ho as [<- | <-]; auto.
Qed.

Example inspect_missing_output :
  match find_separation_witness 256 environment program key with
  | Some W => missing_at _ _ _ W = input (encode_nat 2%Z) /\
              reached_at _ _ _ W = input (encode_nat 0%Z) /\
              unmatched_observation _ _ _ W = vconst (literal 0%Z)
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
(** A proposed common output, or an incomplete reaching schedule, cannot
    certify a missing match. Neither failed attempt refutes the property. *)
Definition candidate_with bits : SeparationHint environment program key :=
  {| schedule_candidate := Some {| varied_input := secret; missing_code := encode_nat 2%Z;
     reaching_code := encode_nat 0%Z; missing_schedule := [true]; reaching_schedule := bits |} |}.
Example common_output_rejected :
  @find_separation_witness 256 environment program key _ _ (candidate_with [true]) = None.
Proof. vm_compute. reflexivity. Qed.
Example incomplete_schedule_rejected :
  @find_separation_witness 256 environment program key _ _ (candidate_with []) = None.
Proof. vm_compute. reflexivity. Qed.
End ReentrantSchedule.
