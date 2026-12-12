From ContextTyping Require Import SecurityChecker CompletedChecking SeparationWitness ObservationTyping.
From ContextTypingExamples Require Import SharedClosure.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import Sugar.
From Stdlib Require Import List.
Import ListNotations.

Module SharedMaskCheck.
Definition high := 1%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxBind high number.
Definition key : lvset := {[LVFree high]}.
Definition target := CTResultSep key number.

(** The outer coin allocates exactly one closure. Its second observation
    reads the same captured mask as its first observation. *)
Definition closure k := vlam TBool (tmatch (vbvar 0)
  (tlete (tprim op_eq0 (vfvar high))
    (tmatch (vbvar 0) (tret (SharedMask.bv (negb k))) (tret (SharedMask.bv k))))
  (tret (SharedMask.bv k))).
Definition program := tlete (coin (tret (closure true)) (tret (closure false)))
  (tlete (tapp (vbvar 0) (SharedMask.bv false))
    (tlete (tapp (vbvar 1) (SharedMask.bv true)) SharedMask.pair_body)).
Definition candidate reaching missing : SeparationHint environment program key :=
  {| schedule_candidate := Some {| varied_input := high; reaching_code := reaching;
       missing_code := missing; reaching_schedule := [true]; missing_schedule := [true] |} |}.
#[local] Instance different_inputs : SeparationHint environment program key := candidate 1 0.
Example two_reads_refuted : SecurityChecker.verdict CompletedExecutions environment program target = Refuted.
Proof. reflexivity. Qed.
Example same_input_rejected : @find_separation_witness 256 environment program key _ _ (candidate 1 1) = None.
Proof. vm_compute. reflexivity. Qed.
End SharedMaskCheck.
