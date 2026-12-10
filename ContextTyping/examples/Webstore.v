From ContextTyping Require Import CompletedChecking ObservationTyping SymbolicResults TypingRegular PublicResultTyping.
From ContextTypingExamples Require Import FirstOrderNI.
From ContextTypeLanguage Require Import Syntax.
From ContextBasicDenotation Require Import TermEval.
From CoreLang Require Import Instantiation InstantiationProps BasicTypingProps Sugar.
From Stdlib Require Import ZArith.

Module Webstore.
Definition product_id := 1%positive.
Definition card_id := 2%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind product_id number) (CtxBind card_id number).

(** A two-cell store is a read function on the two valid addresses.
    True selects offset zero. Updating one address preserves the previous
    store for reads at the other address. *)
Definition allocate (initial : value) := vlam TBool (tret (value_shift 0 initial)).
Definition write (first : bool) (previous new : value) :=
  let read_old := tapp (value_shift 0 previous) (vbvar 0) in
  let read_new := tret (value_shift 0 new) in
  vlam TBool (if first then tmatch (vbvar 0) read_new read_old
             else tmatch (vbvar 0) read_old read_new).
Definition program :=
  tlete (tret (allocate (vconst (literal 0%Z))))
    (tlete (tret (write true (vbvar 0) (vfvar product_id)))
      (tlete (tret (write false (vbvar 0) (vfvar card_id)))
        (tapp (vbvar 0) (vconst (cbool true))))).
Definition target := CTDot {[LVFree product_id]} (CTPersist number).

Example direct_check : check_security_type CompletedExecutions environment program target = Verified.
Proof. reflexivity. Qed.
Theorem derivation : checked_judgment environment program CompletedExecutions target.
Proof. exact (check_security_type_sound _ _ _ _ direct_check). Qed.

Example wrong_public_input : check_security_type CompletedExecutions environment program
    (CTDot {[LVFree card_id]} (CTPersist number)) = Refuted.
Proof. reflexivity. Qed.

Theorem wrong_key_violates_NI : ~ completed_nat_agreement environment program {[LVFree card_id]}.
Proof. exact (refuted_agreement_is_false _ _ _ wrong_public_input). Qed.

(** Malformed keys cannot become a validated security verdict. *)
Example missing_public_input : check_security_type CompletedExecutions environment program
    (CTDot {[LVFree 3%positive]} (CTPersist number)) = Unknown.
Proof. reflexivity. Qed.

(** The source bridge is separate from checking. Both values and the heap
    addresses remain symbolic. The store may include additional columns. *)
Theorem observable_contents s (p cc : Z) w :
  closed_env s -> lc_env s -> s !! product_id = Some (vconst (literal p)) ->
  s !! card_id = Some (vconst (literal cc)) ->
  (tm_eval_in_store s program w <->
    exists o, image (Array.program 0%Z (p,cc)) o /\ w = vconst (literal o)).
Proof.
  intros HC HL Hp Hcc.
  assert (Hlc : lc_tm program).
  { pose proof derivation as C. inversion C; subst.
    match goal with H : completed_nat_agreement _ _ _ |- _ =>
      exact (context_typing_wf_lc_tm _ _ _ _ (proj1 H)) end. }
  rewrite (symbolic_input_result 64 program product_id s (vconst (literal p)) eq_refl
    Hlc HC HL Hp).
  unfold Array.program, Array.put. cbn [image]. split.
  - intros ->. exists p. auto.
  - intros [o [E ->]]. now subst o.
Qed.
Theorem allocated_heap_observations s (p cc : Z) w base (heap : gmap nat Z) :
  closed_env s -> lc_env s -> s !! product_id = Some (vconst (literal p)) ->
  s !! card_id = Some (vconst (literal cc)) ->
  heap !! base = None -> heap !! S base = None ->
  (tm_eval_in_store s program w <->
    exists o, (let allocated := <[S base := 0%Z]> (<[base := 0%Z]> heap) in
      (<[S base := cc]> (<[base := p]> allocated)) !! base = Some o) /\
      w = vconst (literal o)).
Proof.
  intros HC HL Hp Hcc fresh0 fresh1.
  rewrite (observable_contents _ _ _ _ HC HL Hp Hcc). split; intros [o [Ho Hw]]; exists o.
  - apply (Array.N4_array 0%Z base heap p cc o fresh0 fresh1) in Ho. tauto.
  - split; [apply (Array.N4_array 0%Z base heap p cc o fresh0 fresh1); auto|exact Hw].
Qed.

Example total_mode_result : check_security_type TotalCorrectness environment program target = Unknown.
Proof. reflexivity. Qed.
End Webstore.
