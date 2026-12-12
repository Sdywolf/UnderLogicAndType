From ContextTyping Require Export IntegerChoices QuantifiedVC.
From ContextTyping Require Import PublicResultTyping ObservationTyping.
From ContextAlgebra Require Import ResourceInterfaceFacts.
From ContextTypeLanguage Require Import Syntax.
From Denotation Require Import Notation Context ResultSeparation.
From CoreLang Require Import IntegerExpressions Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith.
Import ListNotations QuantifiedVC.QuantifiedVC.

Lemma in_columns s t L : store_restrict s L = store_restrict t L ->
  forall x, In x (elements L) -> read_integer s x = read_integer t x.
Proof. intros E x I. apply (read_integer_agrees s t L E). apply elem_of_elements. now apply list_elem_of_In. Qed.
Lemma certified_choice_public Γ p X :
  context_typing_wf ∅ Γ (choice_term p) (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  valid (agreement (elements (lvars_fv X)) p) -> completed_nat_agreement Γ (choice_term p) X.
Proof.
  intros wf G S VC. split; [exact wf|]. intros m W. pose proof (choice_world_results _ _ _ wf G S m W) as run. split.
  - intros s v Hs V. apply (proj1 (run _ Hs _) ) in V. destruct (choice_is_integer _ _ _ V) as [z ->]. eexists; reflexivity.
  - intros s t u v Hs Ht K U V. apply (proj1 (run _ Hs _)) in U. apply (proj1 (run _ Ht _)) in V.
    destruct (choice_is_integer _ _ _ U) as [a ->]; destruct (choice_is_integer _ _ _ V) as [b ->].
    f_equal. exact (agreement_sound _ _ VC _ _ _ _ (in_columns _ _ _ K) U V).
Qed.
Lemma certified_choice_mix Γ p X :
  context_typing_wf ∅ Γ (choice_term p) (CTResultSep X (CTOver TNat qual_top)) ->
  integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  valid (mix [] p) -> completed_nat_separation Γ (choice_term p) X.
Proof.
  intros wf G S VC. split; [exact wf|]. intros m W. pose proof (choice_world_results _ _ _ wf G S m W) as run. split.
  - apply completed_separation_mix. intros a b u v [s [Hs [K U]]] [t [Ht [_ V]]].
    exists s; split; [exact Hs|]. split; [exact K|]. apply (proj2 (run _ Hs v)).
    apply (proj1 (run _ Hs _)) in U. apply (proj1 (run _ Ht _)) in V.
    destruct (choice_is_integer _ _ _ U) as [i ->]; destruct (choice_is_integer _ _ _ V) as [j ->].
    eapply (mix_sound _ _ VC); [intros ? []|exact U|exact V].
  - intros s v Hs V. apply (proj1 (run _ Hs _)) in V. destruct (choice_is_integer _ _ _ V) as [z ->]. eexists; reflexivity.
Qed.
Lemma certified_choice_fiber Γ p L X :
  context_typing_wf ∅ Γ (choice_term p) (CTDot L (CTResultSep X (CTOver TNat qual_top))) ->
  integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  valid (mix (elements (lvars_fv L)) p) -> completed_fiber_separation Γ (choice_term p) L X.
Proof.
  intros wf G S VC. split; [exact wf|]. intros m W key fiber F.
  pose proof (choice_world_results _ _ _ wf G S m W) as run.
  pose proof (res_fiber_from_projection_store_source m fiber (lvars_fv L) key) as member. split.
  - apply completed_separation_mix. intros a b u v [s [Hs [K U]]] [t [Ht [_ V]]].
    exists s; split; [exact Hs|]. split; [exact K|]. apply (proj2 (run _ (member _ F Hs) v)).
    apply (proj1 (run _ (member _ F Hs) _)) in U. apply (proj1 (run _ (member _ F Ht) _)) in V.
    destruct (choice_is_integer _ _ _ U) as [i ->]; destruct (choice_is_integer _ _ _ V) as [j ->].
    eapply (mix_sound _ _ VC); [apply in_columns; transitivity key; [|symmetry]; eapply res_fiber_from_projection_store_restrict_input; eauto|exact U|exact V].
  - intros s v Hs V. apply (proj1 (run _ (member _ F Hs) _)) in V. destruct (choice_is_integer _ _ _ V) as [z ->]. eexists; reflexivity.
Qed.
Ltac checked_certificate f := let c := constr:(_ : Certificate f) in exact c.
#[export] Hint Extern 1 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (let p := open_constr:(_ : integer_choice) in unify e (choice_term p);
   lazymatch eval hnf in T with
   | CTDot ?L (CTResultSep ?X _) =>
     apply verified_answer,CheckedCompletedFiber,(certified_choice_fiber G p L X)
   | CTDot ?X (CTPersist _) =>
     apply verified_answer,CheckedCompletedLow,(certified_choice_public G p X)
   | CTResultSep ?X _ => apply verified_answer,CheckedCompletedNat,(certified_choice_mix G p X)
   end; [integer_typing_wf|numeric_environment|choice_scope|lazymatch goal with |- valid ?f => checked_certificate f end]) : typeclass_instances.
