From ContextTyping Require Export IntegerChecking.
From ContextTyping Require Import BranchCoverage.
From ContextTypeLanguage Require Import Syntax.
From ContextQualifier Require Import SupportPadding.
From ContextStore Require Import StoreInterface.
From CoreLang Require Import NatIteration IntegerOperations IntegerExpressions Instantiation InstantiationProps Sugar.
From Denotation Require Import Context Notation ResultSeparation.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith.
Import ListNotations.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** Over and Under on the same row. The equivalence is pointwise
    even when other columns of the world are correlated. *)
Theorem precise_row_iff Γ e q :
  completed_nat_precise Γ e q ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ ->
  forall s, (m : WorldT) s -> forall v row, result_row_agrees q row s v ->
    (tm_eval_in_store s e v <-> qual_prop q row).
Proof.
  intros [_ [r [[inside desc] runs]]] m H s S v row A.
  rewrite (runs m H s S v). symmetry. apply desc, (A (LVBound 0) inside).
Qed.

Theorem precise_implies_separation Γ e q X :
  completed_nat_precise Γ e q ->
  context_typing_wf ∅ Γ e (CTResultSep X (CTOver TNat qual_top)) ->
  completed_nat_separation Γ e X.
Proof.
  intros [_ [r [_ runs]]] wf. split; [exact wf|]. intros m H. split.
  - apply completed_separation_mix. intros a b u v [s [Hs [Ha _]]] [t [Ht [_ Hv]]].
    exists s. split; [exact Hs|]. split; [exact Ha|].
    apply (proj2 (runs m H s Hs v)), (proj1 (runs m H t Ht v)), Hv.
  - intros s v Hs Hv. destruct (proj1 (runs m H s Hs v) Hv) as [n [_ E]]. now exists n.
Qed.

Lemma output_describes r : describes_range (output_qual (inferred_range r)) r.
Proof.
  split; [apply elem_of_singleton; reflexivity|]. intros row v E.
  change ((exists c, inferred_range r c /\ lso_store row !! LVBound 0 = Some (vconst c)) <-> range_member r v).
  split.
  - intros [[|b|n] [P H]]; try contradiction. exists n; split; [exact P|apply (inj Some); rewrite <- E; exact H].
  - intros [n [P ->]]. exists (cnat n); split; [exact P|exact E].
Qed.
(** Explicit disjunctions of output equalities can also describe a
    range. The checker reconstructs the range from the predicate. *)
Definition names_range (P : constant -> Prop) r := forall c, P c <-> inferred_range r c.
Lemma names_one n : names_range (fun c => c = cnat n) (listed [n]).
Proof. intros [|b|k]; cbn; intuition congruence. Qed.
Lemma names_union P Q r s : names_range P r -> names_range Q s ->
  names_range (fun c => P c \/ Q c) (ContextSynthesis.combine r s).
Proof.
  intros A B c. rewrite (A c), (B c). destruct c; cbn; try tauto.
  symmetry. apply contains_combine.
Qed.
Lemma predicate_describes P r : names_range P r -> describes_range (output_qual P) r.
Proof.
  unfold names_range. intro E. split; [apply elem_of_singleton; reflexivity|]. intros row v H.
  change ((exists c, P c /\ lso_store row !! LVBound 0 = Some (vconst c)) <-> range_member r v).
  setoid_rewrite E. exact (proj2 (output_describes r) row v H).
Qed.
Lemma pad_describes X q r : describes_range q r -> describes_range (qual_pad X q) r.
Proof.
  intros [inside exact_range]. split; [rewrite qual_pad_vars; set_solver|].
  intros row v E. apply exact_range.
  destruct row as [m Hd]. change ((storeA_restrict m (qual_vars q) : gmap logic_var value) !! LVBound 0 = Some v).
  now apply storeA_restrict_lookup_some_2.
Qed.
Lemma open_describes k x q r :
  describes_range q r -> describes_range (qual_open_atom (S k) x q) r.
Proof.
  destruct q as [D P]. intros [inside exact_range]. split.
  - change (logic_var_open (S k) x (LVBound 0) ∈ lvars_open (S k) x D).
    now rewrite lvars_open_elem_open.
  - intros row v E. apply exact_range.
    change ((storeA_swap (LVBound (S k)) (LVFree x) (lso_store row) : gmap logic_var value) !! LVBound 0 = Some v).
    etransitivity; [apply storeA_swap_lookup_inv|exact E].
Qed.

(** A guard certificate establishes a completion on every input.
    Recognising equal branch ranges alone would be unsound for Under. *)
Definition boolean_guard D e := forall σ ρ, closed_env σ -> represents_integers D σ ρ ->
  exists b, runs_to (msubst σ e) (bool_value b).
Lemma guard_literal D b : boolean_guard D (tret (bool_value b)).
Proof.
  intros σ ρ C R. exists b. rewrite msubst_fresh by set_solver. apply ret_runs_to; constructor.
Qed.
Lemma guard_comparison D x y : x ∈ D -> y ∈ D ->
  boolean_guard D (less_integer (vfvar x) (vfvar y)).
Proof.
  intros X Y σ ρ C R. rewrite instantiate_less_integer,
    (msubst_fvar_lookup_closed _ _ _ C (R x X)), (msubst_fvar_lookup_closed _ _ _ C (R y Y)).
  eexists. apply less_integer_run.
Qed.
Lemma guard_if D g p q : boolean_guard D g -> boolean_guard D p -> boolean_guard D q ->
  boolean_guard D (if_term g p q).
Proof.
  intros G P Q σ ρ C R. rewrite instantiate_if_term.
  destruct (G σ ρ C R) as [b B], (P σ ρ C R) as [x X], (Q σ ρ C R) as [y Y].
  exists (match b with true => x | false => y end). pose proof (if_term_runs _ _ _ _ _ _ B X Y) as run.
  destruct b; exact run.
Qed.

Definition exact_per_input D e r :=
  forall σ ρ, closed_env σ -> represents_integers D σ ρ ->
    lc_tm (msubst σ e) /\ forall v, steps (msubst σ e) (tret v) <-> range_member r v.
Lemma exact_numeric D e r u : checked_numeric e = Some u ->
  included (outputs u) r = true -> included r (outputs u) = true -> exact_per_input D e r.
Proof.
  intros syntax up down σ ρ C R. rewrite <- (checked_numeric_inv _ _ syntax).
  rewrite msubst_fresh by (change (dom σ ∩ fv_tm (term u) = ∅); rewrite (basic_typing_closed_tm _ _ (numeric_basic u ∅)); set_solver).
  split; [apply numeric_lc|]. intro v. rewrite outputs_exact.
  split; intros [n [H ->]]; exists n; split; try reflexivity; eapply included_sound; eassumption.
Qed.
Lemma exact_if D g p q r : boolean_guard D g ->
  exact_per_input D p r -> exact_per_input D q r -> exact_per_input D (if_term g p q) r.
Proof.
  intros G P Q σ ρ C R. rewrite instantiate_if_term.
  destruct (G σ ρ C R) as [b run], (P σ ρ C R) as [Lp Ep], (Q σ ρ C R) as [Lq Eq].
  assert (body : body_tm (tmatch (vbvar 0) (msubst σ p) (msubst σ q))) by now apply coin_body.
  split; [apply lc_lete_iff_body; split; [exact (runs_scoped _ _ run)|exact body]|].
  intro v. unfold if_term. rewrite reduction_lete_iff by exact body.
  assert (path : steps (open_tm 0 (bool_value b) (tmatch (vbvar 0) (msubst σ p) (msubst σ q))) (tret v)
    <-> range_member r v).
  { cbn [open_tm open_value]. rewrite !open_rec_lc_tm by assumption.
    destruct b; [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff]; auto. }
  split.
  - intros [u [U V]]. apply run in U. subst u. now apply path.
  - intro V. exists (bool_value b); split; [apply run; reflexivity|now apply path].
Qed.
Lemma precise_from_coverage Γ e q r :
  context_typing_wf ∅ Γ e (precise_ty TNat q) ->
  integer_env (ctx_erasure_under ∅ Γ) -> describes_range q r ->
  exact_per_input (dom (ctx_erasure_under ∅ Γ)) e r ->
  completed_nat_precise Γ e q.
Proof.
  intros wf G Q exact_rows. split; [exact wf|]. exists r. split; [exact Q|].
  apply (lift_integer_rows Γ e _ (fun _ v => range_member r v) wf G).
  intros σ ρ D C L R. exact (proj2 (exact_rows σ ρ C R)).
Qed.

Ltac prove_guard :=
  first [apply guard_literal
        |apply guard_comparison; apply (bool_decide_unpack _); vm_compute; reflexivity
        |apply guard_if; prove_guard].
Ltac prove_exact_rows :=
  first [eapply exact_numeric; [reflexivity|reflexivity|reflexivity]
        |apply exact_if; [prove_guard|prove_exact_rows|prove_exact_rows]].
Ltac prove_named_range :=
  lazymatch goal with
  | |- names_range (fun c => @?P c \/ @?Q c) _ => eapply (names_union P Q); prove_named_range
  | _ => apply names_one
  end.
Ltac prove_range :=
  first [apply output_describes|apply pad_describes; prove_range|apply open_describes; prove_range
        |apply predicate_describes; prove_named_range].
Ltac check_precise_target G e T :=
  lazymatch eval hnf in T with
  | CTInter ?upperT ?lowerT =>
    lazymatch eval hnf in upperT with CTOver TNat ?q =>
      apply verified_answer,CheckedCompletedPrecise;
      eapply (precise_from_coverage G e q);
      [integer_typing_wf|numeric_environment|prove_range|prove_exact_rows]
    end
  end.
#[export] Hint Extern 1 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (check_precise_target G e T) : typeclass_instances.
