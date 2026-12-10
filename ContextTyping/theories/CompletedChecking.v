From ContextTyping Require Export ProgramInference.
From ContextTyping Require Import BranchCoverage SymbolicResults PublicResultTyping.
From Denotation Require Import Notation ResultSeparation TypeEquivTermBase Context.
From ContextAlgebra Require Import ResultSeparation.
From CoreLang Require Import BasicTypingProps.
From ContextBase Require Import BaseTactics.

(** The first completed-execution rule covers nat-valued Over and native
    Result Separation. It quantifies over the completed input keys. There
    is no Under or must-termination conclusion. *)
Definition completed_nat_separation Γ e X :=
  context_typing_wf ∅ Γ e (CTResultSep X (CTOver TNat qual_top)) /\
  forall m : WfWorldT, m ⊨ ctx_denote_under ∅ Γ ->
    completed_result_separation m (lvars_fv X) e /\
    forall s v, (m : WorldT) s -> tm_eval_in_store s e v -> exists n, v = vconst (cnat n).

Lemma checked_coverage_separates Γ e X r :
  context_typing_wf ∅ Γ e (CTResultSep X (CTOver TNat qual_top)) ->
  infer_coverage e = Some r -> completed_nat_separation Γ e X.
Proof.
  intros Hwf E. destruct (infer_coverage_sound _ _ E) as [n C].
  pose proof (covers_store_results _ _ _ C) as results.
  split; [exact Hwf|]. intros m Hctx. split.
  - apply completed_separation_mix. intros a b u v [s [Hs [Ha Hu]]] [t [_ [_ Hv]]].
    exists s. split; [exact Hs|]. split; [exact Ha|].
    apply (proj2 (results s u Hu v)), (proj1 (results t v Hv v)), Hv.
  - intros s v _ Hv. destruct (proj1 (results s v Hv v) Hv) as [k [_ Ekv]]. now exists k.
Qed.

Local Remove Hints store_lookup store_insert store_singleton store_empty : typeclass_instances.

Lemma lookup_under_fresh_binder (G : gmap atom ty) i A j T :
  i ∉ dom G -> G !! j = Some T -> (<[i := A]> G) !! j = Some T.
Proof.
  intros fresh found. rewrite lookup_insert_ne; [exact found|].
  intro E; subst. apply fresh, elem_of_dom. eauto.
Qed.

Ltac lookup_basic :=
  first [apply lookup_insert_eq | apply lookup_singleton_eq |
    eapply lookup_under_fresh_binder; [assumption | lookup_basic] | reflexivity].

Ltac basic_derivation :=
  cbn [open_tm open_value]; lazymatch goal with
  | |- tm_has_type ?G ?e ?T =>
    let h := eval hnf in e in change (tm_has_type G h T);
    first [lazymatch eval hnf in (checked_numeric h) with Some ?u => exact (numeric_basic u G) end |
      lazymatch h with
      | tret _ => apply TT_Ret; basic_derivation
      | tprim _ _ => eapply TT_Op; [reflexivity|basic_derivation]
      | tapp _ _ => eapply TT_App; basic_derivation
      | tmatch _ _ _ => apply TT_Match; basic_derivation
      | tlete _ _ => let names := constr:(dom G : aset) in eapply TT_Let with (L := names);
          [basic_derivation|let x := fresh "arg" in let Hx := fresh "fresh_arg" in intros x Hx; basic_derivation]
      end]
  | |- value_has_type ?G ?v ?T =>
    let w := eval hnf in v in change (value_has_type G w T);
    lazymatch w with
    | vfvar _ => apply VT_FVar; first [lookup_basic | shelve]
    | vlam ?A ?body =>
        let names := constr:(dom G : aset) in eapply VT_Lam with (L := names);
        let x := fresh "arg" in let Hx := fresh "fresh_arg" in intros x Hx; basic_derivation
    | vconst ?c => exact (VT_Const G c)
    end
  end.

Class ErasedCheck (Γ : ctx) (e : tm) (T : ty) := {
  erased_ok : bool;
  erased_proof : erased_ok = true -> tm_has_type (erase_ctx Γ) e T
}.
#[export] Hint Extern 1 (ErasedCheck ?G ?e ?T) =>
  (refine {| erased_ok := true |}; intros _;
    let env := eval cbn [erase_ctx erase_ty] in (erase_ctx G) in
    change (tm_has_type env e T); solve [unshelve basic_derivation; first [typeclasses eauto | lookup_basic]]) : typeclass_instances.
#[export] Instance unknown_erasure G e T : ErasedCheck G e T | 100 :=
  {| erased_ok := false; erased_proof := fun E => ltac:(discriminate) |}.

(** This decision certifies a completed-observation property. A successful
    answer supplies no execution witness. *)
Definition check_completed_nat Γ e X `{ErasedCheck Γ e (TBase TNat)} : bool :=
  match context_wf_dec ∅ Γ with
  | right _ => false
  | left _ => match type_wf_dec 0 (dom (erase_ctx Γ)) (CTResultSep X (CTOver TNat qual_top)) with
    | right _ => false
    | left _ => match infer_coverage e with Some _ => @erased_ok Γ e (TBase TNat) H | None => false end
    end
  end.

Theorem check_completed_nat_sound Γ e X `{ErasedCheck Γ e (TBase TNat)} :
  check_completed_nat Γ e X = true -> completed_nat_separation Γ e X.
Proof.
  unfold check_completed_nat. destruct context_wf_dec as [HΓ|]; [|discriminate].
  destruct type_wf_dec as [HW|]; [|discriminate]. destruct (infer_coverage e) as [r|] eqn:E; [|discriminate].
  intro Hb. eapply checked_coverage_separates; [|exact E].
  split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [exact HW|exact (erased_proof Hb)].
Qed.

Definition check_public_result fuel Γ e X `{ErasedCheck Γ e (TBase TNat)} : bool :=
  match context_wf_dec ∅ Γ,
        type_wf_dec 0 (dom (erase_ctx Γ)) (CTDot X (CTPersist (CTOver TNat qual_top))),
        symbolic_result fuel e with
  | left _, left _, Some (vfvar x) =>
    match decide (erase_ctx Γ !! x = Some (TBase TNat)), decide (x ∈ lvars_fv X) with
    | left _, left _ => @erased_ok Γ e (TBase TNat) H
    | _, _ => false
    end
  | _, _, _ => false
  end.

Theorem check_public_result_sound fuel Γ e X `{ErasedCheck Γ e (TBase TNat)} :
  check_public_result fuel Γ e X = true -> completed_nat_agreement Γ e X.
Proof.
  unfold check_public_result. destruct context_wf_dec as [HΓ|]; [|discriminate].
  destruct type_wf_dec as [HW|]; [|discriminate].
  destruct (symbolic_result fuel e) as [[c|i|x|t b|t f]|] eqn:E; try discriminate.
  destruct decide as [Hlookup|]; [|discriminate]. destruct decide as [HX|]; [|discriminate].
  intros Hb. eapply symbolic_public_agreement; [|exact Hlookup|exact HX|exact E].
  split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [exact HW|exact (erased_proof Hb)].
Qed.

Inductive checking_mode := TotalCorrectness | CompletedExecutions.
Inductive checked_judgment Γ e : checking_mode -> context_ty -> Prop :=
| CheckedTotal T : has_context_type concrete_Φ ∅ Γ e T ->
    checked_judgment Γ e TotalCorrectness T
| CheckedCompletedNat X : completed_nat_separation Γ e X ->
    checked_judgment Γ e CompletedExecutions (CTResultSep X (CTOver TNat qual_top))
| CheckedCompletedLow X : completed_nat_agreement Γ e X ->
    checked_judgment Γ e CompletedExecutions (CTDot X (CTPersist (CTOver TNat qual_top))).

Inductive verification_status := Verified | Unknown.

Class ModeChecking (mode : checking_mode) (Γ : ctx) (e : tm) (T : context_ty) := {
  check_mode_status : verification_status;
  check_mode_evidence : check_mode_status = Verified -> checked_judgment Γ e mode T
}.

#[export] Instance total_mode_check Γ e T `{Checking Γ e T} : ModeChecking TotalCorrectness Γ e T.
Proof.
  destruct (check_context_type Γ e T) eqn:E.
  - refine {| check_mode_status := Verified |}. intros _. constructor.
    exact (check_context_type_sound _ _ _ E).
  - refine {| check_mode_status := Unknown |}. discriminate.
Defined.

#[export] Instance completed_mode_check Γ e X `{ErasedCheck Γ e (TBase TNat)} :
  ModeChecking CompletedExecutions Γ e (CTResultSep X (CTOver TNat qual_top)).
Proof.
  destruct (check_completed_nat Γ e X) eqn:E.
  - refine {| check_mode_status := Verified |}. intros _. constructor. exact (@check_completed_nat_sound Γ e X H E).
  - refine {| check_mode_status := Unknown |}. discriminate.
Defined.

#[export] Instance completed_public_check Γ e X `{ErasedCheck Γ e (TBase TNat)} :
  ModeChecking CompletedExecutions Γ e (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof.
  destruct (check_public_result 64 Γ e X) eqn:E.
  - refine {| check_mode_status := Verified |}. intros _. constructor.
    exact (@check_public_result_sound 64 Γ e X H E).
  - refine {| check_mode_status := Unknown |}. discriminate.
Defined.

#[export] Instance unsupported_completed_target Γ e T : ModeChecking CompletedExecutions Γ e T | 100 :=
  {| check_mode_status := Unknown; check_mode_evidence := fun H => ltac:(discriminate) |}.
Definition check_security_type mode Γ e T `{ModeChecking mode Γ e T} := check_mode_status.
Theorem check_security_type_sound mode Γ e T `{ModeChecking mode Γ e T} :
  check_security_type mode Γ e T = Verified -> checked_judgment Γ e mode T.
Proof. apply check_mode_evidence. Qed.
