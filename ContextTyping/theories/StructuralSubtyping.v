From ContextTyping Require Import Typing TypingRegular ProgramInference ResultSeparationTyping DotTyping.
From Denotation Require Import Notation Context IndexedTypeLaws TypeDenote TypeDenoteRegular TypeEquivCore TypePersistArrow.
From ContextBasicDenotation Require Import BasicTypingFormula StoreTyping.
From ContextLogic Require Import FormulaSemantics FormulaConnectives.
From ContextTypeLanguage Require Import Syntax WF.
From ContextBase Require Import BaseTactics.

(** Above the syntax depth the denotation no longer changes. Under binders
    the recursions operate on shifted types, which preserve their depth. *)
Lemma denote_saturated gas : forall T Σ e n, cty_depth T <= gas -> gas <= n ->
  ty_denote_gas gas Σ T e = ty_denote_gas n Σ T e.
Proof.
  induction gas as [|g IH]; intros T Σ e n D N.
  - destruct T; cbn [cty_depth] in D; lia.
  - destruct n as [|n]; [lia|]. destruct T; cbn [cty_depth] in D; cbn [ty_denote_gas]; try reflexivity.
    all: try destruct op; cbn [ty_denote_gas]; repeat rewrite (IH _ _ _ n) by (rewrite ?cty_shift_preserves_depth; lia); reflexivity.
Qed.
Definition pointwise_sub Γ A B := forall e, tm_has_type (erase_ctx Γ) e (erase_ty A) ->
  forall m : WfWorldT, m ⊨ ctx_denote_under ∅ Γ -> m ⊨ ty_denote (erase_ctx Γ) A e -> m ⊨ ty_denote (erase_ctx Γ) B e.
Lemma pointwise_subtype Γ A B : wf_ctx_under ∅ Γ -> wf_context_ty Γ A -> wf_context_ty Γ B ->
  erase_ty A = erase_ty B -> pointwise_sub Γ A B -> sub_type_under ∅ Γ A B.
Proof.
  intros wf a b eq sub. split; [exact wf|]. split; [exact a|]. split; [exact b|]. split; [exact eq|].
  intros e He m W. pose proof (basic_world_formula_atom_env_dom_subset _ _ (ctx_denote_under_basic_world ∅ Γ m W)) as Hdom.
  assert (within : dom (erase_ctx Γ) ⊆ world_dom (m : WorldT)) by (etransitivity; [apply ctx_erasure_under_erase_ctx_dom_subset|exact Hdom]).
  pose proof (basic_typing_contains_fv_tm _ _ _ He). pose proof (wf_context_ty_at_fv_subset _ _ _ a).
  pose proof (wf_context_ty_at_fv_subset _ _ _ b). apply res_models_impl_intro_scoped.
  1,2: unfold formula_scoped_in_world,ty_denote; etransitivity; [apply ty_denote_gas_fv_subset|set_solver].
  exact (sub e He m W).
Qed.
Lemma subtype_pointwise Γ A B : sub_type_under ∅ Γ A B -> pointwise_sub Γ A B.
Proof. intros [_ [_ [_ [_ H]]]] e He m W Aok. eapply res_models_impl_elim; [exact (H e He m W)|exact Aok]. Qed.
Lemma inter_components Δ A B e m : m ⊨ ty_denote Δ (CTInter A B) e ->
  m ⊨ ty_denote Δ A e /\ m ⊨ ty_denote Δ B e.
Proof.
  unfold ty_denote. cbn [cty_depth ty_denote_gas]. rewrite !res_models_and_iff. intros [_ [L R]]. split.
  - rewrite (denote_saturated (cty_depth A) A _ _ (Nat.max (cty_depth A) (cty_depth B))) by lia; exact L.
  - rewrite (denote_saturated (cty_depth B) B _ _ (Nat.max (cty_depth A) (cty_depth B))) by lia; exact R.
Qed.
Lemma subtype_inter_left Γ A B : wf_ctx_under ∅ Γ -> wf_context_ty Γ (CTInter A B) -> sub_type_under ∅ Γ (CTInter A B) A.
Proof. intros wf T. apply pointwise_subtype; [exact wf|exact T|exact (proj1 T)|reflexivity|].
  intros e He m W R; exact (proj1 (inter_components _ _ _ _ _ R)). Qed.
Lemma subtype_inter_right Γ A B : wf_ctx_under ∅ Γ -> wf_context_ty Γ (CTInter A B) -> sub_type_under ∅ Γ (CTInter A B) B.
Proof. intros wf T. apply pointwise_subtype; [exact wf|exact T|exact (proj1 (proj2 T))|exact (proj2 (proj2 T))|].
  intros e He m W R; exact (proj2 (inter_components _ _ _ _ _ R)). Qed.
Lemma subtype_arrow_domain Γ b q R : wf_ctx_under ∅ Γ -> wf_context_ty Γ (CTArrow (CTOver b q) R) ->
  sub_type_under ∅ Γ (CTArrow (CTOver b q) R) (CTArrow (CTPersist (CTOver b q)) R).
Proof.
  intros G wf. apply pointwise_subtype; [exact G|exact wf|exact wf|reflexivity|].
  intros e He m W H. apply ty_denote_arrow_over_arg_to_persist_over_arg; [| | |exact H].
  - intros k K. rewrite atom_store_to_lvar_store_dom in K. apply elem_of_map in K as [x [-> inside]]. exact I.
  - exact (wf_context_ty_at_lc 0 (dom (erase_ctx Γ)) (CTOver b q) (proj1 wf)).
  - exact (wf_context_ty_at_lc 1 (dom (erase_ctx Γ)) R (proj2 wf)).
Qed.
Class SubtypeCertificate (Γ : ctx) (A B : context_ty) := subtype_proof : sub_type_under ∅ Γ A B.
Lemma subsume_checked Γ e A B : has_context_type concrete_Φ ∅ Γ e A ->
  sub_type_under ∅ Γ A B -> has_context_type concrete_Φ ∅ Γ e B.
Proof.
  intros typed sub. eapply CT_Sub; [|exact typed|exact sub].
  destruct (typing_wf_under _ _ _ _ _ typed) as [wf [_ erased]].
  destruct sub as [_ [_ [well [eq _]]]]. split; [exact wf|]. split; [exact well|now rewrite <- eq].
Qed.
Ltac wf_native := first [unfold wf_ctx_under; rewrite dom_empty_L; apply ctx_wf_checked; vm_compute; reflexivity|
  apply (@bool_decide_unpack _ (type_wf_dec 0 _ _)); vm_compute; reflexivity].
#[export] Hint Extern 1 (SubtypeCertificate ?G ?A ?B) =>
  (let lhs := eval hnf in A in let rhs := eval hnf in B in
   unfold SubtypeCertificate;
   lazymatch constr:((lhs,rhs)) with
   | (CTArrow ?domain ?R, CTArrow (CTPersist ?domain) ?R) =>
       let d := eval hnf in domain in lazymatch d with CTOver ?b ?q =>
         exact (subtype_arrow_domain G b q R ltac:(wf_native) ltac:(wf_native)) end
   | (CTInter ?L ?R, ?S) => first
       [unify L S; exact (subtype_inter_left G L R ltac:(wf_native) ltac:(wf_native))
       |unify R S; exact (subtype_inter_right G L R ltac:(wf_native) ltac:(wf_native))]
   | (CTResultSep ?X ?T, ?S) => unify T S; apply result_separation_subtype; wf_native
   | (?T, CTDot ∅ ?S) => unify T S; apply empty_dot_subtype; wf_native
   end) : typeclass_instances.
(** Connect synthesis followed by subtyping to the existing total checker.
    The final CT_Sub contains both the original and target typing evidence. *)
#[export] Hint Extern 4 (OpenChecking ?G ?e ?B) =>
  (let d := constr:((ltac:(eexists; unshelve (bidirectional synthesizing); check_contract)) :
                      sigT (fun A => has_context_type concrete_Φ ∅ G e A)) in
   lazymatch d with @existT _ _ ?A ?proof =>
     let sub := constr:(_ : SubtypeCertificate G A B) in
     refine {| open_checked := true |}; intro ignored; exact (subsume_checked G e A B proof sub)
   end) : typeclass_instances.
