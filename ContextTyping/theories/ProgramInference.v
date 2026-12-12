From ContextTyping Require Export ContextSynthesis.
From ContextTyping Require Import TypingRegular ResultSeparationTyping DotTyping UniformReturns BranchCoverage.
From ContextTypeLanguage Require Import WF.
From ContextBase Require Import BaseTactics.
From ContextBasicDenotation Require Import BasicTypingFormula.
From ContextLogic Require Import FormulaConnectives FormulaSemantics.
From ContextAlgebra Require Import ResourceInterfaceFacts.
From Denotation Require Import Context.
From CoreLang Require Import BasicTypingProps.
From Stdlib Require Import List.
Import ListNotations.

Lemma closed_contract_open B x : basic_context_ty ∅ B -> cty_open 0 x B = B.
Proof. intro H. apply (cty_open_above_lc_fresh 0); [lia|eapply basic_context_ty_lc; eauto|].
  pose proof (basic_context_ty_fv_subset _ _ H). set_solver. Qed.
Lemma opened_indexed_closed_inner op X τ x :
  basic_context_ty ∅ τ ->
  cty_open 0 x (CTIndexed op X τ) = CTIndexed op (lvars_open 0 x X) τ.
Proof. intro H. cbn [cty_open]. now rewrite closed_contract_open. Qed.

Lemma opened_separation_closed_inner X τ x :
  basic_context_ty ∅ τ ->
  cty_open 0 x (CTResultSep X τ) = CTResultSep (lvars_open 0 x X) τ.
Proof. apply opened_indexed_closed_inner. Qed.

Lemma weaken_contract Γ A : basic_context_ty ∅ A -> wf_context_ty Γ A.
Proof. intro H. eapply wf_context_ty_at_mono_env; [|exact H]; set_solver. Qed.
Lemma extend_context Γ x A (HΓ : basic_ctx ∅ Γ) (HA : basic_context_ty ∅ A) :
  x ∉ ctx_dom Γ -> basic_ctx ∅ (CtxComma Γ (CtxBind x A)).
Proof. intros Hx. cbn [basic_ctx ctx_dom]. repeat split; auto; try set_solver.
  eapply wf_context_ty_at_mono_env; [|exact HA]; set_solver. Qed.

Lemma name_in_context x A Γ : binding x A Γ -> x ∈ ctx_dom Γ.
Proof. induction 1; cbn [ctx_dom]; set_solver. Qed.
Lemma binding_erasure x A Γ (B : binding x A Γ) D :
  basic_ctx D Γ -> erase_ctx Γ !! x = Some (erase_ty A).
Proof. induction B in D |- *; cbn [erase_ctx basic_ctx].
  - intros; apply lookup_singleton_eq.
  - intros [Hl _]. apply lookup_union_Some_l. eauto.
  - intros [Hl [Hr Hd]]. apply lookup_union_Some_raw. right. split; [|eauto]. apply not_elem_of_dom.
    rewrite (basic_ctx_erase_dom _ _ Hl). pose proof (name_in_context _ _ _ B). set_solver.
Qed.
Lemma infer_variable Γ x A (HΓ : basic_ctx ∅ Γ) (HA : basic_context_ty ∅ A) :
  binding x A Γ -> has_context_type concrete_Φ ∅ Γ (tret (vfvar x)) A.
Proof. intro B. apply read_binding; auto. eapply binding_erasure; eauto. Qed.
Lemma infer_const Γ c (HΓ : basic_ctx ∅ Γ) :
  has_context_type concrete_Φ ∅ Γ (tret (vconst c)) (const_precise_ty c).
Proof.
  pose proof (literal_context_type c) as Hc. destruct (typing_wf _ _ _ _ Hc) as [_ [W _]].
  change (wf_context_ty_at 0 (dom (∅ : gmap atom ty) ∪ ctx_dom CtxEmpty) (const_precise_ty c)) in W.
  rewrite dom_empty_L in W. change (basic_context_ty ∅ (const_precise_ty c)) in W.
  eapply CT_CtxSub with (Γ2 := CtxEmpty).
  - split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [apply weaken_contract; exact W|repeat constructor].
  - exact Hc.
  - split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [exact I|]. split.
    + intros y Hy. cbn [fv_tm fv_value] in Hy.
      pose proof (wf_context_ty_at_fv_subset _ _ _ W). set_solver.
    + intros m _. exists m. split; [apply ResourceInterfaceFacts.res_restrict_le|].
      cbn [Denotation.Context.ctx_denote_under]. apply FormulaConnectives.res_models_and_intro_from_models;
        [apply BasicTypingFormula.basic_world_formula_empty|apply FormulaSemantics.res_models_true].
Qed.
Lemma infer_application Γ f x A B (HΓ : basic_ctx ∅ Γ)
    (HA : basic_context_ty ∅ A) (HB : basic_context_ty ∅ B)
    (fresh_arg : x ∉ fv_value f)
    (Hf : has_context_type concrete_Φ ∅ Γ (tret f) (CTArrow A B))
    (Hx : has_context_type concrete_Φ ∅ Γ (tret (vfvar x)) A) :
  has_context_type concrete_Φ ∅ Γ (tapp f (vfvar x)) B.
Proof. pose proof (closed_contract_open B x HB) as E. rewrite <- E.
  apply (CT_AppFun concrete_Φ ∅ Γ A B f x); [| |exact Hf|exact Hx].
  - change (context_typing_wf ∅ Γ (tapp f (vfvar x)) (cty_open 0 x B)).
    rewrite E. split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [now apply weaken_contract|].
    pose proof (typing_erase _ _ _ _ Hf) as F. pose proof (typing_erase _ _ _ _ Hx) as X.
    inversion F; inversion X; subst; eapply TT_App; eassumption.
  - pose proof (basic_context_ty_fv_subset _ _ HA). pose proof (basic_context_ty_fv_subset _ _ HB). set_solver.
Qed.
(** Instantiate a dependent result at the symbolic argument. The original
    closed-codomain rule remains useful under cofinite binders, where its
    conclusion avoids computing an opening on an abstract fresh name. *)
Lemma infer_dependent_application Γ f x A B
    (closed : basic_context_ty ∅ (CTArrow A B))
    (fresh_arg : x ∉ fv_value f)
    (Hf : has_context_type concrete_Φ ∅ Γ (tret f) (CTArrow A B))
    (Hx : has_context_type concrete_Φ ∅ Γ (tret (vfvar x)) A) :
  has_context_type concrete_Φ ∅ Γ (tapp f (vfvar x)) (cty_open 0 x B).
Proof.
  destruct closed as [HA HB].
  pose proof (typing_erase _ _ _ _ Hf) as F.
  pose proof (typing_erase _ _ _ _ Hx) as X.
  apply (CT_AppFun concrete_Φ ∅ Γ A B f x); try assumption.
  - destruct (typing_wf _ _ _ _ Hf) as [HΓ _]. split; [exact HΓ|]. split.
    + pose proof (basic_typing_contains_fv_tm _ _ _ X) as Hdom.
      cbn [fv_tm fv_value] in Hdom.
      eapply wf_context_ty_at_mono_env;
        [|eapply (wf_context_ty_at_open_at 0 ∅ B x); [set_solver|exact HB]].
      set_solver.
    + rewrite cty_open_preserves_erasure.
      inversion F; inversion X; subst; eapply TT_App; eassumption.
  - pose proof (wf_context_ty_at_fv_subset _ _ _ HA).
    pose proof (wf_context_ty_at_fv_subset _ _ _ HB). set_solver.
Qed.

Lemma infer_let Γ a b A B (HΓ : basic_ctx ∅ Γ) (HB : basic_context_ty ∅ B)
    (Ha : has_context_type concrete_Φ ∅ Γ a A)
    (Hbody : forall x, x ∉ ctx_dom Γ ->
      has_context_type concrete_Φ ∅ (CtxComma Γ (CtxBind x A)) (open_tm 0 (vfvar x) b) B) :
  has_context_type concrete_Φ ∅ Γ (tlete a b) B.
Proof. eapply CT_Let with (L:=ctx_dom Γ); [|exact Ha|exact Hbody]. split.
  - unfold wf_ctx_under. now rewrite dom_empty_L.
  - split; [now apply weaken_contract|]. eapply TT_Let with (L:=ctx_dom Γ);
      [exact (typing_erase _ _ _ _ Ha)|]. intros x Hx. pose proof (typing_erase _ _ _ _ (Hbody x Hx)) as H.
    rewrite erase_ctx_comma_bind_fresh in H by (now rewrite (basic_ctx_erase_dom _ _ HΓ)). exact H.
Qed.
Lemma infer_lambda Γ body T A B (HΓ : basic_ctx ∅ Γ) (HA : basic_context_ty ∅ A)
    (HB : basic_context_ty ∅ B) (WF : basic_context_ty ∅ (CTArrow A B)) (ET : erase_ty A = T)
    (Hbody : forall x, x ∉ ctx_dom Γ ->
      has_context_type concrete_Φ ∅ (CtxComma Γ (CtxBind x A)) (open_tm 0 (vfvar x) body) B) :
  has_context_type concrete_Φ ∅ Γ (tret (vlam T body)) (CTArrow A B).
Proof. subst T. apply CT_Lam with (L:=ctx_dom Γ).
  - split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [now apply weaken_contract|].
    apply TT_Ret,VT_Lam with (L:=ctx_dom Γ). intros x Hx. pose proof (typing_erase _ _ _ _ (Hbody x Hx)) as H.
    rewrite erase_ctx_comma_bind_fresh in H by (now rewrite (basic_ctx_erase_dom _ _ HΓ)). exact H.
  - intros x Hx. rewrite closed_contract_open by exact HB. auto.
Qed.

(** The kernel conversion check compares qualifiers that contain Rocq predicates. *)
Lemma type_wf_checked τ : (match type_wf_dec 0 ∅ τ with left _ => true | right _ => false end) = true -> basic_context_ty ∅ τ.
Proof. destruct (type_wf_dec 0 ∅ τ); intuition discriminate. Qed.
Lemma ctx_wf_checked Γ : (match context_wf_dec ∅ Γ with left _ => true | right _ => false end) = true -> basic_ctx ∅ Γ.
Proof. destruct (context_wf_dec ∅ Γ); intuition discriminate. Qed.
Ltac check_contract := first [assumption|apply type_wf_checked; vm_compute; reflexivity].
Lemma uniform_separation_checked Γ e X τ c :
  has_context_type concrete_Φ ∅ Γ e τ ->
  (match type_wf_dec 0 (dom (erase_ctx Γ)) (CTResultSep X τ) with
   | left _ => true | right _ => false end) = true ->
  uniform_returns e c -> has_context_type concrete_Φ ∅ Γ e (CTResultSep X τ).
Proof.
  intros inner wf cert. apply CT_ResultSepUniform with (v := vconst c); [|exact inner|].
  - destruct (typing_wf _ _ _ _ inner) as [HΓ [_ Hbasic]]. split; [exact HΓ|].
    destruct type_wf_dec; [now split|discriminate].
  - exact (uniform_returns_sound _ _ cert).
Qed.

(** An arbitrary closed term has the same completed result set in every
    input store. Its inner contract must still be checked, including totality. *)
Lemma closed_result_separation_checked Γ e X τ :
  has_context_type concrete_Φ ∅ Γ e τ ->
  (match type_wf_dec 0 (dom (erase_ctx Γ)) (CTResultSep X τ) with
   | left _ => true | right _ => false end) = true ->
  fv_tm e = ∅ -> has_context_type concrete_Φ ∅ Γ e (CTResultSep X τ).
Proof.
  intros inner wf closed.
  assert (same : forall s v, TermEval.tm_eval_in_store s e v <->
      TermEval.tm_eval_in_store ∅ e v).
  { intros s v. pose proof (TermEval.tm_eval_in_store_restrict_fv_subset s e v ∅
      ltac:(rewrite closed; reflexivity)) as H. now rewrite storeA_restrict_empty_set in H. }
  apply CT_ResultSepCovered with (P := fun v => TermEval.tm_eval_in_store ∅ e v);
    [|exact inner|intros s v Hv; exact (proj1 (same s v) Hv)|intros s u Hu v Hv; exact (proj2 (same s v) Hv)].
  destruct (typing_wf _ _ _ _ inner) as [HΓ [_ Hbasic]]. split; [exact HΓ|].
  destruct type_wf_dec; [now split|discriminate].
Qed.

Lemma inferred_coverage_separation_checked Γ e X τ r :
  has_context_type concrete_Φ ∅ Γ e τ ->
  (match type_wf_dec 0 (dom (erase_ctx Γ)) (CTResultSep X τ) with
   | left _ => true | right _ => false end) = true ->
  infer_coverage e = Some r -> has_context_type concrete_Φ ∅ Γ e (CTResultSep X τ).
Proof.
  intros inner wf E. destruct (infer_coverage_sound _ _ E) as [n C].
  pose proof (covers_store_results _ _ _ C) as results.
  apply CT_ResultSepCovered with (P := range_member r); [|exact inner| |].
  - destruct (typing_wf _ _ _ _ inner) as [HΓ [_ Hbasic]]. split; [exact HΓ|].
    destruct type_wf_dec; [now split|discriminate].
  - intros s v Hv. exact (proj1 (results s v Hv v) Hv).
  - intros s u Hu v Hv. exact (proj2 (results s u Hu v) Hv).
Qed.

Ltac certify_uniform :=
  first [apply UniformLiteral | apply UniformLet; certify_uniform |
         apply UniformMatch; certify_uniform].

Ltac check_context := first [assumption|apply ctx_wf_checked; vm_compute; reflexivity].
Ltac synth_binding :=
  first [apply here | apply left_binding; synth_binding | apply right_binding; synth_binding].
Ltac contract_of_name G x :=
  multimatch eval hnf in G with
  | CtxBind x ?A => constr:(A)
  | CtxComma ?l _ => contract_of_name l x
  | CtxComma _ ?r => contract_of_name r x
  end.
Inductive typing_direction := synthesizing | checking.

Ltac under_binder G A :=
  let x := fresh "x" in let Hx := fresh "fresh_name" in intros x Hx;
  let Hg := fresh "context_ok" in
  assert (Hg : basic_ctx ∅ (CtxComma G (CtxBind x A))) by
    (apply extend_context; [check_context|check_contract|exact Hx]);
  cbn [open_tm open_value].

Ltac numeric_subterm dir :=
  lazymatch goal with |- has_context_type _ _ ?G ?e ?B =>
    lazymatch dir with
    | checking => lazymatch B with range_type ?r =>
        apply (check_range_sound G e r); reflexivity end
    | synthesizing =>
        lazymatch eval hnf in (read_numeric e) with Some ?u =>
          apply (typed_numeric G u); [check_context|
            rewrite <- check_own_range; reflexivity] end
    end end.

Ltac bidirectional dir :=
  let synth_child G e :=
    constr:((ltac:(eexists; unshelve (bidirectional synthesizing); check_contract))
      : sigT (fun A : context_ty => has_context_type concrete_Φ ∅ G e A)) in
  lazymatch goal with |- has_context_type ?P ?S ?G ?e ?A =>
    let h := eval hnf in e in change (has_context_type P S G h A) end;
  cbn [open_tm open_value];
  lazymatch goal with
  | |- has_context_type ?P ?S ?G (tret ?v) ?B =>
      let w := eval hnf in v in change (has_context_type P S G (tret w) B)
  | |- has_context_type ?P ?S ?G (tapp ?v ?u) ?B =>
      let w := eval hnf in v in let z := eval hnf in u in
      change (has_context_type P S G (tapp w z) B)
  | _ => idtac end;
  first [lazymatch dir with checking =>
    lazymatch goal with |- has_context_type _ _ _ _ ?T =>
      lazymatch eval hnf in T with
      | CTDot ∅ _ => apply introduce_empty_dot; bidirectional checking
      | CTResultSep _ _ =>
        first [eapply inferred_coverage_separation_checked;
          [bidirectional checking | vm_compute; reflexivity | reflexivity]
        | apply closed_result_separation_checked;
          [bidirectional checking | vm_compute; reflexivity | vm_compute; reflexivity]
        | eapply uniform_separation_checked;
          [bidirectional checking | vm_compute; reflexivity | certify_uniform]]
      end end end |
  solve [lazymatch dir with checking => apply infer_const; check_context end] |
  solve [numeric_subterm dir] |
  lazymatch goal with
  | |- has_context_type _ _ ?G (tlete ?a ?b) ?B =>
      let d := synth_child G a in
      lazymatch d with @existT _ _ ?A ?da =>
        apply (infer_let G a b A B); [check_context|shelve|exact da|
          under_binder G A; bidirectional dir] end
  | |- has_context_type _ _ ?G (tret (vlam ?T ?b)) ?F =>
      lazymatch dir with
      | checking =>
          lazymatch eval hnf in F with CTArrow ?A ?B =>
            apply (infer_lambda G b T A B); [check_context|check_contract|check_contract|
              check_contract|reflexivity|under_binder G A; bidirectional checking] end
      | synthesizing =>
          let A := constr:(lift_ty T) in
          eapply (infer_lambda G b T A); [check_context|check_contract|shelve|shelve|
            reflexivity|under_binder G A; bidirectional synthesizing]
      end
  | |- has_context_type _ _ ?G ?e ?B =>
      lazymatch dir with
      | checking =>
          let d := synth_child G e in
          lazymatch d with @existT _ _ _ ?de =>
            first [exact de | eapply forget_result_separation; exact de |
              let h := fresh "instantiated_contract" in pose proof de as h;
              rewrite opened_indexed_closed_inner in h by check_contract;
              base_swap_normalize;
              first [exact h | eapply forget_result_separation; exact h]] end
      | synthesizing => lazymatch e with
        | tret (vfvar ?x) =>
            let A := contract_of_name G x in
            apply (infer_variable G x A); [check_context|check_contract|synth_binding]
        | tret (vconst ?c) => apply infer_const; check_context
        | tapp ?f (vfvar ?x) =>
            let d := synth_child G (tret f) in
            lazymatch d with @existT _ _ ?F ?df =>
              lazymatch eval hnf in F with CTArrow ?A ?C =>
                first [
                  apply (infer_application G f x A C);
                    [check_context|check_contract|check_contract|
                     cbn [fv_value]; first [rewrite not_elem_of_singleton; congruence|
                       cbn [ctx_dom] in *; set_solver]|exact df|bidirectional checking]
                | apply (infer_dependent_application G f x A C);
                    [check_contract
                    | cbn [fv_value]; set_solver
                    | exact df | bidirectional checking] ] end end
        end
      end
  end].

Class OpenSynthesis (Γ : ctx) (e : tm) := {
  open_answer : option context_ty;
  open_sound : forall τ, open_answer = Some τ -> has_context_type concrete_Φ ∅ Γ e τ
}.
Ltac infer_open G e :=
  let d := constr:((ltac:(eexists; unshelve (bidirectional synthesizing); check_contract))
    : sigT (fun A : context_ty => has_context_type concrete_Φ ∅ G e A)) in
  lazymatch d with @existT _ _ ?A ?de =>
    refine {| open_answer := Some A |}; intros ? E; inversion E; subst; exact de end.
#[export] Hint Extern 1 (OpenSynthesis ?G ?e) => solve [infer_open G e] : typeclass_instances.
#[export] Instance open_unknown G e : OpenSynthesis G e | 100 :=
  {| open_answer := None; open_sound := fun _ E => ltac:(discriminate) |}.

Definition infer_context_type Γ e `{open_result : OpenSynthesis Γ e} : option context_ty :=
  match synthesize Γ e with Some τ => Some τ | None => open_answer end.
Theorem infer_context_type_sound Γ e `{OpenSynthesis Γ e} τ :
  infer_context_type Γ e = Some τ -> has_context_type concrete_Φ ∅ Γ e τ.
Proof. unfold infer_context_type. destruct (synthesize Γ e) eqn:E.
  - intro Ht; inversion Ht; subst. eapply synthesize_sound; eauto.
  - apply open_sound.
Qed.

Class OpenChecking (Γ : ctx) (e : tm) (τ : context_ty) := {
  open_checked : bool;
  open_checked_sound : open_checked = true -> has_context_type concrete_Φ ∅ Γ e τ
}.
#[export] Hint Extern 1 (OpenChecking ?G ?e ?A) =>
  (refine {| open_checked := true |}; intros _;
   solve [unshelve (bidirectional checking); check_contract]) : typeclass_instances.
#[export] Instance open_unchecked G e A : OpenChecking G e A | 100 :=
  {| open_checked := false; open_checked_sound := fun H => ltac:(discriminate) |}.

Class Checking (Γ : ctx) (e : tm) (τ : context_ty) := {
  check_answer : bool;
  check_sound : check_answer = true -> has_context_type concrete_Φ ∅ Γ e τ
}.
#[export] Instance checking_range Γ e r `{OpenChecking Γ e (range_type r)} :
  Checking Γ e (range_type r) | 1.
Proof. refine {| check_answer := check_range Γ e r || open_checked |}.
  rewrite Bool.orb_true_iff. intros [Hrange|Hopen];
    [now apply check_range_sound|now apply open_checked_sound]. Defined.
#[export] Instance checking_open Γ e τ `{OpenChecking Γ e τ} : Checking Γ e τ | 10 :=
  {| check_answer := open_checked; check_sound := open_checked_sound |}.
Definition check_context_type Γ e τ `{Checking Γ e τ} : bool := check_answer.
Theorem check_context_type_sound Γ e τ `{Checking Γ e τ} :
  check_context_type Γ e τ = true -> has_context_type concrete_Φ ∅ Γ e τ.
Proof. apply check_sound. Qed.
