From ContextTyping Require Export ProgramInference.
From ContextTyping Require Import BranchCoverage SymbolicResults PublicResultTyping NumericInputWorld ProbeInputs AgreementWitness SeparationWitness CompletedApplication.
From Denotation Require Import Notation ResultSeparation TypeEquivTermBase Context.
From ContextAlgebra Require Import ResultSeparation.
From CoreLang Require Import BasicTypingProps ErasedInference.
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
#[export] Hint Extern 0 (ErasedCheck ?G ?e ?T) =>
  (refine {| erased_ok := true |}; intros _; apply (proj2 (erased_inference_sound 128));
    vm_compute; reflexivity) : typeclass_instances.
#[export] Hint Extern 1 (ErasedCheck ?G ?e ?T) =>
  (refine {| erased_ok := true |}; intros _;
    let env := eval cbn [erase_ctx erase_ty] in (erase_ctx G) in
    change (tm_has_type env e T); solve [unshelve basic_derivation; first [typeclasses eauto | lookup_basic]]) : typeclass_instances.
#[export] Instance structural_erasure G e T : ErasedCheck G e T | 100.
Proof.
  destruct (decide (erased_term 128 (erase_ctx G) [] e = Some T)) as [E|].
  - refine {| erased_ok := true |}. intros _. exact (proj2 (erased_inference_sound 128) _ _ _ E).
  - refine {| erased_ok := false |}. discriminate.
Defined.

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
(** A base refinement is tested on its declared columns in the extended
    input/output row. A persistent scalar has the same observed value at
    every completing store in its world. Neither judgment asserts that a
    store has a completed run. *)
Definition result_row_agrees (q : type_qualifier) (row : LStoreOn (V := value) (qual_vars q))
    (s : StoreT) (v : value) := forall k, k ∈ qual_vars q ->
    (lso_store row : gmap logic_var value) !! k =
      match k with LVBound 0 => Some v | LVFree x => s !! x | _ => None end.
Definition completed_nat_over Γ e q :=
  context_typing_wf ∅ Γ e (CTOver TNat q) /\
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ -> forall s v,
    (m : WorldT) s -> tm_eval_in_store s e v ->
    (exists n, v = vconst (cnat n)) /\
    exists row, result_row_agrees q row s v /\ qual_prop q row.
Definition completed_nat_persistent Γ e :=
  context_typing_wf ∅ Γ e (CTPersist (CTOver TNat qual_top)) /\
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ ->
    (forall s v, (m : WorldT) s -> tm_eval_in_store s e v -> exists n, v = vconst (cnat n)) /\
    forall s t u v, (m : WorldT) s -> (m : WorldT) t ->
      tm_eval_in_store s e u -> tm_eval_in_store t e v -> u = v.
(** Nested Dot restricts the complete separation obligation to each
    nonempty public fiber. Correlations with other input columns survive. *)
Definition completed_fiber_separation Γ e L X :=
  context_typing_wf ∅ Γ e (CTDot L (CTResultSep X (CTOver TNat qual_top))) /\
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ -> forall key fiber,
    res_fiber_from_projection m (lvars_fv L) key fiber ->
    completed_result_separation fiber (lvars_fv X) e /\
    forall s v, (fiber : WorldT) s -> tm_eval_in_store s e v -> exists n, v = vconst (cnat n).
(** A precise output refinement records a range on the result slot.
    Its lower bound is witnessed at every admissible store, even in
    completed mode. Existence of a run at some other store cannot help. *)
Definition describes_range (q : type_qualifier) r :=
  LVBound 0 ∈ qual_vars q /\
  forall (row : LStoreOn (V := value) (qual_vars q)) v,
    (lso_store row : gmap logic_var value) !! LVBound 0 = Some v ->
    (qual_prop q row <-> range_member r v).
Definition completed_nat_precise Γ e q :=
  context_typing_wf ∅ Γ e (precise_ty TNat q) /\
  exists r, describes_range q r /\
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ ->
    forall s, (m : WorldT) s -> forall v, tm_eval_in_store s e v <-> range_member r v.

Inductive checked_judgment : ctx -> tm -> checking_mode -> context_ty -> Prop :=
| CheckedTotal Γ e T : has_context_type concrete_Φ ∅ Γ e T ->
    checked_judgment Γ e TotalCorrectness T
| CheckedCompletedNat Γ e X : completed_nat_separation Γ e X ->
    checked_judgment Γ e CompletedExecutions (CTResultSep X (CTOver TNat qual_top))
| CheckedCompletedLow Γ e X : completed_nat_agreement Γ e X ->
    checked_judgment Γ e CompletedExecutions (CTDot X (CTPersist (CTOver TNat qual_top)))
| CheckedCompletedOver Γ e q : completed_nat_over Γ e q ->
    checked_judgment Γ e CompletedExecutions (CTOver TNat q)
| CheckedCompletedPrecise Γ e q : completed_nat_precise Γ e q ->
    checked_judgment Γ e CompletedExecutions (precise_ty TNat q)
| CheckedCompletedPersist Γ e : completed_nat_persistent Γ e ->
    checked_judgment Γ e CompletedExecutions (CTPersist (CTOver TNat qual_top))
| CheckedCompletedFiber Γ e L X : completed_fiber_separation Γ e L X ->
    checked_judgment Γ e CompletedExecutions (CTDot L (CTResultSep X (CTOver TNat qual_top)))
| CheckedCompletedFunction kind Γ A B body :
    application_certificate kind Γ A B body ->
    let x := argument_name Γ A B body in
    checked_judgment (argument_context kind Γ x A) (open_tm 0 (vfvar x) body) CompletedExecutions (cty_open 0 x B) ->
    checked_judgment Γ (tret (vlam (erase_ty A) body)) CompletedExecutions (function_target kind A B).

Inductive verification_status := Verified | Refuted | Unknown.

(** Refutation carries replayable operational data, including the admissible
    world. Unsupported target shapes have no counterexample constructor. *)
Inductive security_counterexample : ctx -> tm -> context_ty -> Type :=
| CounterexampleNI Γ e X : agreement_witness Γ e X ->
    security_counterexample Γ e (CTDot X (CTPersist (CTOver TNat qual_top)))
| CounterexampleGNI Γ e X : separation_witness Γ e X ->
    security_counterexample Γ e (CTResultSep X (CTOver TNat qual_top))
| CounterexampleCall kind Γ A B body :
    application_certificate kind Γ A B body ->
    let x := argument_name Γ A B body in
    security_counterexample (argument_context kind Γ x A) (open_tm 0 (vfvar x) body) (cty_open 0 x B) ->
    security_counterexample Γ (tret (vlam (erase_ty A) body)) (function_target kind A B).

(** Applications preserve the underlying input rows and observations. The
    dependent certificate retains the proof of exclusion for GNI. *)
Record observed_pair := {
  first_input : gmap atom value; second_input : gmap atom value;
  first_result : value; second_result : value
}.
Fixpoint counterexample_rows Γ e T (W : security_counterexample Γ e T) : observed_pair :=
  match W with
  | CounterexampleNI _ _ _ w =>
    {| first_input := witness_left _ _ _ w; second_input := witness_right _ _ _ w;
       first_result := left_observation _ _ _ w; second_result := right_observation _ _ _ w |}
  | CounterexampleGNI _ _ _ w =>
    {| first_input := missing_at _ _ _ w; second_input := reached_at _ _ _ w;
       first_result := original_observation _ _ _ w; second_result := unmatched_observation _ _ _ w |}
  | CounterexampleCall _ _ _ _ _ _ nested => counterexample_rows _ _ _ nested
  end.

Class ModeChecking (mode : checking_mode) (Γ : ctx) (e : tm) (T : context_ty) := {
  check_mode_status : verification_status;
  check_mode_evidence : check_mode_status = Verified -> checked_judgment Γ e mode T;
  check_mode_counterexample : check_mode_status = Refuted -> security_counterexample Γ e T
}.

Definition verified_answer mode Γ e T (proof : checked_judgment Γ e mode T) : ModeChecking mode Γ e T :=
  {| check_mode_status := Verified; check_mode_evidence := fun _ => proof;
     check_mode_counterexample := fun E => ltac:(discriminate) |}.
Definition unknown_answer mode Γ e T : ModeChecking mode Γ e T :=
  {| check_mode_status := Unknown; check_mode_evidence := fun E => ltac:(discriminate);
     check_mode_counterexample := fun E => ltac:(discriminate) |}.

#[export] Instance total_mode_check Γ e T `{Checking Γ e T} : ModeChecking TotalCorrectness Γ e T | 10.
Proof.
  destruct (check_context_type Γ e T) eqn:E; [apply verified_answer | apply unknown_answer].
  constructor. exact (check_context_type_sound _ _ _ E).
Defined.

Class NumericInputs (Γ : ctx) := { numeric_inputs : option (numeric_context Γ) }.
#[export] Hint Extern 1 (NumericInputs ?Γ) =>
  (refine {| numeric_inputs := Some _ |}; solve [repeat constructor]) : typeclass_instances.
#[export] Instance other_inputs Γ : NumericInputs Γ | 100 := {| numeric_inputs := None |}.

Class ProbeInputs (Γ : ctx) := { probe_inputs : option (probe_context Γ) }.
#[export] Hint Extern 1 (ProbeInputs ?Γ) =>
  (refine {| probe_inputs := Some _ |};
    solve [repeat first [solve [apply ProbeOrdinary; repeat constructor] | apply ProbeComma | apply ProbeStar]]) : typeclass_instances.
#[export] Instance no_probe_inputs Γ : ProbeInputs Γ | 100 := {| probe_inputs := None |}.

Class SeparationHint (Γ : ctx) (e : tm) (X : lvset) := { schedule_candidate : option schedule_hint }.
#[export] Instance no_separation_hint Γ e X : SeparationHint Γ e X | 100 := {| schedule_candidate := None |}.

Definition find_separation_witness (fuel : nat) Γ e X `{ErasedCheck Γ e (TBase TNat)}
    `{ProbeInputs Γ} `{SeparationHint Γ e X} : option (separation_witness Γ e X).
Proof.
  destruct schedule_candidate as [hint|]; [|exact None].
  destruct probe_inputs as [flat|]; [|exact None].
  destruct (context_wf_dec ∅ Γ) as [wf|]; [|exact None].
  destruct (type_wf_dec 0 (dom (erase_ctx Γ)) (CTResultSep X (CTOver TNat qual_top))); [|exact None].
  destruct (@erased_ok Γ e (TBase TNat) H) eqn:Et; [|exact None].
  exact (validate_missing fuel Γ e X hint flat wf (basic_typing_regular_tm _ _ _ (erased_proof Et))).
Defined.

(** A completed missing match also falsifies the security component in
    total mode, independently of whether termination checking succeeds. *)
Definition checked_total_counterexample Γ e X (W : option (separation_witness Γ e X)) :
    (match W with Some _ => true | None => false end) = true ->
    ModeChecking TotalCorrectness Γ e (CTResultSep X (CTOver TNat qual_top)).
Proof.
  destruct W as [w|]; [intros _|discriminate].
  exact {| check_mode_status := Refuted; check_mode_evidence := fun E => ltac:(discriminate);
           check_mode_counterexample := fun _ => CounterexampleGNI Γ e X w |}.
Defined.
#[export] Hint Extern 1 (ModeChecking TotalCorrectness ?G ?e ?T) =>
  (lazymatch eval hnf in T with
   | CTResultSep ?X ?inner =>
     let W := constr:(find_separation_witness 256 G e X) in
     apply (checked_total_counterexample G e X W); vm_compute; reflexivity
   end) : typeclass_instances.

#[export] Instance completed_mode_check Γ e X `{ErasedCheck Γ e (TBase TNat)}
    `{ProbeInputs Γ} `{SeparationHint Γ e X} :
  ModeChecking CompletedExecutions Γ e (CTResultSep X (CTOver TNat qual_top)).
Proof.
  destruct (check_completed_nat Γ e X) eqn:E.
  - apply verified_answer. constructor. exact (@check_completed_nat_sound Γ e X H E).
  - destruct (find_separation_witness 256 Γ e X) as [W|]; [|apply unknown_answer].
    exact {| check_mode_status := Refuted; check_mode_evidence := fun F => ltac:(discriminate);
             check_mode_counterexample := fun _ => CounterexampleGNI Γ e X W |}.
Defined.

Definition find_agreement_witness (fuel : nat) Γ e X `{ErasedCheck Γ e (TBase TNat)} `{NumericInputs Γ}
    : option (agreement_witness Γ e X).
Proof.
  destruct numeric_inputs as [flat|]; [|exact None].
  destruct (context_wf_dec ∅ Γ) as [wf|]; [|exact None].
  destruct (type_wf_dec 0 (dom (erase_ctx Γ)) (CTDot X (CTPersist (CTOver TNat qual_top)))); [|exact None].
  destruct (@erased_ok Γ e (TBase TNat) H) eqn:Et; [|exact None].
  pose (He := basic_typing_regular_tm _ _ _ (erased_proof Et)).
  destruct (symbolic_result fuel e) as [v|] eqn:E.
  - destruct v as [c|x|i|t b|t f]; [exact None| |exact None|exact None|exact None].
    destruct (decide (x ∈ ctx_dom Γ)) as [Hx|]; [|exact None].
    destruct (decide (x ∈ lvars_fv X)) as [|secret]; [exact None|].
    exact (Some (symbolic_agreement_witness fuel Γ e X x flat wf He E Hx secret)).
  - destruct (elements ((ctx_dom Γ ∩ fv_tm e) ∖ lvars_fv X)) as [|x rest]; [exact None|].
    destruct (decide (x ∈ ctx_dom Γ)) as [Hx|]; [|exact None].
    destruct (decide (x ∈ lvars_fv X)) as [|secret]; [exact None|].
    exact (replay_agreement_witness fuel Γ e X x flat wf He Hx secret).
Defined.

#[export] Instance completed_public_check Γ e X `{ErasedCheck Γ e (TBase TNat)} `{NumericInputs Γ} :
  ModeChecking CompletedExecutions Γ e (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof.
  destruct (check_public_result 64 Γ e X) eqn:E.
  - apply verified_answer. constructor. exact (@check_public_result_sound 64 Γ e X H E).
  - destruct (find_agreement_witness 64 Γ e X) as [W|]; [|apply unknown_answer].
    exact {| check_mode_status := Refuted; check_mode_evidence := fun F => ltac:(discriminate);
             check_mode_counterexample := fun _ => CounterexampleNI Γ e X W |}.
Defined.

(** Expose the outer constructor after a dependent codomain is opened.
    The final conversion still checks the complete target refinement. *)
#[export] Hint Extern 2 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with
   | CTResultSep ?X _ => exact (completed_mode_check G e X)
   | CTDot ?X _ => exact (completed_public_check G e X)
   end) : typeclass_instances.

Definition check_function kind Γ A B body
    (child : let x := argument_name Γ A B body in
      ModeChecking CompletedExecutions (argument_context kind Γ x A) (open_tm 0 (vfvar x) body) (cty_open 0 x B)) :
    ModeChecking CompletedExecutions Γ (tret (vlam (erase_ty A) body)) (function_target kind A B).
Proof.
  destruct (certificate_application kind Γ A B body) as [cert|]; [|apply unknown_answer].
  destruct child as [status yes no]. destruct status.
  - apply verified_answer. eapply CheckedCompletedFunction; [exact cert|exact (yes eq_refl)].
  - refine {| check_mode_status := Refuted; check_mode_evidence := fun E => ltac:(discriminate);
      check_mode_counterexample := fun _ => CounterexampleCall kind Γ A B body cert (no eq_refl) |}.
  - apply unknown_answer.
Defined.

#[export] Hint Extern 2 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in e with
   | tret ?v => lazymatch eval hnf in v with
     | vlam ?S ?body => lazymatch eval hnf in T with
       | CTArrow ?A ?B => apply (check_function ordinary_argument G A B body); typeclasses eauto
       | CTWand ?A ?B => apply (check_function independent_argument G A B body); typeclasses eauto
       end end end) : typeclass_instances.

#[export] Instance unsupported_completed_target Γ e T : ModeChecking CompletedExecutions Γ e T | 100 :=
  unknown_answer _ _ _ _.
(** Contexts with additional, explicit relational assumptions use the
    same status/evidence interface. Each context form fixes its judgment,
    so a conditional derivation cannot inhabit the ordinary judgment. *)
Class SecurityJudgments (C : Type) := {
  security_verified : C -> tm -> checking_mode -> context_ty -> Prop;
  security_refutation : C -> tm -> context_ty -> Type
}.
#[export] Instance native_judgments : SecurityJudgments ctx :=
  {| security_verified := checked_judgment; security_refutation := security_counterexample |}.

Class SecurityAnswer {C} `{SecurityJudgments C} (mode : checking_mode) (Γ : C) (e : tm) (T : context_ty) := {
  answer_status : verification_status;
  answer_verified : answer_status = Verified -> security_verified Γ e mode T;
  answer_refuted : answer_status = Refuted -> security_refutation Γ e T
}.
#[export] Instance native_security_answer mode (Γ : ctx) e T `{ModeChecking mode Γ e T} :
    SecurityAnswer mode Γ e T :=
  {| answer_status := check_mode_status; answer_verified := check_mode_evidence;
     answer_refuted := check_mode_counterexample |}.

Definition check_security_type {C} `{SecurityJudgments C} mode (Γ : C) e T `{!SecurityAnswer mode Γ e T} := answer_status.
Theorem check_security_type_sound {C} `{SecurityJudgments C} mode (Γ : C) e T `{!SecurityAnswer mode Γ e T} :
  check_security_type mode Γ e T = Verified -> security_verified Γ e mode T.
Proof. apply answer_verified. Qed.
Definition check_security_type_refutation {C} `{SecurityJudgments C} mode (Γ : C) e T `{!SecurityAnswer mode Γ e T} :
  check_security_type mode Γ e T = Refuted -> security_refutation Γ e T := answer_refuted.

(** A counterexample inside an actual application also contradicts the
    security obligation of a total function. No termination counterexample
    is manufactured when application checking is inconclusive. *)
Definition total_from_completed_counterexample Γ e T `{ModeChecking CompletedExecutions Γ e T}
    (bad : check_security_type CompletedExecutions Γ e T = Refuted) : ModeChecking TotalCorrectness Γ e T :=
  {| check_mode_status := Refuted; check_mode_evidence := fun E => ltac:(discriminate);
     check_mode_counterexample := fun _ => check_security_type_refutation _ _ _ _ bad |}.

#[export] Hint Extern 2 (ModeChecking TotalCorrectness ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTArrow _ _ => idtac | CTWand _ _ => idtac end;
   apply (total_from_completed_counterexample G e T); vm_compute; reflexivity) : typeclass_instances.

Theorem refuted_agreement_is_false Γ e X
    `{ModeChecking CompletedExecutions Γ e (CTDot X (CTPersist (CTOver TNat qual_top)))} :
  check_security_type CompletedExecutions Γ e (CTDot X (CTPersist (CTOver TNat qual_top))) = Refuted ->
  ~ completed_nat_agreement Γ e X.
Proof.
  intro E. pose proof (check_security_type_refutation _ _ _ _ E) as C.
  inversion C; subst; try (destruct kind; discriminate). eapply agreement_witness_sound; eassumption.
Qed.

Theorem refuted_separation_is_false Γ e X
    `{ModeChecking CompletedExecutions Γ e (CTResultSep X (CTOver TNat qual_top))} :
  check_security_type CompletedExecutions Γ e (CTResultSep X (CTOver TNat qual_top)) = Refuted ->
  ~ completed_nat_separation Γ e X.
Proof.
  intros E [_ all_worlds]. pose proof (check_security_type_refutation _ _ _ _ E) as C.
  inversion C; subst; try (destruct kind; discriminate). match goal with W : separation_witness _ _ _ |- _ =>
    destruct (separation_witness_sound _ _ _ W) as [m [Hctx bad]]; exact (bad (proj1 (all_worlds m Hctx)))
  end.
Qed.
