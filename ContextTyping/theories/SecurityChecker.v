(** User-facing API. Import this module once to register all supported
    rules. The legacy total-only and status-only entry points remain usable. *)
From ContextTyping Require Export SymbolicQualifiers ListSeparation SortChecking RegisterChecking
  IterationContracts IntegerChoices StructuralSubtyping PreciseCoverage.
From ContextTyping Require Import EffectChecking EffectInference CompletedChecking ProgramInference.
From CoreLang Require Import IntegerExpressions ErasedInference Sugar BasicTypingProps.
From Denotation Require Import Context.
From ContextTyping Require Import Typing.
From ContextTypeLanguage Require Import Syntax.
From Stdlib Require Import List.
Import ListNotations QuantifiedVC.QuantifiedVC.

(** Register the built-in comparison contracts without opening the
    sorting implementation or bringing any example probes into scope. *)
#[export] Existing Instances StableListSort.StableListSort.lexical_order
  StableListSort.StableListSort.ordered_fields StableListSort.StableListSort.projected_order.

Module SecurityChecker.
Class InferenceDomain (C : Type) := {
  inferred_type : Type;
  justifies : checking_mode -> C -> tm -> inferred_type -> Prop
}.
#[export] Instance native_domain : InferenceDomain ctx :=
  {| inferred_type := context_ty; justifies := fun mode Γ e T => checked_judgment Γ e mode T |}.
#[export] Instance relational_domain : InferenceDomain effect_context :=
  {| inferred_type := effect_type; justifies := fun mode C e T =>
    mode = CompletedExecutions /\
    wf_ctx_under ∅ (ordinary_context C) /\
    erase_effect <$> relational_bindings C = ctx_erasure_under ∅ (ordinary_context C) /\
    tm_has_type (erase_ctx (ordinary_context C)) e (erase_effect T) /\
    lc_tm e /\ effect_derivation (relational_bindings C) e T |}.
Class Synthesis {C} {d : InferenceDomain C} mode (Γ : C) e :=
  inferred : option { T : inferred_type | justifies mode Γ e T }.
#[export] Instance total_synthesis Γ e {s : OpenSynthesis Γ e} :
  Synthesis TotalCorrectness Γ e.
Proof.
  unfold Synthesis. destruct (ProgramInference.infer_context_type Γ e) as [A|] eqn:E; [|exact None].
  refine (Some (exist _ A _)); apply CheckedTotal. exact (infer_context_type_sound _ _ _ E).
Defined.
Ltac symbolic_synthesis G p :=
  refine (Some (exist _ (synthesized_choice G p) _));
  apply CheckedCompletedOver,synth_choice_over; [integer_typing_wf|numeric_environment|choice_scope].
#[export] Hint Extern 0 (Synthesis CompletedExecutions ?G ?e) =>
  (unfold Synthesis;
   first [let p := open_constr:(_ : integer_choice) in unify e (choice_term p); symbolic_synthesis G p
         |let p := open_constr:(_ : int_expr) in unify e (integer_term p); symbolic_synthesis G (Emit p)]) : typeclass_instances.
#[export] Instance effect_synthesis C e : Synthesis CompletedExecutions C e.
Proof.
  unfold Synthesis. destruct (infer_effect 128 (relational_bindings C) e) as [T|] eqn:E; [|exact None].
  set (Γ := ordinary_context C).
  destruct (context_wf_dec ∅ Γ) as [wf|]; [|exact None].
  destruct (decide (erase_effect <$> relational_bindings C = ctx_erasure_under ∅ Γ))
    as [agree|]; [|exact None].
  destruct (decide (erased_term 128 (erase_ctx Γ) [] e = Some (erase_effect T)))
    as [erased|]; [|exact None].
  pose proof (proj2 (erased_inference_sound 128) _ _ _ erased) as typed.
  refine (Some (exist _ T _)). split; [reflexivity|].
  split; [unfold wf_ctx_under; now rewrite dom_empty_L|].
  split; [exact agree|]. split; [exact typed|].
  split; [exact (basic_typing_regular_tm _ _ _ typed)|exact (infer_effect_sound _ _ _ _ E)].
Defined.
#[export] Instance no_synthesis {C} {D : InferenceDomain C} mode (Γ : C) e : Synthesis mode Γ e | 100 := None.

Definition infer_context_type {C} {D : InferenceDomain C} mode (Γ : C) e {S : Synthesis mode Γ e} := @inferred C D mode Γ e S.

Inductive blocker :=
| TotalDerivationUnavailable
| NoApplicableCompletedRule
| CallContractUnavailable (callee argument : value)
| RecursiveContractUnavailable
| UnprovedTargetRefinement
| UnsupportedEffectTarget
| EffectOrObservationMismatch.
Class Diagnostics (C : Type) := explain : checking_mode -> C -> tm -> context_ty -> blocker.
#[export] Instance native_diagnostics : Diagnostics ctx := fun mode Γ e T =>
  match mode,T with TotalCorrectness,_ => TotalDerivationUnavailable | _,CTOver _ _ => UnprovedTargetRefinement
  | _,_ => NoApplicableCompletedRule end.
#[export] Instance effect_diagnostics : Diagnostics effect_context := fun mode C e T =>
  match mode,T with TotalCorrectness,_ => TotalDerivationUnavailable
  | _,CTDot _ (CTPersist (CTOver TNat _)) =>
    match e with
    | tapp (vfix _ _) _ | tlete (tapp (vfix _ _) _) _ => RecursiveContractUnavailable
    | tapp f a => match infer_call (relational_bindings C) f a with
      | None => CallContractUnavailable f a | _ => EffectOrObservationMismatch end
    | _ => EffectOrObservationMismatch end
  | _,_ => UnsupportedEffectTarget end.

(** An Unknown carries the original query and a proof-search diagnostic.
    A Verified result carries the actual native derivation (or conditional
    contract derivation). Refuted evidence contains an operational witness. *)
Inductive result {C} {J : SecurityJudgments C} mode (Γ : C) e T :=
| VerifiedWith (derivation : security_verified Γ e mode T)
| RefutedWith (counterexample : security_refutation Γ e T)
| UnknownBecause (reason : blocker).
Arguments VerifiedWith {C J mode Γ e T} _.
Arguments RefutedWith {C J mode Γ e T} _.
Arguments UnknownBecause {C J mode Γ e T} _.
Definition check_context_type {C} {J : SecurityJudgments C} {D : Diagnostics C}
    mode (Γ : C) e T {A : SecurityAnswer mode Γ e T} : result mode Γ e T.
Proof.
  destruct (@answer_status C J mode Γ e T A) eqn:E.
  - apply VerifiedWith; exact (@answer_verified C J mode Γ e T A E).
  - apply RefutedWith; exact (@answer_refuted C J mode Γ e T A E).
  - exact (UnknownBecause (explain mode Γ e T)).
Defined.
Definition status {C} {J : SecurityJudgments C} mode (Γ : C) e T (r : result mode Γ e T) :=
  match r with VerifiedWith _ => Verified | RefutedWith _ => Refuted | UnknownBecause _ => Unknown end.
Definition verdict {C} {J : SecurityJudgments C} {D : Diagnostics C} mode (Γ : C) e T
    {A : SecurityAnswer mode Γ e T} := status mode Γ e T (check_context_type mode Γ e T).
Lemma status_agrees {C} {J : SecurityJudgments C} {D : Diagnostics C} mode (Γ : C) e T {A : SecurityAnswer mode Γ e T} :
  status mode Γ e T (check_context_type mode Γ e T) = check_security_type mode Γ e T.
Proof. destruct A as [[| |] evidence refutation]; reflexivity. Qed.

(** Obligations generated from recognised open syntax. A structural rule
    may already establish the target before this VC needs a solver. *)
Class GeneratedVC {C : Type} (mode : checking_mode) (Γ : C) (e : tm) (T : context_ty) := generated_vc : list formula.
#[export] Instance no_generated_vc {C} (m : checking_mode) (G : C) e T : GeneratedVC m G e T | 100 := [].
#[export] Hint Extern 0 (GeneratedVC CompletedExecutions ?G ?e ?T) =>
  (let code := open_constr:(_ : integer_choice) in
   first [unify e (choice_term code)|let p := open_constr:(_ : int_expr) in unify e (integer_term p); unify code (Emit p)];
   lazymatch eval hnf in T with
   | CTDot ?L (CTResultSep _ _) => exact [mix (elements (lvars_fv L)) code]
   | CTDot ?L (CTPersist _) => exact [agreement (elements (lvars_fv L)) code]
   | CTResultSep _ _ => exact [mix [] code]
   | CTOver _ (symbolic_qual _ ?F) => exact [Implies (runs false false code) F]
   end) : typeclass_instances.

Record report {C} {J : SecurityJudgments C} {I : InferenceDomain C} mode (Γ : C) e target := {
  intermediate : option { T : inferred_type | justifies mode Γ e T };
  obligations : list formula;
  conclusion : result mode Γ e target
}.
Definition inspect {C} {J : SecurityJudgments C} {I : InferenceDomain C} {D : Diagnostics C}
    mode (Γ : C) e target {S : Synthesis mode Γ e} {A : SecurityAnswer mode Γ e target} {V : GeneratedVC mode Γ e target} : report mode Γ e target :=
  {| intermediate := infer_context_type mode Γ e; obligations := generated_vc; conclusion := check_context_type mode Γ e target |}.
End SecurityChecker.
Export SecurityChecker.
