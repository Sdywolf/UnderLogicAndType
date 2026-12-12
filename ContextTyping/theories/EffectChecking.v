From ContextTyping Require Export CompletedChecking EffectInference.
From ContextTyping Require Import TypingRegular.
From Denotation Require Import Context Notation.
From ContextBasicDenotation Require Import StoreTyping BasicTypingFormula TermEval.
From CoreLang Require Import ErasedInference BasicTypingProps.
From ContextBase Require Import BaseTactics.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** The observer reads the completed return value. Its representation law
    concerns a pair of return values only. It cannot inspect a program or
    supply a proof about the client's executions. *)
Record effect_context := {
  ordinary_context : ctx;
  relational_bindings : gmap atom effect_type;
  predicate_model : effect_model;
  observed_contract : effect_type;
  public_observation : value -> option nat;
  observation_law : forall u v, related_value predicate_model observed_contract u v ->
    exists n, public_observation u = Some n /\ public_observation v = Some n
}.

Definition models_effect_context C (X : aset) (m : WfWorldT) :=
  forall s t, (m : WorldT) s -> (m : WorldT) t ->
    store_restrict s X = store_restrict t X ->
    effect_inputs (predicate_model C) (relational_bindings C) s t.

(** Every related pair of completing runs has a defined, identical public
    observation. For an abstract callback, membership in the annotated
    context is the explicit assumption of the typing judgment. *)
Inductive annotated_judgment C e : checking_mode -> context_ty -> Prop :=
| AnnotatedPublic X :
    context_typing_wf ∅ (ordinary_context C) e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
    (forall (m : WfWorldT),
     m ⊨ basic_world_formula (atom_env_to_lty_env (ctx_erasure_under ∅ (ordinary_context C))) ->
     models_effect_context C (lvars_fv X) m -> forall s t u v,
       (m : WorldT) s -> (m : WorldT) t -> store_restrict s (lvars_fv X) = store_restrict t (lvars_fv X) ->
       tm_eval_in_store s e u -> tm_eval_in_store t e v ->
       exists n, public_observation C u = Some n /\ public_observation C v = Some n) ->
    annotated_judgment C e CompletedExecutions (CTDot X (CTPersist (CTOver TNat qual_top))).
#[export] Instance effect_judgments : SecurityJudgments effect_context :=
  {| security_verified := annotated_judgment; security_refutation := fun _ _ _ => Empty_set |}.

Definition effect_derivation G e T := lc_tm e ->
  forall M (s t : env), dom s ⊆ dom G -> dom t ⊆ dom G ->
  closed_env s -> closed_env t -> lc_env s -> lc_env t -> effect_inputs M G s t ->
  forall u v, steps (msubst s e) (tret u) -> steps (msubst t e) (tret v) -> related_value M T u v.

Lemma derived_annotated_public C e X :
  context_typing_wf ∅ (ordinary_context C) e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  erase_effect <$> relational_bindings C = ctx_erasure_under ∅ (ordinary_context C) ->
  effect_derivation (relational_bindings C) e (observed_contract C) ->
  annotated_judgment C e CompletedExecutions (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof.
  intros wf same derived. constructor; [exact wf|]. intros m W valid s t u v Hs Ht key Ru Rv.
  set (D := dom (relational_bindings C)).
  assert (dom_eq : D = dom (ctx_erasure_under ∅ (ordinary_context C))).
  { rewrite <- same, dom_fmap_L. reflexivity. }
  assert (Hfv : fv_tm e ⊆ D).
  { rewrite dom_eq. etransitivity; [exact (context_typing_wf_fv_tm_subset _ _ _ _ wf)|].
    apply ctx_erasure_under_erase_ctx_dom_subset. }
  assert (closed : wfworld_closed_on D m).
  { eapply basic_world_formula_wfworld_closed_on_atoms; [|exact W].
    rewrite atom_store_to_lvar_store_dom, dom_eq. reflexivity. }
  destruct (closed s Hs) as [Cs Ls]. destruct (closed t Ht) as [Ct Lt].
  assert (step : forall r w, (m : WorldT) r -> tm_eval_in_store r e w ->
       steps (msubst (store_restrict r D) e) (tret w)).
  { intros r w Hr Ew. apply (proj2 (tm_eval_in_store_restrict_fv_subset r e w D Hfv)) in Ew.
    unfold tm_eval_in_store in Ew. rewrite expr_eval_in_store_no_bvars_iff in Ew by
      (first [apply lc_lstore_lift_free|rewrite lstore_free_part_lift_free; exact (proj1 (closed r Hr))]).
    now rewrite lstore_free_part_lift_free, subst_map_tm_eq_msubst in Ew. }
  assert (subset : forall r : StoreT, dom (store_restrict r D : StoreT) ⊆ D).
  { intro r. change (dom (store_restrict r D : gmap atom value) ⊆ D). rewrite (storeA_restrict_dom r D). set_solver. }
  apply observation_law. eapply (derived (context_typing_wf_lc_tm _ _ _ _ wf)
    _ _ _ (subset s) (subset t) Cs Ct Ls Lt); [|exact (step s u Hs Ru)|exact (step t v Ht Rv)].
  intros x T Hx. destruct (valid s t Hs Ht key x T Hx) as [a [b [Ha [Hb rel]]]].
  assert (inside : x ∈ D) by (apply elem_of_dom; eauto). exists a,b. split; [eapply storeA_restrict_lookup_some_2; eassumption|]. split; [eapply storeA_restrict_lookup_some_2; eassumption|exact rel].
Qed.

Lemma infer_annotated_public fuel C e X :
  context_typing_wf ∅ (ordinary_context C) e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  erase_effect <$> relational_bindings C = ctx_erasure_under ∅ (ordinary_context C) ->
  infer_effect fuel (relational_bindings C) e = Some (observed_contract C) ->
  annotated_judgment C e CompletedExecutions (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof. intros wf eq H. apply derived_annotated_public; auto. exact (infer_effect_sound _ _ _ _ H). Qed.

Definition effect_unknown mode (C : effect_context) e T : SecurityAnswer mode C e T :=
  {| answer_status := Unknown; answer_verified := fun H => ltac:(discriminate);
     answer_refuted := fun H => ltac:(discriminate) |}.

Definition check_derived_effect (fuel : nat) (C : effect_context) e X
    (evidence : option (effect_derivation (relational_bindings C) e (observed_contract C))) : SecurityAnswer CompletedExecutions C e (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof.
  set (Γ := ordinary_context C). set (T := CTDot X (CTPersist (CTOver TNat qual_top))).
  destruct (context_wf_dec ∅ Γ) as [HC|]; [|apply effect_unknown].
  destruct (type_wf_dec 0 (dom (erase_ctx Γ)) T) as [HT|]; [|apply effect_unknown].
  destruct (decide (erased_term fuel (erase_ctx Γ) [] e = Some (TBase TNat))) as [HE|]; [|apply effect_unknown].
  destruct (decide (erase_effect <$> relational_bindings C = ctx_erasure_under ∅ Γ)) as [HG|]; [|apply effect_unknown].
  destruct evidence as [derived|]; [|apply effect_unknown].
  refine {| answer_status := Verified; answer_refuted := fun H => ltac:(discriminate) |}.
  intros _. apply derived_annotated_public; [|exact HG|exact derived].
  split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [exact HT|exact (proj2 (erased_inference_sound fuel) _ _ _ HE)].
Defined.
Definition check_effect_public (fuel : nat) (C : effect_context) e X : SecurityAnswer CompletedExecutions C e (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof.
  apply (check_derived_effect fuel).
  destruct (decide (infer_effect fuel (relational_bindings C) e = Some (observed_contract C))) as [H|].
  - exact (Some (infer_effect_sound _ _ _ _ H)).
  - exact None.
Defined.
#[export] Hint Extern 5 (SecurityAnswer CompletedExecutions ?C ?e ?T) =>
  (lazymatch type of C with effect_context =>
    lazymatch eval hnf in T with CTDot ?X _ => exact (check_effect_public 128 C e X) end end) : typeclass_instances.
#[export] Instance unsupported_effect_target mode (C : effect_context) e T :
  SecurityAnswer mode C e T | 100 := effect_unknown mode C e T.

Definition nat_observation v : option nat := match v with vconst (cnat n) => Some n | _ => None end.
Definition public_nat_context (Γ : ctx) (declarations : gmap atom effect_type) (M : effect_model) : effect_context.
Proof.
  refine {| ordinary_context := Γ; relational_bindings := declarations; predicate_model := M;
    observed_contract := PublicNat; public_observation := nat_observation |}.
  intros u v [_ [_ [n [-> ->]]]]. exists n; auto.
Defined.
