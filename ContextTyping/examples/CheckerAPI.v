From ContextTyping Require Import SecurityChecker EffectInference EffectChecking CompletedChecking.
From ContextTypeLanguage Require Import Syntax.
From ContextTypingExamples Require Import PrivateLength.
From ContextQualifier Require Import SupportPadding.
From CoreLang Require Import Sugar IntegerExpressions RegisterIteration.
From Stdlib Require Import List ZArith.
Import ListNotations.
Module CheckerAPI.
Module API := SecurityChecker.SecurityChecker.
Definition arg := 7%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxBind arg number.
Definition body := Emit (IAdd (IVar arg) (IVar arg)).
Definition program := choice_term body.
Definition key : lvset := {[LVFree arg]}.
Definition target := CTDot key (CTPersist number).
Definition inferred := API.infer_context_type CompletedExecutions environment program.
Example symbolic_double : option_map (@proj1_sig _ _) inferred = Some (synthesized_choice environment body).
Proof. reflexivity. Qed.
Definition report := API.inspect CompletedExecutions environment program target.
Example issued_agreement : API.obligations _ _ _ _ report = [QuantifiedVC.agreement (elements (lvars_fv key)) body].
Proof. reflexivity. Qed.
Example typed_report : API.status _ _ _ _ (API.conclusion _ _ _ _ report) = Verified.
Proof. reflexivity. Qed.
Definition unsupported := CTUnder TNat qual_top.
Example structured_unknown : API.check_context_type CompletedExecutions environment program unsupported =
  API.UnknownBecause API.NoApplicableCompletedRule.
Proof. reflexivity. Qed.
Example contravariant : contract_subtype (EffectArrow SecretNat (ExactNat 7)) (EffectArrow PublicNat PublicNat) = true.
Proof. reflexivity. Qed.
Example unsound_narrowing : contract_subtype (EffectArrow PublicNat PublicNat) (EffectArrow SecretNat PublicNat) = false.
Proof. reflexivity. Qed.
Definition callback := 2%positive.
Definition higher := 1%positive.
Definition declarations : gmap atom effect_type := <[higher := EffectArrow (EffectArrow PublicNat PublicNat) PublicNat]>
  {[callback := EffectArrow SecretNat (ExactNat 7)]}.
Example modular_variance : infer_effect 8 declarations (tapp (vfvar higher) (vfvar callback)) = Some PublicNat.
Proof. reflexivity. Qed.
Definition function_environment := CtxBind arg (CTArrow number number).
Example strengthened_argument : API.verdict TotalCorrectness function_environment (tret (vfvar arg))
  (CTArrow (CTPersist number) number) = Verified.
Proof. reflexivity. Qed.
Definition precise_argument := CTInter number (CTPersist number).
Example intersection_projection :
  API.verdict TotalCorrectness (CtxBind arg precise_argument) (tret (vfvar arg)) (CTPersist number) = Verified.
Proof. reflexivity. Qed.
Example inside_public_fiber : API.verdict CompletedExecutions environment (tret (vfvar arg)) target = Verified.
Proof. reflexivity. Qed.
Example persistence_outside_fiber :
  API.verdict CompletedExecutions environment (tret (vfvar arg)) (CTPersist (CTDot key number)) = Unknown.
Proof. reflexivity. Qed.

(** Every valuation satisfies padded top. Observing the result under an
    empty public key still reveals the open input. *)
Example padding_allows_every_row s : qual_prop (qual_pad key (qual_top : type_qualifier)) s.
Proof. exact I. Qed.
Example unconditioned_input_leaks :
  API.verdict CompletedExecutions environment (tret (vfvar arg)) (CTDot ∅ (CTPersist number)) = Refuted.
Proof. reflexivity. Qed.

Definition impossible_declarations : gmap atom effect_type := {[arg := EffectData TNat 1%positive]}.
Definition impossible_model : effect_model := fun _ _ _ => False.
Definition impossible_context := public_nat_context environment impossible_declarations impossible_model.
Lemma impossible_inputs s t : ~ effect_inputs impossible_model impossible_declarations s t.
Proof.
  intro related. destruct (related arg (EffectData TNat 1%positive) (lookup_singleton_eq _ _))
    as [a [b [_ [_ [_ [_ contradiction]]]]]]. exact contradiction.
Qed.
Example unsatisfiable_context : API.verdict CompletedExecutions impossible_context
  (tret (vfvar arg)) (CTDot ∅ (CTPersist number)) = Unknown.
Proof. reflexivity. Qed.
(** Two closures implement the same abstract private-result signature.
    Their distinct return values remain visible to a private observer. *)
Definition reader_contract := EffectArrow PublicNat PublicNat.
Lemma private_callbacks M n k : related_value M (EffectArrow reader_contract SecretNat)
  (RegisterIteration.constant (vnat n)) (RegisterIteration.constant (vnat k)).
Proof.
  split; [split; [reflexivity|apply RegisterIteration.constant_scope; constructor]|].
  split; [split; [reflexivity|apply RegisterIteration.constant_scope; constructor]|].
  intros x y args u v U V. destruct (related_closed _ _ _ _ args) as [[_ Lx] [_ Ly]].
  apply (proj1 (RegisterIteration.constant_run (vnat n) x (LC_const _) Lx u)) in U.
  apply (proj1 (RegisterIteration.constant_run (vnat k) y (LC_const _) Ly v)) in V.
  subst u v. repeat split; try constructor; eauto.
Qed.
Example different_callbacks M : related_value M (EffectArrow reader_contract SecretNat)
  (RegisterIteration.constant (vnat 0)) (RegisterIteration.constant (vnat 1)).
Proof. apply private_callbacks. Qed.
Example invalid_step_diagnostic : API.check_context_type CompletedExecutions
  PrivateLength.invalid_step PrivateLength.program PrivateLength.target =
  API.UnknownBecause API.RecursiveContractUnavailable.
Proof. reflexivity. Qed.
Definition empty_effects := public_nat_context CtxEmpty ∅ (fun _ _ _ => True).
Definition select_first other := tmatch (vconst (cbool true)) (tret (vnat 0)) (tret other).
Example incompatible_branches :
  API.infer_context_type CompletedExecutions empty_effects (select_first (vconst cunit)) = None.
Proof. reflexivity. Qed.
Example dangling_branch :
  API.infer_context_type CompletedExecutions empty_effects (select_first (vbvar 0)) = None.
Proof. reflexivity. Qed.
Example relational_only :
  API.infer_context_type CompletedExecutions
    (public_nat_context CtxEmpty {[arg := PublicNat]} (fun _ _ _ => True))
    (tret (vfvar arg)) = None.
Proof. reflexivity. Qed.
Example unrelated_extra_binding :
  API.infer_context_type CompletedExecutions
    (public_nat_context CtxEmpty {[arg := PublicNat]} (fun _ _ _ => True))
    (tret (vnat 0)) = None.
Proof. reflexivity. Qed.
Example duplicate_binding :
  API.infer_context_type CompletedExecutions
    (public_nat_context (CtxComma environment environment) {[arg := PublicNat]} (fun _ _ _ => True))
    (tret (vnat 0)) = None.
Proof. reflexivity. Qed.
Example compatible_branches :
  option_map (@proj1_sig _ _) (API.infer_context_type CompletedExecutions empty_effects
    (select_first (vnat 1))) = Some (ExactNat 0).
Proof. reflexivity. Qed.
End CheckerAPI.
