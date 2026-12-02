From ContextTyping Require Export ProgramInference.
From ContextTyping Require Import Soundness.
From ContextTypeLanguage Require Import WF.
From ContextLogic Require Import FormulaSemantics FormulaConnectives.
From ContextStore Require Import Store.
From ContextBasicDenotation Require Import TermEval TermOpen TermTLet TermSyntax RelevantEnvRegular.
From ContextAlgebra Require Import ResourceInterface.
From CoreLang Require Import StrongNormalization BasicTypingProps.
From Stdlib Require Import List.
Import ListNotations.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Fixpoint residual_numeric {A} `{Countable A} (p : computation A) (t : list nat) : numeric :=
  match p with
  | finish a => number (encode_nat a)
  | diverge => no_return
  | branch b p q => test b (residual_numeric p t) (residual_numeric q t)
  | ObservationTyping.choose p q => alternatives (residual_numeric p t) (residual_numeric q t)
  | draw f => match t with [] => no_return | n::s => residual_numeric (f n) s end
  | call p => force (residual_numeric p t)
  end.
Lemma residual_term {A} `{Countable A} (p : computation A) t :
  residual p t emit_value = term (residual_numeric p t).
Proof. induction p in t |- *; cbn [residual residual_numeric term]; try reflexivity.
  - now rewrite IHp1,IHp2.
  - now rewrite IHp1,IHp2.
  - destruct t; auto.
  - now rewrite IHp.
Qed.

Lemma closed_typing_total e τ (H : has_context_type concrete_Φ ∅ CtxEmpty e τ) :
  must_terminating e.
Proof.
  assert (Hctx : res_models res_unit (Denotation.Context.ctx_denote_under ∅ CtxEmpty)).
  { cbn [Denotation.Context.ctx_denote_under ctx_fv]. apply res_models_and_intro_from_models;
      [apply ContextBasicDenotation.BasicTypingFormula.basic_world_formula_empty|apply FormulaSemantics.res_models_true]. }
  pose proof (concrete_Fundamental _ _ _ _ H _ Hctx) as Hd.
  pose proof (Denotation.Context.ty_denote_under_total _ _ _ _ _ Hd) as Ht.
  apply expr_total_formula_to_atom_world in Ht as [_ Ht].
  specialize (Ht (lstore_lift_free (∅ : gmap atom value)) ltac:(exists ∅; split; reflexivity)).
  assert (E : tm_lvars e = ∅).
  { pose proof (ContextTyping.TypingRegular.typing_erase _ _ _ _ H) as Hb.
    rewrite tm_lvars_lc_eq_atoms by (eapply basic_typing_regular_tm; exact Hb).
    rewrite (basic_typing_closed_tm _ _ Hb). apply RelevantEnvRegular.lvars_of_atoms_empty. }
  now rewrite instantiate_no_vars in Ht by exact E.
Qed.
Theorem synth_residual_classifies {A} `{Countable A} (p : computation A) tape :
  (exists τ, synthesize CtxEmpty (residual p tape emit_value) = Some τ) <->
  (exists τ, has_context_type concrete_Φ ∅ CtxEmpty (residual p tape emit_value) τ).
Proof. split; [intros [τ Hτ]; exists τ; now apply synthesize_sound|].
  rewrite residual_term. intros [τ Hτ]. apply closed_typing_total,total_exact in Hτ.
  rewrite synth_term by exact I. rewrite Hτ. eauto. Qed.

Theorem infer_numeric u `{OpenSynthesis CtxEmpty (term u)} :
  infer_context_type CtxEmpty (term u) =
  if totalb u then Some (range_type (outputs u)) else None.
Proof.
  unfold infer_context_type. rewrite synth_term by exact I.
  destruct (totalb u) eqn:T; [reflexivity|].
  destruct open_answer as [τ|] eqn:E; [|reflexivity].
  apply open_sound,closed_typing_total,total_exact in E. congruence.
Qed.

Definition whole_type {A} `{Countable A} (p : computation A) tape :=
  infer_context_type CtxEmpty (residual p tape emit_value).
Definition whole_contract {A} `{Countable A} (p : computation A) tape :=
  range_type (outputs (residual_numeric p tape)).
Definition whole_check {A} `{Countable A} (p : computation A) tape r :=
  check_context_type CtxEmpty (residual p tape emit_value) (range_type r).
Lemma whole_check_exact {A} `{Countable A} (p : computation A) tape r :
  whole_check p tape r = check_exact (residual_numeric p tape) r.
Proof. change (check_range CtxEmpty (residual p tape emit_value) r || false =
    check_exact (residual_numeric p tape) r)%bool.
  rewrite Bool.orb_false_r,residual_term,check_range_term by exact I. reflexivity. Qed.
Lemma whole_check_own {A} `{Countable A} (p : computation A) tape :
  whole_check p tape (outputs (residual_numeric p tape)) = totalb (residual_numeric p tape).
Proof. rewrite whole_check_exact. unfold check_exact.
  now rewrite check_own_range,included_refl,Bool.andb_true_r. Qed.
Lemma whole_type_exact {A} `{Countable A} (p : computation A) tape :
  whole_type p tape =
    if totalb (residual_numeric p tape) then Some (whole_contract p tape) else None.
Proof. unfold whole_type,whole_contract,infer_context_type. rewrite residual_term,synth_term by exact I.
  destruct (totalb _); reflexivity. Qed.
Lemma whole_type_sound {A} `{Countable A} (p : computation A) tape τ :
  whole_type p tape = Some τ -> has_context_type concrete_Φ ∅ CtxEmpty (residual p tape emit_value) τ.
Proof. apply infer_context_type_sound. Qed.
Lemma whole_type_none {A} `{Countable A} (p : computation A) tape :
  whole_type p tape = None <-> forall τ, ~has_context_type concrete_Φ ∅ CtxEmpty (residual p tape emit_value) τ.
Proof. rewrite whole_type_exact. destruct (totalb (residual_numeric p tape)) eqn:T.
  - split; [discriminate|intro Hn; exfalso; eapply Hn,whole_type_sound; rewrite whole_type_exact,T; reflexivity].
  - split; [|reflexivity]. intros _ τ Ht. rewrite residual_term in Ht.
    apply closed_typing_total,total_exact in Ht. congruence.
Qed.

(** Keep precisely the completing alternatives. A total tree is returned verbatim. *)
Definition merge_live (p q : option numeric) :=
  match p,q with Some x,Some y => Some (alternatives x y) | Some x,None => Some x | None,t => t end.
Fixpoint live (u : numeric) : option numeric :=
  match u with
  | no_return => None
  | number _ | arbitrary => Some u
  | test b p q => if b then live p else live q
  | alternatives p q => merge_live (live p) (live q)
  | force p => option_map force (live p)
  end.
Definition completing_part u := if totalb u then Some u else live u.
Definition observations p := match p with Some u => outputs u | None => listed [] end.

Lemma merge_live_exact p q n : contains (observations (merge_live p q)) n <->
  contains (observations p) n \/ contains (observations q) n.
Proof. destruct p,q; cbn [merge_live observations outputs]; try apply contains_combine; cbn; tauto. Qed.
Lemma live_exact u n : contains (observations (live u)) n <-> contains (outputs u) n.
Proof.
  induction u; cbn [live outputs observations]; try reflexivity.
  - destruct b; auto.
  - rewrite merge_live_exact,contains_combine. tauto.
  - destruct (live u); exact IHu.
Qed.
Lemma live_total u : forall t, live u = Some t -> totalb t = true.
Proof.
  induction u; cbn [live]; intros t H; try (inversion H; reflexivity); try discriminate.
  - destruct b; eauto.
  - destruct (live u1) eqn:E1, (live u2) eqn:E2; inversion H; subst; simpl; auto.
    rewrite (IHu1 _ eq_refl),(IHu2 _ eq_refl); reflexivity.
  - destruct (live u) eqn:E; inversion H; subst; simpl; auto.
Qed.
Lemma part_exact u n : contains (observations (completing_part u)) n <-> contains (outputs u) n.
Proof. unfold completing_part. destruct (totalb u); [reflexivity|apply live_exact]. Qed.
Lemma part_total u t : completing_part u = Some t -> totalb t = true.
Proof. unfold completing_part; destruct (totalb u) eqn:E; [intros H; now inversion H; subst|apply live_total]. Qed.

Definition completing_term e := match checked_numeric e with
  | Some u => option_map term (completing_part u) | None => None end.

Lemma completing_term_preserves u candidate (E : completing_term (term u) = Some candidate) v :
  steps (term u) (tret v) <-> steps candidate (tret v).
Proof.
  unfold completing_term in E. rewrite checked_term in E.
  destruct (completing_part u) as [t|] eqn:P; inversion E; subst.
  rewrite !outputs_exact. split; intros [n [Hn ->]]; exists n; split; try reflexivity;
  pose proof (part_exact u n) as H; rewrite P in H; apply H; assumption.
Qed.

(** Read the inferred over qualifier on the singleton result store. *)
Definition accepts (τ : context_ty) (c : constant) :=
  match τ with
  | CTInter (CTOver _ q) (CTUnder _ _) =>
      exists s, lso_store s = {[LVBound 0 := vconst c]} /\ qual_prop q s
  | _ => False end.
Lemma accepts_range r n : accepts (range_type r) (cnat n) <-> contains r n.
Proof.
  split.
  - intros [s [Es [c [Hc E]]]]. change ((lso_store s : gmap logic_var value) !! LVBound 0 = Some (vconst c)) in E.
    rewrite Es in E. change (({[LVBound 0 := vconst (cnat n)]} : gmap logic_var value) !! LVBound 0 = Some (vconst c)) in E.
    rewrite lookup_singleton_eq in E. inversion E; subst. exact Hc.
  - intro H. exists {|storeAO_store := {[LVBound 0 := vconst (cnat n)]};
      storeAO_dom := dom_singleton_L _ _|}. split; [reflexivity|].
    exists (cnat n). split; [exact H|].
    change (({[LVBound 0 := vconst (cnat n)]} : gmap logic_var value) !! LVBound 0 = Some (vconst (cnat n))).
    apply lookup_singleton_eq.
Qed.

Definition synthesized_output e n := exists candidate τ, completing_term e = Some candidate /\
  infer_context_type CtxEmpty candidate = Some τ /\ accepts τ (cnat n).
Theorem synthesized_output_exact u n :
  synthesized_output (term u) n <-> steps (term u) (tret (vconst (cnat n))).
Proof.
  rewrite outputs_exact. unfold synthesized_output,completing_term,infer_context_type. rewrite checked_term.
  pose proof (part_exact u n) as E. destruct (completing_part u) as [t|] eqn:P.
  - change (contains (outputs t) n <-> contains (outputs u) n) in E.
    pose proof (part_total _ _ P) as Ht. split.
    + intros [candidate [τ [Ec [Es Ha]]]]. inversion Ec; subst candidate.
      rewrite synth_term in Es by exact I. rewrite Ht in Es. inversion Es; subst τ.
      exists n. split; [apply E,accepts_range; exact Ha|reflexivity].
    + intros [k [Hk Ek]]. injection Ek as ->. exists (term t),(range_type (outputs t)).
      split; [reflexivity|]. split; [rewrite synth_term,Ht by exact I; reflexivity|].
      apply accepts_range,E. exact Hk.
  - split; [intros [? [? [F _]]]; discriminate|intros [k [Hk Ek]]; injection Ek as ->; apply E in Hk; contradiction].
Qed.
Definition inferred_results {A} `{Countable A} (p : computation A) (a : A) :=
  exists tape, synthesized_output (residual p tape emit_value) (encode_nat a).
Theorem inferred_results_exact {A} `{Countable A} (p : computation A) a :
  inferred_results p a <-> image p a.
Proof.
  rewrite <- observable_exact. unfold inferred_results,observable. split.
  - intros [t Ht]. exists t. split; [rewrite residual_term in *; now apply synthesized_output_exact|apply literal_context_type].
  - intros [t [Ht _]]. exists t. rewrite residual_term in *. now apply synthesized_output_exact.
Qed.
Definition inferred_NI {I A} `{Countable A} (L : I -> I -> Prop) (p : I -> computation A) :=
  forall i j x y, L i j -> inferred_results (p i) x -> inferred_results (p j) y -> x = y.
Definition inferred_GNI {I A} `{Countable A} (L : I -> I -> Prop) (p : I -> computation A) :=
  forall i j x y, L i j -> inferred_results (p i) x -> inferred_results (p j) y -> inferred_results (p i) y.
Lemma inferred_NI_context {I A} `{Countable A} L (p : I -> computation A)
    (r : forall i, L i i) (s : forall i j, L i j -> L j i) : inferred_NI L p <-> ni_context L p.
Proof. unfold inferred_NI. setoid_rewrite inferred_results_exact. rewrite ni_context_iff, ni_rule by assumption.
  reflexivity. Qed.
Lemma inferred_GNI_context {I A} `{Countable I} `{Countable A} L (p : I -> computation A)
    (r : forall i, L i i) (s : forall i j, L i j -> L j i) : inferred_GNI L p <-> separated_GNI L p.
Proof. unfold inferred_GNI. setoid_rewrite inferred_results_exact.
  rewrite separated_GNI_iff,gni_context_iff,gni_rule by assumption. reflexivity. Qed.

Ltac synth_ni_vc :=
  rewrite <- inferred_NI_context by (intros; intuition congruence);
  unfold inferred_NI; setoid_rewrite inferred_results_exact.
Ltac synth_gni_vc :=
  rewrite <- inferred_GNI_context by (intros; intuition congruence);
  unfold inferred_GNI; setoid_rewrite inferred_results_exact.
