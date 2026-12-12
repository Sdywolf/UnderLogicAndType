From ContextTypeLanguage Require Import Syntax.
From ContextTyping Require Import EffectChecking ObservationTyping RelationalEffects.
From ContextTypingExamples Require Import H8StatePassing.
From Denotation Require Import Context Notation.
From ContextBase Require Import BaseTactics.
From ContextTyping Require Import TypingRegular.
From CoreLang Require Import Instantiation InstantiationProps BasicTypingProps.

Module ServiceEffects.
Definition state_type := EffectData TNat 1%positive.
Definition result_type := EffectData TNat 2%positive.
Definition F_type := EffectArrow SecretNat (EffectArrow state_type state_type).
Definition G_type := EffectArrow SecretNat (EffectArrow state_type result_type).
Definition public_key := 6%positive.
Definition environment := CtxComma (H8StatePassing.environment H8StatePassing.data)
    (CtxBind public_key H8StatePassing.data).
Definition bindings : gmap atom effect_type :=
  <[1%positive := F_type]> (<[2%positive := G_type]> (<[3%positive := SecretNat]>
    (<[4%positive := SecretNat]> (<[5%positive := state_type]> (<[public_key := PublicNat]> ∅))))).
Definition target := CTDot {[LVFree public_key]} (CTPersist H8StatePassing.data).

Section Service.
Context {S : Type} `{Countable S}.
Variable pub : S -> nat.
Variable E : S -> value.
Definition state_pair a b := exists s t, a = E s /\ b = E t /\ pub s = pub t.
Definition result_pair := H8StatePassing.public_result_agreement pub.
Definition model : effect_model := fun label =>
  match label with xH => state_pair | xO xH => result_pair | _ => fun _ _ => False end.
Definition view v : option nat :=
  match v with
  | vconst (cnat n) => (fun p : bool * S => encode_nat (pub (snd p), fst p)) <$> decode_nat n
  | _ => None end.
Lemma view_encoded (b : bool) (s : S) :
  view (vconst (literal (b,s))) = Some (encode_nat (pub s,b)).
Proof. unfold view,literal. rewrite decode_encode_nat. reflexivity. Qed.

Definition annotated : effect_context.
Proof.
  refine {| ordinary_context := environment; relational_bindings := bindings; predicate_model := model;
    observed_contract := result_type; public_observation := view |}.
  intros u v [_ [_ [b [s [t [-> [-> same]]]]]]]. rewrite !view_encoded, same. eauto.
Defined.

Example open_service_checked :
  check_security_type CompletedExecutions annotated H8StatePassing.body target = Verified.
Proof. reflexivity. Qed.
Theorem conditional_derivation : annotated_judgment annotated H8StatePassing.body CompletedExecutions target.
Proof. exact (check_security_type_sound _ _ _ _ open_service_checked). Qed.

Definition mismatched_context : effect_context :=
  {| ordinary_context := environment; relational_bindings := <[1%positive := EffectArrow SecretNat (EffectArrow state_type SecretNat)]> bindings;
     predicate_model := model; observed_contract := result_type; public_observation := view;
     observation_law := observation_law annotated |}.
Example missing_intermediate_invariant :
  check_security_type CompletedExecutions mismatched_context H8StatePassing.body target = Unknown.
Proof. reflexivity. Qed.
Example total_mode_result :
  check_security_type TotalCorrectness annotated H8StatePassing.body target = Unknown.
Proof. reflexivity. Qed.

(** Both state and result contracts allow different private final stores. *)
Definition first_spec : state_effect_contract S nat unit :=
  {| effect_pre := fun s _ t _ => pub s = pub t;
     effect_post := fun _ _ _ _ s _ t _ => pub s = pub t |}.
Definition second_spec : state_effect_contract S nat bool :=
  {| effect_pre := fun s _ t _ => pub s = pub t;
     effect_post := fun _ _ _ _ s b t d => b = d /\ pub s = pub t |}.

Lemma service_pre (a b s t : value) :
  related_value model SecretNat a b -> related_value model state_type s t ->
  exists i j u v, a = vnat i /\ b = vnat j /\ s = E u /\ t = E v /\ pub u = pub v.
Proof. intros [_ [_ [[i ->] [j ->]]]] [_ [_ [u [v [-> [-> Hpub]]]]]]. exists i,j,u,v; auto. Qed.

Lemma first_binding f : closed_argument f -> (forall s, closed_argument (E s)) ->
  H8StatePassing.first_contract pub E f -> related_value model F_type f f.
Proof.
  intros cf cells F. apply (effect_contract_arrow first_spec model SecretNat state_type state_type
    vnat E (fun s _ => E s) f cf).
  - intros; eapply service_pre; eassumption.
  - intros s i t j u [] v [] same. split; [apply cells|]. split; [apply cells|].
    exists u,v; auto.
  - intros s i t j u v P Ru Rv. destruct (F i j s t u v P Ru Rv) as [a [b [-> [-> Q]]]].
    exists a,tt,b,tt. auto.
Qed.
Lemma second_binding g : closed_argument g -> H8StatePassing.second_contract pub E g ->
  related_value model G_type g g.
Proof.
  intros cg G. apply (effect_contract_arrow second_spec model SecretNat state_type result_type
    vnat E (fun s b => vconst (literal (b,s))) g cg).
  - intros; eapply service_pre; eassumption.
  - intros s i t j u b v d [-> Eq]. split; [split; [reflexivity|constructor]|].
    split; [split; [reflexivity|constructor]|]. exists d,u,v. auto.
  - intros s i t j u v P Ru Rv. destruct (G i j s t u v P Ru Rv) as [b [u' [v' [-> [-> Q]]]]].
    exists u',b,v',b. cbn [second_spec effect_post]; auto.
Qed.
Definition service_row f g h k s : gmap atom value :=
  <[1%positive := f]> (<[2%positive := g]> (<[3%positive := vnat h]>
    (<[4%positive := vnat k]> (<[5%positive := E s]> (<[public_key := vnat (pub s)]> ∅))))).

Lemma secret_arguments n m : related_value model SecretNat (vnat n) (vnat m).
Proof. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. split; eauto. Qed.
Lemma public_argument n : related_value model PublicNat (vnat n) (vnat n).
Proof. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. exists n; auto. Qed.

Lemma source_rows f g h k h' k' s t :
  closed_argument f -> closed_argument g -> (forall u, closed_argument (E u)) ->
  H8StatePassing.first_contract pub E f -> H8StatePassing.second_contract pub E g ->
  pub s = pub t -> effect_inputs model bindings (service_row f g h k s) (service_row f g h' k' t).
Proof.
  intros cf cg cells F G same. unfold bindings,service_row.
  repeat apply effect_inputs_insert.
  - intros x T eq. rewrite lookup_empty in eq; discriminate.
  - rewrite same. apply public_argument.
  - split; [apply cells|]. split; [apply cells|]. exists s,t; auto.
  - apply secret_arguments.
  - apply secret_arguments.
  - now apply second_binding.
  - now apply first_binding.
Qed.

Lemma row_hygiene f g h k s :
  closed_argument f -> closed_argument g -> closed_argument (E s) ->
  closed_env (service_row f g h k s) /\ lc_env (service_row f g h k s).
Proof.
  intros [F Lf] [G Lg] [U Lu]. unfold service_row, closed_env, lc_env. split;
    repeat apply map_Forall_insert_2; first [assumption|reflexivity|apply map_Forall_empty|constructor].
Qed.

Lemma instantiate_client σ f g h k s :
  msubst σ (H8StatePassing.client f g h k s) =
  H8StatePassing.client (msubst σ f) (msubst σ g) (msubst σ h) (msubst σ k) (msubst σ s).
Proof.
  pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
  - reflexivity.
  - intros x v r Hfresh Hfold IH. rewrite !Hfold. exact (f_equal (fun e : tm => tm_subst x v e) IH).
Qed.
Lemma source_instantiation f g h k s : closed_env (service_row f g h k s) ->
  msubst (service_row f g h k s) H8StatePassing.body =
    H8StatePassing.client f g (vnat h) (vnat k) (E s).
Proof.
  intros HC. unfold H8StatePassing.body. rewrite instantiate_client.
  f_equal; apply (msubst_fvar_lookup_closed _ _ _ HC); reflexivity.
Qed.

(** The scalar observer is a ghost read of the encoded source result. For
    every admissible source execution it returns exactly the public pair.
    No decoding or callback execution precedes checking. *)
Theorem source_public_pair f g h k h' k' s t u v :
  closed_argument f -> closed_argument g -> (forall w, closed_argument (E w)) ->
  H8StatePassing.first_contract pub E f -> H8StatePassing.second_contract pub E g ->
  pub s = pub t ->
  steps (H8StatePassing.client f g (vnat h) (vnat k) (E s)) (tret u) ->
  steps (H8StatePassing.client f g (vnat h') (vnat k') (E t)) (tret v) ->
  exists (b : bool) (final final' : S), u = vconst (literal (b,final)) /\ v = vconst (literal (b,final')) /\
    pub final = pub final' /\ view u = Some (encode_nat (pub final,b)) /\ view v = Some (encode_nat (pub final',b)).
Proof.
  intros cf cg cells F G same Ru Rv. pose proof (source_rows f g h k h' k' s t cf cg cells F G same) as inputs.
  destruct (row_hygiene f g h k s cf cg (cells s)) as [Cs Ls].
  destruct (row_hygiene f g h' k' t cf cg (cells t)) as [Ct Lt].
  rewrite <- (source_instantiation _ _ _ _ _ Cs) in Ru. rewrite <- (source_instantiation _ _ _ _ _ Ct) in Rv.
  assert (inferred : infer_effect 128 bindings H8StatePassing.body = Some result_type) by reflexivity.
  assert (L : lc_tm H8StatePassing.body) by (eapply context_typing_wf_lc_tm, (typing_wf _ _ _ _ H8StatePassing.state_client_typed)).
  assert (D : forall a b c d w, dom (service_row a b c d w) ⊆ dom bindings).
  { intros. unfold service_row, bindings. repeat rewrite dom_insert_L. set_solver. }
  destruct (infer_effect_sound _ _ _ _ inferred L model _ _ (D _ _ _ _ _) (D _ _ _ _ _)
    Cs Ct Ls Lt inputs _ _ Ru Rv) as [_ [_ [b [l [r [-> [-> eq]]]]]]].
  exists b,l,r. rewrite !view_encoded. auto.
Qed.
End Service.
Example private_parts_can_differ :
  state_pair (@fst nat nat) (fun s => vconst (literal s))
    (vconst (literal (7,4))) (vconst (literal (7,9))).
Proof. exists (7,4), (7,9); auto. Qed.
End ServiceEffects.
