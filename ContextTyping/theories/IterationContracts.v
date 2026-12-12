From ContextTyping Require Export EffectChecking.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import NatIteration Instantiation InstantiationProps LocallyNamelessProps ErasedInference BasicTypingProps.
From ContextBase Require Import BaseTactics.
From ContextStore Require Import StoreInterface.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** The invariant relates actual accumulator values. Every completed loop
    with a successor count factors into an actual recursive prefix and step. *)
Inductive iterates (f seed : value) : nat -> value -> Prop :=
| iterated_seed : iterates f seed 0 seed
| iterated_step n x y : iterates f seed n x -> steps (tapp f x) (tret y) -> iterates f seed (S n) y.

Lemma iterate_completions A a f n w : lc_value a -> lc_value f ->
  (steps (tapp (iterate A a f) (vnat n)) (tret w) <-> iterates f a n w).
Proof.
  intros La Lf. induction n as [|n IH] in w |- *.
  - rewrite (proj2 (advance_exact _ _ _ (iterate_zero _ _ _ La Lf) (LC_app _ _ (iterate_lc A _ _ La Lf) (LC_const _)))).
    rewrite (ret_runs_to _ La w). split; intro H; [subst; constructor|inversion H; reflexivity].
  - destruct (advance_exact _ _ _ (iterate_successor _ _ _ n La Lf) (LC_app _ _ (iterate_lc A _ _ La Lf) (LC_const _))) as [L run].
    rewrite run, reduction_lete_iff by exact (proj2 (proj1 (lc_lete_iff_body _ _) L)).
    split.
    + intros [x [R Sx]]. apply IH in R. cbn [open_tm open_value] in Sx.
      rewrite (open_rec_lc_value _ Lf) in Sx. econstructor; eassumption.
    + intro H. inversion H; subst. eexists; split; [apply IH; eassumption|].
      cbn [open_tm open_value]. rewrite (open_rec_lc_value _ Lf). assumption.
Qed.

Lemma iterates_relational (P : value -> value -> Prop) f g a b n u v :
  P a b -> (forall x y u v, P x y -> steps (tapp f x) (tret u) -> steps (tapp g y) (tret v) -> P u v) ->
  iterates f a n u -> iterates g b n v -> P u v.
Proof.
  intros seed step left. induction left in v |- *; intro right; inversion right; subst; eauto.
Qed.

Lemma instantiate_iteration (σ : env) A a f :
  msubst σ (iterate A a f) = iterate A (msubst σ a) (msubst σ f).
Proof.
  pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
  - reflexivity.
  - intros x v r Hfresh Hfold IH. rewrite !Hfold. exact (f_equal (fun t : value => value_subst x v t) IH).
Qed.

Lemma lambda_invariant G T A body x :
  x ∉ dom G ∪ fv_tm body ->
  effect_derivation (<[x := T]> G) (open_tm 0 (vfvar x) body) T ->
  body_tm body -> forall M (s t : env), dom s ⊆ dom G -> dom t ⊆ dom G ->
  closed_env s -> closed_env t -> lc_env s -> lc_env t -> effect_inputs M G s t ->
  forall a b u v, related_value M T a b ->
  steps (tapp (msubst s (vlam A body)) a) (tret u) ->
  steps (tapp (msubst t (vlam A body)) b) (tret v) -> related_value M T u v.
Proof.
  intros fresh derive scope M s t Ds Dt Cs Ct Ls Lt rows a b u v rel Ru Rv.
  destruct (related_closed _ _ _ _ rel) as [[Ca La] [Cb Lb]].
  rewrite msubst_vlam in Ru,Rv. apply reduction_beta in Ru,Rv; [|exact Lb|exact La].
  rewrite <- (msubst_intro_open_tm body 0 a x s) in Ru by (assumption || set_solver).
  rewrite <- (msubst_intro_open_tm body 0 b x t) in Rv by (assumption || set_solver).
  assert (opened : lc_tm (open_tm 0 (vfvar x) body)) by (apply body_open_tm; [exact scope|constructor]).
  eapply (derive opened M (<[x := a]> s) (<[x := b]> t)); [ | | | | | | |exact Ru|exact Rv].
  - rewrite (dom_insert_L s x a), (dom_insert_L G x T); set_solver.
  - rewrite (dom_insert_L t x b), (dom_insert_L G x T); set_solver.
  - now apply map_Forall_insert_2.
  - now apply map_Forall_insert_2.
  - now apply map_Forall_insert_2.
  - now apply map_Forall_insert_2.
  - exact (effect_inputs_insert _ _ _ _ _ _ _ _ rows rel).
Qed.

Definition contract_subtype A B :=
  if decide (A = B) then true else
  match A,B with ExactNat _,PublicNat | ExactNat _,SecretNat | PublicNat,SecretNat => true | _,_ => false end.
Lemma contract_subtype_sound M A B a b : contract_subtype A B = true ->
  related_value M A a b -> related_value M B a b.
Proof.
  unfold contract_subtype. destruct decide as [->|]; [auto|].
  destruct A,B; try discriminate.
  all: intros _ [Ca [Cb H]]; split; [exact Ca|]; split; [exact Cb|].
  all: cbn in H |- *; destruct H as [H K] || idtac.
  all: firstorder.
Qed.
Definition accepts_value G a T :=
  match variable_effect G a with Some A => contract_subtype A T | None => false end.
Lemma accepts_value_sound M G s t a T : closed_env s -> closed_env t -> effect_inputs M G s t ->
  accepts_value G a T = true -> related_value M T (msubst s a) (msubst t a).
Proof.
  intros Cs Ct R. unfold accepts_value. destruct (variable_effect G a) as [A|] eqn:H; [|discriminate].
  intro E. eapply contract_subtype_sound; [exact E|eapply variable_effect_sound; eassumption].
Qed.

Lemma invariant_iteration G T A seed body count :
  accepts_value G seed T = true -> accepts_value G count PublicNat = true ->
  body_tm body ->
  let x := fresh_for (dom G ∪ fv_tm body) in
  effect_derivation (<[x := T]> G) (open_tm 0 (vfvar x) body) T ->
  effect_derivation G (tapp (iterate A seed (vlam A body)) count) T.
Proof.
  cbv zeta. intros seed_ok count_ok scope derive _ M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv.
  pose proof (accepts_value_sound M G s t _ _ Cs Ct rows seed_ok) as seeds.
  destruct (related_closed _ _ _ _ seeds) as [[_ Lseed] [_ Rseed]].
  destruct (accepts_value_sound M G s t _ _ Cs Ct rows count_ok) as [_ [_ [n [Lcount Rcount]]]].
  assert (Ll : lc_value (msubst s (vlam A body))) by (apply msubst_lc; [exact Ls|now apply lc_lam_iff_body]).
  assert (Lr : lc_value (msubst t (vlam A body))) by (apply msubst_lc; [exact Lt|now apply lc_lam_iff_body]).
  rewrite msubst_tapp, instantiate_iteration, Lcount in Ru.
  rewrite msubst_tapp, instantiate_iteration, Rcount in Rv.
  apply iterate_completions in Ru,Rv; try assumption.
  eapply iterates_relational; [exact seeds| |exact Ru|exact Rv].
  eapply lambda_invariant; [apply fresh_for_not_in|exact derive|exact scope|exact Ds|exact Dt|exact Cs|exact Ct|exact Ls|exact Lt|exact rows].
Qed.

Definition derive_iteration (fuel : nat) (G : gmap atom effect_type) T A seed body count :
    option (effect_derivation G (tapp (iterate A seed (vlam A body)) count) T).
Proof.
  set (x := fresh_for (dom G ∪ fv_tm body)).
  destruct (decide (accepts_value G seed T = true)) as [seed_ok|]; [|exact None].
  destruct (decide (accepts_value G count PublicNat = true)) as [count_ok|]; [|exact None].
  destruct (decide (erased_value fuel (erase_effect <$> G) [] (vlam A body) = Some (TArrow A A))) as [well|]; [|exact None].
  destruct (decide (infer_effect fuel (<[x := T]> G) (open_tm 0 (vfvar x) body) = Some T)) as [step_ok|]; [|exact None].
  apply Some, invariant_iteration; [exact seed_ok|exact count_ok| |exact (infer_effect_sound _ _ _ _ step_ok)].
  apply (proj1 (lc_lam_iff_body A body)), (basic_typing_regular_value (erase_effect <$> G) _ (TArrow A A)),
      (proj1 (erased_inference_sound fuel)); exact well.
Defined.
Definition check_iteration (fuel : nat) (C : effect_context) X A seed body count :=
  check_derived_effect fuel C (tapp (iterate A seed (vlam A body)) count) X
    (derive_iteration fuel (relational_bindings C) (observed_contract C) A seed body count).

#[export] Hint Extern 0 (SecurityAnswer CompletedExecutions ?C ?e ?T) =>
  (lazymatch type of C with effect_context =>
    lazymatch eval hnf in T with CTDot ?X _ =>
      lazymatch eval hnf in e with
      | tapp (iterate ?A ?seed ?f) ?count =>
        lazymatch eval hnf in f with vlam _ ?body => exact (check_iteration 128 C X A seed body count) end
      end end end) : typeclass_instances.

Lemma compose_let G rhs body I T x : x ∉ dom G ∪ fv_tm body ->
  effect_derivation G rhs I ->
  effect_derivation (<[x := I]> G) (open_tm 0 (vfvar x) body) T ->
  effect_derivation G (tlete rhs body) T.
Proof.
  intros fresh first next L M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv.
  apply lc_lete_iff_body in L as [Lrhs Lbody].
  rewrite msubst_lete in Ru,Rv. apply reduction_lete in Ru as [a [R U]].
  apply reduction_lete in Rv as [b [S V]]. pose proof (first Lrhs M s t Ds Dt Cs Ct Ls Lt rows a b R S) as rel.
  destruct (related_closed _ _ _ _ rel) as [[Ca La] [Cb Lb]].
  rewrite <- (msubst_intro_open_tm body 0 a x s) in U by (assumption || set_solver).
  rewrite <- (msubst_intro_open_tm body 0 b x t) in V by (assumption || set_solver).
  assert (opened : lc_tm (open_tm 0 (vfvar x) body)) by (apply body_open_tm; [exact Lbody|constructor]).
  eapply (next opened M (<[x:=a]>s) (<[x:=b]>t)); [ | | | | | | |exact U|exact V].
  - rewrite !dom_insert_L; set_solver.
  - rewrite !dom_insert_L; set_solver.
  - now apply map_Forall_insert_2.
  - now apply map_Forall_insert_2.
  - now apply map_Forall_insert_2.
  - now apply map_Forall_insert_2.
  - exact (effect_inputs_insert _ _ _ _ _ _ _ _ rows rel).
Qed.
(** An abstract step must preserve the same accumulator relation on
    every call, including calls after a different private-state update. *)
Lemma iteration_by_contract G T A seed f count :
  accepts_value G seed T = true -> accepts_value G count PublicNat = true ->
  accepts_value G f (EffectArrow T T) = true ->
  effect_derivation G (tapp (iterate A seed f) count) T.
Proof.
  intros seed_ok count_ok step_ok _ M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv.
  pose proof (accepts_value_sound M G s t _ _ Cs Ct rows seed_ok) as seeds.
  destruct (related_closed _ _ _ _ seeds) as [[_ La] [_ Lb]].
  destruct (accepts_value_sound M G s t _ _ Cs Ct rows count_ok) as [_ [_ [n [L R]]]].
  destruct (accepts_value_sound M G s t _ _ Cs Ct rows step_ok) as [[_ Lf] [[_ Lg] preserve]].
  rewrite msubst_tapp, instantiate_iteration, L in Ru.
  rewrite msubst_tapp, instantiate_iteration, R in Rv.
  apply iterate_completions in Ru,Rv; try assumption.
  eapply iterates_relational; [exact seeds| |exact Ru|exact Rv].
  intros x y a b related. exact (preserve x y related a b).
Qed.

Definition derive_step (fuel : nat) G T A seed f count :
    option (effect_derivation G (tapp (iterate A seed f) count) T).
Proof.
  destruct (decide (accepts_value G f (EffectArrow T T) = true)) as [step_ok|].
  - destruct (decide (accepts_value G seed T = true)) as [seed_ok|]; [|exact None].
    destruct (decide (accepts_value G count PublicNat = true)) as [count_ok|]; [|exact None].
    exact (Some (iteration_by_contract _ _ _ _ _ _ seed_ok count_ok step_ok)).
  - destruct f as [| | |B body|]; [exact None|exact None|exact None| |exact None].
    destruct (decide (B = A)) as [->|]; [exact (derive_iteration fuel G T A seed body count)|exact None].
Defined.

Definition check_iteration_let (fuel : nat) (C : effect_context) X A seed f count rest :
    SecurityAnswer CompletedExecutions C (tlete (tapp (iterate A seed f) count) rest)
      (CTDot X (CTPersist (CTOver TNat qual_top))).
Proof.
  apply (check_derived_effect fuel).
  set (G := relational_bindings C). set (T := observed_contract C).
  destruct (variable_effect G seed) as [I|]; [|exact None].
  destruct (derive_step fuel G I A seed f count) as [loop|]; [|exact None].
  set (x := fresh_for (dom G ∪ fv_tm rest)).
  destruct (decide (infer_effect fuel (<[x:=I]>G) (open_tm 0 (vfvar x) rest) = Some T)) as [H|]; [|exact None].
  apply Some. eapply (compose_let _ _ _ _ _ x); [apply fresh_for_not_in|exact loop|exact (infer_effect_sound _ _ _ _ H)].
Defined.
#[export] Hint Extern 0 (SecurityAnswer CompletedExecutions ?C ?e ?T) =>
  (lazymatch type of C with effect_context => lazymatch eval hnf in T with CTDot ?X _ =>
    lazymatch eval hnf in e with tlete ?lhs ?rest =>
      lazymatch eval hnf in lhs with tapp (iterate ?A ?seed ?f) ?count =>
        exact (check_iteration_let 128 C X A seed f count rest)
      end end end end) : typeclass_instances.

Lemma iterates_cons f seed n y :
  iterates f seed (S n) y <-> exists x, steps (tapp f seed) (tret x) /\ iterates f x n y.
Proof.
  induction n as [|n IH] in y |- *.
  - split.
    + intros H. inversion H; subst. match goal with R : iterates _ _ 0 _ |- _ => inversion R; subst end. eauto using iterated_seed.
    + intros [x [R H]]. inversion H; subst. eauto using iterated_step,iterated_seed.
  - split.
    + intros H. inversion H; subst. apply IH in H1 as [first [initial prefix]].
      eauto using iterated_step.
    + intros [x [R H]]. inversion H; subst. eapply iterated_step; [apply IH; eauto|eassumption].
Qed.

Lemma let_prefix_exact e b a : lc_tm (tlete e b) -> runs_to e a ->
  lc_tm (open_tm 0 a b) /\ forall w, steps (tlete e b) (tret w) <-> steps (open_tm 0 a b) (tret w).
Proof.
  intros L R. pose proof (proj2 (proj1 (lc_lete_iff_body _ _) L)) as body.
  split; [apply body_open_tm; [exact body|apply lc_ret_iff_value; eapply steps_regular2; apply R; reflexivity]|].
  intro w. rewrite reduction_lete_iff by exact body. split.
  - intros [y [E H]]. apply R in E. now subst y.
  - intros H. exists a. split; [apply R; reflexivity|exact H].
Qed.
