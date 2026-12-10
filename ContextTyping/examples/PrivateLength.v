From ContextTyping Require Import IterationContracts ObservationTyping.
From ContextTypingExamples Require Import HigherOrderNI.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import Sugar NatIteration IndexedList BranchSteps ErasedInference BasicTypingProps Instantiation InstantiationProps.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List Lia.
Import ListNotations.

Module PrivateLength.
Definition number := CTOver TNat qual_top.
Definition increment_type := EffectArrow SecretNat (EffectArrow PublicNat PublicNat).
Definition reader_type := EffectArrow PublicNat SecretNat.
Definition environment := CtxComma (CtxBind 1%positive (CTArrow number number))
  (CtxComma (CtxBind 2%positive (CTArrow number (CTArrow number number))) (CtxBind 3%positive number)).
Definition declarations : gmap atom effect_type := <[1%positive := reader_type]>
  (<[2%positive := increment_type]> {[3%positive := PublicNat]}).
Definition model : effect_model := fun _ _ _ => True.
Definition annotated := public_nat_context environment declarations model.
Definition update reader callback := vlam TNat (tlete (tapp reader (vbvar 0))
  (tlete (tapp callback (vbvar 0)) (tapp (vbvar 0) (vbvar 2)))).
Definition client reader callback len := tapp (iterate TNat (vnat 0) (update reader callback)) len.
Definition program := client (vfvar 1%positive) (vfvar 2%positive) (vfvar 3%positive).
Definition target := CTDot {[LVFree 3%positive]} (CTPersist number).
Example private_length : check_security_type CompletedExecutions annotated program target = Verified.
Proof. reflexivity. Qed.
Example total_result : check_security_type TotalCorrectness annotated program target = Unknown.
Proof. reflexivity. Qed.
Definition secret_length := public_nat_context environment (<[3%positive := SecretNat]> declarations) model.
Example missing_length : check_security_type CompletedExecutions secret_length program target = Unknown.
Proof. reflexivity. Qed.

Definition invalid_step := public_nat_context environment
  (<[2%positive := EffectArrow SecretNat (EffectArrow PublicNat SecretNat)]> declarations) model.
Example invariant_not_preserved : check_security_type CompletedExecutions invalid_step program target = Unknown.
Proof. reflexivity. Qed.

Definition successor := vlam TNat (tprim op_plus1 (vbvar 0)).
Definition increment := vlam TNat (tret successor).
Local Ltac scoped_value T := apply (basic_typing_regular_value ∅ _ T), (proj1 (erased_inference_sound 32)); reflexivity.
Lemma successor_call n : runs_to (tapp successor (vnat n)) (vnat (S n)).
Proof.
  assert (R : advance 2 (tapp successor (vnat n)) = Some (tret (vnat (S n)))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ R (LC_app successor (vnat n) ltac:(scoped_value (TArrow TNat TNat)) (LC_const _))) w).
  apply ret_runs_to, LC_const.
Qed.
Lemma increment_call n : runs_to (tapp increment (vnat n)) successor.
Proof.
  assert (R : advance 1 (tapp increment (vnat n)) = Some (tret successor)) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ R (LC_app increment (vnat n) ltac:(scoped_value (TArrow TNat (TArrow TNat TNat))) (LC_const _))) w).
  apply ret_runs_to. scoped_value (TArrow TNat TNat).
Qed.
Lemma reader_contract xs ys : related_value model reader_type (list_reader xs) (list_reader ys).
Proof.
  split; [split; [apply list_reader_closed|apply list_reader_lc]|].
  split; [split; [apply list_reader_closed|apply list_reader_lc]|].
  intros a b [_ [_ [i [-> ->]]]] u v Ru Rv.
  apply read_list in Ru,Rv. subst u v. split; [split; [reflexivity|constructor]|].
  split; [split; [reflexivity|constructor]|]. split; eauto.
Qed.
Lemma increment_contract : related_value model increment_type increment increment.
Proof.
  assert (C : closed_argument increment) by (split; [reflexivity|scoped_value (TArrow TNat (TArrow TNat TNat))]).
  assert (S1 : closed_argument successor) by (split; [reflexivity|scoped_value (TArrow TNat TNat)]).
  split; [exact C|]. split; [exact C|]. intros a b [_ [_ [[i ->] [j ->]]]] u v Ru Rv.
  apply increment_call in Ru,Rv. subst u v. split; [exact S1|]. split; [exact S1|].
  intros a b [_ [_ [n [-> ->]]]] u v Ru Rv. apply successor_call in Ru,Rv. subst u v.
  split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto.
Qed.
Definition row xs : env := <[1%positive := list_reader xs]> (<[2%positive := increment]> {[3%positive := vnat (length xs)]}).
Lemma source_rows xs ys : length xs = length ys -> effect_inputs model declarations (row xs) (row ys).
Proof.
  intro Eq. unfold row,declarations. repeat apply effect_inputs_insert.
  - intros x T H; rewrite lookup_empty in H; discriminate.
  - rewrite Eq. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto.
  - exact increment_contract.
  - apply reader_contract.
Qed.

Lemma instantiate xs : msubst (row xs) program = client (list_reader xs) increment (vnat (length xs)).
Proof.
  assert (C : closed_env (row xs)).
  { unfold row,closed_env. repeat apply map_Forall_insert_2; first [apply list_reader_closed|reflexivity|apply map_Forall_empty]. }
  unfold program,client. rewrite msubst_tapp,instantiate_iteration.
  unfold update. rewrite msubst_vlam,!msubst_lete,!msubst_tapp.
  rewrite (msubst_fresh (row xs) (vbvar 0)), (msubst_fresh (row xs) (vbvar 2)), (msubst_fresh (row xs) (vnat 0))
    by (change (dom (row xs) ∩ ∅ = ∅); set_solver).
  repeat match goal with |- context [msubst ?σ (vfvar ?x)] => rewrite (msubst_fvar_lookup_closed σ x _ C eq_refl) end.
  reflexivity.
Qed.
Lemma update_scoped xs : lc_value (update (list_reader xs) increment).
Proof.
  assert (L := list_reader_lc xs). assert (C : lc_value increment) by (scoped_value (TArrow TNat (TArrow TNat TNat))).
  unfold update. repeat first [assumption|apply LC_lam with (L:=∅)|apply LC_lete with (L:=∅)|apply LC_app|
    apply LC_fvar|progress intros|progress cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]|
    progress rewrite (open_rec_lc_value _ L)|progress rewrite (open_rec_lc_value _ C)].
Qed.
Lemma update_call xs n : runs_to (tapp (update (list_reader xs) increment) (vnat n)) (vnat (S n)).
Proof.
  set (tail := tlete (tapp increment (vbvar 0)) (tapp (vbvar 0) (vnat n))).
  assert (R : advance 1 (tapp (update (list_reader xs) increment) (vnat n)) =
    Some (tlete (tapp (list_reader xs) (vnat n)) tail)).
  { unfold update,tail. cbn [advance successors open_tm open_value]. rewrite (open_rec_lc_value _ (list_reader_lc xs)). reflexivity. }
  destruct (advance_exact _ _ _ R (LC_app _ _ (update_scoped xs) (LC_const _))) as [L exact_runs].
  intro w. rewrite exact_runs. apply (let_runs_to _ _ (vnat (nth n xs 0))).
  - exact (proj2 (proj1 (lc_lete_iff_body _ _) L)).
  - apply read_list.
  - change (runs_to (tlete (tapp increment (vnat (nth n xs 0))) (tapp (vbvar 0) (vnat n))) (vnat (S n))).
    apply (let_runs_to _ _ successor).
    + exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (vnat n))). repeat constructor.
    + apply increment_call.
    + apply successor_call.
Qed.
Lemma encoded_run xs : runs_to (msubst (row xs) program) (vnat (length xs)).
Proof.
  rewrite instantiate. unfold client.
  pose proof (iterate_correct vnat S TNat (update (list_reader xs) increment) (fun n => LC_const _)
    (update_scoped xs) (update_call xs) (length xs) 0) as R.
  assert (N : forall n, Nat.iter n S 0 = n). { intro n. induction n; [reflexivity|]. exact (f_equal S IHn). }
  now rewrite N in R.
Qed.

(** Inputs retain all element codes, while the public ghost column is their
    length. Source adequacy and heap adequacy quantify over every source list. *)
Section Source.
Context {X : Type} `{Countable X}.
Definition source_row (xs : list X) := row (map encode_nat xs).
Lemma encoded_inputs (xs ys : list X) : length xs = length ys ->
  effect_inputs model declarations (source_row xs) (source_row ys).
Proof. intros Hlen. apply source_rows. now rewrite !length_map. Qed.
Lemma source_observations (xs : list X) w :
  steps (msubst (source_row xs) program) (tret w) <->
  exists n, image (Iteration.length_program xs) n /\ w = vnat n.
Proof.
  unfold source_row. rewrite (encoded_run _ w), length_map. unfold Iteration.length_program. split.
  - intros ->. exists (length xs). split; [apply image_bind|reflexivity].
    exists (length xs,None,length xs). split; [apply Iteration.counter_exact; reflexivity|reflexivity].
  - intros [n [R ->]]. apply image_bind in R as [p [P E]]. apply Iteration.counter_exact in P. subst p. change (length xs = n) in E. now subst n.
Qed.
Lemma heap_observations (xs : list X) r (m : gmap nat nat) w : m !! r = None ->
  (steps (msubst (source_row xs) program) (tret w) <-> exists n t,
    Iteration.count_at r xs (<[r := 0]> m) t /\ t !! r = Some n /\ w = vnat n).
Proof.
  intro fresh. rewrite source_observations. split.
  - intros [n [R ->]]. apply (Iteration.H2_heap xs r m fresh n) in R as [_ [t [Hrun read]]]. eauto.
  - intros [n [t [R [read ->]]]]. exists n; split; [apply (Iteration.H2_heap xs r m fresh n); eauto|reflexivity].
Qed.
End Source.
End PrivateLength.
