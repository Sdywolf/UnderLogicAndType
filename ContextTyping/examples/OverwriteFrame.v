From ContextTyping Require Import EffectChecking ObservationTyping.
From ContextTypingExamples Require Import HigherOrderNI.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import Sugar NatIteration IntegerExpressions ErasedInference BasicTypingProps Instantiation InstantiationProps.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith.

Module OverwriteFrame.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind 1%positive (CTArrow number number)) (CtxBind 2%positive number).
Definition one := ExactNat (encode_nat (1%Z)).
Definition bindings : gmap atom effect_type := <[1%positive := EffectArrow one one]> {[2%positive := SecretNat]}.
Definition model : effect_model := fun _ _ _ => True.
Definition annotated : effect_context.
Proof.
  refine {| ordinary_context := environment; relational_bindings := bindings; predicate_model := model;
    observed_contract := one; public_observation := nat_observation |}.
  intros u v [_ [_ [-> ->]]]. eexists; auto.
Defined.
(** The two successive state versions are allocation and strong update at the same location. *)
Definition client cb high := tlete (tret high) (tlete (tret (int_value 1)) (tapp cb (vbvar 0))).
Definition program := client (vfvar 1%positive) (vfvar 2%positive).
Definition target := CTDot ∅ (CTPersist number).
Example public_overwrite : check_security_type CompletedExecutions annotated program target = Verified.
Proof. reflexivity. Qed.
Example total_result : check_security_type TotalCorrectness annotated program target = Unknown.
Proof. reflexivity. Qed.
Example missing_write : check_security_type CompletedExecutions annotated (tapp (vfvar 1%positive) (vfvar 2%positive)) target = Unknown.
Proof. reflexivity. Qed.

Definition implements cb (f : Z -> computation Z) := forall w,
  steps (tapp cb (int_value 1)) (tret w) <-> exists z, image (f 1%Z) z /\ w = int_value z.
Lemma callback_binding cb f : closed_argument cb -> implements cb f ->
  (forall z, image (f 1%Z) z -> z = 1%Z) -> related_value model (EffectArrow one one) cb cb.
Proof.
  intros C calls frame. split; [exact C|]. split; [exact C|]. intros a b [_ [_ [-> ->]]] u v Ru Rv.
  apply calls in Ru as [i [Hi ->]]. apply calls in Rv as [j [Hj ->]].
  rewrite (frame _ Hi), (frame _ Hj). repeat split; try reflexivity; constructor.
Qed.
Definition row cb h : env := <[1%positive := cb]> {[2%positive := int_value h]}.
Lemma source_rows cb h k : related_value model (EffectArrow one one) cb cb ->
  effect_inputs model bindings (row cb h) (row cb k).
Proof.
  intro C. unfold bindings,row. repeat apply effect_inputs_insert.
  - intros x T H; rewrite lookup_empty in H; discriminate.
  - split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. split; eauto.
  - exact C.
Qed.

Lemma instantiate cb h : closed_argument cb -> msubst (row cb h) program = client cb (int_value h).
Proof.
  intros [C L]. assert (env_closed : closed_env (row cb h)).
  { unfold row,closed_env. repeat apply map_Forall_insert_2; first [assumption|reflexivity|apply map_Forall_empty]. }
  unfold program,client. rewrite !msubst_lete,!msubst_ret,msubst_tapp.
  rewrite (msubst_fresh (row cb h) (vbvar 0)), (msubst_fresh (row cb h) (int_value 1))
    by (change (dom (row cb h) ∩ ∅ = ∅); set_solver).
  repeat match goal with |- context [msubst ?σ (vfvar ?x)] => rewrite (msubst_fvar_lookup_closed σ x _ env_closed eq_refl) end.
  reflexivity.
Qed.
Lemma successive_writes cb h w : closed_argument cb ->
  (steps (msubst (row cb h) program) (tret w) <-> steps (tapp cb (int_value 1)) (tret w)).
Proof.
  intros C. rewrite instantiate by exact C. assert (L : lc_tm (client cb (int_value h))).
  { unfold client. apply lc_lete_iff_body. split; [repeat constructor|]. exists ∅. intros x _.
    change (lc_tm (tlete (tret (int_value 1)) (tapp (open_value 1 (vfvar x) cb) (vbvar 0)))).
    rewrite open_rec_lc_value by apply C. apply lc_lete_iff_body. split; [repeat constructor|].
    exists ∅. intros y _. change (lc_tm (tapp (open_value 0 (vfvar y) cb) (vfvar y))).
    rewrite open_rec_lc_value by apply C. apply LC_app; [apply C|constructor]. }
  refine (proj2 (advance_exact 2 _ _ _ L) w).
  change (Some (tapp (open_value 0 (int_value 1) (open_value 1 (int_value h) cb)) (int_value 1)) = Some (tapp cb (int_value 1))).
  rewrite (open_rec_lc_value _ (proj2 C)), (open_rec_lc_value _ (proj2 C)). reflexivity.
Qed.
Lemma source_observations cb f h w : closed_argument cb -> implements cb f ->
  (steps (msubst (row cb h) program) (tret w) <-> exists z, image (overwrite f h) z /\ w = int_value z).
Proof. intros C calls. rewrite successive_writes by exact C. apply calls. Qed.
Lemma heap_observations cb f h (r : nat) (heap : gmap nat Z) (effect : nat -> gmap nat Z -> gmap nat Z -> Prop) w : closed_argument cb -> implements cb f -> heap !! r = None ->
  (forall z, image (f 1%Z) z <-> exists m', effect r (<[r := 1%Z]> heap) m' /\ m' !! r = Some z) ->
  (steps (msubst (row cb h) program) (tret w) <-> exists z, heap !! r = None /\
    (exists m', effect r (<[r := 1%Z]> (<[r := h]> heap)) m' /\ m' !! r = Some z) /\ w = int_value z).
Proof.
  intros C calls fresh run. rewrite (source_observations _ _ _ _ C calls).
  split; intros [z H]; exists z; rewrite (H6_heap f effect r heap h z fresh run) in *; tauto.
Qed.
End OverwriteFrame.
