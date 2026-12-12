From ContextTyping Require Import EffectChecking ObservationTyping.
From ContextTypingExamples Require Import HigherOrderNI.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import Instantiation InstantiationProps Sugar NatIteration IntegerExpressions IntegerOperations ErasedInference BasicTypingProps BranchSteps.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith Lia.

Module DependentCell.
Definition number := CTOver TNat qual_top.
Definition cell_ty := TArrow TBool TNat.
Definition cell_context_ty := CTArrow (CTOver TBool qual_top) number.
Definition cell := EffectData cell_ty 1%positive.

(** True selects the flag field, false selects the signed payload field.
    Flag true has zero code, so the client uses an actual CoreLang zero test. *)
Definition represent (p : bool * Z) := vlam TBool
  (tmatch (vbvar 0) (tret (vnat (if fst p then 0 else 1))) (tret (int_value (snd p)))).
Definition allocate := vlam TNat (tret (vlam TBool
  (tmatch (vbvar 0) (tret (vnat 0)) (tret (vbvar 1))))).
Definition read := vlam cell_ty
  (tlete (tapp (vbvar 0) (bool_value true))
    (tlete (tprim op_eq0 (vbvar 0))
      (tmatch (vbvar 0) (tret (int_value 42)) (tapp (vbvar 2) (bool_value false))))).
Definition client init cb observe high := tlete (tapp init high)
    (tlete (tapp cb (vbvar 0)) (tapp observe (vbvar 0))).
Definition program := client (vfvar 1%positive) (vfvar 2%positive) (vfvar 3%positive) (vfvar 4%positive).
Definition environment := CtxComma (CtxBind 1%positive (CTArrow number cell_context_ty))
  (CtxComma (CtxBind 2%positive (CTArrow cell_context_ty cell_context_ty))
    (CtxComma (CtxBind 3%positive (CTArrow cell_context_ty number)) (CtxBind 4%positive number))).
Definition declarations : gmap atom effect_type := <[1%positive := EffectArrow SecretNat cell]>
  (<[2%positive := EffectArrow cell cell]> (<[3%positive := EffectArrow cell PublicNat]> {[4%positive := SecretNat]})).
Definition cells_related a b := exists p q, a = represent p /\ b = represent q /\ ValDep.related p q.
Definition model : effect_model := fun _ => cells_related.
Definition annotated := public_nat_context environment declarations model.
Definition target := CTDot ∅ (CTPersist number).

Example conditional_read : check_security_type CompletedExecutions annotated program target = Verified.
Proof. reflexivity. Qed.
Example total_mode_result : check_security_type TotalCorrectness annotated program target = Unknown.
Proof. reflexivity. Qed.

Local Ltac scoped_term T :=
  apply (basic_typing_regular_tm ∅ _ T), (proj2 (erased_inference_sound 128)); reflexivity.
Local Ltac scoped_value T :=
  apply (basic_typing_regular_value ∅ _ T), (proj1 (erased_inference_sound 128)); reflexivity.
Lemma representation_closed p : closed_argument (represent p).
Proof. destruct p as [[] d]; split; [reflexivity|scoped_value cell_ty|reflexivity|scoped_value cell_ty]. Qed.
Lemma helper_closed : closed_argument allocate /\ closed_argument read.
Proof. split; split; [reflexivity|scoped_value (TArrow TNat cell_ty)|reflexivity|scoped_value (TArrow cell_ty TNat)]. Qed.

Lemma allocation h : runs_to (tapp allocate (int_value h)) (represent (true,h)).
Proof.
  assert (E : advance 1 (tapp allocate (int_value h)) = Some (tret (represent (true,h)))) by reflexivity.
  destruct (advance_exact _ _ _ E ltac:(scoped_term cell_ty)) as [_ run].
  intro w. rewrite run. apply ret_runs_to, (proj2 (representation_closed _)).
Qed.
Lemma field_read p : runs_to (tapp read (represent p)) (int_value (ValDep.read_cell p)).
Proof.
  destruct p as [flag d]. destruct flag.
  - assert (E : advance 7 (tapp read (represent (true,d))) = Some (tret (int_value 42))) by reflexivity.
    destruct (advance_exact _ _ _ E ltac:(scoped_term (TBase TNat))) as [_ run].
    intro w; rewrite run; apply ret_runs_to, LC_const.
  - assert (E : advance 9 (tapp read (represent (false,d))) = Some (tret (int_value d))) by reflexivity.
    destruct (advance_exact _ _ _ E ltac:(scoped_term (TBase TNat))) as [_ run];
    intro w; rewrite run; apply ret_runs_to, LC_const.
Qed.

Lemma allocator_contract : related_value model (EffectArrow SecretNat cell) allocate allocate.
Proof.
  split; [exact (proj1 helper_closed)|]. split; [exact (proj1 helper_closed)|].
  intros a b [_ [_ [[n ->] [m ->]]]] u v Ru Rv.
  rewrite <- (int_value_of_nat n) in Ru. rewrite <- (int_value_of_nat m) in Rv.
  apply allocation in Ru,Rv. subst u v.
  split; [apply representation_closed|]. split; [apply representation_closed|].
  exists (true,signed_of_nat n),(true,signed_of_nat m). repeat split; discriminate.
Qed.
Lemma reader_contract : related_value model (EffectArrow cell PublicNat) read read.
Proof.
  split; [exact (proj2 helper_closed)|]. split; [exact (proj2 helper_closed)|].
  intros a b [_ [_ [p [q [-> [-> Hrel]]]]]] u v Ru Rv. apply field_read in Ru,Rv. subst u v.
  assert (Eq : ValDep.read_cell p = ValDep.read_cell q).
  { destruct p as [b x],q as [c y]. destruct Hrel as [F D]. cbn in F,D. subst c. destruct b; simpl; auto. }
  rewrite Eq. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|].
  eexists; auto.
Qed.
Definition callback_preserves cb := forall p q a b,
  ValDep.related p q -> steps (tapp cb (represent p)) (tret a) -> steps (tapp cb (represent q)) (tret b) ->
  cells_related a b.
Lemma callback_binding cb : closed_argument cb -> callback_preserves cb ->
  related_value model (EffectArrow cell cell) cb cb.
Proof.
  intros C preserves. split; [exact C|]. split; [exact C|].
  intros a b [_ [_ [p [q [-> [-> related]]]]]] u v Ru Rv.
  destruct (preserves _ _ _ _ related Ru Rv) as [l [r [-> [-> post]]]].
  split; [apply representation_closed|]. split; [apply representation_closed|].
  exists l,r; auto.
Qed.

Definition inputs cb h : env := <[1%positive := allocate]> (<[2%positive := cb]>
  (<[3%positive := read]> {[4%positive := int_value h]})).
Lemma source_inputs cb h k : closed_argument cb -> callback_preserves cb ->
  effect_inputs model declarations (inputs cb h) (inputs cb k).
Proof.
  intros C P. unfold declarations,inputs. repeat apply effect_inputs_insert.
  - intros x T Hx. rewrite lookup_empty in Hx. discriminate.
  - split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. split; eauto.
  - exact reader_contract.
  - now apply callback_binding.
  - exact allocator_contract.
Qed.

Lemma read_continuation cb : lc_value cb -> body_tm (tlete (tapp cb (vbvar 0)) (tapp read (vbvar 0))).
Proof.
  intros L. exists ∅. intros x _. change (lc_tm (tlete (tapp (open_value 0 (vfvar x) cb) (vfvar x)) (tapp read (vbvar 0)))). rewrite (open_rec_lc_value _ L).
  apply lc_lete_iff_body. split; [apply LC_app; auto|]. exists ∅. intros y _.
  change (lc_tm (tapp read (vfvar y))). apply LC_app; [exact (proj2 (proj2 helper_closed))|constructor].
Qed.
Lemma client_execution cb h w : lc_value cb ->
  (steps (client allocate cb read (int_value h)) (tret w) <->
   exists u, steps (tapp cb (represent (true,h))) (tret u) /\ steps (tapp read u) (tret w)).
Proof.
  intros L. unfold client. rewrite reduction_lete_iff by now apply read_continuation.
  assert (B : body_tm (tapp read (vbvar 0))).
  { exists ∅. intros x _. change (lc_tm (tapp read (vfvar x))). apply LC_app; [exact (proj2 (proj2 helper_closed))|constructor]. }
  split.
  - intros [v [R T]]. apply allocation in R. subst v. cbn [open_tm open_value] in T.
    rewrite (open_rec_lc_value _ L) in T. apply reduction_lete in T as [u [U V]].
    exists u; split; assumption.
  - intros [u [R V]]. exists (represent (true,h)). split; [apply allocation; reflexivity|].
    cbn [open_tm open_value]. rewrite (open_rec_lc_value _ L).
    eapply reduction_lete_intro; [exact B|exact R|exact V].
Qed.

Definition implements cb (f : bool * Z -> computation (bool * Z)) := forall p w,
  steps (tapp cb (represent p)) (tret w) <-> exists q, image (f p) q /\ w = represent q.
Lemma source_observations cb f h w : lc_value cb -> implements cb f ->
  (steps (client allocate cb read (int_value h)) (tret w) <->
   exists o, image (ValDep.program f h) o /\ w = int_value o).
Proof.
  intros L F. rewrite client_execution by exact L. split.
  - intros [u [U R]]. apply F in U as [p [U ->]]. apply field_read in R. exists (ValDep.read_cell p).
    split; [apply ValDep.H4_cell; exists p; auto|exact R].
  - intros [o [Run ->]]. apply ValDep.H4_cell in Run as [p [P Eq]].
    exists (represent p); split; [apply F; eauto|apply field_read; now rewrite Eq].
Qed.
Lemma source_preserves cb f : implements cb f ->
  (forall p q u v, ValDep.related p q -> image (f p) u -> image (f q) v -> ValDep.related u v) ->
  callback_preserves cb.
Proof.
  intros F preserve p q a b P A B. apply F in A as [l [Hl ->]]. apply F in B as [r [Hr ->]].
  exists l,r. repeat split; auto; apply (preserve p q l r P Hl Hr).
Qed.
Lemma instantiate_program cb h : closed_env (inputs cb h) ->
  msubst (inputs cb h) program = client allocate cb read (int_value h).
Proof.
  intros C. unfold program,client. rewrite !msubst_lete, !msubst_tapp.
  rewrite (msubst_fresh (inputs cb h) (vbvar 0)) by (change (dom (inputs cb h) ∩ ∅ = ∅); set_solver).
  repeat match goal with |- context [msubst ?s (vfvar ?x)] =>
    rewrite (msubst_fvar_lookup_closed s x _ C eq_refl)
  end. reflexivity.
Qed.

Lemma heap_observations cb f effect r heap h w : lc_value cb -> implements cb f ->
  heap !! r = None ->
  (forall p, image (f (true,h)) p <-> exists m', effect r (<[r := (true,h)]> heap) m' /\ m' !! r = Some p) ->
  (steps (client allocate cb read (int_value h)) (tret w) <->
    exists o, heap !! r = None /\ ValDep.heap_observation effect r heap h o /\ w = int_value o).
Proof.
  intros L F fresh call. rewrite (source_observations cb f h w L F).
  split; intros [o H]; exists o; rewrite (ValDep.H4_heap f effect r heap h o fresh call) in *; tauto.
Qed.
Example private_payloads : ValDep.related (true,0%Z) (true,1%Z).
Proof. split; [reflexivity|discriminate]. Qed.
Example exposed_payloads : ~ ValDep.related (false,0%Z) (false,1%Z).
Proof. intros [_ same]. specialize (same eq_refl). discriminate. Qed.
End DependentCell.

