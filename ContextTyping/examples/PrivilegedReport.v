From ContextTyping Require Import EffectChecking ObservationTyping RelationalEffects.
From ContextTypingExamples Require Import HigherOrderNI.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import Sugar NatIteration IntegerExpressions IntegerOperations ErasedInference BasicTypingProps InstantiationProps Instantiation.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith.

Module PrivilegedReport.
Definition number := CTOver TNat qual_top.
Definition unit_ty := CTOver TUnit qual_top.
Definition state_ty := EffectData TNat 1%positive.
Definition worker_ty := EffectArrow PublicNat (EffectArrow state_ty state_ty).
Definition report_ref_ty := EffectArrow SameUnit PublicNat.

Definition ref_reading report := vlam TUnit (tret (int_value report)).
Definition selected worker report_ref s :=
  tlete (tapp report_ref (vconst cunit)) (tlete (tapp worker (vbvar 0)) (tapp (vbvar 0) s)).
Definition privileged worker report_ref secret s :=
  tlete (tapp report_ref (vconst cunit)) (close_tm 7%positive 0
    (tlete (add_integer (vfvar 7%positive) secret) (tlete (tapp worker (vbvar 0)) (tapp (vbvar 0) s)))).
Definition client worker report_ref secret s :=
  tmatch (bool_value false) (privileged worker report_ref secret s) (selected worker report_ref s).
Definition program := client (vfvar 1%positive) (vfvar 2%positive) (vfvar 3%positive) (vfvar 4%positive).
Definition public_args := 5%positive.
Definition environment := CtxComma (CtxBind 1%positive (CTArrow number (CTArrow number number)))
  (CtxComma (CtxBind 2%positive (CTArrow unit_ty number)) (CtxComma (CtxBind 3%positive number)
   (CtxComma (CtxBind 4%positive number) (CtxBind public_args number)))).
Definition declarations : gmap atom effect_type := <[1%positive := worker_ty]> (<[2%positive := report_ref_ty]>
  (<[3%positive := SecretNat]> (<[4%positive := state_ty]> (<[public_args := PublicNat]> ∅)))).
Definition target := CTDot {[LVFree public_args]} (CTPersist number).

Section Report.
Context {S : Type}.
Variable pub : S -> nat.
Variable E : S -> value.
Variable observe : value -> option nat.
Hypothesis view_state : forall s, observe (E s) = Some (pub s).
Definition state_pair a b := exists s t, a = E s /\ b = E t /\ pub s = pub t.
Definition model : effect_model := fun _ => state_pair.
Definition annotated : effect_context.
Proof.
  refine {| ordinary_context := environment; relational_bindings := declarations; predicate_model := model;
     observed_contract := state_ty; public_observation := observe |}.
  intros u v [_ [_ [s [t [-> [-> eq]]]]]]. rewrite !view_state, eq. eauto.
Defined.
Example worker_checked : check_security_type CompletedExecutions annotated program target = Verified.
Proof. reflexivity. Qed.
Example total_mode_result : check_security_type TotalCorrectness annotated program target = Unknown.
Proof. reflexivity. Qed.

Lemma read_exact report : runs_to (tapp (ref_reading report) (vconst cunit)) (int_value report).
Proof.
  assert (K : advance 1 (tapp (ref_reading report) (vconst cunit)) = Some (tret (int_value report))) by reflexivity.
  destruct (advance_exact _ _ _ K ltac:(apply LC_app; [apply LC_lam with (L:=∅); intros; repeat constructor|constructor])) as [_ run].
  intro w. rewrite run. apply ret_runs_to, LC_const.
Qed.
Lemma reader_binding report : related_value model report_ref_ty (ref_reading report) (ref_reading report).
Proof.
  assert (C : closed_argument (ref_reading report)).
  { split; [reflexivity|apply LC_lam with (L := ∅); intros; repeat constructor]. }
  split; [exact C|]. split; [exact C|]. intros a b [_ [_ [-> ->]]] u v Ru Rv.
  apply read_exact in Ru,Rv. subst u v. split; [split; [reflexivity|constructor]|].
  split; [split; [reflexivity|constructor]|]. eexists; auto.
Qed.

Definition worker_spec : state_effect_contract S Z S :=
  {| effect_pre := fun s r t q => pub s = pub t /\ r = q;
     effect_post := fun _ _ _ _ s _ t _ => pub s = pub t |}.
Lemma worker_binding f : closed_argument f -> (forall s, closed_argument (E s)) ->
  (forall r s t u v, pub s = pub t -> steps (state_call f (int_value r) (E s)) (tret u) ->
    steps (state_call f (int_value r) (E t)) (tret v) -> state_pair u v) ->
  related_value model worker_ty f f.
Proof.
  intros C cells worker.
  apply (effect_contract_arrow worker_spec model PublicNat state_ty state_ty int_value E (fun s _ => E s) f C).
  - intros a b s t [_ [_ [n [-> ->]]]] [_ [_ [u [v [-> [-> same]]]]]].
    exists (signed_of_nat n),(signed_of_nat n),u,v. rewrite int_value_of_nat. repeat split; auto.
  - intros s i t j u r v q post. split; [apply cells|]. split; [apply cells|]. exists u,v; auto.
  - intros s i t j u v [same ->] Ru Rv. destruct (worker j s t u v same Ru Rv) as [l [r [-> [-> post]]]].
    exists l,l,r,r; auto.
Qed.
Definition row f (report high : Z) s : env :=
  <[1%positive := f]> (<[2%positive := ref_reading report]>
    (<[3%positive := int_value high]> (<[4%positive := E s]>
    (<[public_args := vnat (encode_nat (report,pub s))]> ∅)))).

Lemma source_rows f report high other s t :
  closed_argument f -> (forall u, closed_argument (E u)) ->
  related_value model worker_ty f f -> pub s = pub t ->
  effect_inputs model declarations (row f report high s) (row f report other t).
Proof.
  intros C cells worker same. unfold declarations,row. repeat apply effect_inputs_insert.
  - intros x T H. rewrite lookup_empty in H; discriminate.
  - rewrite same. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto.
  - split; [apply cells|]. split; [apply cells|]. exists s,t; auto.
  - split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. split; eauto.
  - apply reader_binding.
  - exact worker.
Qed.

Lemma row_hygiene f r h s : closed_argument f -> closed_argument (E s) ->
  closed_env (row f r h s) /\ lc_env (row f r h s).
Proof.
  intros [F L] [U V]. destruct (reader_binding r) as [[C R] _].
  unfold row,closed_env,lc_env. split; repeat apply map_Forall_insert_2;
    first [assumption|reflexivity|apply map_Forall_empty|constructor].
Qed.

Lemma report_execution f r h s w : closed_argument f -> closed_argument (E s) ->
  (steps (msubst (row f r h s) program) (tret w) <->
   steps (state_call f (int_value r) (E s)) (tret w)).
Proof.
  intros F V. destruct (row_hygiene f r h s F V) as [C L].
  assert (scoped : lc_tm (msubst (row f r h s) program)).
  { apply msubst_lc; [exact L|]. apply (basic_typing_regular_tm (erase_ctx environment) _ (TBase TNat)),
      (proj2 (erased_inference_sound 128)); reflexivity. }
  refine (proj2 (advance_exact 3 _ _ _ scoped) w).
  unfold program,client. rewrite msubst_tmatch.
  unfold selected. rewrite !msubst_lete, !msubst_tapp.
  repeat match goal with |- context [msubst ?σ (vfvar ?x)] =>
     rewrite (msubst_fvar_lookup_closed σ x _ C eq_refl)
  end.
  rewrite (msubst_fresh (row f r h s) (vbvar 0)) by (change (dom (row f r h s) ∩ ∅ = ∅); set_solver).
  rewrite (msubst_fresh (row f r h s) (bool_value false)) by (change (dom (row f r h s) ∩ ∅ = ∅); set_solver).
  change (Some (tlete (tapp (open_value 0 (int_value r) f) (int_value r))
      (tapp (vbvar 0) (open_value 1 (int_value r) (E s)))) = Some (state_call f (int_value r) (E s))).
  rewrite (open_rec_lc_value _ (proj2 F)), (open_rec_lc_value _ (proj2 V)). reflexivity.
Qed.

Definition implements f (worker : Z -> S -> computation S) := forall r s w,
  steps (state_call f (int_value r) (E s)) (tret w) <-> exists t, image (worker r s) t /\ w = E t.

Lemma source_binding f worker : closed_argument f -> (forall s, closed_argument (E s)) -> implements f worker ->
  (forall r s t u v, pub s = pub t -> image (worker r s) u -> image (worker r t) v -> pub u = pub v) ->
  related_value model worker_ty f f.
Proof.
  intros F V I P. apply worker_binding; try assumption. intros r s t u v eq U W.
  apply I in U as [a [U ->]]. apply I in W as [b [W ->]]. exists a,b. eauto.
Qed.
Lemma source_observations f worker r h s o : closed_argument f -> closed_argument (E s) -> implements f worker ->
  ((exists w, steps (msubst (row f r h s) program) (tret w) /\ observe w = Some o) <->
  image (report_program pub worker (r,h,s)) o).
Proof.
  intros F V I. rewrite H3_effect. split.
  - intros [w [R O]]. apply (report_execution f r h s w F V) in R. apply I in R as [t [R ->]].
    rewrite view_state in O. injection O as O. eauto.
  - intros [t [R <-]]. exists (E t); split; [apply (report_execution f r h s (E t) F V); apply I; eauto|apply view_state].
Qed.
End Report.
End PrivilegedReport.
