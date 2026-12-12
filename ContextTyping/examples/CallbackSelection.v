From ContextTyping Require Import EffectChecking ObservationTyping.
From ContextTypingExamples Require Import HigherOrderNI.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import Sugar NatIteration ErasedInference BasicTypingProps Instantiation InstantiationProps.
From ContextBase Require Import BaseTactics.

Module CallbackSelection.
Definition number := CTOver TNat qual_top.
Definition callback := CTArrow number number.
Definition environment := CtxComma (CtxBind 1%positive callback)
  (CtxComma (CtxBind 2%positive callback) (CtxComma (CtxBind 3%positive (CTOver TBool qual_top))
    (CtxComma (CtxBind 4%positive number) (CtxBind 5%positive number)))).
Definition state_ty := EffectData TNat 1%positive.
Definition function_ty := PreservingArrow TNat 1%positive.
Definition guard_ty := EffectData TBool 2%positive.
Definition declarations : gmap atom effect_type :=
  <[1%positive := function_ty]> (<[2%positive := function_ty]> (<[3%positive := guard_ty]>
  (<[4%positive := state_ty]> (<[5%positive := PublicNat]> ∅)))).
Definition client guard f g s := tlete (tmatch guard (tret f) (tret g)) (tapp (vbvar 0) s).
Definition program := client (vfvar 3%positive) (vfvar 1%positive) (vfvar 2%positive) (vfvar 4%positive).
Definition target := CTDot {[LVFree 5%positive]} (CTPersist number).

Section Callbacks.
Context {S : Type}.
Variable pub : S -> nat.
Variable E : S -> value.
Variable observe : value -> option nat.
Hypothesis view : forall s, observe (E s) = Some (pub s).
Definition states a b := exists s t, a = E s /\ b = E t /\ pub s = pub t.
Definition model : effect_model := fun k => match k with xH => states | _ => fun _ _ => True end.
Definition annotated : effect_context.
Proof.
  refine {| ordinary_context := environment; relational_bindings := declarations; predicate_model := model;
    observed_contract := state_ty; public_observation := observe |}.
  intros u v [_ [_ [s [t [-> [-> Eq]]]]]]. rewrite !view, Eq. eauto.
Defined.
Example secret_selection : check_security_type CompletedExecutions annotated program target = Verified.
Proof. reflexivity. Qed.
Example total_selection : check_security_type TotalCorrectness annotated program target = Unknown.
Proof. reflexivity. Qed.

(** Equal-output contracts within each callback do not justify mixing the two. *)
Definition weak_context : effect_context :=
  {| ordinary_context := environment; relational_bindings :=
      <[1%positive := EffectArrow state_ty state_ty]> (<[2%positive := EffectArrow state_ty state_ty]> declarations);
     predicate_model := model; observed_contract := state_ty; public_observation := observe;
     observation_law := observation_law annotated |}.
Example missing_cross_agreement : check_security_type CompletedExecutions weak_context program target = Unknown.
Proof. reflexivity. Qed.

Definition implements f (source : S -> computation S) := forall s w,
  steps (tapp f (E s)) (tret w) <-> exists t, image (source s) t /\ w = E t.
Lemma callback_binding f source : closed_argument f -> implements f source ->
  (forall s t, image (source s) t -> pub t = pub s) -> related_value model function_ty f f.
Proof.
  intros C calls stable. split; [exact C|]. split; [exact C|]. split.
  - intros a b u [s [t [-> [-> Eq]]]] R. apply calls in R as [p [P ->]]. exists p,t. rewrite (stable _ _ P); auto.
  - intros a b v [s [t [-> [-> Eq]]]] R. apply calls in R as [p [P ->]]. exists s,p. rewrite (stable _ _ P); auto.
Qed.
Definition row f g h s : env := <[1%positive := f]> (<[2%positive := g]>
  (<[3%positive := vconst (cbool h)]> (<[4%positive := E s]> (<[5%positive := vnat (pub s)]> ∅)))).
Lemma source_inputs f g h k s t :
  related_value model function_ty f f -> related_value model function_ty g g ->
  closed_argument (E s) -> closed_argument (E t) -> pub s = pub t ->
  effect_inputs model declarations (row f g h s) (row f g k t).
Proof.
  intros F G S1 S2 Eq. unfold declarations,row. repeat apply effect_inputs_insert.
  - intros x T H. rewrite lookup_empty in H; discriminate.
  - rewrite Eq. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto.
  - split; [exact S1|]. split; [exact S2|]. exists s,t; auto.
  - split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|exact I].
  - exact G.
  - exact F.
Qed.

Lemma instantiate f g h s : closed_argument f -> closed_argument g -> closed_argument (E s) ->
  msubst (row f g h s) program = client (vconst (cbool h)) f g (E s).
Proof.
  intros [F _] [G _] [U _]. assert (C : closed_env (row f g h s)).
  { unfold row,closed_env. repeat apply map_Forall_insert_2; first [assumption|reflexivity|apply map_Forall_empty]. }
  unfold program,client. rewrite msubst_lete,msubst_tmatch,!msubst_ret,msubst_tapp.
  rewrite (msubst_fresh (row f g h s) (vbvar 0)) by (change (dom (row f g h s) ∩ ∅ = ∅); set_solver).
  repeat match goal with |- context [msubst ?σ (vfvar ?x)] => rewrite (msubst_fvar_lookup_closed σ x _ C eq_refl) end.
  reflexivity.
Qed.
Lemma selected_call (h : bool) f g s w : lc_value f -> lc_value g -> lc_value (E s) ->
  (steps (client (vconst (cbool h)) f g (E s)) (tret w) <-> steps (tapp (if h then f else g) (E s)) (tret w)).
Proof.
  intros F G U. assert (L : lc_tm (client (vconst (cbool h)) f g (E s))).
  { unfold client. apply lc_lete_iff_body. split.
    - apply lc_match_iff_parts. repeat split; constructor; auto.
    - exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (open_value 0 (vfvar x) (E s)))).
      rewrite open_rec_lc_value by exact U. apply LC_app; auto. }
  refine (proj2 (advance_exact 2 _ _ _ L) w).
  destruct h; cbn [client advance BranchSteps.successors BranchSteps.under_let option_map open_tm open_value];
    rewrite open_rec_lc_value by exact U; reflexivity.
Qed.
Lemma source_observation f g F G h s o : closed_argument f -> closed_argument g -> closed_argument (E s) ->
  implements f F -> implements g G ->
  ((exists w n, steps (msubst (row f g h s) program) (tret w) /\ observe w = Some n /\ o = (n,tt)) <->
    image (select pub F G (h,s)) o).
Proof.
  intros Cf Cg Cs RF RG. rewrite H9_effect, instantiate by assumption.
  split.
  - intros [w [n [R [O ->]]]]. apply selected_call in R; try apply Cf; try apply Cg; try apply Cs.
    destruct h; [apply RF in R | apply RG in R]; destruct R as [t [R ->]];
      rewrite view in O; injection O as <-; exists t; auto.
  - intros [t [R ->]]. exists (E t),(pub t). split; [|split; [apply view|reflexivity]].
    apply selected_call; try apply Cf; try apply Cg; try apply Cs.
    destruct h; [apply RF|apply RG]; exists t; auto.
Qed.
End Callbacks.
End CallbackSelection.
