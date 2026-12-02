From ContextTyping Require Export ContextLookup ClosedBaseTyping.
From CoreLang Require Import StrongNormalization BasicTypingProps.
From ContextBasicDenotation Require Import TermSyntax RelevantEnv BasicTypingFormula.
From ContextTypeLanguage Require Import WF.
From Stdlib Require Import List.
Import ListNotations.

(** Closed numeric computations, including all fixed-tape residuals. *)
Inductive numeric :=
| number (n : nat) | no_return | arbitrary
| test (b : bool) (yes no : numeric)
| alternatives (left right : numeric)
| force (body : numeric).

Fixpoint term (u : numeric) : tm :=
  match u with
  | number n => tret (vconst (cnat n))
  | no_return => ObservationTyping.bottom
  | arbitrary => tprim op_natGen (vconst cunit)
  | test b p q => tmatch (vconst (cbool b)) (term p) (term q)
  | alternatives p q => coin (term p) (term q)
  | force p => invoke (term p)
  end.

Definition lift2 {A} (k : A -> A -> A) (p q : option A) :=
  match p,q with Some x,Some y => Some (k x y) | _,_ => None end.

Fixpoint read_numeric (e : tm) : option numeric :=
  match e with
  | tret (vconst (cnat n)) => Some (number n)
  | tprim op_natGen (vconst cunit) => Some arbitrary
  | tmatch (vconst (cbool b)) p q => lift2 (test b) (read_numeric p) (read_numeric q)
  | tlete (tprim op_boolGen (vconst cunit)) (tmatch (vbvar 0) p q) =>
      lift2 alternatives (read_numeric p) (read_numeric q)
  | tapp (vlam (TArrow (TBase TUnit) (TBase TNat)) (tapp (vbvar 0) (vconst cunit)))
         (vlam (TBase TUnit) p) => option_map force (read_numeric p)
  | tapp (vfix _ _) _ => if decide (e = ObservationTyping.bottom) then Some no_return else None
  | _ => None
  end.
Lemma read_term u : read_numeric (term u) = Some u.
Proof. induction u; cbn [term read_numeric coin invoke ObservationTyping.bottom loop_value]; try reflexivity;
  now rewrite ?IHu,?IHu1,?IHu2. Qed.

Inductive nat_outputs := every_nat | listed (ns : list nat).
Definition combine p q := match p,q with
  | listed xs,listed ys => listed (xs ++ ys) | _,_ => every_nat end.
Definition contains r n := match r with every_nat => True | listed ns => In n ns end.
Lemma contains_combine r s n : contains (combine r s) n <-> contains r n \/ contains s n.
Proof. destruct r,s; cbn; try tauto. apply in_app_iff. Qed.
Fixpoint outputs (u : numeric) : nat_outputs :=
  match u with
  | number n => listed [n] | no_return => listed [] | arbitrary => every_nat
  | test b p q => if b then outputs p else outputs q
  | alternatives p q => combine (outputs p) (outputs q)
  | force p => outputs p
  end.
Fixpoint totalb (u : numeric) : bool :=
  match u with
  | number _ | arbitrary => true | no_return => false
  | test b p q => if b then totalb p else totalb q
  | alternatives p q => totalb p && totalb q
  | force p => totalb p
  end.

Definition included (p q : nat_outputs) : bool :=
  match p,q with
  | _, every_nat => true
  | every_nat, listed _ => false
  | listed xs, listed ys => forallb (fun n => if in_dec Nat.eq_dec n ys then true else false) xs
  end.
Lemma included_refl r : included r r = true.
Proof. destruct r as [|xs]; [reflexivity|]. apply forallb_forall.
  intros x H. destruct (in_dec Nat.eq_dec x xs); congruence. Qed.
Lemma included_sound p q : included p q = true -> forall n, contains p n -> contains q n.
Proof. destruct p as [|xs], q as [|ys]; simpl; try tauto; try discriminate.
  rewrite forallb_forall. intros H n Hn. specialize (H n Hn).
  destruct (in_dec Nat.eq_dec n ys); congruence. Qed.
Lemma included_union p q r :
  included (combine p q) r = included p r && included q r.
Proof. destruct p,q,r; simpl; auto using Bool.andb_false_r, forallb_app. Qed.

(** Check every reachable alternative against the expected upper bound.
    Coverage of an exact type is checked once for the entire computation. *)
Fixpoint check_upper (u : numeric) (r : nat_outputs) : bool :=
  match u with
  | number n => included (listed [n]) r | arbitrary => included every_nat r
  | no_return => false
  | test b p q => if b then check_upper p r else check_upper q r
  | alternatives p q => check_upper p r && check_upper q r
  | force p => check_upper p r
  end.
Lemma check_upper_spec u r : check_upper u r = totalb u && included (outputs u) r.
Proof. induction u; simpl; try reflexivity; auto.
  - destruct b; auto.
  - rewrite IHu1, IHu2, included_union.
    destruct (totalb u1), (totalb u2), (included (outputs u1) r); reflexivity.
Qed.
Definition check_exact u r := check_upper u r && included r (outputs u).
Lemma check_own_range u : check_upper u (outputs u) = totalb u.
Proof. rewrite check_upper_spec,included_refl,Bool.andb_true_r. reflexivity. Qed.

Lemma numeric_lc u : lc_tm (term u).
Proof. induction u; cbn [term].
  - repeat constructor.
  - apply bottom_lc.
  - repeat constructor.
  - constructor; auto.
  - apply lc_lete_iff_body; split; [repeat constructor|now apply coin_body].
  - unfold invoke. apply lc_app_iff_values. split; apply lc_lam_iff_body.
    + exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (vconst cunit))); auto.
    + apply lc_implies_body_tm; auto.
Qed.

Local Instance var_scope_dec d D z : Decision (lvar_wf_at d D z).
Proof. destruct z; cbn; apply _. Defined.
Local Instance vars_scope_dec d D L : Decision (lvars_wf_at d D L) :=
  set_Forall_dec (lvar_wf_at d D) L.
Fixpoint type_wf_dec d D τ {struct τ} : Decision (wf_context_ty_at d D τ).
Proof. destruct τ; cbn;
  repeat first [apply and_dec | apply vars_scope_dec | apply ty_eqdec | apply type_wf_dec].
Defined.
Fixpoint context_wf_dec D Γ {struct Γ} : Decision (basic_ctx D Γ).
Proof. destruct Γ; cbn; repeat first [apply and_dec | apply context_wf_dec |
  apply type_wf_dec | solve [apply _]].
Defined.
Lemma numeric_basic u Γ : tm_has_type Γ (term u) (TBase TNat).
Proof.
  induction u in Γ |- *; cbn [term].
  - repeat constructor.
  - apply bottom_typed.
  - eapply TT_Op; [reflexivity|constructor].
  - apply TT_Match; [constructor|apply IHu1|apply IHu2].
  - unfold coin. apply TT_Let with (T1:=TBase TBool) (L:=∅).
    + eapply TT_Op; [reflexivity|constructor].
    + intros x _. change (tm_has_type (<[x:=TBase TBool]>Γ)
        (tmatch (vfvar x) (open_tm 0 (vfvar x) (term u1)) (open_tm 0 (vfvar x) (term u2))) (TBase TNat)).
      rewrite !open_rec_lc_tm by apply numeric_lc.
      apply TT_Match; [apply VT_FVar,lookup_insert_eq|apply IHu1|apply IHu2].
  - unfold invoke. apply TT_App with (s1:=TArrow TUnit TNat).
    + eapply VT_Lam with (L:=∅). intros x _. change (tm_has_type (<[x:=TArrow TUnit TNat]>Γ)
        (tapp (vfvar x) (vconst cunit)) (TBase TNat)).
      eapply TT_App with (s1:=TBase TUnit); [apply VT_FVar,lookup_insert_eq|constructor].
    + eapply VT_Lam with (L:=∅). intros x _.
      change (tm_has_type (<[x:=TBase TUnit]>Γ) (open_tm 0 (vfvar x) (term u)) (TBase TNat)).
      rewrite open_rec_lc_tm by apply numeric_lc. apply IHu.
Qed.

Lemma outputs_exact u v : steps (term u) (tret v) <->
  exists n, contains (outputs u) n /\ v = vconst (cnat n).
Proof.
  induction u in v |- *; cbn [term outputs].
  - split; [intro H; apply value_steps_self in H; inversion H; eexists; cbn; auto|
      intros [k [[E|[]] ->]]; subst; apply value_reduction_any_ctx; constructor].
  - split; [intro H; exfalso; eapply bottom_empty; eauto|intros [? [[] _]]].
  - split; [intro H; apply reduction_prim_const in H as [c [E ->]]; inversion E; subst; eexists; split; [exact I|reflexivity]|
      intros [n [_ ->]]; apply reduction_prim_intro; constructor].
  - destruct b; [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff];
      auto using numeric_lc.
  - rewrite coin_spec by apply numeric_lc. rewrite IHu1,IHu2. setoid_rewrite contains_combine.
    firstorder.
  - rewrite invoke_spec by apply numeric_lc. apply IHu.
Qed.

Lemma must_coin p q (Hp : lc_tm p) (Hq : lc_tm q) :
  must_terminating (coin p q) <-> must_terminating p /\ must_terminating q.
Proof.
  set (body := tmatch (vbvar 0) p q).
  assert (Hb : body_tm body) by (apply coin_body; assumption).
  assert (E : forall b, open_tm 0 (vconst (cbool b)) body = tmatch (vconst (cbool b)) p q).
  { intros b. unfold body. cbn. now rewrite !open_rec_lc_tm by assumption. }
  assert (L : forall b, lc_tm (tmatch (vconst (cbool b)) p q)) by (intros; constructor; auto).
  split.
  - intros H. assert (each : forall b, must_terminating (tmatch (vconst (cbool b)) p q)).
    { intro b. rewrite <- E. eapply must_terminating_tlete_elim_body; [exact Hb| |exact H].
      apply reduction_prim_intro; constructor. }
    split; [apply (proj1 (must_terminating_match_true_equiv _ _ (L true)))|
            apply (proj1 (must_terminating_match_false_equiv _ _ (L false)))]; apply each.
  - intros [Ht Hf]. apply must_terminating_tlete_intro; [exact Hb| |].
    + apply must_terminating_tprim_const; [repeat constructor|exists (cbool true); constructor].
    + intros v Hv. apply reduction_prim_const in Hv as [c [Ho ->]]. inversion Ho; subst.
      fold body. rewrite E.
      destruct b; [apply must_terminating_match_true_equiv|apply must_terminating_match_false_equiv]; auto.
Qed.

Lemma total_exact u : totalb u = true <-> must_terminating (term u).
Proof.
  induction u; cbn [term totalb].
  - split; auto using must_terminating_tret, LC_const.
  - split; [discriminate|intro H; destruct (must_terminating_reaches_result _ H) as [v Hv];
      exfalso; exact (bottom_empty _ Hv)].
  - split; [intros _; apply must_terminating_tprim_const;
      [repeat constructor|exists (cnat 0); constructor]|reflexivity].
  - destruct b; [rewrite must_terminating_match_true_equiv|rewrite must_terminating_match_false_equiv];
      auto using numeric_lc.
  - rewrite Bool.andb_true_iff,must_coin by apply numeric_lc. tauto.
  - rewrite IHu. symmetry. unfold invoke. rewrite must_terminating_lam_app_equiv.
    + change (must_terminating (tapp (vlam TUnit (term u)) (vconst cunit)) <-> must_terminating (term u)).
      rewrite must_terminating_lam_app_equiv.
      * now rewrite open_rec_lc_tm by apply numeric_lc.
      * apply lc_app_iff_values; split; [apply lc_lam_iff_body,lc_implies_body_tm,numeric_lc|constructor].
    + exact (numeric_lc (force u)).
Qed.

Definition inferred_range r : constant -> Prop :=
  fun c => match c with cnat n => contains r n | _ => False end.
Definition range_type r := closed_base_type TNat (inferred_range r).

Lemma typed_closed Γ e b P (HΓ : basic_ctx ∅ Γ)
    (Hbasic : tm_has_type ∅ e (TBase b)) (Ht : must_terminating e)
    (Hout : forall v, steps e (tret v) <-> exists c, P c /\ v = vconst c) :
  has_context_type concrete_Φ ∅ Γ e (closed_base_type b P).
Proof.
  apply CT_ClosedBase; auto.
  - split; [unfold wf_ctx_under; now rewrite dom_empty_L|]. split; [apply output_type_wf|].
    eapply basic_typing_weaken_tm; [exact Hbasic|apply map_empty_subseteq].
  - rewrite tm_lvars_lc_eq_atoms by (eapply basic_typing_regular_tm; eauto).
    rewrite (basic_typing_closed_tm _ _ Hbasic). apply lvars_of_atoms_empty.
Qed.

Lemma typed_numeric Γ u (HΓ : basic_ctx ∅ Γ) (Ht : totalb u = true) :
  has_context_type concrete_Φ ∅ Γ (term u) (range_type (outputs u)).
Proof.
  apply typed_closed; [assumption|apply numeric_basic|now apply total_exact|].
  intro v. rewrite outputs_exact. split.
  - intros [n [Hn ->]]. exists (cnat n); auto.
  - intros [[|b|n] [Hn ->]]; try contradiction. exists n; auto.
Qed.

Lemma check_exact_sound Γ u r (HΓ : basic_ctx ∅ Γ) :
  check_exact u r = true -> has_context_type concrete_Φ ∅ Γ (term u) (range_type r).
Proof.
  unfold check_exact. rewrite check_upper_spec,!Bool.andb_true_iff.
  intros [[Ht Hu] Hl]. apply typed_closed; [assumption|apply numeric_basic|now apply total_exact|].
  intro v. rewrite outputs_exact. split.
  - intros [n [Hn ->]]. exists (cnat n). split; [exact (included_sound _ _ Hu _ Hn)|reflexivity].
  - intros [[|b|n] [Hn ->]]; try contradiction. exists n. split;
      [exact (included_sound _ _ Hl _ Hn)|reflexivity].
Qed.

Definition checked_numeric e :=
  match read_numeric e with
  | Some u => if decide (term u = e) then Some u else None
  | None => None
  end.
Lemma checked_term u : checked_numeric (term u) = Some u.
Proof. unfold checked_numeric. rewrite read_term,decide_True; reflexivity. Qed.
Lemma checked_numeric_inv e u : checked_numeric e = Some u -> term u = e.
Proof. unfold checked_numeric. destruct (read_numeric e); [destruct decide|]; congruence. Qed.

Definition check_range Γ e r :=
  if context_wf_dec ∅ Γ then
    match checked_numeric e with Some u => check_exact u r | None => false end
  else false.
Lemma check_range_sound Γ e r :
  check_range Γ e r = true -> has_context_type concrete_Φ ∅ Γ e (range_type r).
Proof. unfold check_range. destruct (context_wf_dec ∅ Γ); [|discriminate].
  destruct (checked_numeric e) as [u|] eqn:E; [|discriminate].
  rewrite <- (checked_numeric_inv _ _ E). now apply check_exact_sound. Qed.
Lemma check_range_term Γ u r (HΓ : basic_ctx ∅ Γ) :
  check_range Γ (term u) r = check_exact u r.
Proof. unfold check_range. destruct (context_wf_dec ∅ Γ); [now rewrite checked_term|contradiction]. Qed.

Definition synth_numeric e :=
  match checked_numeric e with
  | Some u => if check_upper u (outputs u) then Some (range_type (outputs u)) else None
  | None => None
  end.
Definition synth_leaf Γ e :=
  match e with
  | tret (vfvar x) =>
      match lookup_binding Γ x with
      | Some τ => if type_wf_dec 0 ∅ τ then
          if decide (erase_ctx Γ !! x = Some (erase_ty τ)) then Some τ else None
        else None
      | None => None
      end
  | _ => synth_numeric e
  end.
Definition synthesize (Γ : ctx) (e : tm) : option context_ty :=
  if context_wf_dec ∅ Γ then synth_leaf Γ e else None.

Lemma synth_numeric_sound Γ e τ (HΓ : basic_ctx ∅ Γ) (H : synth_numeric e = Some τ) :
  has_context_type concrete_Φ ∅ Γ e τ.
Proof. unfold synth_numeric in H. destruct (checked_numeric e) as [u|] eqn:E; [|discriminate].
  rewrite check_own_range in H.
  destruct (totalb u) eqn:Ht; inversion H; subst. rewrite <- (checked_numeric_inv _ _ E).
  now apply typed_numeric. Qed.

Theorem synthesize_sound Γ e τ : synthesize Γ e = Some τ -> has_context_type concrete_Φ ∅ Γ e τ.
Proof.
  unfold synthesize. destruct (context_wf_dec ∅ Γ) as [HΓ|]; [|discriminate].
  intro H. destruct e as [v| | | | ]; try solve [apply synth_numeric_sound; assumption].
  destruct v as [c|x| | | ]; try solve [apply synth_numeric_sound; assumption].
  cbn [synth_leaf] in H. destruct (lookup_binding Γ x) eqn:E; [|discriminate].
  destruct (type_wf_dec 0 ∅ c); [|discriminate]. destruct decide; inversion H; subst.
  apply read_binding; auto using lookup_binding_sound.
Qed.

Lemma synth_term Γ u (HΓ : basic_ctx ∅ Γ) :
  synthesize Γ (term u) = if totalb u then Some (range_type (outputs u)) else None.
Proof.
  unfold synthesize. destruct (context_wf_dec ∅ Γ); [|contradiction].
  assert (E : synth_leaf Γ (term u) = synth_numeric (term u)) by (destruct u; reflexivity).
  rewrite E. unfold synth_numeric. now rewrite checked_term,check_own_range.
Qed.
