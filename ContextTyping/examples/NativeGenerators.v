From ContextTyping Require Import CoreObservationVC.
From ContextTypingExamples Require Import FirstOrderNI SharedClosure.
From Stdlib Require Import ZArith List.
Import ListNotations.

Module NativeGenerators.
Definition any_nat := tprim op_natGen (vconst cunit).
Lemma any_nat_exact v : steps any_nat (tret v) <-> exists n, v = vnat n.
Proof. split.
  - intros H. apply reduction_prim_const in H as [c [Hc ->]]. inversion Hc; subst; eauto.
  - intros [n ->]. apply reduction_prim_intro. constructor.
Qed.
Definition succ_term e := tlete e (tprim op_plus1 (vbvar 0)).
Fixpoint above (n : nat) := match n with O => any_nat | S m => succ_term (above m) end.
Fixpoint below (n : nat) := match n with
  | O => tret (vnat 0) | S m => coin (tret (vnat (S m))) (below m) end.
Lemma above_exact n v : steps (above n) (tret v) <-> exists k, v = vnat (n+k).
Proof.
  induction n in v |- *; [apply any_nat_exact|]. cbn [above]. unfold succ_term.
  rewrite reduction_lete_iff by (exists ∅; intros x _; change (lc_tm (tprim op_plus1 (vfvar x))); auto).
  split.
  - intros [w [Hw Hr]]. apply IHn in Hw as [k ->].
    apply reduction_prim_const in Hr as [c [Hc ->]]. inversion Hc; subst. exists k; reflexivity.
  - intros [k ->]. exists (vnat (n+k)). split; [apply IHn; eauto|apply reduction_prim_intro; constructor].
Qed.
Lemma above_lc n : lc_tm (above n).
Proof. apply (steps_regular1 _ (tret (vnat (n+0)))). apply above_exact. eauto. Qed.
Lemma below_lc n : lc_tm (below n).
Proof. induction n; cbn [below]; [repeat constructor|]. unfold coin.
  apply lc_lete_iff_body. split; [repeat constructor|apply coin_body; [repeat constructor|assumption]]. Qed.
Lemma below_exact n v : steps (below n) (tret v) <-> exists k, k <= n /\ v = vnat k.
Proof.
  induction n in v |- *.
  - cbn. split.
    + intros H. apply value_steps_self in H. exists 0. split; congruence || lia.
    + intros [k [H ->]]. replace k with 0 by lia. apply value_reduction_any_ctx. constructor.
  - cbn [below]. rewrite coin_spec by (first [apply below_lc|repeat constructor]). rewrite IHn. split.
    + intros [H|[k [H ->]]]; [apply value_steps_self in H; exists (S n)|exists k]; split; congruence || lia.
    + intros [k [H ->]]. destruct (Nat.eq_dec k (S n)); subst.
      * left. apply value_reduction_any_ctx; constructor.
      * right. exists k; split; [lia|reflexivity].
Qed.

(** A signed integer is a canonical pair of a sign tag and a magnitude. *)
Definition signed_value (negative : bool) (n : nat) :=
  vlam TBool (tmatch (vbvar 0) (tret (vnat (if negative then 1 else 0))) (tret (vnat n))).
Definition tag_body (neg : bool) :=
  tret (vlam TBool (tmatch (vbvar 0) (tret (vnat (if neg then 1 else 0))) (tret (vbvar 1)))).
Definition tagged b gen := tlete gen (tag_body b).
Lemma tag_body_lc b : body_tm (tag_body b).
Proof. unfold tag_body,vnat. SharedMask.prove_body. Qed.
Lemma signed_lc b n : lc_value (signed_value b n).
Proof. unfold signed_value,vnat. SharedMask.scope_core. Qed.
Lemma tagged_exact b gen (P : nat -> Prop)
    (E : forall w, steps gen (tret w) <-> exists n, P n /\ w = vnat n) v :
  steps (tagged b gen) (tret v) <-> exists n, P n /\ v = signed_value b n.
Proof.
  unfold tagged. rewrite reduction_lete_iff by apply tag_body_lc. split.
  - intros [w [Hw Hr]]. apply E in Hw as [n [Hn ->]]. exists n. split; auto.
    change (steps (tret (signed_value b n)) (tret v)) in Hr. apply value_steps_self in Hr. congruence.
  - intros [n [Hn ->]]. exists (vnat n). split; [apply E; eauto|].
    apply value_reduction_any_ctx, signed_lc.
Qed.
Lemma tagged_lc b gen : lc_tm gen -> lc_tm (tagged b gen).
Proof. intro H. apply lc_lete_iff_body. auto using tag_body_lc. Qed.
Definition signed_z (b : bool) n := if b then (-1 - Z.of_nat n)%Z else Z.of_nat n.
Definition observes_z e z := exists b n, z = signed_z b n /\ steps e (tret (signed_value b n)).
Lemma signed_inj b n c m : signed_value b n = signed_value c m -> b = c /\ n = m.
Proof. destruct b,c; unfold signed_value,vnat; intuition congruence. Qed.
Lemma tagged_z b gen P (E : forall w, steps gen (tret w) <-> exists n, P n /\ w = vnat n) z :
  observes_z (tagged b gen) z <-> exists n, P n /\ z = signed_z b n.
Proof.
  split.
  - intros [c [m [Hz Hr]]]. apply (tagged_exact b gen P E) in Hr as [n [Hn He]].
    apply signed_inj in He as [-> ->]. eauto.
  - intros [n [Hn Hz]]. exists b,n. split; auto. apply (tagged_exact b gen P E). eauto.
Qed.
Lemma nat_all w : steps any_nat (tret w) <-> exists n, True /\ w = vnat n.
Proof. rewrite any_nat_exact; firstorder. Qed.
Lemma nat_above a w : steps (above a) (tret w) <-> exists n, a <= n /\ w = vnat n.
Proof. rewrite above_exact. split; [intros [k ->]; exists (a+k); auto with arith|
  intros [k [H ->]]; exists (k-a); f_equal; lia]. Qed.
Lemma observe_coin a b z (Ha : lc_tm a) (Hb : lc_tm b) :
  observes_z (coin a b) z <-> observes_z a z \/ observes_z b z.
Proof. unfold observes_z. setoid_rewrite (coin_spec a b Ha Hb). firstorder. Qed.

Definition all_z := coin (tagged false any_nat) (tagged true any_nat).
Theorem G1_native h z : observes_z all_z z <-> image (g1 h) z.
Proof.
  split; [intros; apply G1_exact|intros _]. unfold all_z.
  rewrite observe_coin by (apply tagged_lc; repeat constructor).
  rewrite ! (tagged_z _ _ _ nat_all). unfold signed_z. destruct (Z_le_dec 0 z).
  - left. exists (Z.to_nat z); split; [exact I|lia].
  - right. exists (Z.to_nat (-1-z)); split; [exact I|lia].
Qed.
Definition upto (u : Z) := if Z.leb 0 u then
  coin (tagged false (below (Z.to_nat u))) (tagged true any_nat)
  else tagged true (above (Z.to_nat (-1-u))).
Theorem G2_native h z : observes_z (upto (h+9)) z <-> image (g2 h) z.
Proof.
  rewrite G2_exact. generalize (h+9)%Z as u. intro u. unfold upto.
  destruct (Z.leb_spec 0 u).
  - rewrite observe_coin by (apply tagged_lc; auto using below_lc; repeat constructor).
    rewrite (tagged_z _ _ _ (below_exact _)), (tagged_z _ _ _ nat_all).
    unfold signed_z. split.
    + intros [[n [Hn ->]]|[n [_ ->]]]; lia.
    + intros Hz. destruct (Z_le_dec 0 z); [left; exists (Z.to_nat z)|right; exists (Z.to_nat (-1-z))]; split; auto; lia.
  - rewrite (tagged_z _ _ _ (nat_above _)). unfold signed_z. split.
    + intros [n [Hn ->]]. lia.
    + intro Hz. exists (Z.to_nat (-1-z)). split; lia.
Qed.
Theorem G3_native l h n : steps (above l) (tret (vnat n)) <-> image (g3 (l,h)) n.
Proof. rewrite G3_exact,nat_above. split; [intros [k [H E]]; injection E as ->; auto|eauto]. Qed.

(** The output observer decodes a code as a list of the public length. *)
Definition list_observer (len code : nat) :=
  match decode_nat (A := list Z) code with
  | Some xs => if Nat.eqb (length xs) len then xs else repeat 0%Z len
  | None => repeat 0%Z len
  end.
Theorem G7_native xs ys :
  (exists n, steps any_nat (tret (vnat n)) /\ list_observer (length xs) n = ys)
  <-> image (MaskedList.program xs) ys.
Proof.
  unfold MaskedList.program. rewrite MaskedList.visit_exact. split.
  - intros [n [_ <-]]. exists (list_observer (length xs) n). rewrite app_nil_r. split; auto.
    unfold list_observer. destruct (decode_nat n) as [zs|]; [destruct (Nat.eqb_spec (length zs) (length xs))|];
      auto using repeat_length.
  - intros [zs [Hl ->]]. rewrite app_nil_r. exists (encode_nat zs).
    split; [apply reduction_prim_intro; constructor|]. unfold list_observer.
    rewrite decode_encode_nat,Hl,Nat.eqb_refl. reflexivity.
Qed.
End NativeGenerators.
