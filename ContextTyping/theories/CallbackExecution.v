From ContextTyping Require Export CoreObservationVC.

(** A schedule records one natural number per step. Only nondeterministic
    primitive redexes inspect its value. *)
Definition primitive_at op c (choice : nat) : option constant :=
  match op,c with
  | op_eq0,cnat n => Some (cbool (Nat.eqb n 0))
  | op_plus1,cnat n => Some (cnat (S n))
  | op_minus1,cnat n => Some (cnat (Nat.pred n))
  | op_boolGen,cunit => Some (cbool (Nat.eqb choice 0))
  | op_natGen,cunit => Some (cnat choice)
  | _,_ => None
  end.
Lemma primitive_at_exact op c d :
  prim_step op c d <-> exists n, primitive_at op c n = Some d.
Proof.
  split.
  - intro H. destruct H; try (exists 0; reflexivity).
    + destruct b; [exists 0|exists 1]; reflexivity.
    + exists n. reflexivity.
  - intros [n E]. destruct op,c; cbn in E; try discriminate; inversion E; constructor.
Qed.
Definition head_at e (n : nat) :=
  match e with
  | tlete (tret w) b => Some (open_tm 0 w b)
  | tprim op (vconst c) => option_map (fun d => tret (vconst d)) (primitive_at op c n)
  | tapp (vlam _ b) a => Some (open_tm 0 a b)
  | tapp (vfix t f) a => Some (tapp (open_value 0 a f) (vfix t f))
  | tmatch (vconst (cbool b)) t f => Some (if b then t else f)
  | _ => None
  end.
Lemma head_at_exact e d (Hlc : lc_tm e) :
  head_step e d <-> exists n, head_at e n = Some d.
Proof.
  split.
  - intro H. destruct H; try (exists 0; reflexivity).
    apply primitive_at_exact in H as [n Hn]. exists n. cbn. now rewrite Hn.
  - intros [n E]. destruct e as [v|e b|op a|f a|a t f]; cbn in E; try discriminate.
    + destruct e; inversion E; subst; constructor; auto.
    + destruct a; try discriminate. destruct (primitive_at op c n) as [c'|] eqn:Ep;
        inversion E; subst. apply HS_Op; [apply primitive_at_exact; eauto|assumption].
    + destruct f; inversion E; subst; constructor; auto.
    + destruct a; try discriminate. destruct c; try discriminate.
      destruct b; inversion E; subst; constructor; auto.
Qed.
Fixpoint step_at (e : tm) (n : nat) : option tm :=
  match e with
  | tlete e1 b => match e1 with
      | tret w => Some (open_tm 0 w b)
      | _ => option_map (fun d => tlete d b) (step_at e1 n)
      end
  | _ => head_at e n
  end.
Lemma ret_cannot_step w d : ~ step (tret w) d.
Proof. intro H. inversion H; subst. match goal with Hs : head_step _ _ |- _ => inversion Hs end. Qed.
Lemma outside_let_exact e d (Hlc : lc_tm e)
    (form : forall p q, e <> tlete p q)
    (at_head : forall n, step_at e n = head_at e n) :
  step e d <-> exists n, step_at e n = Some d.
Proof.
  setoid_rewrite at_head. rewrite <- head_at_exact by exact Hlc.
  split; [intro H; destruct H; [assumption|exfalso; eapply form; reflexivity]|apply Step_head].
Qed.
Lemma step_at_exact e d (Hlc : lc_tm e) :
  step e d <-> exists n, step_at e n = Some d.
Proof.
  revert d Hlc. induction e as [w|e IH b IHb|op a|f a|a t IHt f IHf]; intros d Hlc.
  all: try solve [apply outside_let_exact; [exact Hlc|discriminate|reflexivity]].
  assert (Hsub : lc_tm e) by (apply lc_lete_iff_body in Hlc; tauto).
  destruct e as [w|e1 e2|op a|f a|a t f].
  { split; [intro H; inversion H; subst|intros [n E]; inversion E; subst; apply Step_head, HS_Ret; exact Hlc].
    + match goal with Hs : head_step _ _ |- _ => inversion Hs; subst; exists 0; reflexivity end.
    + exfalso; eapply ret_cannot_step; eassumption. }
  all: split.
  all: try solve [intro H; inversion H; subst;
    [match goal with Hs : head_step _ _ |- _ => inversion Hs end|
     match goal with Hs : step _ ?d' |- _ => apply (IH d' Hsub) in Hs as [n Hn];
       exists n; match type of Hn with step_at ?src _ = _ =>
         change (option_map (fun u => tlete u b) (step_at src n) = Some (tlete d' b)) end;
       rewrite Hn; reflexivity end]].
  all: intros [n E]; match type of Hsub with lc_tm ?src =>
    change (option_map (fun u => tlete u b) (step_at src n) = Some d) in E end;
    match type of E with option_map _ ?c = _ => destruct c as [d'|] eqn:Ec end;
    inversion E; subst; apply Step_let; [apply (IH _ Hsub); eauto|assumption].
Qed.

Fixpoint replay (s : list nat) (e : tm) : option value :=
  match s with
  | [] => match e with tret w => Some w | _ => None end
  | n::s' => match step_at e n with Some d => replay s' d | None => None end
  end.
Theorem replay_exact e v (Hlc : lc_tm e) :
  steps e (tret v) <-> exists s, replay s e = Some v.
Proof.
  split.
  - intro H. remember (tret v) as r eqn:E. induction H.
    + subst. exists []; reflexivity.
    + destruct (IHsteps (step_regular2 _ _ H) E) as [s Hs].
      apply (step_at_exact _ _ Hlc) in H as [n Hn]. exists (n::s). cbn. now rewrite Hn.
  - intros [s Hs]. induction s as [|n s IH] in e,Hlc,Hs |- *.
    + destruct e; inversion Hs; subst; constructor; auto.
    + cbn in Hs. destruct (step_at e n) as [d|] eqn:E; try discriminate.
      assert (Hd : step e d) by (apply step_at_exact; eauto).
      eapply Steps_step; [exact Hd|apply IH; eauto using step_regular2].
Qed.

Definition read_result `{Countable A} (v : value) : option A :=
  match v with
  | vconst (cnat n) =>
      match decode_nat n with
      | Some a => if Nat.eqb (encode_nat a) n then Some a else None
      | None => None end
  | _ => None end.
Lemma read_result_exact `{Countable A} v (a : A) :
  read_result v = Some a <-> v = vconst (literal a).
Proof.
  split.
  - destruct v; try discriminate. destruct c; try discriminate. cbn [read_result].
    destruct (decode_nat n) as [b|]; try discriminate. destruct (Nat.eqb_spec (encode_nat b) n);
    intro E; inversion E; subst; reflexivity.
  - intros ->. unfold literal,read_result. now rewrite decode_encode_nat,Nat.eqb_refl.
Qed.
Definition run_callback `{Countable A} (e : tm) : computation A :=
  draw (fun code =>
    match decode_nat (A := list nat) code with
    | Some s => match replay s e with
      | Some v => match read_result v with Some a => finish a | None => diverge end
      | None => diverge end
    | None => diverge end).
Theorem run_callback_exact `{Countable A} e (a : A) (Hlc : lc_tm e) :
  image (run_callback e) a <-> steps e (emit_value a).
Proof.
  unfold emit_value. rewrite replay_exact by exact Hlc. split.
  - intros [code Hr]. destruct (decode_nat code) as [s|]; [|contradiction].
    destruct (replay s e) as [v|] eqn:E; [|contradiction].
    destruct (read_result v) as [b|] eqn:Eb; [|contradiction].
    cbn in Hr. subst b. apply read_result_exact in Eb. subst v. eauto.
  - intros [s Hs]. exists (encode_nat s). rewrite decode_encode_nat,Hs.
    rewrite (proj2 (read_result_exact _ a) eq_refl). reflexivity.
Qed.
