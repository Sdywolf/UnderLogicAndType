From ContextTyping Require Import SynthesisObservations.
From Stdlib Require Import List ZArith.
Import ListNotations.

Module Iteration.
Section Iter.
Context {X S : Type}.
Variable f : X -> S -> computation (S * option nat).

Fixpoint iter (xs : list X) (s : S) : computation (nat * option nat * S) :=
  match xs with
  | [] => finish (0,None,s)
  | x :: tail => bind (call (f x s)) (fun '(s',err) =>
      match err with
      | Some k => finish (1,Some k,s')
      | None => bind (iter tail s') (fun '(n,e,t) => finish (Datatypes.S n,e,t))
      end)
  end.

(** Big-step semantics for the source callback, observable exception and state. *)
Variable effect : X -> S -> S -> option nat -> Prop.
Inductive traversal : list X -> S -> nat -> option nat -> S -> Prop :=
| empty s : traversal [] s 0 None s
| stop x xs s t k : effect x s t (Some k) -> traversal (x::xs) s 1 (Some k) t
| continue x xs s t u n e : effect x s t None -> traversal xs t n e u ->
    traversal (x::xs) s (Datatypes.S n) e u.

Hypothesis callback_exact : forall x s t e, image (f x s) (t,e) <-> effect x s t e.
Theorem iter_exact xs s n e t : image (iter xs s) (n,e,t) <-> traversal xs s n e t.
Proof.
  induction xs as [|x xs IH] in s,n,e,t |- *.
  - cbn. split; intro H; inversion H; subst; constructor || reflexivity.
  - cbn [iter]. rewrite image_bind. split.
    + intros [[u [k|]] [Hf Hrest]]; apply callback_exact in Hf.
      * inversion Hrest; subst. now apply stop.
      * apply image_bind in Hrest as [[[m e'] v] [Htail Hret]].
        inversion Hret; subst. eapply continue; [exact Hf|apply IH; eauto].
    + intros H; inversion H; subst.
      * eexists (_,Some _). split; [apply callback_exact; eassumption|reflexivity].
      * eexists (_,None). split; [apply callback_exact; eassumption|].
        apply image_bind. eexists (_,_,_). split; [apply IH; eassumption|reflexivity].
Qed.

Variable public : S -> nat.
Hypothesis callback_low : forall x y s t s' t' e d,
  public s = public t -> effect x s s' e -> effect y t t' d ->
  public s' = public t' /\ e = d.

Lemma traversal_low xs s n e u (H : traversal xs s n e u) :
  forall ys t m d v, traversal ys t m d v -> length xs = length ys ->
    public s = public t -> n = m /\ e = d /\ public u = public v.
Proof.
  induction H; intros ys t0 m d v Hr Hlen Hpub; inversion Hr; subst;
    cbn in Hlen; try discriminate; auto.
  all: match goal with
    | H1 : effect _ _ _ _, H2 : effect _ _ _ _ |- _ =>
      first [destruct (callback_low _ _ _ _ _ _ _ _ Hpub H1 H2) as [Hnext E]
            |destruct (callback_low _ _ _ _ _ _ _ _ Hpub H2 H1) as [Hnext E]]
    end; try discriminate; try solve [auto].
  match goal with IH : forall _ _ _ _ _, _ -> _ -> _ -> _, Ht : traversal _ _ _ _ _ |- _ =>
    destruct (IH _ _ _ _ _ Ht ltac:(lia) Hnext) as [-> [-> ->]]; auto end.
Qed.

Definition visible (i : list X * S) :=
  bind (iter (fst i) (snd i)) (fun '(n,e,t) => finish (n,e,public t)).

Theorem H1_NI : ni_context (fun i j => length (fst i) = length (fst j) /\
                                   public (snd i) = public (snd j)) visible.
Proof.
  synth_ni_vc. intros [xs s] [ys t] a b [Hl Hu] Ha Hb.
  apply image_bind in Ha as [[[n e] u] [Ha <-]].
  apply image_bind in Hb as [[[m d] v] [Hb <-]].
  apply iter_exact in Ha. apply iter_exact in Hb.
  destruct (traversal_low _ _ _ _ _ Ha _ _ _ _ _ Hb Hl Hu) as [-> [-> ->]]. reflexivity.
Qed.
End Iter.

Definition increment {X} (_ : X) (n : nat) : computation (nat * option nat) :=
  finish (Datatypes.S n,None).
Lemma counter_exact {X} (xs : list X) c r :
  image (iter increment xs c) r <-> r = (length xs,None,c + length xs).
Proof.
  induction xs as [|x xs IH] in c,r |- *.
  - cbn. rewrite Nat.add_0_r. intuition congruence.
  - cbn [iter]. rewrite image_bind. split.
    + intros [p [Hp Hr]]. change ((Datatypes.S c,None) = p) in Hp. subst p.
      apply image_bind in Hr as [q [Hq Hr]]. apply IH in Hq. subst q.
      cbn in *. subst. f_equal. lia.
    + intros ->. exists (Datatypes.S c,None). split; [reflexivity|].
      apply image_bind. eexists. split; [apply IH; reflexivity|]. cbn. f_equal. lia.
Qed.
Definition length_program {X} (xs : list X) :=
  bind (iter increment xs 0) (fun r => finish (snd r)).

Inductive count_at {X : Type} (r : nat) :
    list X -> gmap nat nat -> gmap nat nat -> Prop :=
| count_done m : count_at r [] m m
| count_next x xs m v m' : m !! r = Some v ->
    count_at r xs (<[r := S v]> m) m' -> count_at r (x::xs) m m'.

Lemma count_at_exact {X} (xs : list X) r (m : gmap nat nat) c
    (Hread : m !! r = Some c) o :
  (exists m', count_at r xs m m' /\ m' !! r = Some o) <-> o = c + length xs.
Proof.
  induction xs as [|x xs IH] in m,c,Hread,o |- *.
  - cbn. rewrite Nat.add_0_r. split; [intros [t [Hrun Hout]]; inversion Hrun; subst; congruence|
      intros ->; exists m; split; [constructor|exact Hread]].
  - cbn. split.
    + intros [t [Hrun Hout]]. inversion Hrun; subst.
      match goal with E : m !! r = Some ?a |- _ =>
        assert (a = c) by congruence end.
      subst. assert (o = S c + length xs) by
        (apply (proj1 (IH _ (S c) (lookup_insert_eq m r (S c)) o)); eauto).
      lia.
    + intro Ho. destruct (proj2 (IH _ (S c) (lookup_insert_eq m r (S c)) o) ltac:(lia))
        as [t [Ht Hr]]. exists t. split; [eapply count_next; eauto|exact Hr].
Qed.

Theorem H2_heap {X} (xs : list X) r (m : gmap nat nat) (fresh : m !! r = None) o :
  image (length_program xs) o <-> m !! r = None /\
    exists t, count_at r xs (<[r := 0]> m) t /\ t !! r = Some o.
Proof.
  rewrite count_at_exact with (c := 0) by apply lookup_insert_eq.
  unfold length_program. rewrite image_bind. split.
  - intros [z [Hz <-]]. apply counter_exact in Hz. subst. auto.
  - intros [_ ->]. eexists (_,_,_). split; [apply counter_exact; reflexivity|reflexivity].
Qed.
Theorem H2_NI {X} : ni_context (fun a b : list X => length a = length b) length_program.
Proof.
  synth_ni_vc. intros a b x y Hlen Hx Hy.
  apply image_bind in Hx as [p [Hp <-]]. apply image_bind in Hy as [q [Hq <-]].
  apply counter_exact in Hp. apply counter_exact in Hq. subst. exact Hlen.
Qed.
End Iteration.

Section Workers.
Context {S : Type}.
Variable public : S -> nat.
Variable worker : Z -> S -> computation S.
Definition report_program (i : Z * Z * S) :=
  let '(report,secret,s) := i in
  bind (branch false (call (worker (report+secret)%Z s)) (call (worker report s)))
    (fun t => finish (public t)).
Lemma H3_effect report h s o :
  image (report_program (report,h,s)) o <->
  exists t, image (worker report s) t /\ public t = o.
Proof. unfold report_program. rewrite image_bind. reflexivity. Qed.

Lemma H3_reference (r : nat) (m : gmap nat Z) report h s o
    (report_read : m !! r = Some report)
    (run : nat -> gmap nat Z -> S -> S -> Prop)
    (callback : forall t, run r m s t <-> image (worker report s) t) :
  image (report_program (report,h,s)) o <->
    exists contents t, m !! r = Some contents /\ contents = report /\ run r m s t /\ public t = o.
Proof. rewrite H3_effect. split.
  - intros [t [Ht E]]. exists report,t. repeat split; auto. apply callback; exact Ht.
  - intros [z [t [_ [_ [Ht E]]]]]. exists t. split; [apply callback|]; assumption.
Qed.
Theorem H3_NI
  (Hw : forall r s t u v, public s = public t -> image (worker r s) u ->
                              image (worker r t) v -> public u = public v) :
  ni_context (fun i j => fst (fst i) = fst (fst j) /\ public (snd i) = public (snd j)) report_program.
Proof.
  synth_ni_vc. intros [[r h] s] [[r' h'] t] x y [E H] Hx Hy. cbn in E; subst.
  apply H3_effect in Hx as [u [Hu <-]]. apply H3_effect in Hy as [v [Hv <-]]. eauto.
Qed.
End Workers.

Module ValDep.
Definition related (p q : bool * Z) :=
  fst p = fst q /\ (fst p = false -> snd p = snd q).
Definition read_cell (p : bool * Z) := if fst p then 42%Z else snd p.
Definition program (f : bool * Z -> computation (bool * Z)) h :=
  bind (call (f (true,h))) (fun p => branch (fst p) (finish 42%Z) (finish (snd p))).
Lemma H4_cell f h o : image (program f h) o <->
  exists p, image (f (true,h)) p /\ read_cell p = o.
Proof. unfold program. rewrite image_bind. split; intros [p [Hp H]]; exists p;
  destruct p as [[] n]; cbn in *; auto. Qed.

(** Allocation, the callback, and the final dereference at the same address.
    The callback may access other cells, captured by the heap relation. *)
Definition heap := gmap nat (bool * Z).
Definition heap_observation (effect : nat -> heap -> heap -> Prop)
    (r : nat) (m : heap) (h o : Z) :=
  exists m' p, effect r (<[r := (true,h)]> m) m' /\
               m' !! r = Some p /\ read_cell p = o.
Theorem H4_heap f effect r m h o (fresh : m !! r = None)
    (callback : forall p, image (f (true,h)) p <->
      exists m', effect r (<[r := (true,h)]> m) m' /\ m' !! r = Some p) :
  image (program f h) o <-> m !! r = None /\ heap_observation effect r m h o.
Proof.
  rewrite H4_cell. split.
  - intros [p [Hp E]]. apply callback in Hp as [m' [Hr Hread]]. split; [exact fresh|].
    exists m',p; auto.
  - intros [_ [m' [p [Hr [Hread E]]]]]. exists p; split; [apply callback; eauto|exact E].
Qed.
Theorem H4_NI f (Hf : forall p q u v, related p q -> image (f p) u ->
                                     image (f q) v -> related u v) :
  ni_context (fun _ _ => True) (program f).
Proof.
  synth_ni_vc. intros h k a b _ Ha Hb. apply H4_cell in Ha as [p [Hp <-]].
  apply H4_cell in Hb as [q [Hq <-]].
  assert (Hinit : related (true,h) (true,k)) by (split; cbn; congruence).
  destruct (Hf _ _ _ _ Hinit Hp Hq) as [E D].
  unfold read_cell. destruct p as [[] n], q as [[] m]; cbn in *; auto; congruence.
Qed.
End ValDep.

Module Memo.
Section Cache.
Context {S : Type}.
Variable f : Z -> S -> computation (Z * S).
Variable g : Z -> Z.
Hypothesis graph : forall x s a t, image (f x s) (a,t) -> a = g x.

Fixpoint requests (qs : list Z) (key saved : Z) (s : S) : computation (list Z) :=
  match qs with
  | [] => finish []
  | x :: tail =>
      let step := if Z.eqb x key then finish (saved,s) else call (f x s) in
      bind step (fun '(ans,t) =>
        bind (requests tail x ans t) (fun ys => finish (ans :: ys)))
  end.
Definition program qs s :=
  bind (call (f 0%Z s)) (fun '(v,t) => requests qs 0%Z v t).

(** Source transitions keep the same allocated cache across recursive calls. *)
Inductive client : list Z -> Z -> Z -> S -> list Z -> Prop :=
| nil_run k a s : client [] k a s []
| hit x xs a s ys : client xs x a s ys -> client (x::xs) x a s (a::ys)
| miss x xs k a s b t ys : x <> k -> image (f x s) (b,t) ->
    client xs x b t ys -> client (x::xs) k a s (b::ys).

Theorem cache_exact qs k a s ys : image (requests qs k a s) ys <-> client qs k a s ys.
Proof.
  induction qs as [|x xs IH] in k,a,s,ys |- *.
  - cbn; split; intro H; inversion H; subst; constructor || reflexivity.
  - cbn [requests]. rewrite image_bind. split.
    + intros [[b t] [Hstep Hrest]]. apply image_bind in Hrest as [zs [Hz <-]].
      apply IH in Hz. destruct (Z.eqb_spec x k); subst; cbn in Hstep.
      * inversion Hstep; subst. now apply hit.
      * eapply miss; eauto.
    + intro H; inversion H; subst.
      * rewrite Z.eqb_refl. eexists (_,_). split; [reflexivity|].
        apply image_bind. eexists. split; [apply IH; eassumption|reflexivity].
      * match goal with Hne : ?x <> ?k |- _ => rewrite (proj2 (Z.eqb_neq x k) Hne) end.
        eexists (_,_). split; [eassumption|]. apply image_bind. eexists.
        split; [apply IH; eassumption|reflexivity].
Qed.
Lemma cache_invariant qs k a s ys (H : client qs k a s ys) :
  a = g k -> ys = map g qs.
Proof.
  induction H; intro E; cbn; auto.
  - f_equal; auto.
  - pose proof (graph _ _ _ _ H0) as Hb. f_equal; auto.
Qed.
Lemma H5_client qs s ys : image (program qs s) ys <->
  exists a t, image (f 0%Z s) (a,t) /\ client qs 0%Z a t ys.
Proof. unfold program. rewrite image_bind. split.
  - intros [[a t] [Hinit Hrest]]. exists a,t. split; [exact Hinit|now apply cache_exact].
  - intros [a [t [Hinit Hrest]]]. exists (a,t). split; [exact Hinit|now apply cache_exact].
Qed.
Lemma memo_result qs s ys : image (program qs s) ys -> ys = map g qs.
Proof.
  intro H. apply image_bind in H as [[a t] [Hinit Hrest]]. apply cache_exact in Hrest.
  eapply cache_invariant; [exact Hrest|eapply graph; exact Hinit].
Qed.
Theorem H5_NI : ni_context (fun i j : list Z * S => fst i = fst j)
                    (fun i => program (fst i) (snd i)).
Proof.
  synth_ni_vc. intros [xs s] [ys t] a b E Ha Hb. cbn in E; subst.
  cbn [fst snd] in Ha,Hb. rewrite (memo_result _ _ _ Ha), (memo_result _ _ _ Hb). reflexivity.
Qed.
End Cache.
End Memo.

Definition overwrite (f : Z -> computation Z) (_ : Z) := call (f 1%Z).
Lemma H6_heap (f : Z -> computation Z) (effect : nat -> gmap nat Z -> gmap nat Z -> Prop)
    (r : nat) (m : gmap nat Z) secret o (fresh : m !! r = None)
    (callback : forall x, image (f 1%Z) x <->
      exists m', effect r (<[r := 1%Z]> m) m' /\ m' !! r = Some x) :
  image (overwrite f secret) o <-> m !! r = None /\ exists m',
    effect r (<[r := 1%Z]> (<[r := secret]> m)) m' /\ m' !! r = Some o.
Proof. rewrite insert_insert, decide_True by reflexivity. split; [intro H; split; [exact fresh|apply callback; exact H]|
  intros [_ H]; apply callback; exact H]. Qed.
Theorem H6_NI (f : Z -> computation Z) (frame : forall r, image (f 1%Z) r -> r = 1%Z) :
  ni_context (fun _ _ => True) (overwrite f).
Proof. synth_ni_vc. intros i j x y _ Hx Hy. unfold overwrite in *. cbn in *.
  rewrite (frame _ Hx), (frame _ Hy). reflexivity. Qed.

Module Reentry.
Local Open Scope Z_scope.
Inductive phase := before_write | after_secret | after_one.
Inductive child_step (h : Z) : phase * Z -> phase * Z -> Prop :=
| write_secret x : child_step h (before_write,x) (after_secret,h)
| write_one x : child_step h (after_secret,x) (after_one,1).
Inductive prefix (h : Z) : phase * Z -> Prop :=
| start : prefix h (before_write,1)
| advance p q : prefix h p -> child_step h p q -> prefix h q.
Definition parent_read h x := exists phase, prefix h (phase,x).
Definition program (h : Z) := choose (finish 1) (call (finish h)).
Theorem H7_schedule h x : parent_read h x <-> image (program h) x.
Proof.
  split.
  - intros [k H]. remember (k,x) as p. induction H in k,x,Heqp |- *.
    + inversion Heqp; subst. now left.
    + inversion H0; subst; [right|left]; congruence.
  - change ((1 = x \/ h = x) -> parent_read h x). intros [E|E]; subst x.
    + exists before_write; apply start.
    + exists after_secret; eapply advance; [apply start|apply write_secret].
Qed.
Theorem H7_not_GNI : ~ separated_GNI (fun _ _ => True) program.
Proof. synth_gni_vc. intro H. specialize (H 2 0 1 0 I (or_introl eq_refl) (or_intror eq_refl)).
  destruct H; discriminate. Qed.
End Reentry.

Section Select.
Context {S : Type}.
Variable public : S -> nat.
Variable f g : S -> computation S.
Definition select (i : bool * S) := bind
  (branch (fst i) (call (f (snd i))) (call (g (snd i)))) (fun t => finish (public t,tt)).
Lemma H9_effect h s o : image (select (h,s)) o <->
  exists t, image ((if h then f else g) s) t /\ o = (public t,tt).
Proof. unfold select. rewrite image_bind. destruct h; cbn; split; intros [t [Ht E]];
  exists t; split; congruence. Qed.
Theorem H9_NI
  (F : forall s t, image (f s) t -> public t = public s)
  (G : forall s t, image (g s) t -> public t = public s) :
  ni_context (fun i j => public (snd i) = public (snd j)) select.
Proof.
  synth_ni_vc. intros [h s] [k t] x y Hu Hx Hy.
  apply image_bind in Hx as [u [Hf <-]]. apply image_bind in Hy as [v [Hg <-]].
  assert (Eu : public u = public s) by (destruct h; cbn in Hf; eauto).
  assert (Ev : public v = public t) by (destruct k; cbn in Hg; eauto).
  cbn in Hu. congruence.
Qed.
End Select.
