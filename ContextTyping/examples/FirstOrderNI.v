From ContextTyping Require Import SynthesisObservations.
From Stdlib Require Import ZArith List.
Import ListNotations.

Section Integers.
Local Open Scope Z_scope.
Definition integer {A} (k : Z -> computation A) :=
  choose (draw (fun n => k (Z.of_nat n))) (draw (fun n => k (- Z.of_nat n))).
Lemma integer_image {A} (k : Z -> computation A) x :
  image (integer k) x <-> exists z, image (k z) x.
Proof.
  cbn. split.
  - intros [[n H]|[n H]]; eauto.
  - intros [z Hz]. destruct (Z_le_dec 0 z).
    + left. exists (Z.to_nat z). rewrite Z2Nat.id by lia. exact Hz.
    + right. exists (Z.to_nat (-z)). rewrite Z2Nat.id by lia.
      rewrite Z.opp_involutive. exact Hz.
Qed.
Definition g1 h := integer (fun y => finish (h+y)).
Lemma G1_exact h o : image (g1 h) o.
Proof. apply integer_image. exists (o-h). cbn. lia. Qed.
Theorem G1_GNI : separated_GNI (fun _ _ => True) g1.
Proof. synth_gni_vc. intros. apply G1_exact. Qed.

Definition g2 h := integer (fun y => branch (Z.leb y 9) (finish (h+y)) diverge).
Lemma G2_exact h o : image (g2 h) o <-> o <= h+9.
Proof.
  unfold g2. rewrite integer_image. cbn. split.
  - intros [y Hy]. destruct (Z.leb_spec y 9); [lia|contradiction].
  - intro H. exists (o-h). destruct (Z.leb_spec (o-h) 9); lia.
Qed.
Theorem G2_not_GNI : ~ separated_GNI (fun _ _ => True) g2.
Proof.
  synth_gni_vc. intro H. specialize (H 10 11 19 20 I).
  rewrite !G2_exact in H. lia.
Qed.

Definition g3 (i : nat * Z) :=
  let '(l,h) := i in branch (Z.ltb (Z.of_nat l) h)
    (draw (fun t => finish (l+t)%nat))
    (draw (fun x => branch (Nat.leb x l) (finish l) (finish x))).
Lemma G3_exact l h o : image (g3 (l,h)) o <-> (l <= o)%nat.
Proof.
  cbn. destruct (Z.ltb (Z.of_nat l) h).
  - split; [intros [n E]; lia|intro H; exists (o-l)%nat; lia].
  - split.
    + intros [x E]. destruct (Nat.leb_spec x l); lia.
    + intro H. exists o. destruct (Nat.leb_spec o l); lia.
Qed.
Theorem G3_GNI : separated_GNI (fun i j => fst i = fst j) g3.
Proof. synth_gni_vc. intros [l h] [l' h'] x y E Hx Hy.
  cbn in E; subst. apply G3_exact. now apply G3_exact in Hy. Qed.

Definition g4 (i : Z * Z) : computation Z :=
  let '(l,h) := i in let b := if Z.ltb l h then 0 else 1 in
  choose (finish (1-b)) (finish b).
Lemma G4_exact l h o : image (g4 (l,h)) o <-> o = 0 \/ o = 1.
Proof.
  change ((1 - (if Z.ltb l h then 0 else 1) = o \/ (if Z.ltb l h then 0 else 1) = o)
    <-> o = 0 \/ o = 1).
  destruct (Z.ltb l h); intuition lia.
Qed.
Theorem G4_GNI : separated_GNI (fun i j => fst i = fst j) g4.
Proof. synth_gni_vc. intros [l h] [l' h'] x y E Hx Hy.
  apply G4_exact. now apply G4_exact in Hy. Qed.

Definition g5 (i : Z * Z) := choose (finish (snd i + fst i)) (finish (fst i)).
Theorem G5_not_GNI : ~ separated_GNI (fun i j => fst i = fst j) g5.
Proof. synth_gni_vc. intro H. specialize (H (0,0) (0,1) 0 1 eq_refl).
  cbn in H. intuition discriminate. Qed.

Definition g6 (h : Z) : computation nat :=
  branch (Z.ltb 0 h) (choose (finish 1%nat) (finish 2%nat))
                      (choose (finish 2%nat) (finish 1%nat)).
Lemma G6_exact h o : image (g6 h) o <-> o = 1%nat \/ o = 2%nat.
Proof. cbn. destruct (Z.ltb 0 h); intuition congruence. Qed.
Theorem G6_GNI : separated_GNI (fun _ _ => True) g6.
Proof. synth_gni_vc. intros i j x y _ Hx Hy. apply G6_exact. now apply G6_exact in Hy. Qed.

End Integers.
Module MaskedList.
Local Open Scope Z_scope.
Fixpoint visit (xs : list Z) (s : Z) (out : list Z) :=
  match xs with
  | [] => finish out
  | v :: tail => integer (fun k => visit tail (s+v) (Z.lxor (s+v) k :: out))
  end.

(** A newly allocated node stores the previous head address. *)
Definition heap := list (Z * option nat).
Definition head (m : heap) := match length m with O => None | S n => Some n end.
Definition alloc (x : Z) (m : heap) : heap := m ++ [(x,head m)].
Inductive reads (m : heap) : option nat -> list Z -> Prop :=
| reads_nil : reads m None []
| reads_cons a x next xs : nth_error m a = Some (x,next) ->
    reads m next xs -> reads m (Some a) (x::xs).
Lemma reads_extend m a xs (H : reads m a xs) v : reads (alloc v m) a xs.
Proof. induction H; constructor || idtac.
  eapply reads_cons; [unfold alloc; rewrite nth_error_app1; [eassumption|apply nth_error_Some; congruence]|assumption].
Qed.
Lemma reads_alloc m xs (H : reads m (head m) xs) v :
  reads (alloc v m) (head (alloc v m)) (v::xs).
Proof.
  unfold head at 1. unfold alloc at 2. rewrite length_app. cbn [length].
  replace (length m + 1)%nat with (S (length m)) by lia.
  eapply reads_cons; [unfold alloc; rewrite nth_error_app2 by lia;
    rewrite Nat.sub_diag; reflexivity|apply reads_extend; exact H].
Qed.
Lemma reads_unique m a xs (H : reads m a xs) ys : reads m a ys -> xs = ys.
Proof. induction H in ys |- *; intro Hr; inversion Hr; subst; auto.
  match goal with H1 : nth_error _ _ = Some _, H2 : nth_error _ _ = Some _ |- _ =>
    rewrite H1 in H2; inversion H2; subst end. f_equal; auto.
Qed.
Inductive heap_run : list Z -> Z -> heap -> heap -> Prop :=
| heap_end s m : heap_run [] s m m
| heap_push v xs s m k m' :
    heap_run xs (s+v) (alloc (Z.lxor (s+v) k) m) m' -> heap_run (v::xs) s m m'.
Theorem G7_heap_exact xs s m acc (Hacc : reads m (head m) acc) ys :
  image (visit xs s acc) ys <->
  exists m', heap_run xs s m m' /\ reads m' (head m') ys.
Proof.
  induction xs as [|v xs IH] in s,m,acc,Hacc,ys |- *.
  - cbn. split; [intros <-; exists m; auto using heap_end|].
    intros [m' [Hrun Hr]]. inversion Hrun; subst. eapply reads_unique; eauto.
  - cbn [visit]. rewrite integer_image. split.
    + intros [k Hk]. apply (IH _ _ _ (reads_alloc _ _ Hacc _) _) in Hk as [m' [Hrun Hr]].
      exists m'; split; auto. eapply heap_push; eauto.
    + intros [m' [Hrun Hr]]. inversion Hrun; subst. eexists.
      eapply (IH _ _ _ (reads_alloc _ _ Hacc _) _). eauto.
Qed.

Inductive pointer_run (input : heap) : option nat -> Z -> heap -> heap -> Prop :=
| pointer_end s m : pointer_run input None s m m
| pointer_push addr v tail s m k m' : nth_error input addr = Some (v,tail) ->
    pointer_run input tail (s+v) (alloc (Z.lxor (s+v) k) m) m' ->
    pointer_run input (Some addr) s m m'.

Lemma input_list_exact input addr xs (Hr : reads input addr xs) s m m' :
  pointer_run input addr s m m' <-> heap_run xs s m m'.
Proof.
  induction Hr in s,m,m' |- *.
  - split; intro Hrun; inversion Hrun; subst; constructor.
  - split; intro Hrun; inversion Hrun; subst.
    + match goal with H1 : nth_error _ _ = Some _, H2 : nth_error _ _ = Some _ |- _ =>
        rewrite H1 in H2; inversion H2; subst end.
      eapply heap_push; apply IHHr; eassumption.
    + eapply pointer_push; [exact H|apply IHHr; eassumption].
Qed.
Theorem G7_pointers input addr xs (Hr : reads input addr xs) ys :
  image (visit xs 0 []) ys <->
  exists m', pointer_run input addr 0 [] m' /\ reads m' (head m') ys.
Proof.
  rewrite (G7_heap_exact xs 0 [] [] (reads_nil []) ys).
  split; intros [m [Hrun Hys]]; exists m; split; auto;
    apply (input_list_exact _ _ _ Hr); exact Hrun.
Qed.
Lemma visit_exact xs s acc ys : image (visit xs s acc) ys <->
  exists prefix, length prefix = length xs /\ ys = prefix ++ acc.
Proof.
  induction xs as [|v xs IH] in s,acc,ys |- *.
  - cbn. split; [intros <-; exists []; auto|].
    intros [[|a L] [Hl ->]]; [reflexivity|discriminate].
  - cbn [visit]. rewrite integer_image. split.
    + intros [k Hk]. apply IH in Hk as [p [Hl ->]].
      exists (p ++ [Z.lxor (s+v) k]). rewrite length_app, <- app_assoc. cbn; split; [lia|reflexivity].
    + intros [p [Hl ->]]. destruct (rev p) as [|t ts] eqn:E.
      * apply (f_equal (@rev Z)) in E. rewrite rev_involutive in E. subst; discriminate.
      * apply (f_equal (@rev Z)) in E. rewrite rev_involutive in E. cbn in E; subst.
        exists (Z.lxor (s+v) t). apply IH. exists (rev ts). split.
        -- rewrite length_app in Hl. cbn in Hl. lia.
        -- rewrite <- app_assoc, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.
Definition program xs := visit xs 0 [].
Theorem G7_GNI : separated_GNI (fun xs ys => length xs = length ys) program.
Proof.
  synth_gni_vc. intros xs ys a b E Ha Hb. apply visit_exact in Hb as [p [Hp ->]].
  apply visit_exact. exists p. split; [congruence|reflexivity].
Qed.
End MaskedList.

Section Hypra.
Local Open Scope Z_scope.
Definition n1 (i : Z * Z) :=
  let '(l,h) := i in
  let first := branch (Z.ltb 0 h) (finish (2*l)) (finish l) in
  bind first (fun x => branch (Z.leb h 0) (finish (x+l)) (finish x)).
Lemma N1_cell l h v : image (n1 (l,h)) v <-> v = 2*l.
Proof. unfold n1. rewrite image_bind. cbn [image]. destruct (Z.ltb_spec 0 h), (Z.leb_spec h 0); try lia.
  all: split; [intros [? [E F]]; lia|intro; eexists; split; [reflexivity|lia]].
Qed.
Definition n1_heap (r : nat) (m : gmap nat Z) l h o :=
  let allocated := <[r := (if Z.ltb 0 h then 2*l else l)]> m in
  exists initial, allocated !! r = Some initial /\
    (if Z.leb h 0 then <[r := initial+l]> allocated else allocated) !! r = Some o.
Theorem N1_heap r m l h o (fresh : m !! r = None) :
  image (n1 (l,h)) o <-> m !! r = None /\ n1_heap r m l h o.
Proof.
  unfold n1_heap. rewrite N1_cell. split.
  - intros ->. split; [exact fresh|]. eexists. split; [apply lookup_insert_eq|].
    destruct (Z.ltb_spec 0 h), (Z.leb_spec h 0); try lia; rewrite lookup_insert_eq; f_equal; lia.
  - intros [_ [v [E F]]]. rewrite lookup_insert_eq in E. injection E as <-.
    destruct (Z.ltb_spec 0 h), (Z.leb_spec h 0); try lia; rewrite lookup_insert_eq in F; injection F; lia.
Qed.
Theorem N1_NI : ni_context (fun i j => fst i = fst j) n1.
Proof. synth_ni_vc. intros [l h] [l' h'] a b E Ha Hb. apply N1_cell in Ha.
  apply N1_cell in Hb. cbn in E; lia. Qed.
End Hypra.

Fixpoint counter_loop (remaining i : nat) (w : Z) (x : nat) (secret : Z) :=
  match remaining with
  | O => finish (i,w,x)
  | S n => branch (Nat.ltb i x)
      (counter_loop n (i+2) (if Nat.leb x 0 then secret else w) (S x) secret)
      (finish (i,w,x))
  end.
Lemma counter_loop_inv n i w x h o : x = i+n -> 0 < x ->
  (image (counter_loop n i w x h) o <-> o = (i+2*n,w,x+n)).
Proof.
  induction n in i,w,x,o |- *; intros E Hpos; cbn [counter_loop image].
  - replace (i+2*0) with i by lia. replace (x+0) with x by lia. intuition congruence.
  - destruct (Nat.ltb_spec i x); [|lia]. destruct (Nat.leb_spec x 0); [lia|].
    rewrite IHn by lia. replace (i+2+2*n) with (i+2*S n) by lia.
    replace (S x+n) with (x+S n) by lia. reflexivity.
Qed.
Definition n2 := counter_loop 100 0 2%Z 100.
Inductive while_counter (secret : Z) : nat -> Z -> nat -> nat * Z * nat -> Prop :=
| counter_exit i w x : x <= i -> while_counter secret i w x (i,w,x)
| counter_body i w x r : i < x ->
    while_counter secret (i+2) (if Nat.leb x 0 then secret else w) (S x) r ->
    while_counter secret i w x r.
Lemma N2_while n i w x h o : x = i+n ->
  (image (counter_loop n i w x h) o <-> while_counter h i w x o).
Proof.
  induction n in i,w,x,o |- *; intro E; cbn [counter_loop image].
  - split; [intros <-; apply counter_exit; lia|intro Hrun; inversion Hrun; subst; auto; lia].
  - destruct (Nat.ltb_spec i x); [|lia]. rewrite IHn by lia.
    split; [intro Hr; apply counter_body; auto|intro Hr; inversion Hr; subst; auto; lia].
Qed.
Theorem N2_NI : ni_context (fun _ _ => True) n2.
Proof. synth_ni_vc. intros i j x y _ Hx Hy. unfold n2 in *.
  apply counter_loop_inv in Hx, Hy; congruence || lia. Qed.

Fixpoint shift_loop n i a b c (secret : Z) :=
  match n with O => finish (i,a,0%Z,0%Z) | S n => shift_loop n (S i) b c secret secret end.
Definition n3 (i : Z * Z * Z * Z) :=
  let '(a,b,c,s) := i in shift_loop 3 0 a b c s.
Theorem N3_not_NI : ~ ni_context (fun i j => fst i = fst j) n3.
Proof. synth_ni_vc. intro H. specialize (H (0,0,0,0)%Z (0,0,0,1)%Z _ _ eq_refl eq_refl eq_refl).
  discriminate. Qed.

Module Array.
Section Contents.
Context `{Countable A}.
Variable initial : A.
Definition put (a : nat -> A) i x := fun j => if Nat.eqb j i then x else a j.
Definition program (i : A * A) :=
  let a := fun _ : nat => initial in finish ((put (put a 0 (fst i)) 1 (snd i)) 0).
Lemma N4_cell p cc o : image (program (p,cc)) o <-> p = o.
Proof. reflexivity. Qed.
Theorem N4_array (base : nat) (m : gmap nat A) p cc o
    (fresh0 : m !! base = None) (fresh1 : m !! S base = None) :
  image (program (p,cc)) o <-> m !! base = None /\ m !! S base = None /\
    let allocated := <[S base := initial]> (<[base := initial]> m) in
    (<[S base := cc]> (<[base := p]> allocated)) !! base = Some o.
Proof. rewrite N4_cell. cbv zeta. rewrite lookup_insert_ne by lia.
  rewrite lookup_insert_eq. intuition congruence. Qed.
Theorem N4_NI : ni_context (fun i j => fst i = fst j) program.
Proof. synth_ni_vc. intros [p c] [q d] a b E Ha Hb. cbn in *. congruence. Qed.
End Contents.
End Array.

Module Reviews.
Definition public_record := (Z * list nat)%type.
Definition review := (Z * public_record)%type.
Fixpoint lex (a b : list nat) := match a,b with
  | [],_ => true | _::_,[] => false
  | x::xs,y::ys => if Nat.eqb x y then lex xs ys else Nat.ltb x y end.
Definition public_le (a b : public_record) :=
  if Z.eqb (fst a) (fst b) then lex (snd a) (snd b) else Z.ltb (fst a) (fst b).
Definition secret_le (r s : review) := if Z.eqb (fst r) (fst s)
  then public_le (snd r) (snd s) else Z.ltb (fst r) (fst s).
Fixpoint insert {A} (le : A -> A -> bool) (x : A) (xs : list A) :=
  match xs with [] => [x] | y::ys => if le x y then x::xs else y :: insert le x ys end.
Fixpoint sort {A} (le : A -> A -> bool) (xs : list A) :=
  match xs with [] => [] | x::ys => insert le x (sort le ys) end.
Definition notify le (xs : list review) := finish (map snd (sort le xs)).
Lemma insert_pub x xs :
  map snd (insert (fun a b : review => public_le (snd a) (snd b)) x xs) =
  insert public_le (snd x) (map snd xs).
Proof. induction xs; cbn; auto. destruct (public_le (snd x) (snd a)); cbn; congruence. Qed.
Lemma sort_pub xs : map snd (sort (fun a b : review => public_le (snd a) (snd b)) xs) =
  sort public_le (map snd xs).
Proof. induction xs; cbn; [reflexivity|rewrite insert_pub, IHxs; reflexivity]. Qed.
Theorem N5_NI : ni_context (fun i j => map snd i = map snd j)
  (notify (fun a b => public_le (snd a) (snd b))).
Proof. synth_ni_vc. intros i j x y E Hx Hy. cbn in Hx, Hy. subst.
  rewrite !sort_pub,E. reflexivity. Qed.
Theorem N6_swap (a b : public_record) :
  image (notify secret_le [(0%Z,a);(1%Z,b)]) [a;b] /\
  image (notify secret_le [(1%Z,a);(0%Z,b)]) [b;a].
Proof. split; reflexivity. Qed.
Theorem N6_not_NI : ~ ni_context (fun i j => map snd i = map snd j) (notify secret_le).
Proof. synth_ni_vc. intro H. set (a := (0%Z, @nil nat)). set (b := (1%Z,@nil nat)).
  destruct (N6_swap a b) as [Ha Hb].
  specialize (H [(0%Z,a);(1%Z,b)] [(1%Z,a);(0%Z,b)] _ _ eq_refl Ha Hb). discriminate.
Qed.
End Reviews.
