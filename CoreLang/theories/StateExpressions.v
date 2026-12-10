From CoreLang Require Import Sugar NatIteration BranchSteps Instantiation InstantiationProps LocallyNamelessExtra.
From ContextBase Require Import BaseTactics.

(** Derived applicative and conditional expressions over an incoming state.
    All applications evaluate the callee and its argument once. *)
Module StateExpressions.
Inductive expr :=
| Current
| Given (v : value)
| Apply (f a : expr)
| Choose (guard yes no : expr)
| Primitive (op : prim_op) (a : expr).
Inductive slot := Bound (i : nat) | Known (s : value).
Definition at_slot r := match r with Bound i => vbvar i | Known v => v end.
Definition deeper r := match r with Bound i => Bound (S i) | Known v => Known v end.
Fixpoint code e r := match e with
  | Current => tret (at_slot r) | Given v => tret v
  | Apply f a => tlete (code f r) (tlete (code a (deeper r)) (tapp (vbvar 1) (vbvar 0)))
  | Choose b p q => tlete (code b r) (tmatch (vbvar 0) (code p (deeper r)) (code q (deeper r)))
  | Primitive op a => tlete (code a r) (tprim op (vbvar 0))
  end.
Definition reader A e := vlam A (code e (Bound 0)).
Fixpoint scoped e : Prop := match e with Current => True | Given v => lc_value v
  | Apply f a => scoped f /\ scoped a | Choose g t f => scoped g /\ scoped t /\ scoped f
  | Primitive _ a => scoped a end.
Fixpoint outputs s e w : Prop := match e with
  | Current => w = s | Given v => w = v
  | Apply f a => exists vf va, outputs s f vf /\ outputs s a va /\ steps (tapp vf va) (tret w)
  | Choose g t f => exists b : bool, outputs s g (vconst (cbool b)) /\ (if b then outputs s t w else outputs s f w)
  | Primitive op a => exists c, outputs s a (vconst c) /\ exists d, prim_step op c d /\ w = vconst d end.
Lemma open_code e s n : scoped e -> open_tm n s (code e (Bound n)) = code e (Known s).
Proof.
  induction e in n |- *; cbn [code scoped at_slot deeper open_tm open_value]; intros H.
  - by rewrite decide_True.
  - by rewrite open_rec_lc_value.
  - destruct H as [F A]. rewrite IHe1,IHe2 by assumption. repeat rewrite decide_False by lia; reflexivity.
  - destruct H as [G [P Q]]. rewrite IHe1,IHe2,IHe3 by assumption. rewrite decide_False by lia; reflexivity.
  - rewrite IHe by assumption. rewrite decide_False by lia; reflexivity.
Qed.
Lemma code_scoped e s : scoped e -> lc_value s -> lc_tm (code e (Known s)).
Proof.
  induction e; cbn [scoped code at_slot deeper]; intros H L; try (constructor; assumption).
  - destruct H as [F A]. apply lc_lete_iff_body; split; [now apply IHe1|]. exists ∅. intros x _.
    cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]. rewrite (open_rec_lc_tm _ (IHe2 A L)). apply lc_lete_iff_body; split; [now apply IHe2|].
    exists ∅. intros y _. change (lc_tm (tapp (vfvar x) (vfvar y))). auto.
  - destruct H as [G [P Q]]. apply lc_lete_iff_body; split; [now apply IHe1|]. exists ∅; intros x _.
    cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]. rewrite (open_rec_lc_tm _ (IHe2 P L)), (open_rec_lc_tm _ (IHe3 Q L)).
    apply LC_match; [constructor|exact (IHe2 P L)|exact (IHe3 Q L)].
  - apply lc_lete_iff_body; split; [now apply IHe|]. exists ∅; intros x _. change (lc_tm (tprim op (vfvar x))); auto.
Qed.
Lemma reader_scoped A e : scoped e -> lc_value (reader A e).
Proof. intro H. apply lc_lam_iff_body. exists ∅; intros x _. rewrite open_code by exact H. apply code_scoped; auto. Qed.

Lemma guard_completed v yes no w : steps (tmatch v yes no) (tret w) ->
  exists b : bool, v = vconst (cbool b) /\ steps (if b then yes else no) (tret w).
Proof.
  intro R. destruct (steps_inv _ _ R) as [[E _]|[e [edge later]]]; [discriminate|].
  inversion edge; subst. inversion H; subst; [exists true|exists false]; auto.
Qed.
Lemma code_exact s e w : lc_value s -> scoped e -> (steps (code e (Known s)) (tret w) <-> outputs s e w).
Proof.
  intro L. induction e in w |- *; cbn [code outputs scoped deeper at_slot]; intros H.
  - apply ret_runs_to,L.
  - apply ret_runs_to,H.
  - destruct H as [F A]. pose proof (code_scoped _ _ A L) as La.
    rewrite reduction_lete_iff by exact (proj2 (proj1 (lc_lete_iff_body _ _) (code_scoped (Apply _ _) s (conj F A) L))).
    split.
    + intros [f [R U]]. cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value] in U. rewrite (open_rec_lc_tm _ La) in U.
      apply reduction_lete in U as [a [V Z]]. cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value] in Z.
      rewrite (open_rec_lc_value _ (proj1 (lc_ret_iff_value f) (steps_regular2 _ _ R))) in Z.
      exists f,a; split; [apply IHe1; assumption|]. split; [apply IHe2; assumption|exact Z].
    + intros [f [a [F1 [A1 R]]]]. apply (IHe1 f F) in F1. apply (IHe2 a A) in A1.
      pose proof (proj1 (lc_ret_iff_value _) (steps_regular2 _ _ F1)) as Lf.
      exists f. split; [exact F1|]. cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]. rewrite (open_rec_lc_tm _ La).
      eapply reduction_lete_intro; [|exact A1|].
      * exists ∅; intros x _. change (lc_tm (tapp (open_value 0 (vfvar x) f) (vfvar x))). rewrite open_rec_lc_value by exact Lf; auto.
      * cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]. now rewrite open_rec_lc_value by exact Lf.
  - destruct H as [G [P Q]]. pose proof (code_scoped _ _ P L) as Lp. pose proof (code_scoped _ _ Q L) as Lq.
    rewrite reduction_lete_iff by exact (proj2 (proj1 (lc_lete_iff_body _ _) (code_scoped (Choose _ _ _) s (conj G (conj P Q)) L))).
    split.
    + intros [v [R U]]. cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value] in U. rewrite (open_rec_lc_tm _ Lp),(open_rec_lc_tm _ Lq) in U.
      change (steps (tmatch v (code e2 (Known s)) (code e3 (Known s))) (tret w)) in U.
      apply guard_completed in U as [b [-> path]]. exists b. split; [apply IHe1; assumption|].
      destruct b; [apply IHe2|apply IHe3]; assumption.
    + intros [b [R path]]. exists (vconst (cbool b)); split; [apply IHe1; assumption|].
      cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]. rewrite (open_rec_lc_tm _ Lp),(open_rec_lc_tm _ Lq). destruct b.
      * apply reduction_match_true_intro; auto. apply IHe2; assumption.
      * apply reduction_match_false_intro; auto. apply IHe3; assumption.
  - rewrite reduction_lete_iff by exact (proj2 (proj1 (lc_lete_iff_body _ _) (code_scoped (Primitive _ _) s H L))).
    split.
    + intros [v [R U]]. change (steps (tprim op v) (tret w)) in U.
      destruct (steps_inv _ _ U) as [[E _]|[z [edge later]]]; [discriminate|].
      inversion edge; subst. inversion H0; subst. apply value_steps_self in later. injection later as ->.
      eexists. split; [apply IHe; eassumption|eauto].
    + intros [c [R [d [D ->]]]]. exists (vconst c); split; [apply IHe; assumption|exact (reduction_prim_intro _ _ _ D)].
Qed.
Lemma reader_exact A s e w : lc_value s -> scoped e ->
  (steps (tapp (reader A e) s) (tret w) <-> outputs s e w).
Proof.
  intros L H. unfold reader. rewrite reduction_beta_iff by (exact L || apply (proj1 (lc_lam_iff_body _ _) (reader_scoped A e H))).
  rewrite open_code by exact H. now apply code_exact.
Qed.


Definition app2 f a b := Apply (Apply f a) b.
Definition returns s e v := forall w, outputs s e w <-> w = v.
Lemma given_returns s v : returns s (Given v) v.
Proof. intro w; reflexivity. Qed.
Lemma current_returns s : returns s Current s.
Proof. intro w; reflexivity. Qed.
Lemma applying s f a g x w : returns s f g -> returns s a x ->
  (outputs s (Apply f a) w <-> steps (tapp g x) (tret w)).
Proof.
  intros F A; cbn [outputs]. split; [intros [u [v [U [V R]]]]; apply F in U; apply A in V; now subst|].
  intro R; exists g,x; split; [apply F; reflexivity|]. split; [apply A; reflexivity|exact R].
Qed.
Lemma app_returns s f a g x y : returns s f g -> returns s a x -> runs_to (tapp g x) y ->
  returns s (Apply f a) y.
Proof. intros F A R w. rewrite (applying s f a g x w F A); apply R. Qed.
Lemma app2_outputs s f a b g x y w : returns s f g -> returns s a x -> returns s b y -> lc_value y ->
  (outputs s (app2 f a b) w <-> steps (tlete (tapp g x) (tapp (vbvar 0) y)) (tret w)).
Proof.
  intros F A B L. unfold app2. cbn [outputs]. rewrite reduction_lete_iff.
  2: { exists ∅. intros k _. change (lc_tm (tapp (vfvar k) (open_value 0 (vfvar k) y))). rewrite open_rec_lc_value by exact L; auto. }
  split.
  - intros [fn [v [[u [z [Fu [Az partial]]]] [Bv run]]]].
    apply F in Fu. apply A in Az. apply B in Bv. subst.
    exists fn; split; [exact partial|]. cbn [open_tm open_value]. now rewrite open_rec_lc_value by exact L.
  - intros [fn [partial run]]. cbn [open_tm open_value] in run; rewrite open_rec_lc_value in run by exact L.
    exists fn,y; split; [exists g,x; split; [apply F|split; [apply A|exact partial]]; reflexivity|].
    split; [apply B; reflexivity|exact run].
Qed.
Lemma primitive_returns s a x op c :
  returns s a (vconst x) -> prim_step op x c -> (forall d, prim_step op x d -> d = c) ->
  returns s (Primitive op a) (vconst c).
Proof.
  intros A P det w; cbn [outputs]. split.
  - intros [u [U [v [V ->]]]]. apply A in U; injection U as ->. now rewrite (det _ V).
  - intros ->. exists x; split; [apply A; reflexivity|eauto].
Qed.
Lemma choosing s guard flag yes no w : returns s guard (vconst (cbool flag)) ->
  (outputs s (Choose guard yes no) w <-> outputs s (if flag then yes else no) w).
Proof.
  intros G; cbn [outputs]. split.
  - intros [b [B R]]. apply G in B; injection B as ->. destruct flag; exact R.
  - intro R; exists flag. split; [apply G; reflexivity|destruct flag; exact R].
Qed.

Fixpoint map_values (f : value -> value) e := match e with
  | Current => Current | Given v => Given (f v)
  | Apply p q => Apply (map_values f p) (map_values f q)
  | Choose p q z => Choose (map_values f p) (map_values f q) (map_values f z)
  | Primitive op p => Primitive op (map_values f p) end.
Definition map_slot f r := match r with Known s => Known (f s) | Bound n => Bound n end.
Lemma substitute_code x v e r : tm_subst x v (code e r) = code (map_values (value_subst x v) e) (map_slot (value_subst x v) r).
Proof. induction e in r |- *; destruct r; cbn [code map_values map_slot at_slot deeper tm_subst value_subst]; f_equal; repeat match goal with H : forall r, _ |- _ => progress rewrite H end; reflexivity. Qed.
Lemma substitute_reader x v A e : value_subst x v (reader A e) = reader A (map_values (value_subst x v) e).
Proof. unfold reader; cbn [value_subst]. now rewrite substitute_code. Qed.
Definition named x A e := vlam A (close_tm x 0 e).
Lemma named_open x v e : lc_tm e -> lc_value v ->
  open_tm 0 v (close_tm x 0 e) = tm_subst x v e.
Proof.
  intros E V. rewrite <- (subst_intro_tm x v 0 _ (close_rm_fv_tm _ _ _) V), open_close_var_tm by exact E. reflexivity.
Qed.
Lemma named_scope x A e : lc_tm e -> lc_value (named x A e).
Proof. intro E. apply lc_lam_iff_body. exists ∅; intros y _. rewrite named_open by auto. now apply subst_lc_tm. Qed.
Lemma named_ret_run x A v p : lc_value p -> lc_value v ->
  runs_to (tapp (named x A (tret p)) v) (value_subst x v p).
Proof.
  intros P V w. unfold named. rewrite reduction_beta_iff by (exact V || apply (proj1 (lc_lam_iff_body _ _) (named_scope x A _ (LC_ret _ P)))).
  rewrite named_open by auto. apply ret_runs_to. now apply subst_lc_value.
Qed.
End StateExpressions.
