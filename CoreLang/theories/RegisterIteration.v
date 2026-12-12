From CoreLang Require Import Sugar NatIteration IndexedList IntegerExpressions IntegerOperations
  BranchSteps ErasedInference BasicTypingProps Instantiation InstantiationProps LocallyNamelessExtra.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import ListNotations.

Module RegisterIteration.
Definition registers := TArrow TNat TNat.
Definition record_value (xs : list Z) := list_reader (map (fun z : Z => encode_nat z) xs).
Definition constant a := vlam registers (tret a).
Definition field k := vlam registers (tapp (vbvar 0) (vnat k)).
Definition combine op p q := vlam registers (tlete (tapp p (vbvar 0))
  (tlete (tapp q (vbvar 1)) (tlete (tapp op (vbvar 1)) (tapp (vbvar 0) (vbvar 1))))).
Definition select guard yes no := vlam registers (tlete (tapp guard (vbvar 0))
  (tmatch (vbvar 0) (tapp yes (vbvar 1)) (tapp no (vbvar 1)))).
Definition invoke2 f a b := tlete (tapp f a) (tapp (vbvar 0) b).

Local Ltac scope :=
  repeat first [assumption|apply LC_lam with (L:=∅)|apply LC_lete with (L:=∅)|apply LC_match|
    apply LC_app|apply LC_ret|apply LC_fvar|apply LC_const|progress intros|
    progress cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]|
    match goal with L : lc_value ?v |- _ => progress rewrite (open_rec_lc_value v L) end].
Lemma constant_scope a : lc_value a -> lc_value (constant a).
Proof. intro. unfold constant. scope. Qed.
Lemma field_scope k : lc_value (field k).
Proof. unfold field. scope. Qed.
Lemma combine_scope op p q : lc_value op -> lc_value p -> lc_value q -> lc_value (combine op p q).
Proof. intros. unfold combine. scope. Qed.
Lemma select_scope f p q : lc_value f -> lc_value p -> lc_value q -> lc_value (select f p q).
Proof. intros. unfold select. scope. Qed.

Lemma constant_run a s : lc_value a -> lc_value s -> runs_to (tapp (constant a) s) a.
Proof. intros L S w. unfold constant. rewrite reduction_beta_iff by (exact S || (apply lc_implies_body_tm; now constructor)).
  change (steps (tret (open_value 0 s a)) (tret w) <-> w = a).
  rewrite open_rec_lc_value by exact L. apply ret_runs_to,L.
Qed.
Lemma field_run k xs : runs_to (tapp (field k) (record_value xs)) (int_value (nth k xs 0%Z)).
Proof.
  assert (R : advance 1 (tapp (field k) (record_value xs)) = Some (tapp (record_value xs) (vnat k))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ R (LC_app _ _ (field_scope _) (list_reader_lc _))) w).
  unfold record_value. rewrite (read_list _ k w). unfold int_value. assert (K : nth k (map (fun z : Z => encode_nat z) xs) 0 = encode_nat (nth k xs 0%Z)). {
  change (nth k (map (fun z : Z => encode_nat z) xs) (encode_nat 0%Z) = encode_nat (nth k xs 0%Z)).
  apply map_nth. } now rewrite K.
Qed.
Lemma combine_run op p q s a b r : lc_value op -> lc_value p -> lc_value q -> lc_value s ->
  runs_to (tapp p s) a -> runs_to (tapp q s) b -> runs_to (invoke2 op a b) r ->
  runs_to (tapp (combine op p q) s) r.
Proof.
  intros Lo Lp Lq Ls P Q E.
  assert (La : lc_value a) by (apply lc_ret_iff_value; eapply steps_regular2; apply P; reflexivity).
  assert (Lb : lc_value b) by (apply lc_ret_iff_value; eapply steps_regular2; apply Q; reflexivity).
  assert (edge : advance 1 (tapp (combine op p q) s) = Some (tlete (tapp p s)
    (tlete (tapp q s) (tlete (tapp op (vbvar 1)) (tapp (vbvar 0) (vbvar 1)))))).
  { cbn [advance successors combine open_tm open_value]. rewrite (open_rec_lc_value _ Lp),(open_rec_lc_value _ Lq),(open_rec_lc_value _ Lo). reflexivity. }
  destruct (advance_exact _ _ _ edge (LC_app _ _ (combine_scope _ _ _ Lo Lp Lq) Ls)) as [L run].
  intro w. rewrite run. apply (let_runs_to _ _ a); [exact (proj2 (proj1 (lc_lete_iff_body _ _) L))|exact P|].
  cbn [open_tm open_value]. rewrite (open_rec_lc_value _ Lq),(open_rec_lc_value _ Lo),(open_rec_lc_value _ Ls).
  apply (let_runs_to _ _ b); [exists ∅; intros; scope|exact Q|].
  cbn [open_tm open_value]. rewrite (open_rec_lc_value _ Lo),(open_rec_lc_value _ La). exact E.
Qed.
Lemma select_run g p q s flag a b : lc_value g -> lc_value p -> lc_value q -> lc_value s ->
  runs_to (tapp g s) (bool_value flag) -> runs_to (tapp p s) a -> runs_to (tapp q s) b ->
  runs_to (tapp (select g p q) s) (if flag then a else b).
Proof.
  intros Lg Lp Lq Ls G P Q. assert (edge : advance 1 (tapp (select g p q) s) =
    Some (if_term (tapp g s) (tapp p s) (tapp q s))).
  { cbn [advance successors select open_tm open_value]. rewrite (open_rec_lc_value _ Lg),(open_rec_lc_value _ Lp),(open_rec_lc_value _ Lq). reflexivity. }
  intro w. rewrite (proj2 (advance_exact _ _ _ edge (LC_app _ _ (select_scope _ _ _ Lg Lp Lq) Ls)) w).
  apply (if_term_runs _ _ _ _ _ _ G P Q).
Qed.

Definition arithmetic_op (op : value -> value -> tm) := vlam TNat (close_tm 1%positive 0
  (tret (vlam TNat (close_tm 2%positive 0 (op (vfvar 1%positive) (vfvar 2%positive)))))).
Definition addition := arithmetic_op add_integer.
Definition comparison := arithmetic_op less_integer.
Local Ltac scoped T := apply (basic_typing_regular_value ∅ _ T), (proj1 (erased_inference_sound 128)); reflexivity.
Lemma addition_scoped : lc_value addition.
Proof. scoped (TArrow TNat (TArrow TNat TNat)). Qed.
Lemma comparison_scoped : lc_value comparison.
Proof. scoped (TArrow TNat (TArrow TNat TBool)). Qed.
Lemma prepend_scoped : lc_value prepend_reader.
Proof. scoped (TArrow TNat (TArrow registers registers)). Qed.
Lemma invoke_scope f a b : lc_value f -> lc_value a -> lc_value b -> lc_tm (invoke2 f a b).
Proof. intros. unfold invoke2; scope. Qed.
Lemma addition_run x y : runs_to (invoke2 addition (int_value x) (int_value y)) (int_value (x+y)).
Proof.
  assert (K : advance 3 (invoke2 addition (int_value x) (int_value y)) = Some (add_integer (int_value x) (int_value y))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ K (invoke_scope _ _ _ addition_scoped (LC_const _) (LC_const _))) w).
  apply add_integer_run.
Qed.
Lemma comparison_run x y : runs_to (invoke2 comparison (int_value x) (int_value y)) (bool_value (Z.ltb x y)).
Proof.
  assert (K : advance 3 (invoke2 comparison (int_value x) (int_value y)) = Some (less_integer (int_value x) (int_value y))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ K (invoke_scope _ _ _ comparison_scoped (LC_const _) (LC_const _))) w).
  apply less_integer_run.
Qed.
Lemma prepend_run x xs : runs_to (invoke2 prepend_reader (int_value x) (record_value xs)) (record_value (x :: xs)).
Proof.
  assert (K : advance 3 (invoke2 prepend_reader (int_value x) (record_value xs)) = Some (tret (record_value (x :: xs)))).
  { cbn [advance invoke2 successors prepend_reader under_let option_map open_tm open_value].
    rewrite open_rec_lc_value by apply list_reader_lc. reflexivity. }
  intro w. rewrite (proj2 (advance_exact _ _ _ K (invoke_scope _ _ _ prepend_scoped (LC_const _) (list_reader_lc _))) w).
  apply ret_runs_to,list_reader_lc.
Qed.

Inductive expression :=
| Literal (z : Z)
| Capture
| Register (index : nat)
| Plus (a b : expression)
| IfLess (a b yes no : expression).
Fixpoint meaning e h xs := match e with
  | Literal z => z | Capture => h | Register k => nth k xs 0%Z
  | Plus a b => (meaning a h xs + meaning b h xs)%Z
  | IfLess a b yes no => if Z.ltb (meaning a h xs) (meaning b h xs) then meaning yes h xs else meaning no h xs end.
Fixpoint compile e h := match e with
  | Literal z => constant (int_value z) | Capture => constant h | Register k => field k
  | Plus a b => combine addition (compile a h) (compile b h)
  | IfLess a b yes no => select (combine comparison (compile a h) (compile b h)) (compile yes h) (compile no h) end.
Fixpoint compile_fields es h := match es with [] => constant nil_reader
  | e :: tail => combine prepend_reader (compile e h) (compile_fields tail h) end.
Definition transition es h xs := map (fun e => meaning e h xs) es.
Lemma compile_scoped e h : lc_value h -> lc_value (compile e h).
Proof.
  intro L. induction e; cbn [compile]; eauto using field_scope, constant_scope, LC_const,
      combine_scope,addition_scoped,select_scope,comparison_scoped.
Qed.
Lemma compile_fields_scoped es h : lc_value h -> lc_value (compile_fields es h).
Proof.
  intro L. induction es; cbn [compile_fields]; [apply constant_scope, (list_reader_lc [])|].
  apply combine_scope; eauto using prepend_scoped,compile_scoped.
Qed.
Lemma compile_run e h xs : runs_to (tapp (compile e (int_value h)) (record_value xs)) (int_value (meaning e h xs)).
Proof.
  induction e; cbn [compile meaning].
  - apply constant_run; [constructor|apply list_reader_lc].
  - apply constant_run; [constructor|apply list_reader_lc].
  - apply field_run.
  - eapply combine_run; eauto using addition_scoped,compile_scoped,LC_const,list_reader_lc,addition_run.
  - assert (G : runs_to (tapp (combine comparison (compile e1 (int_value h)) (compile e2 (int_value h))) (record_value xs))
         (bool_value (Z.ltb (meaning e1 h xs) (meaning e2 h xs)))).
    { eapply combine_run; eauto using comparison_scoped,compile_scoped,LC_const,list_reader_lc,comparison_run. }
    pose proof (select_run _ _ _ _ _ _ _ (combine_scope _ _ _ comparison_scoped
      (compile_scoped _ _ (LC_const _)) (compile_scoped _ _ (LC_const _)))
      (compile_scoped _ _ (LC_const _)) (compile_scoped _ _ (LC_const _))
      (list_reader_lc _) G IHe3 IHe4) as R.
    destruct (Z.ltb (meaning e1 h xs) (meaning e2 h xs)); exact R.
Qed.
Lemma compile_fields_run es h xs :
  runs_to (tapp (compile_fields es (int_value h)) (record_value xs)) (record_value (transition es h xs)).
Proof.
  induction es; cbn [compile_fields transition map].
  - apply constant_run; [apply (list_reader_lc [])|apply list_reader_lc].
  - eapply combine_run; eauto using prepend_scoped,compile_scoped,compile_fields_scoped,LC_const,list_reader_lc,compile_run,prepend_run.
Qed.


Lemma substitute_expr x v e h :
  value_subst x v (compile e h) = compile e (value_subst x v h).
Proof.
  induction e; cbn [compile]; try reflexivity.
  - match goal with |- _ = ?rhs => change (combine addition (value_subst x v (compile e1 h)) (value_subst x v (compile e2 h)) = rhs) end.
    now rewrite IHe1,IHe2.
  - match goal with |- _ = ?rhs => change (select (combine comparison (value_subst x v (compile e1 h)) (value_subst x v (compile e2 h)))
      (value_subst x v (compile e3 h)) (value_subst x v (compile e4 h)) = rhs) end.
    now rewrite IHe1,IHe2,IHe3,IHe4.
Qed.
Lemma substitute_fields x v es h : value_subst x v (compile_fields es h) = compile_fields es (value_subst x v h).
Proof.
  induction es; [reflexivity|]. match goal with |- _ = ?rhs => change (combine prepend_reader (value_subst x v (compile a h))
    (value_subst x v (compile_fields es h)) = rhs) end. now rewrite substitute_expr,IHes.
Qed.
Lemma instantiate_fields (σ : env) es h : msubst σ (compile_fields es h) = compile_fields es (msubst σ h).
Proof.
  pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
  - reflexivity.
  - intros x v r Hfresh Hfold IH. rewrite !Hfold. exact (eq_trans (f_equal (value_subst x v) IH) (substitute_fields x v es _)).
Qed.

Definition loop es init n h addr := tlete
  (tapp (iterate registers (record_value init) (compile_fields es h)) (vnat n)) (tapp (vbvar 0) addr).
Lemma instantiate_loop (σ : env) es init n h addr :
  msubst σ (loop es init n h addr) = loop es init n (msubst σ h) (msubst σ addr).
Proof.
  unfold loop. rewrite msubst_lete,!msubst_tapp.
  assert (fold : forall A a f, msubst σ (iterate A a f) = iterate A (msubst σ a) (msubst σ f)).
  { intros. pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
    - reflexivity.
    - intros x v r Hfresh Hfold IH. rewrite !Hfold. exact (f_equal (fun t : value => value_subst x v t) IH). }
  rewrite fold,instantiate_fields, (msubst_fresh σ (record_value init)), (msubst_fresh σ (vnat n)), (msubst_fresh σ (vbvar 0));
    first [reflexivity|change (dom σ ∩ ∅ = ∅); set_solver|change (dom σ ∩ fv_value (record_value init) = ∅);
    unfold record_value; rewrite list_reader_closed; set_solver].
Qed.
Definition final_registers es init n h := Nat.iter n (transition es h) init.
Lemma loop_run es init n h k : runs_to (loop es init n (int_value h) (vnat k))
    (int_value (nth k (final_registers es init n h) 0%Z)).
Proof.
  set (regs := final_registers es init n h). unfold loop.
  apply (let_runs_to _ _ (record_value regs)).
  - exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (vnat k))). repeat constructor.
  - apply iterate_correct; eauto using list_reader_lc,compile_fields_scoped,compile_fields_run,LC_const.
  - change (runs_to (tapp (record_value regs) (vnat k)) (int_value (nth k regs 0%Z))).
    unfold record_value. intro w. rewrite (read_list _ _ w).
    change (w = vnat (nth k (map (fun z : Z => encode_nat z) regs) (encode_nat 0%Z)) <-> w = int_value (nth k regs 0%Z)).
    now rewrite map_nth.
Qed.
End RegisterIteration.
