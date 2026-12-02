From ContextTyping Require Import CallbackExecution.
From ContextTypingExamples Require Import HigherOrderNI SharedClosure.
From Stdlib Require Import ZArith List.
Import ListNotations.

Module NativeCallbacks.
Definition tag (b : bool) := vnat (if b then 1 else 0).
Definition cell (p : bool * Z) := vlam TBool
  (tmatch (vbvar 0) (tret (tag (fst p))) (emit_value (snd p))).
Definition select_payload := tlete (tapp (vbvar 0) (SharedMask.bv true))
  (tlete (tprim op_eq0 (vbvar 0))
    (tmatch (vbvar 0) (tapp (vbvar 2) (SharedMask.bv false)) (emit_value 42%Z))).
Definition valdep (f : value) (secret : Z) := tlete (tapp f (cell (true,secret))) select_payload.
Lemma cell_lc p : lc_value (cell p).
Proof. unfold cell,tag,emit_value,vnat. SharedMask.scope_core. Qed.
Lemma cell_get p b v : steps (tapp (cell p) (SharedMask.bv b)) (tret v) <->
  v = (if b then tag (fst p) else vconst (literal (snd p))).
Proof. unfold cell. rewrite reduction_beta_iff by (SharedMask.prove_body || constructor).
  change (steps (tmatch (SharedMask.bv b) (tret (tag (fst p))) (emit_value (snd p))) (tret v) <->
    v = (if b then tag (fst p) else vconst (literal (snd p)))).
  destruct b; [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff];
    try solve [repeat constructor].
  all: split; [intro H; apply value_steps_self in H; congruence|
    intros ->; apply value_reduction_any_ctx; constructor].
Qed.
Lemma select_cell p v : steps (open_tm 0 (cell p) select_payload) (tret v) <->
  v = vconst (literal (ValDep.read_cell p)).
Proof.
  destruct p as [b z]. unfold select_payload. cbn [open_tm open_value].
  rewrite reduction_lete_iff by (unfold cell,tag,emit_value,vnat,SharedMask.bv; SharedMask.prove_body).
  split.
  - intros [w [Hw Hr]]. apply cell_get in Hw. subst w.
    apply reduction_lete in Hr as [q [Hq Hlast]].
    apply reduction_prim_const in Hq as [c [Hc ->]].
    destruct b; inversion Hc; subst;
      cbn [ValDep.read_cell fst snd tag vnat open_tm open_value] in Hlast |- *.
    + apply reduction_match_false in Hlast. apply value_steps_self in Hlast. congruence.
    + apply reduction_match_true in Hlast. apply cell_get in Hlast. exact Hlast.
  - intros ->. exists (tag b). split; [apply cell_get; reflexivity|].
    eapply reduction_lete_intro with (vx := SharedMask.bv (negb b)).
    + unfold cell,tag,emit_value,vnat,SharedMask.bv. SharedMask.prove_body.
    + destruct b; apply reduction_prim_intro; constructor.
    + destruct b.
      * apply reduction_match_false_intro; [unfold cell,tag,emit_value,vnat,SharedMask.bv; SharedMask.scope_core|
          repeat constructor|apply value_reduction_any_ctx; constructor].
      * apply reduction_match_true_intro; [unfold cell,tag,emit_value,vnat,SharedMask.bv; SharedMask.scope_core|
          repeat constructor|apply cell_get; reflexivity].
Qed.

Theorem H4_native f model h v
  (callback : forall p w, steps (tapp f (cell p)) (tret w) <->
    exists q, image (model p) q /\ w = cell q) :
  steps (valdep f h) (tret v) <->
  exists z, image (ValDep.program model h) z /\ v = vconst (literal z).
Proof.
  unfold valdep. rewrite reduction_lete_iff by
    (unfold select_payload,SharedMask.bv,emit_value; SharedMask.prove_body).
  split.
  - intros [w [Hw Hr]]. apply callback in Hw as [q [Hq ->]]. apply select_cell in Hr.
    exists (ValDep.read_cell q); split; auto. apply ValDep.H4_cell. eauto.
  - intros [z [Hz ->]]. apply ValDep.H4_cell in Hz as [q [Hq <-]].
    exists (cell q). split; [apply callback; eauto|apply select_cell; reflexivity].
Qed.

Definition sequence (e rest : tm) := tlete e rest.
Lemma sequence_exact e rest (Hlc : lc_tm rest) v :
  steps (sequence e rest) (tret v) <-> (exists w, steps e (tret w)) /\ steps rest (tret v).
Proof.
  unfold sequence. rewrite reduction_lete_iff by (apply lc_implies_body_tm; exact Hlc).
  setoid_rewrite (open_rec_lc_tm rest Hlc 0). firstorder.
Qed.
Definition cache_read (f : value) (key saved x : Z) :=
  tmatch (SharedMask.bv (Z.eqb x key)) (emit_value saved) (tapp f (vconst (literal x))).
Lemma cache_read_lc f k a x : lc_value f -> lc_tm (cache_read f k a x).
Proof. intros H. unfold cache_read,SharedMask.bv,emit_value; SharedMask.scope_core. Qed.
Definition cache_closure f k a x := vlam TUnit (cache_read f k a x).
Definition cached_call f k a x := tapp (cache_closure f k a x) (vconst cunit).
Lemma cached_exact f k a x v (Hf : lc_value f) :
  steps (cached_call f k a x) (tret v) <->
  if Z.eqb x k then v = vconst (literal a) else steps (tapp f (vconst (literal x))) (tret v).
Proof.
  unfold cached_call,cache_closure. rewrite reduction_beta_iff by
    (first [apply lc_implies_body_tm; apply cache_read_lc; exact Hf|constructor]).
  rewrite open_rec_lc_tm by auto using cache_read_lc. unfold cache_read.
  destruct (Z.eqb x k); [rewrite reduction_match_true_iff|rewrite reduction_match_false_iff];
    try solve [unfold emit_value; repeat constructor; auto].
  - split; [intro Hr; apply value_steps_self in Hr; congruence|intros ->; apply value_reduction_any_ctx; constructor].
Qed.

(** Specialize the cache invariant saved=g(key) and the public request list.
    A miss executes f; its effects on completion are retained. *)
Fixpoint memo_calls (f : value) (g : Z -> Z) (qs : list Z) (key : Z) (result : tm) :=
  match qs with
  | [] => result
  | x::xs => sequence (cached_call f key (g key) x) (memo_calls f g xs x result)
  end.
Definition memo_native f g qs := sequence (tapp f (vconst (literal 0%Z)))
  (memo_calls f g qs 0%Z (emit_value (map g qs))).
Lemma memo_lc f g xs k r (Hf : lc_value f) (Hr : lc_tm r) : lc_tm (memo_calls f g xs k r).
Proof. induction xs in k |- *; cbn; auto. apply lc_lete_iff_body. split.
  - apply lc_app_iff_values. split; [apply lc_lam_iff_body,lc_implies_body_tm,cache_read_lc|constructor]; auto.
  - apply lc_implies_body_tm. auto.
Qed.
Section MemoCallback.
Variable f : value.
Variable model : Z -> unit -> computation (Z * unit).
Variable g : Z -> Z.
Hypothesis Hf : lc_value f.
Hypothesis callback : forall x w, steps (tapp f (vconst (literal x))) (tret w) <->
  exists a, image (model x tt) (a,tt) /\ w = vconst (literal a).
Hypothesis graph : forall x a, image (model x tt) (a,tt) -> a = g x.
Lemma memo_calls_exact xs k r v (Hr : lc_tm r) :
  steps (memo_calls f g xs k r) (tret v) <->
  Memo.client model xs k (g k) tt (map g xs) /\ steps r (tret v).
Proof.
  induction xs as [|x xs IH] in k |- *.
  - cbn. intuition auto using Memo.nil_run.
  - cbn [memo_calls map]. rewrite sequence_exact by auto using memo_lc.
    rewrite IH. setoid_rewrite (cached_exact f k (g k) x _ Hf).
    destruct (Z.eqb_spec x k) as [->|Hne].
    + split.
      * intros [_ [Hrest Hr']]; split; auto using Memo.hit.
      * intros [Hsrc Hr']. inversion Hsrc; subst; [|contradiction].
        split; [eexists; reflexivity|auto].
    + split.
      * intros [[w Hw] [Hrest Hr']]. apply callback in Hw as [a [Ha ->]].
        specialize (graph x a Ha) as Ea. subst a. split; auto. eapply Memo.miss; eauto.
      * intros [Hsrc Hr']. inversion Hsrc; subst; [contradiction|].
        repeat match goal with s : unit |- _ => destruct s end.
        split; [eexists; apply callback; eauto|auto].
Qed.
Theorem H5_native qs v :
  steps (memo_native f g qs) (tret v) <->
  exists ys, image (Memo.program model qs tt) ys /\ v = vconst (literal ys).
Proof.
  unfold memo_native. rewrite sequence_exact by (apply memo_lc; auto; repeat constructor).
  rewrite memo_calls_exact by repeat constructor. unfold Memo.program. split.
  - intros [[w Hw] [Hsrc Hr]]. apply callback in Hw as [a [Ha _]].
    exists (map g qs). split.
    + apply image_bind. exists (a,tt). split; auto. apply Memo.cache_exact.
      rewrite (graph _ _ Ha). exact Hsrc.
    + apply value_steps_self in Hr. congruence.
  - intros [ys [Hy ->]]. apply image_bind in Hy as [[a []] [Ha Hy]].
    apply Memo.cache_exact in Hy. assert (Ey : ys = map g qs).
    { eapply (Memo.cache_invariant model g); [intros ? [] ? []; apply graph|exact Hy|apply graph; exact Ha]. }
    subst ys. split; [eexists; apply callback; eauto|]. split.
    + rewrite <- (graph _ _ Ha). exact Hy.
    + apply value_reduction_any_ctx. constructor.
Qed.
End MemoCallback.

Definition invoke_function {A B} `{Countable A} `{Countable B} (f : value) (a : A) :
    computation B := run_callback (tapp f (vconst (literal a))).
Lemma invoke_function_exact {A B} `{Countable A} `{Countable B} f a (b : B) (Hf : lc_value f) :
  image (invoke_function (A := A) f a) b <-> steps (tapp f (vconst (literal a))) (emit_value b).
Proof. apply run_callback_exact. constructor; auto. Qed.

Definition pure_model f (x : Z) (_ : unit) :=
  bind (invoke_function f x) (fun a : Z => finish (a,tt)).
Lemma pure_model_exact f x a (Hf : lc_value f) :
  image (pure_model f x tt) (a,tt) <-> steps (tapp f (vconst (literal x))) (emit_value a).
Proof. unfold pure_model. rewrite image_bind. split.
  - intros [b [Hb E]]. inversion E; subst; apply invoke_function_exact; auto.
  - intro Hr. exists a; split; [apply invoke_function_exact; auto|reflexivity].
Qed.
Theorem H5_native_graph f (g : Z -> Z) qs v (Hf : lc_value f)
    (spec : forall x w, steps (tapp f (vconst (literal x))) (tret w) -> w = vconst (literal (g x))) :
  steps (memo_native f g qs) (tret v) <->
  exists ys, image (Memo.program (pure_model f) qs tt) ys /\ v = vconst (literal ys).
Proof.
  apply H5_native; [exact Hf| |].
  - intros x w. split.
    + intro Hr. exists (g x). pose proof (spec x w Hr) as E. subst w.
      split; [apply pure_model_exact; auto|reflexivity].
    + intros [a [Ha ->]]. now apply pure_model_exact in Ha.
  - intros x a Ha. apply pure_model_exact in Ha; [|exact Hf].
    pose proof (spec x _ Ha) as E. injection E as E. now apply (inj encode_nat) in E.
Qed.

Theorem H4_callback_context f (Hf : lc_value f)
    (spec : forall p q u v, ValDep.related p q ->
      steps (tapp f (vconst (literal p))) (emit_value u) ->
      steps (tapp f (vconst (literal q))) (emit_value v) -> ValDep.related u v) :
  ni_context (fun _ _ => True) (ValDep.program (invoke_function f)).
Proof.
  apply ValDep.H4_NI. intros p q u v Hrel Hu Hv.
  eapply spec; [exact Hrel|apply invoke_function_exact; eauto|apply invoke_function_exact; eauto].
Qed.
End NativeCallbacks.
