From ContextTyping Require Import IterationContracts ObservationTyping RelationalEffects.
From ContextTypingExamples Require Import HigherOrderNI PrivateLength H8StatePassing.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import Sugar NatIteration IndexedList BranchSteps ErasedInference BasicTypingProps Instantiation InstantiationProps LocallyNamelessExtra.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List Lia.
Import ListNotations.

Module ExceptionTraversal.
Definition number := CTOver TNat qual_top.
Definition reader := TArrow TNat TNat.
Definition reader_ctx := CTArrow number number.
Definition acc := EffectData reader 1%positive.
Definition response := EffectData reader 2%positive.
Definition state := EffectData TNat 3%positive.
Definition element := EffectData TNat 4%positive.
Definition callback_type := EffectArrow element (EffectArrow state response).
Definition environment := CtxComma (CtxBind 1%positive (CTArrow reader_ctx number))
  (CtxComma (CtxBind 2%positive (CTArrow reader_ctx number))
  (CtxComma (CtxBind 3%positive (CTArrow reader_ctx number))
  (CtxComma (CtxBind 4%positive (CTArrow number number))
  (CtxComma (CtxBind 5%positive (CTArrow number (CTArrow number reader_ctx)))
  (CtxComma (CtxBind 6%positive (CTArrow number (CTArrow reader_ctx reader_ctx)))
  (CtxComma (CtxBind 7%positive reader_ctx) (CtxComma (CtxBind 8%positive number)
  (CtxComma (CtxBind 9%positive (CTArrow reader_ctx number)) (CtxBind 10%positive number))))))))).
Definition declarations : gmap atom effect_type :=
  <[1%positive := EffectArrow acc PublicNat]> (<[2%positive := EffectArrow acc PublicNat]>
  (<[3%positive := EffectArrow acc state]> (<[4%positive := EffectArrow PublicNat element]>
  (<[5%positive := callback_type]> (<[6%positive := EffectArrow PublicNat (EffectArrow response acc)]>
  (<[7%positive := acc]> (<[8%positive := PublicNat]> (<[9%positive := EffectArrow acc PublicNat]>
  {[10%positive := PublicNat]})))))))).
(** acc is in scope throughout the live branch. The index is the number of
    callbacks that have actually run. A stopped state does not read the list. *)
Definition live get_count get_state read cb pack :=
  tlete (tapp get_count (vbvar 2))
   (tlete (tapp read (vbvar 0))
    (tlete (tapp get_state (vbvar 4))
     (tlete (tlete (tapp cb (vbvar 1)) (tapp (vbvar 0) (vbvar 1)))
       (tlete (tprim op_plus1 (vbvar 3))
        (tlete (tapp pack (vbvar 0)) (tapp (vbvar 0) (vbvar 2))))))).
Definition update get_count get_err get_state read cb pack :=
  vlam reader (tlete (tapp get_err (vbvar 0))
    (tlete (tprim op_eq0 (vbvar 0)) (tmatch (vbvar 0) (live get_count get_state read cb pack) (tret (vbvar 2))))).
Definition client a b c d f p seed count obs :=
  tlete (tapp (iterate reader seed (update a b c d f p)) count) (tapp obs (vbvar 0)).
Definition program := client (vfvar 1%positive) (vfvar 2%positive) (vfvar 3%positive) (vfvar 4%positive)
  (vfvar 5%positive) (vfvar 6%positive) (vfvar 7%positive) (vfvar 8%positive) (vfvar 9%positive).
Definition target := CTDot {[LVFree 8%positive; LVFree 10%positive]} (CTPersist number).
Definition tag (e : option nat) := match e with None => 0 | Some n => S n end.
Definition inject_tag a b : tag a = tag b -> a = b.
Proof. destruct a,b; cbn; congruence. Qed.
Definition projection k := vlam reader (tapp (vbvar 0) (vnat k)).
Definition pack := vlam TNat (tret (vlam reader (tret (vlam TNat
  (tlete (tprim op_eq0 (vbvar 0)) (tmatch (vbvar 0) (tret (vbvar 3))
    (tlete (tprim op_minus1 (vbvar 1)) (tapp (vbvar 3) (vbvar 0))))))))).
Definition observed_field n := match n with 0 => 0 | 1 => 1 | _ => 3 end.
Section States.
Context {X S : Type} `{Countable X} `{Countable S}.
Variable pub : S -> nat.
Definition reply_values (s : S) e := [tag e; encode_nat s; pub s].
Definition response_value s e := list_reader (reply_values s e).
Definition acc_value n s e := list_reader (n :: reply_values s e).
Definition state_rel a b := exists s t : S, a = vnat (encode_nat s) /\ b = vnat (encode_nat t) /\ pub s = pub t.
Definition response_rel a b := exists s t e, a = response_value s e /\ b = response_value t e /\ pub s = pub t.
Definition acc_rel a b := exists n s t e, a = acc_value n s e /\ b = acc_value n t e /\ pub s = pub t.
Definition elements a b := (exists x : X, a = vnat (encode_nat x)) /\ (exists y : X, b = vnat (encode_nat y)).
Definition model : effect_model := fun i => match i with
  | xH => acc_rel | xO xH => response_rel | xI xH => state_rel | _ => elements end.
Definition annotated := public_nat_context environment declarations model.
Example checked : check_security_type CompletedExecutions annotated program target = Verified.
Proof. reflexivity. Qed.
Example total_result : check_security_type TotalCorrectness annotated program target = Unknown.
Proof. reflexivity. Qed.
Example missing_exception : check_security_type CompletedExecutions
  (public_nat_context environment (<[2%positive := EffectArrow acc SecretNat]> declarations) model) program target = Unknown.
Proof. reflexivity. Qed.
Definition absent := vlam TNat ObservationTyping.bottom.
Lemma absent_scope : closed_argument absent.
Proof. split; [reflexivity|apply lc_lam_iff_body,lc_implies_body_tm,bottom_lc]. Qed.
Lemma absent_empty n w : ~ steps (tapp absent (vnat n)) (tret w).
Proof.
  intro R. apply reduction_beta in R; [|constructor]. rewrite (open_rec_lc_tm _ bottom_lc) in R. exact (bottom_empty _ R).
Qed.
Definition private_reader (xs : list X) := reader_with_tail (map encode_nat xs) absent.
Lemma private_reader_scope xs : closed_argument (private_reader xs).
Proof. split; [apply reader_with_tail_closed|apply reader_with_tail_lc]; apply absent_scope. Qed.
Lemma private_read xs n w : steps (tapp (private_reader xs) (vnat n)) (tret w) <->
  exists x, nth_error xs n = Some x /\ w = vnat (encode_nat x).
Proof.
  unfold private_reader. rewrite read_with_tail by apply absent_scope.
  rewrite nth_error_map. destruct (nth_error xs n) as [x|]; cbn [option_map].
  - split; [eauto|intros [y [E ->]]; now injection E as ->].
  - split; [intros R; exfalso; exact (absent_empty _ _ R)|intros [x [E _]]; discriminate].
Qed.
Lemma reader_contract xs ys : related_value model (EffectArrow PublicNat element) (private_reader xs) (private_reader ys).
Proof.
  split; [apply private_reader_scope|]. split; [apply private_reader_scope|].
  intros a b [_ [_ [i [-> ->]]]] u v A B. apply private_read in A as [x [_ ->]]. apply private_read in B as [y [_ ->]].
  split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. split; eauto.
Qed.

Lemma projection_scope i : closed_argument (projection i).
Proof. split; [reflexivity|apply (basic_typing_regular_value ∅ _ (TArrow reader TNat)), (proj1 (erased_inference_sound 32)); reflexivity]. Qed.
Lemma projection_run i fields : runs_to (tapp (projection i) (list_reader fields)) (vnat (nth i fields 0)).
Proof.
  assert (R : advance 1 (tapp (projection i) (list_reader fields)) = Some (tapp (list_reader fields) (vnat i))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ R (LC_app _ _ (proj2 (projection_scope i)) (list_reader_lc fields))) w).
  apply read_list.
Qed.
Lemma acc_scope n s e : closed_argument (acc_value n s e).
Proof. split; [apply list_reader_closed|apply list_reader_lc]. Qed.
Lemma reply_scope s e : closed_argument (response_value s e).
Proof. split; [apply list_reader_closed|apply list_reader_lc]. Qed.
Definition public_scalar n e p k := match k with 0 => n | 1 => tag e | _ => p end.
Lemma observe_run n s e k : runs_to (tapp (projection (observed_field k)) (acc_value n s e)) (vnat (public_scalar n e (pub s) k)).
Proof. destruct k as [|[|k]]; apply projection_run. Qed.
Lemma public_components n e p m d q : (forall k, public_scalar n e p k = public_scalar m d q k) <->
  (n,e,p) = (m,d,q).
Proof.
  split; [|intro agree; now inversion agree]. intro agree. pose proof (agree 0) as N. pose proof (agree 1) as E. pose proof (agree 2) as P.
  cbn [public_scalar] in N,E,P. apply inject_tag in E. now subst.
Qed.
Lemma public_projection k : related_value model (EffectArrow acc PublicNat) (projection (observed_field k)) (projection (observed_field k)).
Proof.
  split; [apply projection_scope|]. split; [apply projection_scope|].
  intros a b [_ [_ [n [s [t [e [-> [-> eq]]]]]]]] u v A B.
  apply observe_run in A,B. subst u v. rewrite eq. split; [split; [reflexivity|constructor]|].
  split; [split; [reflexivity|constructor]|]. eexists; auto.
Qed.
Lemma private_state_projection : related_value model (EffectArrow acc state) (projection 2) (projection 2).
Proof.
  split; [apply projection_scope|]. split; [apply projection_scope|].
  intros a b [_ [_ [n [s [t [e [-> [-> eq]]]]]]]] u v A B.
  apply projection_run in A,B. subst u v. split; [split; [reflexivity|constructor]|].
  split; [split; [reflexivity|constructor]|]. exists s,t; auto.
Qed.
Definition packed n := vlam reader (tret (vlam TNat (tlete (tprim op_eq0 (vbvar 0))
    (tmatch (vbvar 0) (tret (vnat n)) (tlete (tprim op_minus1 (vbvar 1)) (tapp (vbvar 3) (vbvar 0))))))).
Local Ltac scoped_value T := apply (basic_typing_regular_value ∅ _ T), (proj1 (erased_inference_sound 32)); reflexivity.
Lemma pack_scope : closed_argument pack.
Proof. split; [reflexivity|scoped_value (TArrow TNat (TArrow reader reader))]. Qed.
Lemma partial_scope n : closed_argument (packed n).
Proof. split; [reflexivity|scoped_value (TArrow reader reader)]. Qed.
Lemma pack_first n : runs_to (tapp pack (vnat n)) (packed n).
Proof.
  assert (R : advance 1 (tapp pack (vnat n)) = Some (tret (packed n))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ R (LC_app _ _ (proj2 pack_scope) (LC_const _))) w).
  apply ret_runs_to, partial_scope.
Qed.
Lemma pack_second n s e : runs_to (tapp (packed n) (response_value s e)) (acc_value n s e).
Proof.
  assert (R : advance 1 (tapp (packed n) (response_value s e)) = Some (tret (acc_value n s e))) by reflexivity.
  intro w. rewrite (proj2 (advance_exact _ _ _ R (LC_app _ _ (proj2 (partial_scope n)) (proj2 (reply_scope s e)))) w).
  apply ret_runs_to, acc_scope.
Qed.
Lemma packing_contract : related_value model (EffectArrow PublicNat (EffectArrow response acc)) pack pack.
Proof.
  split; [apply pack_scope|]. split; [apply pack_scope|].
  intros a b [_ [_ [n [-> ->]]]] u v A B. apply pack_first in A,B. subst u v.
  split; [apply partial_scope|]. split; [apply partial_scope|].
  intros a b [_ [_ [s [t [e [-> [-> eq]]]]]]] u v A B. apply pack_second in A,B. subst u v.
  split; [apply acc_scope|]. split; [apply acc_scope|]. exists n,s,t,e; auto.
Qed.

Variable source : X -> S -> computation (S * option nat).
Definition implements cb := forall x s w,
  steps (state_call cb (vnat (encode_nat x)) (vnat (encode_nat s))) (tret w) <->
  exists t e, image (source x s) (t,e) /\ w = response_value t e.
Definition callback_spec : state_effect_contract S X (option nat) :=
  {| effect_pre := fun s _ t _ => pub s = pub t;
     effect_post := fun _ _ _ _ u e v d => pub u = pub v /\ e = d |}.
Lemma callback_binding cb : closed_argument cb -> implements cb ->
  (forall x y s t u v e d, pub s = pub t -> image (source x s) (u,e) -> image (source y t) (v,d) ->
    pub u = pub v /\ e = d) -> related_value model callback_type cb cb.
Proof.
  intros C calls low. apply (effect_contract_arrow callback_spec model element state response
    (fun x : X => vnat (encode_nat x)) (fun s : S => vnat (encode_nat s)) response_value cb C).
  - intros a b s t [_ [_ [[x ->] [y ->]]]] [_ [_ [p [q [-> [-> eq]]]]]]. exists x,y,p,q. auto.
  - intros s i t j u e v d [eq ->]. split; [apply reply_scope|]. split; [apply reply_scope|]. exists u,v,d. auto.
  - intros s i t j u v eq A B. apply calls in A as [l [e [L ->]]]. apply calls in B as [r [d [R ->]]].
    exists l,e,r,d; split; [reflexivity|]. split; [reflexivity|]. exact (low i j s t l r e d eq L R).
Qed.
Definition row cb xs s k : env := <[1%positive := projection 0]> (<[2%positive := projection 1]>
  (<[3%positive := projection 2]> (<[4%positive := private_reader xs]> (<[5%positive := cb]>
  (<[6%positive := pack]> (<[7%positive := acc_value 0 s None]> (<[8%positive := vnat (length xs)]>
  (<[9%positive := projection (observed_field k)]> {[10%positive := vnat (encode_nat (k,pub s))]})))))))).
Lemma source_rows cb xs ys s t k : related_value model callback_type cb cb -> length xs = length ys -> pub s = pub t ->
  effect_inputs model declarations (row cb xs s k) (row cb ys t k).
Proof.
  intros F len eq. unfold row,declarations. repeat apply effect_inputs_insert.
  - intros x T Hx; rewrite lookup_empty in Hx; discriminate.
  - rewrite eq. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto.
  - apply public_projection.
  - rewrite len. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto.
  - split; [apply acc_scope|]. split; [apply acc_scope|]. exists 0,s,t,None; auto.
  - apply packing_contract.
  - exact F.
  - apply reader_contract.
  - apply private_state_projection.
  - exact (public_projection 1).
  - exact (public_projection 0).
Qed.
Definition step_fn xs cb := update (projection 0) (projection 1) (projection 2) (private_reader xs) cb pack.
Lemma update_scoped a b c d f p : lc_value a -> lc_value b -> lc_value c -> lc_value d -> lc_value f -> lc_value p ->
  lc_value (update a b c d f p).
Proof.
  intros. unfold update,live.
  repeat first [assumption|apply LC_lam with (L:=∅)|apply LC_lete with (L:=∅)|apply LC_match|apply LC_ret|apply LC_op|apply LC_app|
    apply LC_fvar|apply LC_const|progress intros|progress cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]|
    match goal with L : lc_value ?v |- _ => progress rewrite (open_rec_lc_value v L) end].
Qed.
Lemma step_fn_lc xs cb : lc_value cb -> lc_value (step_fn xs cb).
Proof. intro C. apply update_scoped; first [apply projection_scope|apply private_reader_scope|exact C|apply pack_scope]. Qed.
Lemma instantiate_client (σ : env) a b c d f p seed count obs :
  msubst σ (client a b c d f p seed count obs) =
  client (msubst σ a) (msubst σ b) (msubst σ c) (msubst σ d) (msubst σ f) (msubst σ p)
    (msubst σ seed) (msubst σ count) (msubst σ obs).
Proof.
  pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
  - reflexivity.
  - intros x v r Hfresh Hfold IH. rewrite !Hfold. exact (f_equal (fun t : tm => tm_subst x v t) IH).
Qed.
Lemma source_instantiation cb xs s k : closed_argument cb ->
  msubst (row cb xs s k) program = tlete (tapp (iterate reader (acc_value 0 s None) (step_fn xs cb)) (vnat (length xs)))
    (tapp (projection (observed_field k)) (vbvar 0)).
Proof.
  intros [C L]. assert (closed : closed_env (row cb xs s k)).
  { unfold row,closed_env. repeat apply map_Forall_insert_2; first [exact C|apply (proj1 (private_reader_scope _))|
    apply (proj1 (acc_scope _ _ _))|reflexivity|apply map_Forall_empty]. }
  unfold program. rewrite instantiate_client. repeat match goal with |- context [msubst ?σ (vfvar ?x)] =>
    rewrite (msubst_fvar_lookup_closed σ x _ closed eq_refl) end. reflexivity.
Qed.

(** Expose the control path once, leaving all data, callback and state arguments symbolic. *)
Local Ltac normalize_binders_in H :=
  repeat first [progress cbn [open_tm open_value] in H
      | progress rewrite decide_True in H by reflexivity | progress rewrite decide_False in H by discriminate
      | match goal with L : lc_value ?v |- _ => progress rewrite (open_rec_lc_value v L) in H end].
Lemma control_prefix a b c d f p store err :
  lc_value a -> lc_value b -> lc_value c -> lc_value d -> lc_value f -> lc_value p -> lc_value store ->
  runs_to (tapp b store) (vnat err) ->
  let next := if Nat.eqb err 0 then
    tlete (tapp a store) (tlete (tapp d (vbvar 0)) (tlete (tapp c store)
      (tlete (tlete (tapp f (vbvar 1)) (tapp (vbvar 0) (vbvar 1)))
       (tlete (tprim op_plus1 (vbvar 3)) (tlete (tapp p (vbvar 0)) (tapp (vbvar 0) (vbvar 2)))))))
    else tret store in
  lc_tm next /\ forall w, steps (tapp (update a b c d f p) store) (tret w) <-> steps next (tret w).
Proof.
  intros La Lb Lc Ld Lf Lp Ls read. cbv zeta.
  set (body := open_tm 0 store (tlete (tapp b (vbvar 0)) (tlete (tprim op_eq0 (vbvar 0))
    (tmatch (vbvar 0) (live a c d f p) (tret (vbvar 2)))))).
  assert (edge : advance 1 (tapp (update a b c d f p) store) = Some body) by reflexivity.
  destruct (advance_exact _ _ _ edge (LC_app _ _ (update_scoped _ _ _ _ _ _ La Lb Lc Ld Lf Lp) Ls)) as [L run].
  unfold body,live in L,run. normalize_binders_in L.
  normalize_binders_in run.
  destruct (let_prefix_exact _ _ _ L read) as [L1 E1]. normalize_binders_in L1. normalize_binders_in E1.
  destruct err; cbn [Nat.eqb].
  all: match type of L1 with lc_tm ?current => match goal with |- lc_tm ?next /\ _ =>
    assert (K : advance 3 current = Some next) by
      (repeat first [progress cbn [advance successors primitive_steps under_let option_map open_tm open_value vnat Nat.eqb]
        | progress rewrite decide_True by reflexivity | progress rewrite decide_False by discriminate
        | match goal with Hlc : lc_value ?v |- _ => progress rewrite (open_rec_lc_value v Hlc) end]; reflexivity);
    destruct (advance_exact _ _ _ K L1) as [L2 E2] end end.
  all: split; [exact L2|intro w; rewrite run,E1,E2; reflexivity].
Qed.
Lemma step_control xs cb n s e : lc_value cb ->
  let store := acc_value n s e in
  let next := match e with Some _ => tret store | None =>
    tlete (tapp (projection 0) store) (tlete (tapp (private_reader xs) (vbvar 0))
      (tlete (tapp (projection 2) store) (tlete (tlete (tapp cb (vbvar 1)) (tapp (vbvar 0) (vbvar 1)))
       (tlete (tprim op_plus1 (vbvar 3)) (tlete (tapp pack (vbvar 0)) (tapp (vbvar 0) (vbvar 2))))))) end in
  lc_tm next /\ forall w, steps (tapp (step_fn xs cb) store) (tret w) <-> steps next (tret w).
Proof.
  intros L. pose proof (control_prefix (projection 0) (projection 1) (projection 2) (private_reader xs) cb pack
    (acc_value n s e) (tag e) (proj2 (projection_scope _)) (proj2 (projection_scope _)) (proj2 (projection_scope _))
    (proj2 (private_reader_scope _)) L (proj2 pack_scope) (proj2 (acc_scope _ _ _))
    (projection_run 1 (n :: reply_values s e))) as R. destruct e; exact R.
Qed.
Lemma stopped_step xs cb n s k : lc_value cb ->
  runs_to (tapp (step_fn xs cb) (acc_value n s (Some k))) (acc_value n s (Some k)).
Proof.
  intros C w. rewrite (proj2 (step_control xs cb n s (Some k) C) w). apply ret_runs_to, acc_scope.
Qed.

Lemma read_at_input xs n x : nth_error xs n = Some x ->
  runs_to (tapp (private_reader xs) (vnat n)) (vnat (encode_nat x)).
Proof. intros index w. rewrite private_read. split; [intros [y [E ->]]; now rewrite index in E; injection E as ->|eauto]. Qed.

Local Ltac peel_prefix L proof Lnext Enext :=
  destruct (let_prefix_exact _ _ _ L proof) as [Lnext Enext];
  normalize_binders_in Lnext; normalize_binders_in Enext.

Lemma live_step cb xs n s x w : lc_value cb -> implements cb -> nth_error xs n = Some x ->
  (steps (tapp (step_fn xs cb) (acc_value n s None)) (tret w) <->
   exists t e, image (source x s) (t,e) /\ w = acc_value (Datatypes.S n) t e).
Proof.
  intros C calls index. destruct (step_control xs cb n s None C) as [L0 E0]. rewrite E0.
  pose proof (proj2 (private_reader_scope xs)) as Lr. pose proof (proj2 (acc_scope n s None)) as La.
  peel_prefix L0 (projection_run 0 (n :: reply_values s None)) L1 E1.
  peel_prefix L1 (read_at_input _ _ _ index) L2 E2.
  peel_prefix L2 (projection_run 2 (n :: reply_values s None)) L3 E3.
  rewrite E1,E2,E3. rewrite reduction_lete_iff by exact (proj2 (proj1 (lc_lete_iff_body _ _) L3)).
  assert (after : forall t e, runs_to
      (tlete (tprim op_plus1 (vnat n)) (tlete (tapp pack (vbvar 0)) (tapp (vbvar 0) (response_value t e))))
      (acc_value (Datatypes.S n) t e)).
  { intros t e. pose proof (proj2 (reply_scope t e)) as Lreply.
    assert (L : lc_tm (tlete (tprim op_plus1 (vnat n)) (tlete (tapp pack (vbvar 0)) (tapp (vbvar 0) (response_value t e))))).
    { repeat first [assumption|apply LC_lete with (L:=∅)|apply LC_app|apply LC_op|apply LC_const|apply LC_fvar|
       apply (proj2 pack_scope)|progress intros|progress cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value]|
       progress rewrite (open_rec_lc_value _ Lreply)]. }
    assert (inc : runs_to (tprim op_plus1 (vnat n)) (vnat (Datatypes.S n))).
    { intro z. split; [intro R; apply reduction_prim_const in R as [c [P ->]]; now inversion P|intros ->; apply reduction_prim_intro; constructor]. }
    peel_prefix L inc L4 E4. peel_prefix L4 (pack_first (Datatypes.S n)) L5 E5. intro z. rewrite E4,E5. apply pack_second. }
  split.
  - intros [v [R U]]. apply calls in R as [t [e [P ->]]]. exists t,e. split; [exact P|].
    apply (after t e). exact U.
  - intros [t [e [P ->]]]. exists (response_value t e). split; [apply calls; eauto|].
    apply (after t e); reflexivity.
Qed.
Lemma stopped_suffix cb xs remaining n s k w : lc_value cb ->
  (iterates (step_fn xs cb) (acc_value n s (Some k)) remaining w <-> w = acc_value n s (Some k)).
Proof.
  intro C. induction remaining as [|m IH].
  - split; [inversion 1; reflexivity|intros ->; constructor].
  - rewrite iterates_cons. split.
    + intros [v [R B]]. apply (stopped_step xs cb n s k C) in R. now subst v; apply IH.
    + intros ->. exists (acc_value n s (Some k)). split; [apply (stopped_step xs cb n s k C)|apply IH]; reflexivity.
Qed.

Lemma traversal_suffix cb xs prefix rest s w : lc_value cb -> implements cb -> xs = prefix ++ rest ->
  (iterates (step_fn xs cb) (acc_value (length prefix) s None) (length rest) w <->
   exists n e t, image (Iteration.iter source rest s) (n,e,t) /\ w = acc_value (length prefix + n) t e).
Proof.
  intros C calls. induction rest as [|x tail IH] in prefix,s,w |- *; intro whole.
  - cbn [length Iteration.iter]. split.
    + intro R. inversion R; subst. exists 0,None,s. rewrite Nat.add_0_r; split; reflexivity.
    + intros [n [e [t [P ->]]]]. inversion P; subst. rewrite Nat.add_0_r. constructor.
  - cbn [length Iteration.iter]. rewrite iterates_cons.
    assert (at_index : nth_error xs (length prefix) = Some x).
    { rewrite whole, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    assert (next_list : xs = (prefix ++ [x]) ++ tail) by (rewrite <- app_assoc; exact whole).
    assert (len : length (prefix ++ [x]) = Datatypes.S (length prefix)) by (rewrite length_app; cbn; lia).
    split.
    + intros [v [first later]]. apply (live_step cb xs _ _ _ _ C calls at_index) in first as [t [e [R ->]]].
      destruct e as [k|].
      * apply stopped_suffix in later; [|exact C]. exists 1,(Some k),t. split.
        -- apply image_bind. exists (t,Some k); split; [exact R|reflexivity].
        -- now rewrite Nat.add_1_r.
      * rewrite <- len in later. apply (IH (prefix ++ [x]) t w next_list) in later as [n [e [u [P ->]]]].
        exists (Datatypes.S n),e,u. split.
        -- apply image_bind. exists (t,None). split; [exact R|]. apply image_bind. exists (n,e,u); split; [exact P|reflexivity].
        -- rewrite len. f_equal; lia.
    + intros [n [e [t [P ->]]]]. apply image_bind in P as [[mid [k|]] [R tail_run]].
      * injection tail_run as <- <- <-. exists (acc_value (Datatypes.S (length prefix)) mid (Some k)). split.
        -- apply (live_step cb xs _ _ _ _ C calls at_index). eauto.
        -- apply stopped_suffix; [exact C|]. now rewrite Nat.add_1_r.
      * apply image_bind in tail_run as [[[m d] final] [P result]]. injection result as <- <- <-.
        exists (acc_value (Datatypes.S (length prefix)) mid None). split.
        -- apply (live_step cb xs _ _ _ _ C calls at_index). eauto.
        -- rewrite <- len. apply (IH (prefix ++ [x]) mid _ next_list). exists m,d,final; split; [exact P|].
           rewrite len. f_equal; lia.
Qed.

Lemma source_observations cb xs s k w : closed_argument cb -> implements cb ->
  (steps (msubst (row cb xs s k) program) (tret w) <->
   exists n e p, image (Iteration.visible source pub (xs,s)) (n,e,p) /\ w = vnat (public_scalar n e p k)).
Proof.
  intros C calls. rewrite source_instantiation by exact C. rewrite reduction_lete_iff.
  2: { exists ∅. intros x _. change (lc_tm (tapp (projection (observed_field k)) (vfvar x))).
       apply LC_app; [apply projection_scope|constructor]. }
  assert (fold : forall a, steps (tapp (iterate reader (acc_value 0 s None) (step_fn xs cb)) (vnat (length xs))) (tret a) <->
      exists n e t, image (Iteration.iter source xs s) (n,e,t) /\ a = acc_value n t e).
  { intro a. rewrite iterate_completions by (apply acc_scope || apply step_fn_lc,C).
    exact (traversal_suffix cb xs [] xs s a (proj2 C) calls eq_refl). }
  split.
  - intros [a [A O]]. apply fold in A as [n [e [t [R ->]]]]. apply observe_run in O. exists n,e,(pub t).
    split; [apply image_bind; exists (n,e,t); split; [exact R|reflexivity]|exact O].
  - intros [n [e [p [P ->]]]]. apply image_bind in P as [[[m d] t] [R O]].
    injection O as <- <- <-. exists (acc_value m t d). split; [apply fold; eauto|apply observe_run; reflexivity].
Qed.
End States.
End ExceptionTraversal.
