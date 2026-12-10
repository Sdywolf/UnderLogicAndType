From ContextTyping Require Import ProgramInference ObservationContexts RelationalEffects.
From ContextTypeLanguage Require Import Syntax.
From ContextLogic Require Import FormulaSemantics.
From Denotation Require Import Context.
From ContextTypingExamples Require Import SharedClosure.

Module H8StatePassing.

(** Both callbacks are curried. The first returns the next store. The second
    returns the encoding of its boolean and its final store. *)
Definition call_with_store (f secret store : value) : tm :=
  tlete (tapp f secret) (tapp (vbvar 0) store).
Definition client (f g h k store : value) : tm :=
  tlete (call_with_store f h store)
    (tlete (tapp g k) (tapp (vbvar 0) (vbvar 1))).

Lemma call_results f h s v (Hs : lc_value s) :
  steps (call_with_store f h s) (tret v) <->
  exists fn, steps (tapp f h) (tret fn) /\ steps (tapp fn s) (tret v).
Proof.
  unfold call_with_store. rewrite reduction_lete_iff.
  - cbn [open_tm open_value]. setoid_rewrite (open_rec_lc_value s Hs 0). reflexivity.
  - exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (open_value 0 (vfvar x) s))).
    rewrite open_rec_lc_value by assumption.
    apply lc_app_iff_values; auto.
Qed.

Lemma client_results f g h k s v (Hg : lc_value g) (Hk : lc_value k) :
  steps (client f g h k s) (tret v) <->
  exists next, steps (call_with_store f h s) (tret next) /\
               steps (call_with_store g k next) (tret v).
Proof.
  unfold client. rewrite reduction_lete_iff.
  - cbn [open_tm open_value]. setoid_rewrite (open_rec_lc_value g Hg 0).
    setoid_rewrite (open_rec_lc_value k Hk 0). reflexivity.
  - exists ∅. intros x _. change (lc_tm (tlete
      (tapp (open_value 0 (vfvar x) g) (open_value 0 (vfvar x) k)) (tapp (vbvar 0) (vfvar x)))).
    rewrite !open_rec_lc_value by assumption.
    apply lc_lete_iff_body. split; [apply lc_app_iff_values; auto|].
    exists ∅. intros y _. change (lc_tm (tapp (vfvar y) (vfvar x))). auto.
Qed.

Definition data := CTOver TNat qual_top.
Definition environment store_ty := CtxComma
  (CtxComma (CtxBind 1%positive (CTArrow data (CTArrow store_ty store_ty)))
            (CtxBind 2%positive (CTArrow data (CTArrow store_ty data))))
  (CtxComma (CtxBind 3%positive data)
    (CtxComma (CtxBind 4%positive data) (CtxBind 5%positive store_ty))).
Definition body := client (vfvar 1%positive) (vfvar 2%positive)
  (vfvar 3%positive) (vfvar 4%positive) (vfvar 5%positive).
Example state_client_inferred : infer_context_type (environment data) body = Some data.
Proof. reflexivity. Qed.
Theorem state_client_typed : has_context_type concrete_Φ ∅ (environment data) body data.
Proof. apply (infer_context_type_sound (environment data) body). exact state_client_inferred. Qed.

Section CallbackSemantics.
Context {S : Type} `{Countable S}.
Variable encode_store : S -> value.
Variable first second : S -> bool -> S -> Prop.
Variable f g h k : value.
Hypothesis g_lc : lc_value g.
Hypothesis k_lc : lc_value k.
(** The relations describe the two source applications at their given
    arguments. Each target implementation must realize its own relation. *)
Hypothesis first_exact : forall s w,
  steps (call_with_store f h (encode_store s)) (tret w) <->
  exists a t, first s a t /\ w = encode_store t.
Hypothesis second_exact : forall t w,
  steps (call_with_store g k (encode_store t)) (tret w) <->
  exists b u, second t b u /\ w = vconst (literal (b,u)).

Lemma state_client_values s w :
  steps (client f g h k (encode_store s)) (tret w) <->
  exists a t b u, first s a t /\ second t b u /\ w = vconst (literal (b,u)).
Proof.
  rewrite client_results by assumption. split.
  - intros [next [F G]]. apply first_exact in F as [a [t [F ->]]].
    apply second_exact in G as [b [u [G ->]]]. eauto 8.
  - intros [a [t [b [u [F [G ->]]]]]]. exists (encode_store t). split.
    + apply first_exact. eauto.
    + apply second_exact. eauto.
Qed.
Theorem state_client_exact s b u :
  steps (client f g h k (encode_store s)) (emit_value (b,u)) <->
  exists a t, first s a t /\ second t b u.
Proof. unfold emit_value. rewrite state_client_values. split.
  - intros [a [t [c [v [F [G E]]]]]]. unfold literal in E.
    injection E as E. apply (inj encode_nat) in E. inversion E; subst. eauto.
  - intros [a [t [F G]]]. eauto 8.
Qed.
End CallbackSemantics.

Section Noninterference.
Context {S : Type} `{Countable S}.
Variable pub : S -> nat.
Variable encode_store : S -> value.
Variables f g : value.

Definition first_contract := forall h h' s s' w w',
  pub s = pub s' ->
  steps (call_with_store f (vconst (cnat h)) (encode_store s)) (tret w) ->
  steps (call_with_store f (vconst (cnat h')) (encode_store s')) (tret w') ->
  exists t t', w = encode_store t /\ w' = encode_store t' /\ pub t = pub t'.

Definition public_result_agreement (v v' : value) :=
  exists (b : bool) (u u' : S),
    v = vconst (literal (b,u)) /\ v' = vconst (literal (b,u')) /\ pub u = pub u'.

Definition second_contract := forall k k' t t' v v',
  pub t = pub t' ->
  steps (call_with_store g (vconst (cnat k)) (encode_store t)) (tret v) ->
  steps (call_with_store g (vconst (cnat k')) (encode_store t')) (tret v') ->
  public_result_agreement v v'.

Hypothesis g_lc : lc_value g.
Hypothesis F : first_contract.
Hypothesis G : second_contract.

(** The first callback returns its updated store. Its observable component is
    unit. For the complete client the returned boolean is observable too. *)
Definition first_effect : state_effect_contract S (nat * nat) unit :=
  {| effect_pre := fun s _ s' _ => pub s = pub s';
     effect_post := fun _ _ _ _ t _ t' _ => pub t = pub t' |}.

Definition client_effect : state_effect_contract S (nat * nat) bool :=
  {| effect_pre := fun s _ s' _ => pub s = pub s';
     effect_post := fun _ _ _ _ t b t' b' => b = b' /\ pub t = pub t' |}.

Lemma client_realizes_effect :
  realizes_effect client_effect (fun t b => vconst (literal (b,t)))
    (fun s hk => client f g (vconst (cnat (fst hk))) (vconst (cnat (snd hk))) (encode_store s)).
Proof.
  unfold client. eapply effect_let_sound with
    (first := first_effect) (pack_first := fun t (_ : unit) => encode_store t).
  - intros s [h k] s' [h' k'] w w' Hpub Hr Hr'.
    destruct (F h h' s s' w w' Hpub Hr Hr') as [t [t' [Hw [Hw' Hnext]]]].
    exists t, tt, t', tt. auto.
  - intros s [h k]. exists ∅. intros x _.
    change (lc_tm (tlete (tapp (open_value 0 (vfvar x) g) (vconst (cnat k)))
                         (tapp (vbvar 0) (vfvar x)))).
    rewrite open_rec_lc_value by assumption.
    apply lc_lete_iff_body. split; [apply lc_app_iff_values; auto|].
    exists ∅. intros y _. change (lc_tm (tapp (vfvar y) (vfvar x))). auto.
  - intros. assumption.
  - intros s [h k] s' [h' k'] t [] t' [] v v' _ Hnext Hr Hr'.
    cbn [open_tm open_value snd] in Hr, Hr'.
    rewrite !open_rec_lc_value in Hr, Hr' by assumption.
    destruct (G k k' t t' v v' Hnext Hr Hr') as [b [u [u' [Hv [Hv' Hpub]]]]].
    exists u, b, u', b. repeat split; assumption.
Qed.

Theorem state_client_NI h k s h' k' s' v v' :
  pub s = pub s' ->
  steps (client f g (vconst (cnat h)) (vconst (cnat k)) (encode_store s)) (tret v) ->
  steps (client f g (vconst (cnat h')) (vconst (cnat k')) (encode_store s')) (tret v') ->
  public_result_agreement v v'.
Proof.
  intros Hpub Run Run'.
  destruct (client_realizes_effect s (h,k) s' (h',k') v v' Hpub Run Run')
    as [u [b [u' [b' [Hv [Hv' [Heq Hu]]]]]]]. subst b'. exists b, u, u'. auto.
Qed.

Definition public_outputs (D : nat * nat * S -> Prop) (out : nat * bool) :=
  exists h k s (b : bool) (u : S), D (h,k,s) /\
    steps (client f g (vconst (cnat h)) (vconst (cnat k)) (encode_store s)) (emit_value (b,u)) /\
    out = (pub u,b).

Theorem H8_NI o D (admissible : forall i j, D i -> D j -> pub (snd i) = pub (snd j))
    (ne : exists out, public_outputs D out) :
  res_models (output_world o (public_outputs D) ne) (ctx_denote (CtxBind o (low_context_ty TNat))).
Proof.
  apply output_persistent_iff.
  intros x y [h [k [s [b [u [Hi [Run ->]]]]]]] [h' [k' [s' [b' [u' [Hj [Run' ->]]]]]]].
  destruct (state_client_NI h k s h' k' s' _ _ (admissible _ _ Hi Hj) Run Run')
    as [c [t [t' [Ev [Ev' Hpub]]]]].
  unfold literal in Ev, Ev'. injection Ev as E. injection Ev' as E'.
  apply (inj encode_nat) in E, E'. inversion E; inversion E'; subst. congruence.
Qed.
End Noninterference.

Section SharedCell.
(** One captured public boolean cell. The first callback writes a fixed bit,
    the second reads it. Its final cell and public result are both observed. *)
Definition bit b := vconst (cbool b).
Definition writer b := vlam TNat (tret (vlam TBool (tret (bit b)))).
Definition read_body := tmatch (vbvar 0) (emit_value (true,true)) (emit_value (false,false)).
Definition reader := vlam TNat (tret (vlam TBool read_body)).
Example bit_store_client_inferred :
  infer_context_type (environment (CTOver TBool qual_top)) body = Some data.
Proof. reflexivity. Qed.

Local Ltac scope := unfold read_body, emit_value, bit; SharedMask.scope_core.
Lemma constant_result w v (Hw : lc_value w) :
  steps (tret w) (tret v) <-> v = w.
Proof. split; [intros H; apply value_steps_self in H; congruence|
  intros ->; apply value_reduction_any_ctx; assumption]. Qed.
Lemma return_closure T fn x v (Hfn : lc_value fn) (Hx : lc_value x) :
  steps (tapp (vlam T (tret fn)) x) (tret v) <-> v = fn.
Proof. rewrite reduction_beta_iff by (auto using lc_implies_body_tm, LC_ret).
  cbn [open_tm]. rewrite open_rec_lc_value by assumption. now apply constant_result. Qed.
Lemma call_returned T fn h s v (Hfn : lc_value fn) (Hh : lc_value h) (Hs : lc_value s) :
  steps (call_with_store (vlam T (tret fn)) h s) (tret v) <-> steps (tapp fn s) (tret v).
Proof. rewrite call_results by assumption. split.
  - intros [z [Hfirst Hnext]]. apply return_closure in Hfirst; subst; auto.
  - intros Hnext. exists fn. split; [apply return_closure; auto|exact Hnext].
Qed.
Lemma writer_exact b h s w :
  steps (call_with_store (writer b) (vconst (cnat h)) (bit s)) (tret w) <-> w = bit b.
Proof.
  unfold writer. rewrite call_returned by scope. apply return_closure; scope.
Qed.
Lemma reader_exact k s w :
  steps (call_with_store reader (vconst (cnat k)) (bit s)) (tret w) <->
  w = vconst (literal (s,s)).
Proof.
  unfold reader. rewrite call_returned by scope.
  rewrite reduction_beta_iff by (first [solve [scope]|exists ∅; intros; scope]).
  destruct s; cbn [open_tm open_value read_body bit];
    first [rewrite reduction_match_true_iff by scope|rewrite reduction_match_false_iff by scope];
    apply constant_result; scope.
Qed.
Theorem shared_cell_result h k initial written v :
  steps (client (writer written) reader (vconst (cnat h)) (vconst (cnat k)) (bit initial)) (tret v) <->
  v = vconst (literal (written,written)).
Proof.
  rewrite client_results by (unfold reader; scope). setoid_rewrite writer_exact.
  split; [intros [z [-> H]]; exact (proj1 (reader_exact k written v) H)|].
  intro E. exists (bit written). split; [reflexivity|exact (proj2 (reader_exact k written v) E)].
Qed.

Definition public_bit (b : bool) := encode_nat b.

Lemma writer_contract written : first_contract public_bit bit (writer written).
Proof.
  intros h h' s s' w w' _ Run Run'.
  apply writer_exact in Run. apply writer_exact in Run'. exists written, written. auto.
Qed.

Lemma reader_contract : second_contract public_bit bit reader.
Proof.
  intros k k' t t' v v' Hpub Run Run'.
  unfold public_bit in Hpub. apply (inj encode_nat) in Hpub. subst t'.
  apply reader_exact in Run. apply reader_exact in Run'. exists t, t, t. auto.
Qed.

Theorem shared_cell_NI written o D
    (admissible : forall i j, D i -> D j -> public_bit (snd i) = public_bit (snd j))
    (ne : exists out, public_outputs public_bit bit (writer written) reader D out) :
  res_models (output_world o _ ne) (ctx_denote (CtxBind o (low_context_ty TNat))).
Proof.
  apply (H8_NI public_bit bit (writer written) reader); auto using writer_contract, reader_contract.
  unfold reader. scope.
Qed.
End SharedCell.
End H8StatePassing.
