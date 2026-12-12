From ContextTyping Require Import SortChecking IntegerChecking ObservationTyping SynthesisObservations.
From ContextTypingExamples Require Import FirstOrderNI.
From CoreLang Require Import PackedComparisons PackedList StableListSort IndexedList IntegerExpressions NatIteration LocallyNamelessProps Instantiation InstantiationProps Sugar.
From ContextTypeLanguage Require Import Syntax.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import ListNotations PackedComparisons.PackedComparisons PackedList.PackedList StableListSort.StableListSort.
Module ReviewerNotifications.
Definition pub := 1%positive.
Definition priv := 2%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind pub number) (CtxBind priv number).
Definition public : lvset := {[LVFree pub]}.
Definition target := CTDot public (CTPersist number).
Definition public_order := compare_fields lex.
Definition client cmp := sort_client cmp (vfvar pub) (vfvar priv).
Definition safe := client (by_payload public_order).
Definition leaking := client (compare_fields public_order).
Definition public_code (r : Reviews.public_record) := cons_code (encode_nat (fst r)) (list_code (snd r)).
Definition identifier (r : Reviews.review) := encode_nat (fst r).
Definition row_code (r : Reviews.review) := cons_code (identifier r) (public_code (snd r)).
Definition public_list rs := list_code (map public_code rs).
Definition input (rs : list Reviews.review) : env :=
  <[pub := vnat (public_list (map snd rs))]> {[priv := vnat (list_code (map identifier rs))]}.
Definition probe (rs : list Reviews.review) : gmap atom Z :=
  <[pub := signed_of_nat (public_list (map snd rs))]> {[priv := signed_of_nat (list_code (map identifier rs))]}.
Definition a : Reviews.public_record := (0%Z,[]).
Definition b : Reviews.public_record := (1%Z,[]).
Definition left_rows : list Reviews.review := [(0%Z,a);(1%Z,b)].
Definition right_rows : list Reviews.review := [(1%Z,a);(0%Z,b)].
#[local] Instance swap_inputs : IntegerProbe environment public :=
  {| probe_integer_left := probe left_rows; probe_integer_right := probe right_rows |}.
Example public_sort_checked : check_security_type CompletedExecutions environment safe target = Verified.
Proof. reflexivity. Qed.
Example identity_let : check_security_type CompletedExecutions environment
  (tlete safe (tret (vbvar 0))) target = Verified.
Proof. reflexivity. Qed.
(** This client sorts by an independent lexical contract, supplies
    a constant identifier stream and projects a second time. *)
Definition second_client := tlete (sort_client (by_payload lex) (vfvar pub) (vnat 0))
  (tapp payloads (vbvar 0)).
Example reuse_contracts : check_security_type CompletedExecutions environment second_client target = Verified.
Proof. reflexivity. Qed.
Example private_sort_refuted : check_security_type CompletedExecutions environment leaking target = Refuted.
Proof. reflexivity. Qed.
Example total_public : check_security_type TotalCorrectness environment safe target = Unknown.
Proof. reflexivity. Qed.
Example total_private : check_security_type TotalCorrectness environment leaking target = Refuted.
Proof. reflexivity. Qed.
Module SameInput.
#[local] Instance identical : IntegerProbe environment public | 0 :=
  {| probe_integer_left := probe left_rows; probe_integer_right := probe left_rows |}.
Example invalid_swap : check_security_type CompletedExecutions environment leaking target = Unknown.
Proof. reflexivity. Qed.
End SameInput.

Lemma decode_id z : signed_of_nat (encode_nat z) = z.
Proof. unfold signed_of_nat. now rewrite decode_encode_nat. Qed.
Lemma lex_source xs ys : lex_le xs ys = Reviews.lex xs ys.
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys]; try reflexivity.
  cbn [lex_le Reviews.lex]. destruct (Nat.eqb_spec x y); [subst; rewrite Nat.ltb_irrefl; apply IH|].
  destruct (Nat.ltb_spec x y), (Nat.ltb_spec y x); try lia; reflexivity.
Qed.
Lemma signed_source a b tie : signed_order a b tie = if Z.eqb a b then tie else Z.ltb a b.
Proof. unfold signed_order; destruct (Z.eqb_spec a b), (Z.ltb_spec a b), (Z.ltb_spec b a); try lia; reflexivity. Qed.
Lemma public_cmp_source x y : @order public_order _ (public_code x) (public_code y) = Reviews.public_le x y.
Proof.
  destruct x as [a xs],y as [b ys]. change (signed_order (signed_of_nat (head0 (cons_code (encode_nat a) (list_code xs))))
    (signed_of_nat (head0 (cons_code (encode_nat b) (list_code ys))))
    (lex_le (items (tail0 (cons_code (encode_nat a) (list_code xs)))) (items (tail0 (cons_code (encode_nat b) (list_code ys))))) = Reviews.public_le (a,xs) (b,ys)).
  unfold head0,tail0. rewrite !uncons_cons. cbn [fst snd]. rewrite !decode_id,!code_items,lex_source,signed_source. reflexivity.
Qed.
Lemma projected_cmp_source x y :
  @order (by_payload public_order) _ (row_code x) (row_code y) = Reviews.public_le (snd x) (snd y).
Proof. change (@order public_order _ (tail0 (row_code x)) (tail0 (row_code y)) = Reviews.public_le (snd x) (snd y)).
  unfold row_code,tail0. rewrite !uncons_cons. apply public_cmp_source. Qed.
Lemma private_cmp_source x y :
  @order (compare_fields public_order) _ (row_code x) (row_code y) = Reviews.secret_le x y.
Proof.
  change (signed_order (signed_of_nat (head0 (row_code x))) (signed_of_nat (head0 (row_code y)))
    (@order public_order _ (tail0 (row_code x)) (tail0 (row_code y))) = Reviews.secret_le x y).
  unfold row_code,head0,tail0,identifier. rewrite !uncons_cons. cbn [fst snd].
  now rewrite !decode_id,public_cmp_source,signed_source.
Qed.
Lemma attach_rows rs : attach (map public_code (map snd rs)) (list_code (map identifier rs)) = map row_code rs.
Proof. induction rs as [|r rs IH]; [reflexivity|]. cbn [map list_code attach]. unfold head0,tail0. rewrite !uncons_cons. cbn [fst snd]. now rewrite IH. Qed.
Lemma sort_rows_source orderF cmp : (forall x y, orderF (row_code x) (row_code y) = cmp x y) ->
  forall rs, sort orderF (map row_code rs) = map row_code (Reviews.sort cmp rs).
Proof.
  intro O. assert (I : forall x xs, insert orderF (row_code x) (map row_code xs) = map row_code (Reviews.insert cmp x xs)).
  { intro x; induction xs as [|y ys IH]; [reflexivity|]. cbn [insert Reviews.insert map]. rewrite O. destruct (cmp x y); cbn [map]; congruence. }
  induction rs; [reflexivity|]. cbn [sort Reviews.sort map]. now rewrite IHrs,I.
Qed.
Lemma payload_rows rs : map tail0 (map row_code rs) = map public_code (map snd rs).
Proof. induction rs; [reflexivity|]. cbn [map]. rewrite IHrs. f_equal. unfold row_code,tail0. now rewrite uncons_cons. Qed.
Lemma source_observations f {C : OrderContract f} cmp : sort_closed f ->
  (forall x y, order (row_code x) (row_code y) = cmp x y) -> forall rs w,
  steps (msubst (input rs) (client f)) (tret w) <->
  exists ps, image (Reviews.notify cmp rs) ps /\ w = vnat (public_list ps).
Proof.
  intros [Cl [Ci Cf]] O rs w.
  assert (S : closed_env (input rs)).
  { unfold input,closed_env; repeat apply map_Forall_insert_2; first [reflexivity|apply map_Forall_empty]. }
  set (p := public_list (map snd rs)). set (h := list_code (map identifier rs)).
  assert (run : runs_to (msubst (input rs) (client f)) (vnat (result order p h))).
  { unfold client,sort_client. rewrite msubst_lete,msubst_tapp,instantiate_columns.
    rewrite (msubst_fresh (input rs) (sort_rows f)) by
      (change (dom (input rs) ∩ fv_value (sort_rows f) = ∅); rewrite Cl; set_solver).
    rewrite (msubst_fvar_lookup_closed _ pub _ S eq_refl),(msubst_fvar_lookup_closed _ priv _ S eq_refl).
    rewrite (msubst_fresh _ (tapp payloads (vbvar 0))) by (change (dom (input rs) ∩ (∅:aset) = ∅); set_solver).
    pose proof (sort_run _ _ order_scope Ci Cf order_correct (items p) h) as sorted.
    rewrite items_code in sorted. refine (let_runs_to _ _ _ _ _ sorted _).
    - exists ∅; intros x _. cbn [open_one open_tm_inst open_tm_atom_inst open_value_inst open_tm open_value].
      rewrite (open_rec_lc_value _ payload_scope). apply LC_app; [apply payload_scope|constructor].
    - cbn [open_tm open_value]. rewrite (open_rec_lc_value _ payload_scope). apply payload_run. }
  rewrite (run w). unfold result,p,h,public_list at 1. rewrite code_items,attach_rows,(sort_rows_source _ _ O),payload_rows.
  split; [intro E; eexists; split; [reflexivity|exact E]|intros [ps [<- E]]; exact E].
Qed.
Theorem public_observations rs w : steps (msubst (input rs) safe) (tret w) <->
  exists ps, image (Reviews.notify (fun x y => Reviews.public_le (snd x) (snd y)) rs) ps /\ w = vnat (public_list ps).
Proof. apply (@source_observations (by_payload public_order) (projected_order public_order)); [vm_compute; repeat split; reflexivity|apply projected_cmp_source]. Qed.
Theorem private_observations rs w : steps (msubst (input rs) leaking) (tret w) <->
  exists ps, image (Reviews.notify Reviews.secret_le rs) ps /\ w = vnat (public_list ps).
Proof. apply (@source_observations (compare_fields public_order) (ordered_fields public_order)); [vm_compute; repeat split; reflexivity|apply private_cmp_source]. Qed.
Lemma public_code_injective x y : public_code x = public_code y -> x = y.
Proof.
  destruct x as [a xs],y as [b ys]. intro E. apply cons_injective in E as [K L]. apply (inj encode_nat) in K. apply list_code_injective in L.
  cbn in K,L. congruence.
Qed.
Lemma all_notifications xs ys : public_list xs = public_list ys -> xs=ys.
Proof. intro E; apply list_code_injective in E. induction xs in ys,E |- *; destruct ys; try discriminate; auto.
  injection E as A B. apply public_code_injective in A. subst; f_equal; auto. Qed.
End ReviewerNotifications.
