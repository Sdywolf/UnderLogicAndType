From ContextTyping Require Import ListSeparation ObservationTyping IterationContracts SynthesisObservations.
From ContextTypingExamples Require Import FirstOrderNI.
From CoreLang Require Import Instantiation InstantiationProps ListEmission PackedList BitOperations IntegerExpressions IndexedList NatIteration Sugar.
From ContextTypeLanguage Require Import Syntax.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith.
Import ListNotations ListEmission.ListEmission PackedList.PackedList.
Module MaskedTraversal.
Definition high := 1%positive.
Definition count := 2%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind high number) (CtxBind count number).
Definition public : lvset := {[LVFree count]}.
Definition secret : lvset := {[LVFree high]}.
Definition target := CTDot public (CTResultSep secret number).
Definition remaining := Part false (Field 1).
Definition new_sum := Add (Field 2) (Part true (Field 1)).
Definition update := emit_step remaining new_sum xor_draw.
Definition program := list_loop update (vfvar high) (vfvar count).
Example masked_checked : check_security_type CompletedExecutions environment program target = Verified.
Proof. reflexivity. Qed.
Example total_result : check_security_type TotalCorrectness environment program target = Unknown.
Proof. reflexivity. Qed.
Example missing_public_length : check_security_type CompletedExecutions environment program
  (CTDot ∅ (CTResultSep secret number)) = Unknown.
Proof. reflexivity. Qed.
Definition identity := vlam TNat (tret (vbvar 0)).
Example missing_randomization : check_security_type CompletedExecutions environment
  (list_loop (emit_step remaining new_sum identity) (vfvar high) (vfvar count)) target = Unknown.
Proof. reflexivity. Qed.

Definition codes (xs : list Z) := list_code (map (fun z : Z => encode_nat z) xs).
Lemma codes_injective xs ys : codes xs = codes ys -> xs = ys.
Proof. unfold codes; intro E; apply list_code_injective in E. induction xs in ys,E |- *; destruct ys; try discriminate; auto.
  injection E as A T. apply (inj encode_nat) in A. subst; f_equal; auto. Qed.
Lemma signed_code z : signed_of_nat (encode_nat z) = z.
Proof. unfold signed_of_nat. now rewrite decode_encode_nat. Qed.
Definition snapshot xs s acc := state (codes acc) (codes xs) (encode_nat (s : Z)).
Lemma visit_node x xs s acc w :
  steps (tapp update (snapshot (x::xs) s acc)) (tret w) <->
  exists k, w = snapshot xs (s+x)%Z (Z.lxor (s+x) k :: acc).
Proof.
  unfold update,snapshot. set (o := codes acc). set (r := codes (x::xs)).
  set (a := encode_nat s). assert (head : uncons r = (encode_nat x,codes xs)) by apply uncons_cons.
  assert (A : field_value remaining o r a = codes xs) by (cbn [remaining field_value nth]; now rewrite head).
  assert (B : field_value new_sum o r a = encode_nat (s+x)%Z).
  { cbn [new_sum field_value nth]. rewrite head. cbn [fst]. unfold a. now rewrite !signed_code. }
  rewrite (emit_outcomes remaining new_sum xor_draw o r a (fun k : Z => encode_nat (Z.lxor (s+x) k)) w).
  - rewrite A,B; reflexivity.
  - intro u. rewrite B. change (vnat (encode_nat (s+x)%Z)) with (int_value (s+x)).
    rewrite xor_draw_run. split; intros [k K]; exists k; now rewrite Z.lxor_comm.
  - apply xor_draw_scoped.
Qed.
Lemma visit_run xs s acc w :
  steps (observe_walk update (snapshot xs s acc) (vnat (length xs))) (tret w) <->
  exists ys, image (MaskedList.visit xs s acc) ys /\ w = vnat (codes ys).
Proof.
  induction xs as [|x xs IH] in s,acc,w |- *; rewrite walk_completed by (apply list_reader_lc || apply emit_scope,xor_draw_scoped).
  - split.
    + intros [v [R V]]. inversion R; subst. exists acc; split; [reflexivity|].
      exact (proj1 (read_list [codes acc;codes [];encode_nat s] 0 w) V).
    + intros [ys [E ->]]. change (acc = ys) in E; subst ys.
      exists (snapshot [] s acc); split; [constructor|apply (proj2 (read_list [codes acc;codes [];encode_nat s] 0 _)); reflexivity].
  - cbn [length MaskedList.visit]. split.
    + intros [v [R V]]. apply iterates_cons in R as [u [U R]]. apply visit_node in U as [k ->].
      assert (W : steps (observe_walk update (snapshot xs (s+x) (Z.lxor (s+x) k :: acc)) (vnat (length xs))) (tret w)).
      { apply walk_completed; [apply list_reader_lc|apply emit_scope,xor_draw_scoped|eauto]. }
      apply IH in W as [ys [Y out]]. exists ys; split; [apply integer_image; eauto|exact out].
    + intros [ys [Y out]]. apply integer_image in Y as [k Y].
      assert (W := proj2 (IH (s+x)%Z (Z.lxor (s+x) k :: acc) w) (ex_intro _ ys (conj Y out))).
      apply walk_completed in W as [v [R V]]; [|apply list_reader_lc|apply emit_scope,xor_draw_scoped].
      exists v; split; [apply iterates_cons; eexists; split; [apply visit_node; eauto|exact R]|exact V].
Qed.
Definition source_row xs : env := <[high := vnat (codes xs)]> {[count := vnat (length xs)]}.
Lemma source_observations xs w :
  steps (msubst (source_row xs) program) (tret w) <->
  exists ys, image (MaskedList.program xs) ys /\ w = vnat (codes ys).
Proof.
  unfold program. rewrite loop_substitution by reflexivity.
  assert (C : closed_env (source_row xs)).
  { unfold closed_env,source_row. repeat apply map_Forall_insert_2; first [reflexivity|apply map_Forall_empty]. }
  rewrite (msubst_fvar_lookup_closed _ high _ C eq_refl),(msubst_fvar_lookup_closed _ count _ C eq_refl).
  apply (visit_run xs 0%Z []).
Qed.
Theorem heap_observations input addr xs (H : MaskedList.reads input addr xs) w :
  steps (msubst (source_row xs) program) (tret w) <->
  exists ys heap, MaskedList.pointer_run input addr 0 [] heap /\ MaskedList.reads heap (MaskedList.head heap) ys /\ w = vnat (codes ys).
Proof.
  rewrite source_observations. split.
  - intros [ys [Y ->]]. apply (proj1 (MaskedList.G7_pointers _ _ _ H ys)) in Y as [heap [R read]]. eauto.
  - intros [ys [heap [R [read ->]]]]. exists ys; split; [apply (proj2 (MaskedList.G7_pointers _ _ _ H ys)); eauto|reflexivity].
Qed.
End MaskedTraversal.
