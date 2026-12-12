From ContextTypeLanguage Require Import Syntax.
From ContextTyping Require Import CompletedChecking SymbolicResults ObservationTyping AgreementWitness NumericInputWorld PublicResultTyping.
From ContextTypingExamples Require Import FirstOrderNI.
From CoreLang Require Import Syntax Sugar Instantiation InstantiationProps BasicTypingProps ErasedInference.
From ContextBasicDenotation Require Import TermEval.
From Stdlib Require Import ZArith.

Module RedShift.
Definition y0 := 1%positive.
Definition y1 := 2%positive.
Definition y2 := 3%positive.
Definition secret := 4%positive.
Definition field := 5%positive.
Definition number := CTOver TNat qual_top.
Definition environment := CtxComma (CtxComma (CtxBind y0 number) (CtxBind y1 number))
  (CtxComma (CtxBind y2 number) (CtxComma (CtxBind field number) (CtxBind secret number))).
Definition public : lvset := {[LVFree y0; LVFree y1; LVFree y2; LVFree field]}.
Definition target := CTDot public (CTPersist number).

Definition bind (x : atom) a b := tlete a (close_tm x 0 b).
Definition lam (x : atom) A b := vlam A (close_tm x 0 b).
Definition number_fun := (TBase TNat →ₜ TBase TNat)%core.
Definition loop_ty := (TBase TNat →ₜ (number_fun →ₜ number_fun))%core.

(** Four-field state reader. Address zero selects a, one selects i, two
    selects b and all later addresses select c. Each field is observable. *)
Definition quad (i a b c : value) :=
  lam 10%positive (TBase TNat)
    (bind 11%positive (tprim op_eq0 (vfvar 10%positive))
      (tmatch (vfvar 11%positive) (tret a)
        (bind 12%positive (tprim op_minus1 (vfvar 10%positive))
          (bind 13%positive (tprim op_eq0 (vfvar 12%positive))
            (tmatch (vfvar 13%positive) (tret i)
              (bind 14%positive (tprim op_minus1 (vfvar 12%positive))
                (bind 15%positive (tprim op_eq0 (vfvar 14%positive))
                  (tmatch (vfvar 15%positive) (tret b) (tret c))))))))).
Definition read_at (s : value) k := tapp s (vnat k).

(** The self call receives the decremented number of iterations left. Its
    state argument receives all four freshly calculated loop variables. *)
Definition loop :=
  let n := 20%positive in let self := 21%positive in let state := 22%positive in
  let test := 23%positive in let i := 24%positive in let next_i := 25%positive in
  let b := 26%positive in let c := 27%positive in let left := 28%positive in
  let again := 29%positive in
  vfix loop_ty (close_value n 0 (lam self loop_ty (tret (lam state number_fun
    (bind test (tprim op_eq0 (vfvar n))
      (tmatch (vfvar test) (tret (vfvar state))
        (bind i (read_at (vfvar state) 1)
          (bind next_i (tprim op_plus1 (vfvar i))
            (bind b (read_at (vfvar state) 2)
              (bind c (read_at (vfvar state) 3)
                (bind left (tprim op_minus1 (vfvar n))
                  (bind again (tapp (vfvar self) (vfvar left))
                    (tapp (vfvar again) (quad (vfvar next_i) (vfvar b) (vfvar c) (vfvar secret))))))))))))))).
Definition tuple_program :=
  bind 30%positive (tapp loop (vnat 3))
    (bind 31%positive (tapp (vfvar 30%positive) (quad (vnat 0) (vfvar y0) (vfvar y1) (vfvar y2)))
      (bind 32%positive (read_at (vfvar 31%positive) 1)
        (bind 33%positive (read_at (vfvar 31%positive) 0)
          (tret (quad (vfvar 32%positive) (vfvar 33%positive) (vnat 0) (vnat 0)))))).
Definition program := bind 34%positive tuple_program (tapp (vfvar 34%positive) (vfvar field)).

Example loop_observation : symbolic_result 64 tuple_program =
  Some (quad (vnat 3) (vfvar secret) (vnat 0) (vnat 0)).
Proof. vm_compute. reflexivity. Qed.

Example full_observer_refuted : check_security_type CompletedExecutions environment program target = Refuted.
Proof. vm_compute. reflexivity. Qed.
Theorem public_agreement_fails : ~ completed_nat_agreement environment program public.
Proof. exact (refuted_agreement_is_false _ _ _ full_observer_refuted). Qed.

Definition inputs (a b c h k : nat) : gmap atom value :=
  <[y0 := vnat a]> (<[y1 := vnat b]> (<[y2 := vnat c]>
    (<[secret := vnat h]> (<[field := vnat k]> ∅)))).

Lemma inputs_numeric a b c h k : numeric_store (inputs a b c h k).
Proof.
  unfold inputs. repeat apply numeric_store_insert.
  intros x v H. change ((∅ : gmap atom value) !! x = Some v) in H. discriminate.
Qed.

Lemma program_scoped : lc_tm program.
Proof.
  apply (basic_typing_regular_tm (erase_ctx environment) _ (TBase TNat)), (proj2 (erased_inference_sound 128)).
  vm_compute. reflexivity.
Qed.

Definition observe (k : nat) (o : nat * Z * Z * Z) : nat :=
  let '(i,a,b,c) := o in match k with
  | 0 => encode_nat a | 1 => i | 2 => encode_nat b | _ => encode_nat c end.

(** Equality at every address is exactly equality of all four public
    components, for arbitrary tuples, including unequal third/fourth fields. *)
Lemma all_fields_equal p q : (forall k, observe k p = observe k q) <-> p = q.
Proof.
  destruct p as [[[i a] b] c], q as [[[j d] f] g]. split; [|intros E k; now rewrite E].
  intro H. pose proof (H 0) as Ha. pose proof (H 1) as Hi.
  pose proof (H 2) as Hb. pose proof (H 3) as Hc.
  cbn [observe] in *. apply (inj encode_nat) in Ha, Hb, Hc. now subst.
Qed.

Lemma encoded_run a b c h k w :
  tm_eval_in_store (inputs a b c h k) program w <->
  w = vnat (match k with 0 => h | 1 => 3 | _ => 0 end).
Proof.
  apply (replay_nat_exact 64 _ _ _ (inputs_numeric _ _ _ _ _) program_scoped).
  destruct k as [|[|[|k]]]; vm_compute; reflexivity.
Qed.

Theorem source_observations (a b c h : Z) k w :
  tm_eval_in_store (inputs (encode_nat a) (encode_nat b) (encode_nat c) (encode_nat h) k) program w <->
  exists o, image (n3 (a,b,c,h)) o /\ w = vnat (observe k o).
Proof.
  rewrite encoded_run. cbn [n3 shift_loop image].
  split.
  - intros ->. exists (3,h,0%Z,0%Z). split; [reflexivity|]. destruct k as [|[|[|k]]]; reflexivity.
  - intros [o [<- ->]]. destruct k as [|[|[|k]]]; reflexivity.
Qed.

(** With equal initial public values, comparing all scalar reads is
    equivalent to comparing complete source result tuples. *)
Theorem full_source_NI_iff :
  (forall (a b c h h' : Z) p q,
    image (n3 (a,b,c,h)) p -> image (n3 (a,b,c,h')) q -> p = q) <->
  (forall (a b c h h' : Z) k u v,
    tm_eval_in_store (inputs (encode_nat a) (encode_nat b) (encode_nat c) (encode_nat h) k) program u ->
    tm_eval_in_store (inputs (encode_nat a) (encode_nat b) (encode_nat c) (encode_nat h') k) program v ->
    u = v).
Proof.
  split.
  - intros H a b c h h' k u v Hu Hv.
    apply source_observations in Hu as [p [Hp ->]], Hv as [q [Hq ->]].
    now rewrite (H a b c h h' p q Hp Hq).
  - intros H a b c h h' p q Hp Hq. apply all_fields_equal. intro k.
    assert (Eu := proj2 (source_observations a b c h k _) (ex_intro _ p (conj Hp eq_refl))).
    assert (Ev := proj2 (source_observations a b c h' k _) (ex_intro _ q (conj Hq eq_refl))).
    specialize (H a b c h h' k _ _ Eu Ev). now injection H.
Qed.

(** Inspect the certificate from the checker, including both complete input
    rows. The natural codes for source integers 0 and 1 are 0 and 1. *)
Example reported_source_rows :
  match find_agreement_witness 64 environment program public with
  | Some W => witness_left _ _ _ W = inputs 0 0 0 (encode_nat 0%Z) 0 /\
              witness_right _ _ _ W = inputs 0 0 0 (encode_nat 1%Z) 0 /\
              left_observation _ _ _ W = vnat 0 /\ right_observation _ _ _ W = vnat 1
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example total_mode_result : check_security_type TotalCorrectness environment program target = Unknown.
Proof. reflexivity. Qed.
End RedShift.
