From Stdlib Require Import List.
From CoreLang Require Import BasicTyping BasicTypingProps.
From ContextBase Require Import BaseTactics.
Import ListNotations.

(** Inference for the erased simply typed core. The list stores the types of
    locally bound indices, nearest binder first. Fuel bounds syntax depth. *)
Fixpoint erased_value fuel (G : gmap atom ty) (L : list ty) v : option ty :=
  match fuel with O => None | S n =>
    match v with
    | vconst c => Some (TBase (base_ty_of_const c))
    | vfvar x => G !! x
    | vbvar i => L !! i
    | vlam A b => option_map (TArrow A) (erased_term n G (A :: L) b)
    | vfix (TArrow A B as F) f =>
        if decide (erased_value n G (A :: L) f = Some (TArrow F B)) then Some F else None
    | vfix _ _ => None
    end
  end
with erased_term fuel (G : gmap atom ty) (L : list ty) e : option ty :=
  match fuel with O => None | S n =>
    match e with
    | tret v => erased_value n G L v
    | tlete a b => match erased_term n G L a with
                   | Some A => erased_term n G (A :: L) b | None => None end
    | tprim op v => let '(A,B) := prim_op_type op in
        if decide (erased_value n G L v = Some (TBase A)) then Some (TBase B) else None
    | tapp f a => match erased_value n G L f with
                  | Some (TArrow A B) =>
                      if decide (erased_value n G L a = Some A) then Some B else None
                  | _ => None end
    | tmatch v p q =>
        if decide (erased_value n G L v = Some (TBase TBool)) then
          let P := erased_term n G L p in
          if decide (P = erased_term n G L q) then P else None
        else None
    end
  end.

Lemma erased_open_index (L : list ty) A k : length L <> k ->
  L !! k = (L ++ [A]) !! k.
Proof. induction L in k |- *; destruct k; simpl; intuition. Qed.

Lemma erased_open fuel :
  (forall v G L x A, x ∉ fv_value v ->
    erased_value fuel (<[x := A]> G) L (open_value (length L) (vfvar x) v) =
    erased_value fuel G (L ++ [A]) v) /\
  (forall e G L x A, x ∉ fv_tm e ->
    erased_term fuel (<[x := A]> G) L (open_tm (length L) (vfvar x) e) =
    erased_term fuel G (L ++ [A]) e).
Proof.
  induction fuel as [|n [Iv It]]; [split; reflexivity|]. split.
  - intros v G L x A fresh. destruct v as [c|y|i|B b|[B|B C] f];
      cbn [open_value erased_value fv_value] in *; try reflexivity.
    + rewrite lookup_insert_ne; [reflexivity|set_solver].
    + destruct (decide (length L = i)) as [<-|Hne].
      * cbn [erased_value]. rewrite lookup_insert_eq, lookup_app_r by lia. now rewrite Nat.sub_diag.
      * cbn [erased_value]. apply erased_open_index; exact Hne.
    + pose proof (It b G (B::L) x A fresh) as E. cbn [length app] in E. now rewrite E.
    + pose proof (Iv f G (B::L) x A fresh) as E. cbn [length app] in E. now rewrite E.
  - intros e G L x A fresh. destruct e as [v|a b|op v|f a|v p q];
      cbn [open_tm erased_term fv_tm] in *.
    + apply Iv, fresh.
    + rewrite (It a G L x A) by set_solver. destruct (erased_term n G (L ++ [A]) a) as [B|]; [|reflexivity].
      apply (It b G (B::L) x A). set_solver.
    + destruct (prim_op_type op) as [B C]. rewrite (Iv v G L x A fresh). reflexivity.
    + rewrite (Iv f G L x A), (Iv a G L x A) by set_solver. reflexivity.
    + rewrite (Iv v G L x A), (It p G L x A), (It q G L x A) by set_solver. reflexivity.
Qed.

Theorem erased_inference_sound fuel :
  (forall v G T, erased_value fuel G [] v = Some T -> value_has_type G v T) /\
  (forall e G T, erased_term fuel G [] e = Some T -> tm_has_type G e T).
Proof.
  induction fuel as [|n [Iv It]]; [split; discriminate|]. split.
  - intros v G T H. destruct v as [c|x|i|A b|[A|A B] f]; cbn [erased_value] in H.
    + injection H as <-. constructor.
    + now constructor.
    + destruct i; discriminate.
    + destruct (erased_term n G [A] b) as [B|] eqn:E; [|discriminate]. injection H as <-.
      apply VT_Lam with (L := fv_tm b). intros x fresh. apply It.
      exact (eq_trans (proj2 (erased_open n) b G [] x A fresh) E).
    + discriminate.
    + destruct decide as [E|]; [|discriminate]. injection H as <-.
      apply VT_Fix with (L := fv_value f). intros x fresh. apply Iv.
      exact (eq_trans (proj1 (erased_open n) f G [] x A fresh) E).
  - intros e G T H. destruct e as [v|a b|op v|f a|v p q]; cbn [erased_term] in H.
    + constructor. now apply Iv.
    + destruct (erased_term n G [] a) as [A|] eqn:E; [|discriminate].
      eapply TT_Let with (L := fv_tm b) (T1 := A); [now apply It|].
      intros x fresh. apply It. exact (eq_trans (proj2 (erased_open n) b G [] x A fresh) H).
    + destruct (prim_op_type op) as [A B] eqn:E. destruct decide as [Ev|]; [|discriminate].
      injection H as <-. econstructor; [exact E|now apply Iv].
    + destruct (erased_value n G [] f) as [[B|A B]|] eqn:E; try discriminate.
      destruct decide as [Ea|]; [|discriminate]. injection H as <-. eapply TT_App; apply Iv; eassumption.
    + destruct decide as [Ev|]; [|discriminate]. destruct decide as [Eq|]; [|discriminate].
      constructor; [now apply Iv|now apply It|apply It; congruence].
Qed.
