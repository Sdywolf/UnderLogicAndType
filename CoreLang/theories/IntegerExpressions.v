From CoreLang Require Import Syntax Sugar Instantiation LocallyNamelessProps IntegerOperations NatIteration InstantiationProps LocallyNamelessExtra ErasedInference BasicTypingProps.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith Lia.

(** An ANF view of ordinary CoreLang terms. Integer variables denote signed
    values using the same encoding as the operational arithmetic library. *)
Inductive int_operand := IVar (x : atom) | ILit (z : Z).
Inductive int_expr :=
| IReturn (a : int_operand)
| IAdd (a b : int_operand)
| IIfLess (a b : int_operand) (yes no : int_expr)
| ILet (x : atom) (rhs body : int_expr).

Definition int_value z := vnat (encode_nat (z : Z)).
Definition operand_term a := match a with IVar x => vfvar x | ILit z => int_value z end.
Fixpoint integer_term p :=
  match p with
  | IReturn a => tret (operand_term a)
  | IAdd a b => add_integer (operand_term a) (operand_term b)
  | IIfLess a b yes no => if_term (less_integer (operand_term a) (operand_term b))
      (integer_term yes) (integer_term no)
  | ILet x rhs body => tlete (integer_term rhs) (close_tm x 0 (integer_term body))
  end.

Definition operand_denote (ρ : atom -> Z) a := match a with IVar x => ρ x | ILit z => z end.
Definition bind_integer (ρ : atom -> Z) x z y := if decide (y = x) then z else ρ y.
Fixpoint integer_denote ρ p : Z :=
  match p with
  | IReturn a => operand_denote ρ a
  | IAdd a b => (operand_denote ρ a + operand_denote ρ b)%Z
  | IIfLess a b yes no => if Z.ltb (operand_denote ρ a) (operand_denote ρ b)
      then integer_denote ρ yes else integer_denote ρ no
  | ILet x rhs body => integer_denote (bind_integer ρ x (integer_denote ρ rhs)) body
  end.

(** The operators are syntax templates. Substitution traverses their fixed
    binders and changes only the supplied values or branches. *)
Local Ltac template_subst :=
  match goal with |- context [msubst ?s _] =>
    pattern s; match goal with |- ?P s =>
      refine (fin_maps.map_fold_ind P _ _ s) end end;
  cbv beta; unfold msubst;
  [reflexivity | intros x v s Hfresh Hfold IH; rewrite !Hfold; exact (f_equal (fun e : tm => tm_subst x v e) IH)].

Lemma instantiate_add_integer (σ : env) a b :
  msubst σ (add_integer a b) = add_integer (msubst σ a) (msubst σ b).
Proof. template_subst. Qed.
Lemma instantiate_less_integer (σ : env) a b :
  msubst σ (less_integer a b) = less_integer (msubst σ a) (msubst σ b).
Proof. template_subst. Qed.
Lemma instantiate_natural_integer (σ : env) a :
  msubst σ (natural_integer a) = natural_integer (msubst σ a).
Proof. template_subst. Qed.
Lemma instantiate_if_term (σ : env) g t f :
  msubst σ (if_term g t f) = if_term (msubst σ g) (msubst σ t) (msubst σ f).
Proof. template_subst. Qed.

Definition operand_bound D a : Prop := match a with IVar x => x ∈ (D : gset atom) | ILit _ => True end.
Fixpoint integer_scoped (D : gset atom) p : Prop :=
  match p with
  | IReturn a => operand_bound D a
  | IAdd a b => operand_bound D a /\ operand_bound D b
  | IIfLess a b yes no => operand_bound D a /\ operand_bound D b /\
      integer_scoped D yes /\ integer_scoped D no
  | ILet x rhs body => x ∉ D /\ integer_scoped D rhs /\ integer_scoped ({[x]} ∪ D) body /\
      lc_tm (integer_term body) /\ lc_tm (integer_term (ILet x rhs body))
  end.

Definition represents_integers D (σ : env) (ρ : atom -> Z) :=
  forall x, x ∈ (D : gset atom) -> σ !! x = Some (int_value (ρ x)).
Lemma instantiate_operand D σ ρ a : closed_env σ -> represents_integers D σ ρ ->
  operand_bound D a -> msubst σ (operand_term a) = int_value (operand_denote ρ a).
Proof.
  intros HC Hrow Ha. destruct a as [x|z]; cbn [operand_term operand_denote].
  - apply msubst_fvar_lookup_closed; auto.
  - apply msubst_fresh. change (dom σ ∩ ∅ = ∅); set_solver.
Qed.

Theorem integer_term_runs D p σ ρ :
  integer_scoped D p -> dom σ ⊆ D -> closed_env σ -> lc_env σ ->
  represents_integers D σ ρ ->
  runs_to (msubst σ (integer_term p)) (int_value (integer_denote ρ p)).
Proof.
  induction p as [a|a b|a b yes IHyes no IHno|x rhs IHrhs body IHbody] in D,σ,ρ |- *;
    intros HS Hdom HC HL Hrow; cbn [integer_scoped] in HS; cbn [integer_term integer_denote].
  - rewrite msubst_ret, (instantiate_operand D σ ρ) by assumption. apply ret_runs_to, LC_const.
  - destruct HS as [Ha Hb]. rewrite instantiate_add_integer, !(instantiate_operand D σ ρ) by assumption.
    apply add_integer_run.
  - destruct HS as [Ha [Hb [Hy Hn]]].
    rewrite instantiate_if_term, instantiate_less_integer, !(instantiate_operand D σ ρ) by assumption.
    pose proof (if_term_runs _ _ _ _ _ _ (less_integer_run (operand_denote ρ a) (operand_denote ρ b))
      (IHyes D σ ρ Hy Hdom HC HL Hrow) (IHno D σ ρ Hn Hdom HC HL Hrow)) as E.
    destruct (Z.ltb (operand_denote ρ a) (operand_denote ρ b)); exact E.
  - destruct HS as [Hx [Hr [Hb [Hlc Hlet]]]]. set (z := integer_denote ρ rhs).
    pose proof (msubst_lc σ _ HL Hlet) as L.
    change (lc_tm (msubst σ (tlete (integer_term rhs) (close_tm x 0 (integer_term body))))) in L.
    rewrite msubst_lete in L |- *. apply lc_lete_iff_body in L as [_ LB].
    apply let_runs_to with (u := int_value z); [exact LB|now apply (IHrhs D σ ρ)|].
    rewrite <- (msubst_intro_open_tm _ 0 (int_value z) x σ).
    2-6: first [exact HC|reflexivity|apply LC_const|exact HL|
      pose proof (close_rm_fv_tm x 0 (integer_term body)); set_solver].
    rewrite open_close_var_tm by exact Hlc. eapply IHbody with (D := {[x]} ∪ D); [exact Hb| | | |].
    + rewrite (dom_insert_L σ x (int_value z)); set_solver.
    + apply map_Forall_insert_2; [reflexivity|exact HC].
    + apply map_Forall_insert_2; [apply LC_const|exact HL].
    + intros y Hy. unfold bind_integer. case_decide as E.
      * subst. apply lookup_insert_eq.
      * rewrite (lookup_insert_ne σ x y (int_value z)) by congruence. apply Hrow; set_solver.
Qed.

Definition signed_of_nat n := default 0%Z (decode_nat n : option Z).
Lemma int_value_of_nat n : int_value (signed_of_nat n) = vnat n.
Proof.
  unfold int_value, signed_of_nat, encode_nat, decode_nat.
  remember (Pos.of_nat (S n)) as p eqn:E.
  assert (N : Pos.to_nat p = S n) by (rewrite E, Nat2Pos.id; lia).
  assert (K : encode (default 0%Z (decode p : option Z)) = p) by (destruct p; reflexivity).
  rewrite K, N. reflexivity.
Qed.
