From ContextTyping Require Export IntegerChecking.
From ContextTyping Require Import CompletedChecking PublicResultTyping.
From CoreLang Require Import RegisterIteration InstantiationProps ErasedInference BasicTypingProps.
From ContextTypeLanguage Require Import Syntax.
From Denotation Require Import Notation Context.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith List Lia.
Import ListNotations RegisterIteration.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

(** Lower bounds are optional. The annotation also fixes the shape of the
    accumulator. Neither preservation nor the security conclusion is assumed. *)
Fixpoint within (bounds : list (option Z)) (values : list Z) : Prop :=
  match bounds,values with
  | [],[] => True
  | b::bs,v::vs => (match b with None => True | Some low => (low <= v)%Z end) /\ within bs vs
  | _,_ => False end.
Definition register_vc bounds es := forall xs h k, within bounds xs ->
  within bounds (transition es h xs) /\ transition es h xs = transition es k xs.
Class RegisterBounds (es : list expression) (init : list Z) := register_bounds : list (option Z).

Lemma register_induction bounds es init n : within bounds init -> register_vc bounds es ->
  forall h k, within bounds (final_registers es init n h) /\ final_registers es init n h = final_registers es init n k.
Proof.
  intros seed step h k. induction n as [|n [valid agree]]; [split; auto; reflexivity|].
  change (within bounds (transition es h (final_registers es init n h)) /\
    transition es h (final_registers es init n h) = transition es k (final_registers es init n k)).
  rewrite <- agree. apply step, valid.
Qed.

Lemma register_world Γ es init n hi key X :
  context_typing_wf ∅ Γ (loop es init n (vfvar hi) (vfvar key)) (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  let D := dom (ctx_erasure_under ∅ Γ) in
  integer_env (ctx_erasure_under ∅ Γ) -> hi ∈ D -> key ∈ D ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ -> forall s, (m : WorldT) s -> forall w,
    tm_eval_in_store s (loop es init n (vfvar hi) (vfvar key)) w <->
    w = int_value (nth (encode_nat (read_integer s key)) (final_registers es init n (read_integer s hi)) 0%Z).
Proof.
  intros wf D env_ok Hhi Hkey. eapply (lift_integer_rows Γ _ _
    (fun r w => w = int_value (nth (encode_nat (r key)) (final_registers es init n (r hi)) 0%Z)) wf env_ok).
  intros σ r dom_ok closed local row w. rewrite instantiate_loop,
    (msubst_fvar_lookup_closed _ _ _ closed (row hi Hhi)), (msubst_fvar_lookup_closed _ _ _ closed (row key Hkey)).
  apply loop_run.
Qed.
Theorem check_register_agreement Γ es init n hi key X bounds :
  context_typing_wf ∅ Γ (loop es init n (vfvar hi) (vfvar key)) (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  let D := dom (ctx_erasure_under ∅ Γ) in integer_env (ctx_erasure_under ∅ Γ) ->
  hi ∈ D -> key ∈ D -> key ∈ lvars_fv X -> within bounds init -> register_vc bounds es ->
  completed_nat_agreement Γ (loop es init n (vfvar hi) (vfvar key)) X.
Proof.
  intros wf D env_ok Hhi Hkey public seed step. split; [exact wf|]. intros m world.
  pose proof (register_world _ _ _ _ _ _ _ wf env_ok Hhi Hkey m world) as run.
  split.
  - intros s w member R. apply (run s member) in R. subst w. eexists; reflexivity.
  - intros s t u v L R same U V. apply (run s L) in U. apply (run t R) in V. subst u v.
    rewrite (read_integer_agrees s t _ same key public).
    now rewrite (proj2 (register_induction _ _ _ n seed step (read_integer s hi) (read_integer t hi))).
Qed.

Ltac register_cases bounds xs valid :=
  lazymatch bounds with
  | [] => destruct xs; [idtac|exfalso; exact valid]
  | _ :: ?bs => let x := fresh "reg" in let tail := fresh "tail" in
      destruct xs as [|x tail]; [exfalso; exact valid|];
      let bound := fresh "bound" in destruct valid as [bound valid]; register_cases bs tail valid
  end.
Ltac solve_register_vc bounds es :=
  let xs := fresh "xs" in let h := fresh "h" in let k := fresh "k" in let valid := fresh "valid" in
  let annotation := eval vm_compute in bounds in let code := eval vm_compute in es in
  change (register_vc annotation code); unfold register_vc; intros xs h k valid;
  register_cases annotation xs valid;
  cbn [transition map meaning nth within] in *;
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end;
  repeat split; try reflexivity; lia.
#[export] Hint Extern 0 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTDot ?X _ =>
   let code := open_constr:(_ : list expression) in let seed := open_constr:(_ : list Z) in
   let n := open_constr:(_ : nat) in let h := open_constr:(_ : atom) in let k := open_constr:(_ : atom) in
   unify e (loop code seed n (vfvar h) (vfvar k));
   let bounds := constr:(_ : RegisterBounds code seed) in
   refine (verified_answer CompletedExecutions G e T (CheckedCompletedLow G e X _)); apply (check_register_agreement _ _ _ _ _ _ _ bounds);
   [integer_typing_wf | apply map_Forall_to_list; vm_compute; repeat constructor
   |apply (bool_decide_unpack _); vm_compute; reflexivity |apply (bool_decide_unpack _); vm_compute; reflexivity
   |apply (bool_decide_unpack _); vm_compute; reflexivity | vm_compute; repeat split; discriminate
   |solve_register_vc bounds code] end) : typeclass_instances.
