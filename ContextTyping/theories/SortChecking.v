From ContextTyping Require Export CompletedChecking.
From ContextTyping Require Import IntegerChecking ListSeparation PublicResultTyping AgreementWitness NumericInputWorld.
From CoreLang Require Import StableListSort PackedComparisons PackedList IndexedList IntegerExpressions
  InstantiationProps Instantiation NatIteration Sugar.
From ContextTypeLanguage Require Import Syntax.
From Denotation Require Import Notation Context.
From ContextStore Require Import StoreInterface.
From ContextBasicDenotation Require Import TermEval.
From ContextBase Require Import BaseTactics.
Import StableListSort.StableListSort PackedComparisons.PackedComparisons.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Definition sort_client cmp pub priv := tapp (notifications cmp) (cons_slot pub (cons_slot priv nil_reader)).
Lemma sort_instantiate (σ : env) cmp p h : fv_value (notifications cmp) = ∅ ->
  msubst σ (sort_client cmp p h) = sort_client cmp (msubst σ p) (msubst σ h).
Proof.
  intro C. unfold sort_client. rewrite msubst_tapp,(msubst_fresh σ (notifications cmp))
    by (change (dom σ ∩ fv_value (notifications cmp) = ∅); rewrite C; set_solver). f_equal.
  pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
  - reflexivity.
  - intros x v r fresh fold IH. rewrite !fold. exact (f_equal (value_subst x v) IH).
Qed.
Definition sort_closed cmp := fv_value (notifications cmp) = ∅ /\ fv_value (ins cmp) = ∅ /\ fv_value cmp = ∅.
Definition sort_output le (r : atom -> Z) p h := vnat (result le (encode_nat (r p)) (encode_nat (r h))).
Lemma sort_world Γ cmp {C : OrderContract cmp} p h T :
  context_typing_wf ∅ Γ (sort_client cmp (vfvar p) (vfvar h)) T ->
  sort_closed cmp -> integer_env (ctx_erasure_under ∅ Γ) ->
  p ∈ dom (ctx_erasure_under ∅ Γ) -> h ∈ dom (ctx_erasure_under ∅ Γ) ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ -> forall s, (m : WorldT) s -> forall w,
  tm_eval_in_store s (sort_client cmp (vfvar p) (vfvar h)) w <-> w = sort_output order (read_integer s) p h.
Proof.
  intros wf [Cf [Ci Cc]] G P H. apply (lift_integer_rows Γ _ _ (fun r w => w = sort_output order r p h) wf G).
  intros σ r D closed local inputs w. rewrite sort_instantiate by assumption.
  rewrite (msubst_fvar_lookup_closed _ _ _ closed (inputs p P)),(msubst_fvar_lookup_closed _ _ _ closed (inputs h H)).
  exact (notifications_run cmp Ci Cc (encode_nat (r p)) (encode_nat (r h)) w).
Qed.
Lemma projected_sort_public Γ cmp {C : OrderContract cmp} p h X :
  let e := sort_client (by_payload cmp) (vfvar p) (vfvar h) in
  context_typing_wf ∅ Γ e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  sort_closed (by_payload cmp) -> integer_env (ctx_erasure_under ∅ Γ) ->
  p ∈ dom (ctx_erasure_under ∅ Γ) -> h ∈ dom (ctx_erasure_under ∅ Γ) -> p ∈ lvars_fv X -> completed_nat_agreement Γ e X.
Proof.
  intros e wf Cc G P H public. split; [exact wf|]. intros m W.
  pose proof (sort_world _ _ _ _ _ wf Cc G P H m W) as run. split.
  - intros s w member R. apply (proj1 (run s member w)) in R; subst w; eexists; reflexivity.
  - intros s t u v S T same U V. apply (proj1 (run s S u)) in U. apply (proj1 (run t T v)) in V.
    subst u v. unfold sort_output. rewrite !notify_projection,(read_integer_agrees s t _ same p public). reflexivity.
Qed.

Definition sort_refutation Γ cmp {C : OrderContract cmp} p h X s t :
  let e := sort_client cmp (vfvar p) (vfvar h) in
  context_typing_wf ∅ Γ e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  sort_closed cmp -> numeric_context Γ -> integer_env (ctx_erasure_under ∅ Γ) ->
  p ∈ dom (ctx_erasure_under ∅ Γ) -> h ∈ dom (ctx_erasure_under ∅ Γ) ->
  dom s = ctx_dom Γ -> dom t = ctx_dom Γ ->
  store_restrict (integer_store s) (lvars_fv X) = store_restrict (integer_store t) (lvars_fv X) ->
  sort_output order (read_integer (integer_store s)) p h <> sort_output order (read_integer (integer_store t)) p h ->
  agreement_witness Γ e X.
Proof.
  intros e wf Cc flat G P H Ds Dt same diff. set (m := numeric_world (ctx_dom Γ)).
  assert (W : m ⊨ ctx_denote_under ∅ Γ) by (apply numeric_context_admits; [exact flat|exact (proj1 wf)|reflexivity]).
  assert (member : forall row, dom row = ctx_dom Γ -> (m : WorldT) (integer_store row)).
  { intros row D. split; [unfold integer_store; now rewrite dom_fmap_L|apply integer_store_numeric]. }
  refine {| witness_world := m; witness_left := integer_store s; witness_right := integer_store t;
    witness_admissible := W; left_member := member s Ds; right_member := member t Dt;
    public_inputs_agree := same; observations_differ := diff |}.
  all: apply (sort_world _ _ _ _ _ wf Cc G P H m W); auto.
Defined.
Ltac sort_member := apply (bool_decide_unpack _); vm_compute; reflexivity.
#[export] Hint Extern 0 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTDot ?X (CTPersist _) =>
   lazymatch eval hnf in e with
   | tapp (notifications (by_payload ?cmp)) (cons_slot (vfvar ?p) (cons_slot (vfvar ?h) nil_reader)) =>
   let C := constr:(_ : OrderContract cmp) in
   apply verified_answer,CheckedCompletedLow,(@projected_sort_public G cmp C p h X);
   [integer_typing_wf|vm_compute; repeat split; reflexivity|numeric_environment|sort_member|sort_member|sort_member] end end) : typeclass_instances.
#[export] Hint Extern 1 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTDot ?X (CTPersist _) =>
   lazymatch eval hnf in e with
   | tapp (notifications ?cmp) (cons_slot (vfvar ?p) (cons_slot (vfvar ?h) nil_reader)) =>
   let C := constr:(_ : OrderContract cmp) in
   let rows := constr:(_ : IntegerProbe G X) in let W := fresh "validated" in
   assert (W : agreement_witness G e X) by
     (apply (@sort_refutation G cmp C p h X (@probe_integer_left G X rows) (@probe_integer_right G X rows));
      [integer_typing_wf|vm_compute; repeat split; reflexivity|repeat constructor|numeric_environment|sort_member|sort_member
      |vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate]);
   exact {| check_mode_status := Refuted; check_mode_evidence := fun F => ltac:(discriminate);
            check_mode_counterexample := fun _ => CounterexampleNI G e X W |} end end) : typeclass_instances.

#[export] Hint Extern 2 (ModeChecking TotalCorrectness ?G ?e ?T) =>
  (lazymatch eval hnf in e with tapp (notifications _) (cons_slot _ (cons_slot _ nil_reader)) =>
   apply (total_from_completed_counterexample G e T); reflexivity end) : typeclass_instances.
