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

From Stdlib Require Import List.
From CoreLang Require Import LocallyNamelessProps.
Import ListNotations PackedList.PackedList.

(** The input representation is a pair of packed columns. Its contract
    describes attachment independently of any comparator or consumer. *)
Definition columns a b := cons_slot a (cons_slot b nil_reader).
Definition column D v (f : (atom -> Z) -> nat) :=
  forall σ r, closed_env σ -> represents_integers D σ r -> msubst σ v = vnat (f r).
Lemma input_column D x : x ∈ D -> column D (vfvar x) (fun r => encode_nat (r x)).
Proof. intros X σ r C R. exact (msubst_fvar_lookup_closed σ x _ C (R x X)). Qed.
Lemma literal_column D n : column D (vnat n) (fun _ => n).
Proof. intros σ r C R. apply msubst_fresh; set_solver. Qed.
Definition attached D args (rows : (atom -> Z) -> list nat) :=
  forall σ r, closed_env σ -> represents_integers D σ r ->
    exists ps ids, msubst σ args = list_reader [list_code ps;ids] /\ rows r = attach ps ids.
Lemma instantiate_columns (σ : env) a b :
  msubst σ (columns a b) = columns (msubst σ a) (msubst σ b).
Proof.
  pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
  - reflexivity.
  - intros x v r fresh fold IH. rewrite !fold. exact (f_equal (value_subst x v) IH).
Qed.
Lemma attach_columns D a b f g : column D a f -> column D b g ->
  attached D (columns a b) (fun r => attach (items (f r)) (g r)).
Proof.
  intros F G σ r C R. exists (items (f r)), (g r).
  rewrite instantiate_columns, (F _ _ C R), (G _ _ C R), items_code. split; reflexivity.
Qed.

Definition list_result D e (contents : (atom -> Z) -> list nat) :=
  forall σ r, closed_env σ -> represents_integers D σ r ->
    runs_to (msubst σ e) (vnat (list_code (contents r))).
Lemma packed_column D a f : column D a f -> list_result D (tret a) (fun r => items (f r)).
Proof.
  intros F σ r C R. rewrite msubst_ret, (F _ _ C R), items_code. apply ret_runs_to; constructor.
Qed.
Definition sort_closed cmp := fv_value (sort_rows cmp) = ∅ /\ fv_value (ins cmp) = ∅ /\ fv_value cmp = ∅.
Lemma sorted_rows D cmp {C : OrderContract cmp} args rows :
  sort_closed cmp -> attached D args rows ->
  list_result D (tapp (sort_rows cmp) args) (fun r => sort order (rows r)).
Proof.
  intros [F [I K]] A σ r closed input.
  destruct (A σ r closed input) as [ps [ids [E ->]]].
  rewrite msubst_tapp, E, (msubst_fresh σ (sort_rows cmp)) by
    (change (dom σ ∩ fv_value (sort_rows cmp) = ∅); rewrite F; set_solver).
  exact (sort_run _ _ order_scope I K order_correct ps ids).
Qed.
Lemma project_list D e rows : list_result D e rows ->
  list_result D (tlete e (tapp payloads (vbvar 0))) (fun r => map tail0 (rows r)).
Proof.
  intros R σ r C A. rewrite msubst_lete, (msubst_fresh σ (tapp payloads (vbvar 0))) by
    (change (dom σ ∩ (∅ : aset) = ∅); set_solver).
  refine (let_runs_to _ _ _ _ _ (R _ _ C A) _).
  - exists ∅; intros x _. cbn [open_one open_tm_inst open_tm_atom_inst open_tm open_value].
    rewrite (open_rec_lc_value _ payload_scope). apply LC_app; [apply payload_scope|constructor].
  - cbn [open_tm open_value]. rewrite (open_rec_lc_value _ payload_scope). apply payload_run.
Qed.
Lemma return_list D e rows : list_result D e rows ->
  list_result D (tlete e (tret (vbvar 0))) rows.
Proof.
  intros R σ r C A. rewrite msubst_lete, (msubst_fresh σ (tret (vbvar 0))) by set_solver.
  eapply let_runs_to; [exists ∅; intros; repeat constructor|exact (R _ _ C A)|].
  apply ret_runs_to; constructor.
Qed.

Definition sort_client cmp pub priv :=
  tlete (tapp (sort_rows cmp) (columns pub priv)) (tapp payloads (vbvar 0)).
Lemma list_world Γ e rows T :
  context_typing_wf ∅ Γ e T -> integer_env (ctx_erasure_under ∅ Γ) ->
  list_result (dom (ctx_erasure_under ∅ Γ)) e rows ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ -> forall s, (m : WorldT) s -> forall w,
  tm_eval_in_store s e w <-> w = vnat (list_code (rows (read_integer s))).
Proof.
  intros wf G R. apply (lift_integer_rows Γ e T (fun r w => w = vnat (list_code (rows r))) wf G).
  intros σ r D closed local inputs. exact (R σ r closed inputs).
Qed.
Lemma list_public Γ e X rows :
  context_typing_wf ∅ Γ e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  integer_env (ctx_erasure_under ∅ Γ) -> list_result (dom (ctx_erasure_under ∅ Γ)) e rows ->
  (forall r t, (forall x, x ∈ lvars_fv X -> r x = t x) -> rows r = rows t) ->
  completed_nat_agreement Γ e X.
Proof.
  intros wf G R public. split; [exact wf|]. intros m W.
  pose proof (list_world _ _ _ _ wf G R m W) as run. split.
  - intros s w member U. apply (proj1 (run s member w)) in U; subst w; eexists; reflexivity.
  - intros s t u v S T same U V. apply (proj1 (run s S u)) in U. apply (proj1 (run t T v)) in V.
    rewrite U,V,(public _ _ (read_integer_agrees _ _ _ same)). reflexivity.
Qed.

Definition list_refutation Γ e X rows s t :
  context_typing_wf ∅ Γ e (CTDot X (CTPersist (CTOver TNat qual_top))) ->
  numeric_context Γ -> integer_env (ctx_erasure_under ∅ Γ) ->
  list_result (dom (ctx_erasure_under ∅ Γ)) e rows ->
  dom s = ctx_dom Γ -> dom t = ctx_dom Γ ->
  store_restrict (integer_store s) (lvars_fv X) = store_restrict (integer_store t) (lvars_fv X) ->
  vnat (list_code (rows (read_integer (integer_store s)))) <> vnat (list_code (rows (read_integer (integer_store t)))) ->
  agreement_witness Γ e X.
Proof.
  intros wf flat G R Ds Dt same diff. set (m := numeric_world (ctx_dom Γ)).
  assert (W : m ⊨ ctx_denote_under ∅ Γ) by (apply numeric_context_admits; [exact flat|exact (proj1 wf)|reflexivity]).
  assert (member : forall row, dom row = ctx_dom Γ -> (m : WorldT) (integer_store row)).
  { intros row D. split; [unfold integer_store; now rewrite dom_fmap_L|apply integer_store_numeric]. }
  refine {| witness_world := m; witness_left := integer_store s; witness_right := integer_store t;
    witness_admissible := W; left_member := member s Ds; right_member := member t Dt;
    public_inputs_agree := same; observations_differ := diff |}.
  all: apply (list_world _ _ _ _ wf G R m W); auto.
Defined.

Lemma projected_contents cmp {C : OrderContract cmp} xs :
  map tail0 (sort (@order _ (projected_order cmp)) xs) = sort order (map tail0 xs).
Proof. apply sorted_projection. Qed.

Ltac column_contract D a :=
  lazymatch eval hnf in a with
  | vfvar ?x => constr:(input_column D x ltac:(apply (bool_decide_unpack _); vm_compute; reflexivity))
  | vconst (cnat ?n) => constr:(literal_column D n)
  end.
Ltac attached_contract D args :=
  lazymatch args with
  | columns ?a ?b =>
    let p := column_contract D a in let h := column_contract D b in
    constr:(attach_columns D a b _ _ p h)
  end.
Ltac list_contract D e :=
  lazymatch eval hnf in e with
  | tret ?a => let P := column_contract D a in constr:(packed_column D a _ P)
  | tapp (sort_rows ?cmp) ?args =>
    let A := attached_contract D args in let C := constr:(_ : OrderContract cmp) in
    constr:(@sorted_rows D cmp C args _ ltac:(vm_compute; repeat split; reflexivity) A)
  | tlete ?a (tapp payloads (vbvar 0)) =>
    let R := list_contract D a in constr:(project_list D a _ R)
  | tlete ?a (tret (vbvar 0)) =>
    let R := list_contract D a in constr:(return_list D a _ R)
  end.
Ltac public_contents :=
  let left := fresh "left_row" in let right := fresh "right_row" in let agree := fresh "agree" in
  intros left right agree; cbv beta;
  repeat rewrite projected_contents; repeat rewrite attach_projection;
  repeat match goal with |- context [left ?x] =>
    rewrite (agree x ltac:(apply (bool_decide_unpack _); vm_compute; reflexivity)) end;
  reflexivity.
Ltac check_lists G e X :=
  let D := constr:(dom (ctx_erasure_under ∅ G)) in
  let R := list_contract D e in
  lazymatch type of R with list_result _ _ ?rows =>
    first [apply verified_answer,CheckedCompletedLow,(list_public G e X rows);
           [integer_typing_wf|numeric_environment|exact R|public_contents]
    |let probe := constr:(_ : IntegerProbe G X) in let W := fresh "validated" in
     assert (W : agreement_witness G e X) by
       (apply (list_refutation G e X rows (@probe_integer_left G X probe) (@probe_integer_right G X probe));
        [integer_typing_wf|repeat constructor|numeric_environment|exact R
        |vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate]);
     exact {| check_mode_status := Refuted; check_mode_evidence := fun F => ltac:(discriminate);
              check_mode_counterexample := fun _ => CounterexampleNI G e X W |}]
  end.
#[export] Hint Extern 1 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTDot ?X (CTPersist _) => check_lists G e X end) : typeclass_instances.
#[export] Hint Extern 2 (ModeChecking TotalCorrectness ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTDot ?X (CTPersist _) =>
    let R := list_contract (dom (ctx_erasure_under ∅ G)) e in
    apply (total_from_completed_counterexample G e T); reflexivity end) : typeclass_instances.
