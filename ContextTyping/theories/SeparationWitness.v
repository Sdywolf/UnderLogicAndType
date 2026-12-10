From ContextTyping Require Import NumericInputWorld ProbeInputs.
From CoreLang Require Import BranchSteps InstantiationProps.
From Denotation Require Import Notation Context ResultSeparation.
From ContextAlgebra Require Import ResultSeparation.
From ContextBasicDenotation Require Import TermEval.
From ContextBase Require Import BaseTactics.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Record separation_witness Γ e (X : lvset) := {
  separation_world : WfWorldT;
  missing_at : gmap atom value;
  reached_at : gmap atom value;
  original_observation : value;
  unmatched_observation : value;
  separation_admissible : separation_world ⊨ ctx_denote_under ∅ Γ;
  missing_member : (separation_world : WorldT) missing_at;
  reaching_member : (separation_world : WorldT) reached_at;
  fixed_other_inputs : store_restrict missing_at (ctx_dom Γ ∖ lvars_fv X) =
                       store_restrict reached_at (ctx_dom Γ ∖ lvars_fv X);
  missing_key_completes : tm_eval_in_store missing_at e original_observation;
  other_key_reaches : tm_eval_in_store reached_at e unmatched_observation;
  no_matching_run : forall s, (separation_world : WorldT) s ->
    store_restrict s (lvars_fv X) = store_restrict missing_at (lvars_fv X) ->
    ~ tm_eval_in_store s e unmatched_observation
}.

Lemma separation_witness_sound Γ e X (W : separation_witness Γ e X) :
  exists m : WfWorldT, m ⊨ ctx_denote_under ∅ Γ /\ ~ completed_result_separation m (lvars_fv X) e.
Proof.
  destruct W as [m s t u v Hctx Hs Ht same Eu Ev exclude]. exists m. split; [exact Hctx|].
  eapply unmatched_result_refutes with
    (a := store_restrict s (lvars_fv X)) (b := store_restrict t (lvars_fv X)) (x := u) (y := v).
  - exists s; auto.
  - exists t; auto.
  - intros [r [Hr [Hkey Hrun]]]. exact (exclude r Hr Hkey Hrun).
Qed.

Definition paired_world (s t : gmap atom value) (E : dom s = dom t) : WfWorldT.
Proof.
  refine (exist _ {| worldA_dom := dom s; worldA_stores := fun r => r = s \/ r = t |} _).
  split.
  - exists s. left; reflexivity.
  - intros r [-> | ->]; [reflexivity|exact (eq_sym E)].
Defined.

Definition varied_row (D : aset) (x : atom) (n : nat) : gmap atom value :=
  <[x := vconst (cnat n)]> (zero_inputs D).
Lemma varied_dom D x n : x ∈ D -> dom (varied_row D x n) = D.
Proof. intro Hx. unfold varied_row. rewrite dom_insert_L, zero_inputs_dom. set_solver. Qed.
Lemma varied_numeric D x n : numeric_store (varied_row D x n).
Proof. apply numeric_store_insert, zero_inputs_numeric. Qed.
Lemma varied_keys_differ D X x a b : x ∈ X -> a <> b ->
  store_restrict (varied_row D x a) X <> store_restrict (varied_row D x b) X.
Proof.
  intros Hx Hd E. apply (f_equal (fun s : gmap atom value => s !! x)) in E.
  rewrite !storeA_restrict_lookup in E. destruct decide; [|contradiction].
  unfold varied_row in E. rewrite !lookup_insert_eq in E. congruence.
Qed.

Lemma instanced_steps s e v : numeric_store s ->
  (tm_eval_in_store s e v <-> steps (msubst s e) (tret v)).
Proof.
  intros Hs. destruct (numeric_store_closed _ Hs) as [HC HL]. unfold tm_eval_in_store.
  rewrite expr_eval_in_store_no_bvars_iff by
    (first [apply lc_lstore_lift_free | now rewrite lstore_free_part_lift_free]).
  rewrite lstore_free_part_lift_free, subst_map_tm_eq_msubst. reflexivity.
Qed.

(** Only the input codes and the two schedules are hints. The proposed
    observation is read from the reaching execution. Its absence from the
    other fiber must be proved by exhausting the possible small steps. *)
Record schedule_hint := { varied_input : atom; missing_code : nat; reaching_code : nat;
  missing_schedule : list bool; reaching_schedule : list bool }.

Definition hint_on_key X a b left right : option schedule_hint :=
  match elements (lvars_fv X) with
  | [x] => Some {| varied_input := x; missing_code := a; reaching_code := b;
                    missing_schedule := left; reaching_schedule := right |}
  | _ => None
  end.

Definition validate_missing (fuel : nat) Γ e X (hint : schedule_hint) :
  probe_context Γ -> basic_ctx ∅ Γ -> lc_tm e -> option (separation_witness Γ e X).
Proof.
  intros flat wf He. destruct hint as [x a b left right].
  set (D := ctx_dom Γ). destruct (decide (x ∈ D)) as [Hx|]; [|exact None].
  destruct (decide (x ∈ lvars_fv X)) as [Hkey|]; [|exact None].
  destruct (decide (a = b)) as [|Hd]; [exact None|].
  set (s := varied_row D x a). set (t := varied_row D x b).
  destruct (replay_schedule fuel left (msubst s e)) as [u|] eqn:Eu; [|exact None].
  destruct (replay_schedule fuel right (msubst t e)) as [v|] eqn:Ev; [|exact None].
  destruct (excludes_result fuel (msubst s e) v) eqn:Eno; [|exact None].
  assert (Ds : dom s = D) by (apply varied_dom; exact Hx).
  assert (Dt : dom t = D) by (apply varied_dom; exact Hx).
  pose (m := paired_world s t (eq_trans Ds (eq_sym Dt))).
  apply Some. refine {| separation_world := m; missing_at := s; reached_at := t;
    original_observation := u; unmatched_observation := v |}.
  - apply (probe_context_admits Γ flat ∅ m x); [| |now rewrite dom_empty_L|].
    + intros r [-> | ->]; apply varied_numeric.
    + intros p q [-> | ->] [-> | ->] y Hne; try reflexivity;
        unfold s,t,varied_row; rewrite !lookup_insert_ne by congruence; reflexivity.
    + change (D ⊆ dom s). rewrite Ds. reflexivity.
  - left; reflexivity.
  - right; reflexivity.
  - transitivity (store_restrict (zero_inputs D) (ctx_dom Γ ∖ lvars_fv X));
      [|symmetry]; apply storeA_restrict_insert_notin; set_solver.
  - apply instanced_steps; [apply varied_numeric|]. eapply replay_schedule_sound; [|exact Eu].
    apply msubst_lc; [apply (proj2 (numeric_store_closed _ (varied_numeric _ _ _)))|exact He].
  - apply instanced_steps; [apply varied_numeric|]. eapply replay_schedule_sound; [|exact Ev].
    apply msubst_lc; [apply (proj2 (numeric_store_closed _ (varied_numeric _ _ _)))|exact He].
  - intros r [-> | ->] E R.
    + apply (excludes_result_sound _ _ _ Eno). apply instanced_steps; [apply varied_numeric|exact R].
    + apply (varied_keys_differ D (lvars_fv X) x a b Hkey Hd). symmetry; exact E.
Defined.

Theorem witness_refutes_total_separation Γ e X (W : separation_witness Γ e X) :
  exists m : WfWorldT, m ⊨ ctx_denote_under ∅ Γ /\ ~ total_result_separation m (lvars_fv X) e.
Proof.
  destruct (separation_witness_sound _ _ _ W) as [m [Hctx bad]].
  exists m. split; [exact Hctx|]. intro total. apply total_separation_iff in total. tauto.
Qed.
