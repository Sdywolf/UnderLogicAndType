From ContextTyping Require Import NumericInputWorld SymbolicResults PublicResultTyping.
From Denotation Require Import Context Notation.
From CoreLang Require Import InstantiationProps.
From ContextBase Require Import BaseTactics.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Record agreement_witness (Γ : ctx) (e : tm) (X : lvset) := {
  witness_world : WfWorldT;
  witness_left : gmap atom value;
  witness_right : gmap atom value;
  left_observation : value;
  right_observation : value;
  witness_admissible : witness_world ⊨ ctx_denote_under ∅ Γ;
  left_member : (witness_world : WorldT) witness_left;
  right_member : (witness_world : WorldT) witness_right;
  public_inputs_agree : store_restrict witness_left (lvars_fv X) =
                        store_restrict witness_right (lvars_fv X);
  left_completes : tm_eval_in_store witness_left e left_observation;
  right_completes : tm_eval_in_store witness_right e right_observation;
  observations_differ : left_observation <> right_observation
}.

Theorem agreement_witness_sound Γ e X : agreement_witness Γ e X -> ~ completed_nat_agreement Γ e X.
Proof.
  intros [m s t u v Hctx Hs Ht E Hu Hv Hne] [_ H]. exact (Hne (proj2 (H m Hctx) s t u v Hs Ht E Hu Hv)).
Qed.

(** The symbolic result names the differing column. The witness therefore
    needs neither input search nor an evaluator that guesses executions. *)
Definition symbolic_agreement_witness fuel Γ e X x :
  numeric_context Γ -> basic_ctx ∅ Γ -> lc_tm e -> symbolic_result fuel e = Some (vfvar x) ->
  x ∈ ctx_dom Γ -> x ∉ lvars_fv X -> agreement_witness Γ e X.
Proof.
  intros flat wf Hlc E Hx secret.
  set (D := ctx_dom Γ). set (s := zero_inputs D).
  set (t := <[x := vconst (cnat 1)]> s : gmap atom value).
  assert (Hs : numeric_store s) by apply zero_inputs_numeric.
  assert (Ht : numeric_store t) by (apply numeric_store_insert; exact Hs).
  refine {| witness_world := numeric_world D; witness_left := s; witness_right := t;
            left_observation := vconst (cnat 0); right_observation := vconst (cnat 1) |}.
  - apply numeric_context_admits; [exact flat|now rewrite dom_empty_L|reflexivity].
  - split; [apply zero_inputs_dom | exact Hs].
  - split; [unfold t; rewrite dom_insert_L; unfold s; rewrite zero_inputs_dom; set_solver|exact Ht].
  - symmetry. apply storeA_restrict_insert_notin. exact secret.
  - destruct (numeric_store_closed _ Hs) as [HC HL].
    assert (Hz : s !! x = Some (vconst (cnat 0))).
    { unfold s, zero_inputs. apply lookup_gset_to_gmap_Some. auto. }
    exact (proj2 (symbolic_input_result fuel e x s _ E Hlc HC HL Hz _) eq_refl).
  - destruct (numeric_store_closed _ Ht) as [HC HL].
    assert (Ho : t !! x = Some (vconst (cnat 1))) by (unfold t; apply lookup_insert_eq).
    exact (proj2 (symbolic_input_result fuel e x t (vconst (cnat 1)) E Hlc HC HL
      Ho _) eq_refl).
  - discriminate.
Defined.

(** Replay a completed deterministic execution at an indicated input.
    The certificate reconstructs reductions of the original program after
    closing substitution. A timeout supplies no negative evidence. *)
Definition replay_nat fuel (s : gmap atom value) e : option nat :=
  match symbolic_result fuel (msubst s e) with
  | Some (vconst (cnat n)) => Some n
  | _ => None
  end.

Lemma replay_nat_exact fuel s e n : numeric_store s -> lc_tm e ->
  replay_nat fuel s e = Some n -> forall w, tm_eval_in_store s e w <-> w = vconst (cnat n).
Proof.
  intros Hs He. destruct (numeric_store_closed _ Hs) as [HC HL]. unfold replay_nat.
  destruct (symbolic_result fuel (msubst s e)) as [[[|b|k]|x|i|T b|T f]|] eqn:E; try discriminate.
  intro En; injection En as <-. intro w. unfold tm_eval_in_store.
  rewrite expr_eval_in_store_no_bvars_iff by
    (first [apply lc_lstore_lift_free | now rewrite lstore_free_part_lift_free]).
  rewrite lstore_free_part_lift_free, subst_map_tm_eq_msubst.
  pose proof (proj2 (symbolic_result_exact _ _ _ E (msubst_lc _ _ HL He))
    (∅ : env) (map_Forall_empty _) (map_Forall_empty _) w) as run.
  rewrite !msubst_empty in run. exact run.
Qed.

Lemma replay_nat_sound fuel s e n : numeric_store s -> lc_tm e ->
  replay_nat fuel s e = Some n -> tm_eval_in_store s e (vconst (cnat n)).
Proof. intros Hs He E. exact (proj2 (replay_nat_exact _ _ _ _ Hs He E _) eq_refl). Qed.

Definition replay_agreement_witness (fuel : nat) Γ e X x :
  numeric_context Γ -> basic_ctx ∅ Γ -> lc_tm e ->
  x ∈ ctx_dom Γ -> x ∉ lvars_fv X -> option (agreement_witness Γ e X).
Proof.
  intros flat wf He Hx Hsecret. set (D := ctx_dom Γ). set (s := zero_inputs D).
  set (t := <[x := vconst (cnat 1)]> s : gmap atom value).
  destruct (replay_nat fuel s e) as [u|] eqn:Eu; [|exact None].
  destruct (replay_nat fuel t e) as [v|] eqn:Ev; [|exact None].
  destruct (decide (u = v)) as [|different]; [exact None|].
  assert (Hs : numeric_store s) by apply zero_inputs_numeric.
  assert (Ht : numeric_store t) by (apply numeric_store_insert; exact Hs).
  apply Some. refine {| witness_world := numeric_world D; witness_left := s; witness_right := t;
    left_observation := vconst (cnat u); right_observation := vconst (cnat v);
    left_completes := replay_nat_sound _ _ _ _ Hs He Eu;
    right_completes := replay_nat_sound _ _ _ _ Ht He Ev |}.
  - apply numeric_context_admits; [exact flat|now rewrite dom_empty_L|reflexivity].
  - split; [apply zero_inputs_dom|exact Hs].
  - split; [unfold t; rewrite dom_insert_L; unfold s; rewrite zero_inputs_dom; set_solver|exact Ht].
  - symmetry. apply storeA_restrict_insert_notin. exact Hsecret.
  - congruence.
Defined.
