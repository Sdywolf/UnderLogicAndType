From CoreLang Require Import Syntax Sugar Instantiation InstantiationProps LocallyNamelessProps OperationalProps.
From ContextBasicDenotation Require Import TermEval TermSyntax.
From ContextBase Require Import BaseTactics.

(** Values may contain free input names. A successful evaluation selects
    only deterministic redexes and keeps the resulting value symbolic. *)
Fixpoint symbolic_result (fuel : nat) (e : tm) : option value :=
  match fuel with
  | O => None
  | S n =>
    match e with
    | tret v => Some v
    | tlete a body =>
      match symbolic_result n a with
      | Some v => symbolic_result n (open_tm 0 v body)
      | None => None
      end
    | tapp (vlam _ body) arg => symbolic_result n (open_tm 0 arg body)
    | tmatch (vconst (cbool b)) l r => symbolic_result n (if b then l else r)
    | _ => None
    end
  end.

Local Lemma symbolic_open σ e x :
  closed_env σ -> lc_env σ -> lc_value x ->
  msubst σ (open_tm 0 x e) = open_tm 0 (msubst σ x) (msubst σ e).
Proof. apply (msubst_open e 0 x σ). Qed.

Lemma symbolic_result_exact fuel e v : symbolic_result fuel e = Some v ->
  lc_tm e -> lc_value v /\ forall σ : env, closed_env σ -> lc_env σ ->
    forall w, steps (msubst σ e) (tret w) <-> w = msubst σ v.
Proof.
  induction fuel as [|n IH] in e,v |- *; [discriminate|].
  destruct e as [x|a body|op x|fn arg|flag p q]; cbn [symbolic_result].
  - intros Ev He. injection Ev as <-. apply lc_ret_iff_value in He. split; [exact He|].
    intros σ HC HL w. rewrite msubst_ret. split.
    + intro run. apply value_steps_self in run. now injection run.
    + intros ->. apply value_reduction_any_ctx, msubst_lc; assumption.
  - destruct (symbolic_result n a) as [x|] eqn:E; [|discriminate].
    intros Eb He. destruct (proj1 (lc_lete_iff_body _ _) He) as [Ha Hb].
    destruct (IH a x E Ha) as [Hx first].
    destruct (IH _ v Eb (body_open_tm _ _ Hb Hx)) as [Hv last]. split; [exact Hv|].
    intros σ HC HL w. pose proof (msubst_lc σ (tlete a body) HL He) as Hlet.
    rewrite msubst_lete in Hlet |- *. apply lc_lete_iff_body in Hlet as [_ Hbody].
    rewrite reduction_lete_iff by exact Hbody. split.
    + intros [y [Hy Hw]]. apply (first σ HC HL) in Hy. subst y.
      apply (proj1 (last σ HC HL w)). rewrite symbolic_open by assumption. exact Hw.
    + intro Hw. exists (msubst σ x). split; [apply (first σ HC HL); reflexivity|].
      pose proof (proj2 (last σ HC HL w) Hw) as R. rewrite symbolic_open in R by assumption. exact R.
  - discriminate.
  - destruct fn as [c|i|x|T body|T fn]; try discriminate.
    intros E He. destruct (proj1 (lc_app_iff_values _ _) He) as [Hf Harg].
    apply lc_lam_iff_body in Hf. destruct (IH _ v E (body_open_tm _ _ Hf Harg)) as [Hv call].
    split; [exact Hv|]. intros σ HC HL w.
    pose proof (msubst_lc σ (tapp (vlam T body) arg) HL He) as Happ.
    rewrite msubst_tapp, msubst_vlam in Happ |- *. apply lc_app_iff_values in Happ as [Hfn Ha].
    apply lc_lam_iff_body in Hfn. rewrite reduction_beta_iff by assumption.
    specialize (call σ HC HL w). rewrite symbolic_open in call by assumption. exact call.
  - destruct flag as [c|i|x|T body|T fn]; try discriminate. destruct c as [|b|i]; try discriminate.
    intros E He. destruct (proj1 (lc_match_iff_parts _ _ _) He) as [_ [Hp Hq]].
    destruct b; [specialize (IH p v E Hp)|specialize (IH q v E Hq)];
      destruct IH as [Hv rest]; split; try exact Hv; intros σ HC HL w;
      rewrite msubst_tmatch; rewrite (msubst_fresh σ (vconst _)) by (cbn [fv_value]; set_solver).
    + rewrite reduction_match_true_iff; [apply rest; assumption|apply msubst_lc; assumption|apply msubst_lc; assumption].
    + rewrite reduction_match_false_iff; [apply rest; assumption|apply msubst_lc; assumption|apply msubst_lc; assumption].
Qed.


Lemma symbolic_input_result fuel e x s u :
  symbolic_result fuel e = Some (vfvar x) -> lc_tm e ->
  closed_env s -> lc_env s -> s !! x = Some u ->
  forall w, tm_eval_in_store s e w <-> w = u.
Proof.
  intros E Hlc HC HL Hx w. unfold tm_eval_in_store.
  rewrite expr_eval_in_store_no_bvars_iff by
    (first [apply lc_lstore_lift_free | now rewrite lstore_free_part_lift_free]).
  rewrite lstore_free_part_lift_free, subst_map_tm_eq_msubst.
  rewrite (proj2 (symbolic_result_exact _ _ _ E Hlc) s HC HL w),
    (msubst_fvar_lookup_closed _ _ _ HC Hx). reflexivity.
Qed.
