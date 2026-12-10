From ContextTyping Require Import ObservationContexts ObservationTyping LowContextType.
From Denotation Require Import Context TypeEquivCore Notation.
From ContextBasicDenotation Require Import StoreTyping.
From ContextBase Require Import BaseTactics.
From CoreLang Require Import Instantiation InstantiationProps.
Local Remove Hints store_lookup store_insert store_union store_singleton store_empty : typeclass_instances.

Definition numeric_store (s : gmap atom value) :=
  forall x v, s !! x = Some v -> exists n, v = vconst (cnat n).
Definition zero_inputs (D : aset) : gmap atom value := gset_to_gmap (vconst (cnat 0)) D.

Lemma zero_inputs_dom D : dom (zero_inputs D) = D.
Proof. unfold zero_inputs. apply dom_gset_to_gmap. Qed.
Lemma zero_inputs_numeric D : numeric_store (zero_inputs D).
Proof. intros x v H. apply lookup_gset_to_gmap_Some in H. exists 0. intuition congruence. Qed.
Lemma numeric_store_insert (s : gmap atom value) x n : numeric_store s -> numeric_store (<[x := vconst (cnat n)]> s).
Proof.
  intros H y v Hy. destruct (decide (x = y)) as [->|Hne].
  - rewrite lookup_insert_eq in Hy. injection Hy as <-. eauto.
  - rewrite lookup_insert_ne in Hy by congruence. eauto.
Qed.
Lemma numeric_store_closed s : numeric_store s -> closed_env s /\ lc_env s.
Proof.
  intros H. split; apply map_Forall_lookup_2; intros x v Hv;
    destruct (H x v Hv) as [n ->]; [reflexivity | constructor].
Qed.

(** All natural-valued rows on D form one admissible world. Input contexts
    may restrict this world. Below we establish admissibility specifically
    for comma contexts of unrestricted natural-valued variables. *)
Definition numeric_world (D : aset) : WfWorldT.
Proof.
  refine (exist _ {| worldA_dom := D;
    worldA_stores := fun s => dom s = D /\ numeric_store s |} _).
  split; [exists (zero_inputs D); split; [apply zero_inputs_dom|apply zero_inputs_numeric]|].
  intros s [E _]. exact E.
Defined.

Definition numeric_rows (m : WfWorldT) := forall s, (m : WorldT) s -> numeric_store s.

Lemma numeric_world_basic (m : WfWorldT) x : numeric_rows m -> x ∈ worldA_dom (m : WorldT) ->
  m ⊨ basic_world_formula (<[LVFree x := TBase TNat]> ∅).
Proof.
  intros rows Hx. set (D := worldA_dom (m : WorldT)) in *. apply basic_world_formula_models_iff. rewrite dom_insert_L, dom_empty_L, union_empty_r_L.
  split; [intros z Hz; apply elem_of_singleton in Hz as ->; exact I|].
  rewrite lvars_fv_singleton_free. split; [change ({[x]} ⊆ D); set_solver|]. split.
  - rewrite dom_insert_L, dom_empty_L, union_empty_r_L.
    change ({[LVFree x]} ⊆ lvars_of_atoms D). unfold lvars_of_atoms. set_solver.
  - intros t [s [Hs ->]] z T v Hz Hv.
    apply lookup_insert_Some in Hz as [[Ez Et]|[_ Hz]]; [|rewrite lookup_empty in Hz; discriminate].
    subst z T. rewrite lstore_lift_free_lookup_free in Hv. destruct (rows s Hs x v Hv) as [n ->]. constructor.
Qed.

Inductive numeric_context : ctx -> Prop :=
| NCEmpty : numeric_context CtxEmpty
| NCBind x : numeric_context (CtxBind x (CTOver TNat qual_top))
| NCComma Γ Δ : numeric_context Γ -> numeric_context Δ -> numeric_context (CtxComma Γ Δ).

Lemma numeric_rows_admit Γ : numeric_context Γ -> forall Σ (m : WfWorldT),
  numeric_rows m -> basic_ctx (dom Σ) Γ ->
  ctx_dom Γ ⊆ worldA_dom (m : WorldT) -> m ⊨ ctx_denote_under Σ Γ.
Proof.
  induction 1 as [|x|Γ Δ HG IH HD JH]; intros Σ m rows Hwf HDom.
  - cbn [ctx_denote_under ctx_fv erase_ctx]. rewrite storeA_restrict_empty_set.
    apply res_models_and_iff. split; [apply basic_world_formula_empty|apply res_models_true].
  - rewrite ctx_denote_under_minimal. cbn [ctx_fv]. rewrite top_over_no_free_vars, storeA_restrict_empty_set.
    eapply ctx_denote_bind_from_arg_denotation with (Σ := <[x := TBase TNat]> ∅).
    + apply over_top_basic.
    + apply lookup_insert_eq.
    + unfold ty_denote. apply over_top_denotation_gas, (primop_arg_guard_formula op_eq0 x).
      apply numeric_world_basic; [exact rows|]. apply HDom. cbn [ctx_dom]. set_solver.
  - destruct Hwf as [HΓ [HΔ _]]. cbn [ctx_dom] in HDom. apply ctx_denote_under_comma_intro; [exact HΓ| |].
    + apply IH; [exact rows|exact HΓ|set_solver].
    + apply JH; [exact rows| |set_solver]. change (basic_ctx (dom ((Σ : gmap atom ty) ∪ erase_ctx Γ : gmap atom ty)) Δ). rewrite dom_union_L, (basic_ctx_erase_dom _ _ HΓ). exact HΔ.
Qed.


Lemma numeric_context_admits Γ : numeric_context Γ -> forall Σ D,
  basic_ctx (dom Σ) Γ -> ctx_dom Γ ⊆ D -> numeric_world D ⊨ ctx_denote_under Σ Γ.
Proof. intros flat Σ D wf HD. apply numeric_rows_admit; auto. intros s [_ Hs]. exact Hs. Qed.
