From ContextTyping Require Export IntegerChecking.
From ContextTyping Require Import ObservationTyping.
From CoreLang Require Import NatIteration IntegerOperations Sugar Instantiation InstantiationProps LocallyNamelessExtra.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import ZArith Lia.

(** Integer draws use all codes of the existing unbounded nat generator.
    A failed guard is the existing diverging CoreLang fixed point. *)
Inductive integer_source := SignedDraw | NaturalDraw | NaturalInput (input : int_operand).
Inductive integer_choice :=
| Emit (p : int_expr)
| Block
| WhenLess (a b : int_operand) (yes no : integer_choice)
| BindChoice (x : atom) (src : integer_source) (body : integer_choice).
Definition DrawInteger x := BindChoice x SignedDraw.
Definition draw_natural := tlete (tprim op_natGen (vconst cunit))
  (close_tm 1%positive 0 (natural_integer (vfvar 1%positive))).

Definition draw_integer := tprim op_natGen (vconst cunit).
Definition source_term src := match src with
  | SignedDraw => draw_integer | NaturalDraw => draw_natural
  | NaturalInput a => natural_integer (operand_term a) end.
Definition source_scoped D src := match src with NaturalInput a => operand_bound D a | _ => True end.
Definition source_allows r src z := match src with
  | SignedDraw => True | NaturalDraw => (0 <= z)%Z
  | NaturalInput a => z = Z.of_nat (encode_nat (operand_denote r a)) end.
Definition source_continues r src (K : Z -> Prop) := match src with
  | SignedDraw => exists z, K z | NaturalDraw => exists z, (0 <= z)%Z /\ K z
  | NaturalInput a => K (Z.of_nat (encode_nat (operand_denote r a))) end.
Lemma source_continues_iff r src K : source_continues r src K <->
    exists z, source_allows r src z /\ K z.
Proof. destruct src; simpl; firstorder congruence. Qed.
Fixpoint choice_term p :=
  match p with
  | Emit a => integer_term a
  | Block => ObservationTyping.bottom
  | WhenLess a b yes no => if_term (less_integer (operand_term a) (operand_term b)) (choice_term yes) (choice_term no)
  | BindChoice x src body => tlete (source_term src) (close_tm x 0 (choice_term body))
  end.
Fixpoint choice_outputs (ρ : atom -> Z) p (v : value) : Prop :=
  match p with
  | Emit a => v = int_value (integer_denote ρ a)
  | Block => False
  | WhenLess a b yes no => if Z.ltb (operand_denote ρ a) (operand_denote ρ b)
       then choice_outputs ρ yes v else choice_outputs ρ no v
  | BindChoice x src body => source_continues ρ src (fun z => choice_outputs (bind_integer ρ x z) body v)
  end.
Fixpoint choice_scoped D p : Prop :=
  match p with
  | Emit a => integer_scoped D a
  | Block => True
  | WhenLess a b yes no => operand_bound D a /\ operand_bound D b /\ choice_scoped D yes /\ choice_scoped D no /\
      lc_tm (choice_term yes) /\ lc_tm (choice_term no)
  | BindChoice x src body => x ∉ D /\ source_scoped D src /\ choice_scoped ({[x]} ∪ D) body /\ lc_tm (choice_term body) /\ lc_tm (choice_term p)
  end.

Lemma signed_draw_exact v : steps draw_integer (tret v) <-> exists z, v = int_value z.
Proof.
  split.
  - intros R. apply reduction_prim_const in R as [c [P ->]]. inversion P; subst.
    eexists. symmetry. apply int_value_of_nat.
  - intros [z ->]. apply reduction_prim_intro. constructor.
Qed.

Lemma natural_draw_exact v : steps draw_natural (tret v) <-> exists z, (0 <= z)%Z /\ v = int_value z.
Proof.
  assert (L : lc_tm draw_natural) by integer_local_closure.
  apply lc_lete_iff_body in L as [_ Hb]. unfold draw_natural. rewrite reduction_lete_iff by exact Hb.
  split.
  - intros [u [Hu H]]. apply reduction_prim_const in Hu as [c [P ->]]. inversion P; subst.
    match goal with n : nat |- _ => exists (Z.of_nat n); split; [lia|apply (natural_integer_run n); exact H] end.
  - intros [z [Hz ->]]. exists (vnat (Z.to_nat z)). split; [apply reduction_prim_intro; constructor|].
    change (steps (natural_integer (vnat (Z.to_nat z))) (tret (int_value z))).
    apply (natural_integer_run (Z.to_nat z)). unfold int_value. now rewrite Z2Nat.id by lia.
Qed.
Lemma source_exact D σ r src : closed_env σ -> represents_integers D σ r -> source_scoped D src ->
  forall v, steps (msubst σ (source_term src)) (tret v) <-> exists z, source_allows r src z /\ v = int_value z.
Proof.
  intros HC row HS v. destruct src; cbn [source_term source_allows].
  - rewrite (msubst_fresh σ draw_integer) by (change (dom σ ∩ ∅ = ∅); set_solver).
    rewrite signed_draw_exact. firstorder.
  - rewrite (msubst_fresh σ draw_natural) by (change (dom σ ∩ ∅ = ∅); set_solver).
    apply natural_draw_exact.
  - rewrite instantiate_natural_integer, (instantiate_operand D σ r) by assumption.
    unfold int_value. rewrite (natural_integer_run (encode_nat (operand_denote r input)) v). split; [intro E; eexists; split; [reflexivity|exact E]|intros [z [-> E]]; exact E].
Qed.

Lemma if_test_exact g b yes no v : runs_to g (bool_value b) -> lc_tm yes -> lc_tm no ->
  (steps (if_term g yes no) (tret v) <-> steps (if b then yes else no) (tret v)).
Proof.
  intros guard Hy Hn. unfold if_term.
  assert (Hb : body_tm (tmatch (vbvar 0) yes no)).
  { exists ∅. intros x _. change (lc_tm (tmatch (vfvar x) (open_tm 0 (vfvar x) yes) (open_tm 0 (vfvar x) no))).
    rewrite !open_rec_lc_tm by assumption. auto. }
  rewrite reduction_lete_iff by exact Hb.
  assert (run : steps (open_tm 0 (bool_value b) (tmatch (vbvar 0) yes no)) (tret v) <->
                steps (if b then yes else no) (tret v)).
  { cbn [open_tm open_value]. rewrite !open_rec_lc_tm by assumption.
    destruct b; [apply reduction_match_true_iff|apply reduction_match_false_iff]; assumption. }
  split; [intros [w [Hw R]]; apply guard in Hw; subst w; now apply run|].
  intro R. exists (bool_value b). split; [apply guard; reflexivity|now apply run].
Qed.

Theorem choice_term_exact D p σ ρ :
  choice_scoped D p -> dom σ ⊆ D -> closed_env σ -> lc_env σ -> represents_integers D σ ρ ->
  forall v, steps (msubst σ (choice_term p)) (tret v) <-> choice_outputs ρ p v.
Proof.
  induction p as [p| |a b yes IHyes no IHno|x src body IH] in D,σ,ρ |- *;
    intros HS HD HC HL Hrow v; cbn [choice_term choice_outputs choice_scoped] in *.
  - exact (integer_term_runs D p σ ρ HS HD HC HL Hrow v).
  - rewrite msubst_fresh by (change (dom σ ∩ ∅ = ∅); set_solver).
    split; [apply bottom_empty|contradiction].
  - destruct HS as [Ha [Hb [Sy [Sn [Ly Ln]]]]]. rewrite instantiate_if_term, instantiate_less_integer,
      !(instantiate_operand D σ ρ) by assumption.
    rewrite (if_test_exact _ _ _ _ _ (less_integer_run (operand_denote ρ a) (operand_denote ρ b))) by (apply msubst_lc; assumption).
    destruct (Z.ltb (operand_denote ρ a) (operand_denote ρ b)); [apply (IHyes D)|apply (IHno D)]; assumption.
  - destruct HS as [Hx [Hsrc [Sb [Lc Llet]]]]. pose proof (msubst_lc σ _ HL Llet) as L.
    change (lc_tm (msubst σ (tlete (source_term src) (close_tm x 0 (choice_term body))))) in L.
    rewrite msubst_lete in L |- *. apply lc_lete_iff_body in L as [_ LB]. rewrite reduction_lete_iff by exact LB.
    rewrite source_continues_iff.
    assert (tail : forall z, steps (open_tm 0 (int_value z) (msubst σ (close_tm x 0 (choice_term body)))) (tret v)
        <-> choice_outputs (bind_integer ρ x z) body v).
    { intro z. rewrite <- (msubst_intro_open_tm _ 0 (int_value z) x σ).
      2-6: first [exact HC|reflexivity|apply LC_const|exact HL|pose proof (close_rm_fv_tm x 0 (choice_term body)); set_solver].
      rewrite open_close_var_tm by exact Lc. apply (IH ({[x]} ∪ D)); [exact Sb| | | |].
      - rewrite (dom_insert_L σ x (int_value z)); set_solver.
      - apply map_Forall_insert_2; [reflexivity|exact HC].
      - apply map_Forall_insert_2; [apply LC_const|exact HL].
      - intros y Hy. unfold bind_integer. case_decide as E; [subst; apply lookup_insert_eq|].
        rewrite (lookup_insert_ne σ x y (int_value z)) by congruence. apply Hrow; set_solver. }
    split.
    + intros [u [Hu R]]. apply (source_exact D σ ρ src HC Hrow Hsrc) in Hu as [z [Hz ->]]. exists z; split; [exact Hz|now apply tail].
    + intros [z [Hz R]]. exists (int_value z). split; [apply (source_exact D σ ρ src HC Hrow Hsrc); eauto|now apply tail].
Qed.

From Denotation Require Import Notation Context ResultSeparation.
From ContextAlgebra Require Import ResultSeparation.
Local Remove Hints store_lookup store_insert store_singleton store_empty : typeclass_instances.

Lemma choice_world_results Γ p T : context_typing_wf ∅ Γ (choice_term p) T ->
  let G := ctx_erasure_under ∅ Γ in integer_env G -> choice_scoped (dom G) p ->
  forall (m : WfWorldT), m ⊨ ctx_denote_under ∅ Γ -> forall s, (m : WorldT) s ->
    forall v, tm_eval_in_store s (choice_term p) v <-> choice_outputs (read_integer s) p v.
Proof.
  intros wf G HG S. apply (lift_integer_rows Γ (choice_term p) T (fun r v => choice_outputs r p v) wf HG).
  intros σ ρ D C L row. exact (choice_term_exact _ _ σ ρ S D C L row).
Qed.

Lemma choice_is_integer p : forall ρ v, choice_outputs ρ p v -> exists z, v = int_value z.
Proof.
  induction p; intros ρ v H; cbn [choice_outputs] in H; eauto; try contradiction.
  - destruct (Z.ltb _ _) in H; eauto.
  - apply source_continues_iff in H as [z [_ H]]. eauto.
Qed.

(** Coverage asks for a fresh draw at the first input. The second input's
    draw need not be reused. Both the upper and coverage obligations range
    over unbounded signed outputs. *)
Definition choice_coverage_vc p := forall (r t : atom -> Z) z,
  choice_outputs t p (int_value z) -> choice_outputs r p (int_value z).

Theorem choice_separates Γ p X :
  context_typing_wf ∅ Γ (choice_term p) (CTResultSep X (CTOver TNat qual_top)) ->
  integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  choice_coverage_vc p -> completed_nat_separation Γ (choice_term p) X.
Proof.
  intros wf HG S VC. split; [exact wf|]. intros m Hctx.
  pose proof (choice_world_results Γ p _ wf HG S m Hctx) as run. split.
  - apply completed_separation_mix. intros a b u v [s [Hs [Hskey Hu]]] [t [Ht [_ Hv]]].
    apply (run t Ht) in Hv. destruct (choice_is_integer _ _ _ Hv) as [z ->].
    exists s. split; [exact Hs|]. split; [exact Hskey|]. apply (run s Hs), (VC _ _ _ Hv).
  - intros s v Hs Hv. apply (run s Hs) in Hv. destruct (choice_is_integer _ _ _ Hv) as [z ->]. eexists; reflexivity.
Qed.

Lemma int_value_inj a b : int_value a = int_value b -> a = b.
Proof. intros E. injection E as K. now apply (inj encode_nat) in K. Qed.

Ltac choice_tree p :=
  let c := eval hnf in p in
  lazymatch c with
  | Emit ?a => let expr := integer_syntax a in constr:(Emit expr)
  | BindChoice ?x ?src ?b => let body := choice_tree b in constr:(BindChoice x src body)
  | WhenLess ?a ?b ?t ?f => let t := choice_tree t in let f := choice_tree f in constr:(WhenLess a b t f)
  | Block => c
  end.

Ltac arithmetic_paths :=
  repeat match goal with H : exists _, _ |- _ => destruct H end;
  repeat first [progress rewrite decide_True in * by reflexivity | progress rewrite decide_False in * by discriminate];
  repeat match goal with
  | H : context [Z.ltb ?a ?b] |- _ => destruct (Z.ltb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  end;
  repeat match goal with H : int_value _ = int_value _ |- _ => apply int_value_inj in H end;
  first [contradiction | solve [f_equal; lia] | lia].

Ltac choice_scope :=
  cbn [choice_scoped source_scoped integer_scoped operand_bound]; repeat split;
  first [integer_local_closure | apply (bool_decide_unpack _); vm_compute; reflexivity].

Fixpoint sample_choice ρ p (draws : list Z) : option Z :=
  match p with
  | Emit e => Some (integer_denote ρ e)
  | Block => None
  | WhenLess a b yes no =>
      match Z.ltb (operand_denote ρ a) (operand_denote ρ b) with
      | true => sample_choice ρ yes draws | false => sample_choice ρ no draws end
  | BindChoice x (NaturalInput a) b => sample_choice (bind_integer ρ x (Z.of_nat (encode_nat (operand_denote ρ a)))) b draws
  | BindChoice x SignedDraw b => match draws with [] => None | z :: zs => sample_choice (bind_integer ρ x z) b zs end
  | BindChoice x NaturalDraw b => match draws with [] => None | z :: zs =>
      match Z.leb 0 z with true => sample_choice (bind_integer ρ x z) b zs | false => None end end
  end.

Lemma sample_choice_sound p : forall r draws z,
  sample_choice r p draws = Some z -> choice_outputs r p (int_value z).
Proof.
  induction p; intros r draws z H; cbn [choice_outputs sample_choice] in *.
  - now injection H as <-.
  - discriminate.
  - destruct (Z.ltb _ _); eauto.
  - destruct src; cbn [source_continues] in *.
    + destruct draws as [|k rest]; [discriminate|]. exists k; eauto.
    + destruct draws as [|k rest]; [discriminate|]. destruct (Z.leb_spec 0 k); [exists k; eauto|discriminate].
    + eauto.
Qed.

From ContextTyping Require Import SeparationWitness NumericInputWorld.

Class DrawProbe (Γ : ctx) (X : lvset) := {
  first_draw_inputs : gmap atom Z; second_draw_inputs : gmap atom Z;
  first_draws : list Z; second_draws : list Z
}.

Definition draw_refutation Γ p X s t draws draws' o z :
  context_typing_wf ∅ Γ (choice_term p) (CTResultSep X (CTOver TNat qual_top)) ->
  numeric_context Γ -> integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  dom s = ctx_dom Γ -> dom t = ctx_dom Γ ->
  let s' := integer_store s in let t' := integer_store t in
  store_restrict s' (ctx_dom Γ ∖ lvars_fv X) = store_restrict t' (ctx_dom Γ ∖ lvars_fv X) ->
  store_restrict s' (lvars_fv X) <> store_restrict t' (lvars_fv X) ->
  sample_choice (read_integer s') p draws = Some o ->
  sample_choice (read_integer t') p draws' = Some z ->
  (~ choice_outputs (read_integer s') p (int_value z)) ->
  separation_witness Γ (choice_term p) X.
Proof.
  intros wf flat HG S Ds Dt l r Eother Ekey Hfirst Hsecond absent.
  assert (Dl : dom l = ctx_dom Γ) by (unfold l,integer_store; now rewrite dom_fmap_L).
  assert (Dr : dom r = ctx_dom Γ) by (unfold r,integer_store; now rewrite dom_fmap_L).
  set (m := paired_world l r (eq_trans Dl (eq_sym Dr))).
  assert (Hctx : m ⊨ ctx_denote_under ∅ Γ).
  { eapply numeric_rows_admit; [exact flat| |exact (proj1 wf)|].
    - intros k [->| ->]; apply integer_store_numeric.
    - change (ctx_dom Γ ⊆ dom l). rewrite Dl. reflexivity. }
  assert (Hl : (m : WorldT) l) by now left.
  assert (Hr : (m : WorldT) r) by now right.
  pose proof (choice_world_results _ _ _ wf HG S m Hctx) as run.
  refine {| separation_world := m; missing_at := l; reached_at := r;
    original_observation := int_value o; unmatched_observation := int_value z;
    separation_admissible := Hctx; missing_member := Hl; reaching_member := Hr;
    fixed_other_inputs := Eother |}.
  - apply (run l Hl). exact (sample_choice_sound _ _ _ _ Hfirst).
  - apply (run r Hr). exact (sample_choice_sound _ _ _ _ Hsecond).
  - intros k Hk E Hrun. destruct Hk as [->| ->]; [apply absent, (run l Hl); exact Hrun|congruence].
Defined.

Ltac exclude_integer_draw :=
  lazymatch goal with |- ~ choice_outputs (read_integer ?s) ?p (int_value ?out) =>
    let paths := fresh "paths" in let n := eval vm_compute in out in change out with n;
    let tree := choice_tree p in change p with tree; intro paths;
    cbn [choice_outputs source_continues integer_denote operand_denote] in paths;
    repeat match type of paths with exists _, _ =>
      let drawn := fresh "drawn" in destruct paths as [drawn paths] end;
    unfold bind_integer in paths;
    repeat first [rewrite decide_True in paths by reflexivity | rewrite decide_False in paths by discriminate];
    repeat match type of paths with context [read_integer ?row ?x] =>
      let num := eval vm_compute in (read_integer row x) in change (read_integer row x) with num in paths end;
    arithmetic_paths
  end.

#[export] Hint Extern 1 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTResultSep ?X _ =>
    let p := open_constr:(_ : integer_choice) in unify e (choice_term p);
    let hint := constr:(_ : DrawProbe G X) in
    let s := constr:(@first_draw_inputs G X hint) in let t := constr:(@second_draw_inputs G X hint) in
    let left := constr:(@first_draws G X hint) in let right := constr:(@second_draws G X hint) in
    let o := eval vm_compute in (sample_choice (read_integer (integer_store s)) p left) in
    let z := eval vm_compute in (sample_choice (read_integer (integer_store t)) p right) in
    lazymatch o with Some ?v => lazymatch z with Some ?w =>
      let W := fresh "missing_result" in
      assert (W : separation_witness G e X) by
        (apply (draw_refutation G p X s t left right v w);
         [integer_typing_wf|repeat constructor|numeric_environment|choice_scope|
          vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate|
          vm_compute; reflexivity|vm_compute; reflexivity|exclude_integer_draw]);
      exact {| check_mode_status := Refuted; check_mode_evidence := fun F => ltac:(discriminate);
               check_mode_counterexample := fun _ => CounterexampleGNI G e X W |}
    end end
  end) : typeclass_instances.

#[export] Hint Extern 1 (ModeChecking TotalCorrectness ?G ?e ?T) =>
  (lazymatch eval hnf in T with CTResultSep _ _ =>
    let p := open_constr:(_ : integer_choice) in unify e (choice_term p);
    apply (total_from_completed_counterexample G e T); vm_compute; reflexivity
  end) : typeclass_instances.

From ContextAlgebra Require Import ResourceInterfaceFacts.
Definition fiber_coverage_vc L p := forall (r t : atom -> Z) z,
  (forall x, x ∈ (L : aset) -> r x = t x) ->
  choice_outputs t p (int_value z) -> choice_outputs r p (int_value z).

Theorem choice_fiber_separates Γ p L X :
  context_typing_wf ∅ Γ (choice_term p) (CTDot L (CTResultSep X (CTOver TNat qual_top))) ->
  integer_env (ctx_erasure_under ∅ Γ) -> choice_scoped (dom (ctx_erasure_under ∅ Γ)) p ->
  fiber_coverage_vc (lvars_fv L) p -> completed_fiber_separation Γ (choice_term p) L X.
Proof.
  intros wf HG S VC. split; [exact wf|]. intros m Hctx key fiber Hb.
  pose proof (choice_world_results _ _ _ wf HG S m Hctx) as run.
  pose proof (res_fiber_from_projection_store_source m fiber (lvars_fv L) key) as member.
  split.
  - apply completed_separation_mix.
    intros a b u v [s [Hs [Hkey _]]] [t [Ht [_ Hv]]].
    apply (run t (member t Hb Ht)) in Hv. destruct (choice_is_integer _ _ _ Hv) as [z ->].
    exists s. split; [exact Hs|]. split; [exact Hkey|]. apply (run s (member s Hb Hs)). apply (VC (read_integer s) (read_integer t) z); [|exact Hv].
    eapply read_integer_agrees. transitivity key; [|symmetry];
      eapply res_fiber_from_projection_store_restrict_input; eauto.
  - intros s v Hs Hv. apply (run s (member s Hb Hs)) in Hv.
    destruct (choice_is_integer _ _ _ Hv) as [z ->]. eexists; reflexivity.
Qed.

Ltac reduce_name_tests :=
  repeat multimatch goal with
  | H : context [@decide ?P ?d] |- _ =>
      let K := eval hnf in (@decide P d) in
      progress (change (@decide P d) with K in H; cbv beta iota in H)
  | |- context [@decide ?P ?d] =>
      let K := eval hnf in (@decide P d) in
      progress (change (@decide P d) with K; cbv beta iota)
  end.

(** Local exact images for completed integer choices. These are predicates
    on signed observations in a single row, outside the object language. *)
Module ChoiceRanges.

(** Synthesize a deterministic observation for the continuation of a draw.
    [integer_term_runs] supplies the exact operational interpretation of
    the arithmetic applications in [Emit]; [if_test_exact] does the same
    for the guard in [WhenLess], via [choice_term_exact]. *)
Fixpoint synth_point p : option int_expr :=
  match p with
  | Emit e => Some e
  | WhenLess a b yes no =>
      match synth_point yes, synth_point no with
      | Some u, Some v => Some (IIfLess a b u v)
      | _, _ => None
      end
  | _ => None
  end.

Lemma synth_point_exact p e : synth_point p = Some e ->
  forall r z, choice_outputs r p (int_value z) <-> z = integer_denote r e.
Proof.
  induction p as [a| |a b yes IHyes no IHno|x src body IH] in e |- *;
    cbn [synth_point]; try discriminate.
  - intros [= <-] r z. cbn [choice_outputs]. split; [apply int_value_inj|now intros ->].
  - destruct (synth_point yes) as [u|] eqn:Ey; [|discriminate].
    destruct (synth_point no) as [v|] eqn:En; [|discriminate].
    intros [= <-] r z. cbn [choice_outputs integer_denote].
    destruct (Z.ltb _ _); [apply IHyes|apply IHno]; reflexivity.
Qed.

(** The target supplies an expected image to both arms. An input let
    specializes the row. A draw let consumes the synthesized continuation:
    its first VC checks every allowed sample; its second constructs an
    allowed inverse image for each requested output. [CheckDrawImage]
    instead checks a possibly empty output predicate [B d] per allowed
    sample, so different returning arms may supply different inverses. *)
Inductive checks (r : atom -> Z) : integer_choice -> (Z -> Prop) -> Prop :=
| CheckEmit e Q :
    (forall z, z = integer_denote r e <-> Q z) -> checks r (Emit e) Q
| CheckBlock Q :
    (forall z, ~ Q z) -> checks r Block Q
| CheckWhen a b yes no Q :
    ((operand_denote r a < operand_denote r b)%Z -> checks r yes Q) ->
    ((operand_denote r b <= operand_denote r a)%Z -> checks r no Q) ->
    checks r (WhenLess a b yes no) Q
| CheckInput x a body Q :
    checks (bind_integer r x (Z.of_nat (encode_nat (operand_denote r a)))) body Q ->
    checks r (BindChoice x (NaturalInput a) body) Q
| CheckDraw x src body e (Q : Z -> Prop) :
    synth_point body = Some e ->
    (forall d, source_allows r src d -> Q (integer_denote (bind_integer r x d) e)) ->
    (forall z, Q z -> exists d, source_allows r src d /\ z = integer_denote (bind_integer r x d) e) ->
    checks r (BindChoice x src body) Q
| CheckDrawImage x src body (B : Z -> Z -> Prop) (Q : Z -> Prop) :
    (forall d, source_allows r src d -> checks (bind_integer r x d) body (B d)) ->
    (forall d z, source_allows r src d -> B d z -> Q z) ->
    (forall z, Q z -> exists d, source_allows r src d /\ B d z) ->
    checks r (BindChoice x src body) Q.

Theorem checks_exact r p Q : checks r p Q ->
  forall z, choice_outputs r p (int_value z) <-> Q z.
Proof.
  induction 1 as [r e Q leaf|r Q empty|r a b yes no Q _ yes_exact _ no_exact
      |r x a body Q _ input_exact|r x src body e Q point within covers
      |r x src body B Q _ body_exact within covers];
    intro z; cbn [choice_outputs].
  - rewrite <- leaf. split; [apply int_value_inj|now intros ->].
  - specialize (empty z). tauto.
  - destruct (Z.ltb_spec (operand_denote r a) (operand_denote r b)); auto.
  - exact (input_exact z).
  - rewrite source_continues_iff. split.
    + intros [d [allowed run]]. apply (synth_point_exact _ _ point) in run. rewrite run. auto.
    + intro required. destruct (covers z required) as [d [allowed E]].
      exists d. split; [exact allowed|now apply (synth_point_exact _ _ point)].
  - rewrite source_continues_iff. split.
    + intros [d [allowed run]]. apply (within d z allowed), (body_exact d allowed z), run.
    + intro required. destruct (covers z required) as [d [allowed result]].
      exists d. split; [exact allowed|now apply (body_exact d allowed z)].
Qed.

(** Each returning path proposes an offset for inverting a translation of the
    draw. Evaluate its expression with the draw bound to zero, ignoring guards
    only while collecting proposals. Nested draws require further samples. *)
Fixpoint expression_offsets (r : atom -> Z) e : list Z :=
  match e with
  | IIfLess _ _ yes no => expression_offsets r yes ++ expression_offsets r no
  | _ => [integer_denote r e]
  end.

Fixpoint return_offsets (r : atom -> Z) body : list Z :=
  match body with
  | Emit e => expression_offsets r e
  | WhenLess _ _ yes no => return_offsets r yes ++ return_offsets r no
  | BindChoice y (NaturalInput a) b =>
      return_offsets (bind_integer r y (Z.of_nat (encode_nat (operand_denote r a)))) b
  | _ => []
  end.

(** Try the observation itself and its translations back by each offset.
    Every witness must be allowed and produce [z] through the entire body. *)
Definition partial_candidate r x src body (z : Z) : Prop :=
  List.Exists (fun d => source_allows r src d /\
    sample_choice (bind_integer r x d) body [] = Some z)
    (z :: map (Z.sub z) (return_offsets (bind_integer r x 0%Z) body)).

Lemma partial_candidate_witness r x src body z : partial_candidate r x src body z ->
  exists d, source_allows r src d /\ sample_choice (bind_integer r x d) body [] = Some z.
Proof. unfold partial_candidate. rewrite List.Exists_exists. firstorder. Qed.

(** For a synthesized continuation the same branch witnesses discharge the
    inverse VC of [CheckDraw], using the exact observation of each sample. *)
Lemma partial_point_witness r x src body e z :
  synth_point body = Some e -> partial_candidate r x src body z ->
  exists d, source_allows r src d /\ z = integer_denote (bind_integer r x d) e.
Proof.
  intros point candidate.
  destruct (partial_candidate_witness _ _ _ _ _ candidate) as [d [allowed sampled]].
  exists d. split; [exact allowed|].
  apply (synth_point_exact _ _ point), (sample_choice_sound body _ [] z), sampled.
Qed.

Definition uses_sample x e := bool_decide (x ∈ fv_tm (integer_term e)).

(** The occurrence test only guides search. A draw ignored by its
    continuation yields a singleton. Otherwise try all integers or an
    interval extending upwards from the value at zero. *)
Definition interval_candidate (depends : atom -> int_expr -> bool) r x src e : Z -> Prop :=
  let at_zero := integer_denote (bind_integer r x 0%Z) e in
  match depends x e with
  | true => match src with
    | SignedDraw => fun _ => True
    | _ => fun z => (at_zero <= z)%Z
    end
  | false => fun z => z = at_zero
  end.

(** For f(d) given by the synthesized expression, the allowed fixed points
    are its exact image if every allowed draw maps to an allowed fixed point.
    [CheckDraw] checks this inclusion and uses [d = z] for coverage. *)
Definition fixed_point_candidate r x src e (z : Z) : Prop :=
  source_allows r src z /\ z = integer_denote (bind_integer r x z) e.

(** First propose the same image for both arms. If the active arm matters,
    [use_guards] retains its guard in the candidate. [draw_image] proposes
    an image for a draw from its entire continuation. *)
Fixpoint candidate_with_draw (use_guards : bool)
    (draw_image : (atom -> Z) -> atom -> integer_source -> integer_choice -> Z -> Prop) r p : Z -> Prop :=
  match p with
  | Emit e => fun z => z = integer_denote r e
  | Block => fun _ => False
  | WhenLess a b yes no =>
      match use_guards with
      | false =>
          match synth_point (WhenLess a b yes no) with
          | Some e => fun z => z = integer_denote r e
          | None => candidate_with_draw use_guards draw_image r yes
          end
      | true => fun z =>
          match Z.ltb (operand_denote r a) (operand_denote r b) with
          | true => candidate_with_draw use_guards draw_image r yes z
          | false => candidate_with_draw use_guards draw_image r no z
          end
      end
  | BindChoice x (NaturalInput a) body =>
      candidate_with_draw use_guards draw_image
        (bind_integer r x (Z.of_nat (encode_nat (operand_denote r a)))) body
  | BindChoice x src body => draw_image r x src body
  end.

Definition candidate_using use_guards
    (draw_image : (atom -> Z) -> atom -> integer_source -> int_expr -> Z -> Prop) :=
  candidate_with_draw use_guards (fun r x src body =>
    match synth_point body with
    | Some e => draw_image r x src e
    | None => partial_candidate r x src body
    end).

Definition candidate_with use_guards depends :=
  candidate_using use_guards (interval_candidate depends).
Definition candidate := candidate_with false uses_sample.

Definition stable_on (L : aset) (image : (atom -> Z) -> Z -> Prop) :=
  forall r t z, (forall x, x ∈ L -> r x = t x) -> image t z -> image r z.

Lemma fiber_coverage L p image :
  (forall r, checks r p (image r)) -> stable_on L image -> fiber_coverage_vc L p.
Proof.
  intros derive stable r t z agree out. apply (checks_exact _ _ _ (derive r)).
  apply (stable r t z agree), (checks_exact _ _ _ (derive t)), out.
Qed.

Lemma coverage p image :
  (forall r, checks r p (image r)) -> stable_on ∅ image -> choice_coverage_vc p.
Proof.
  intros derive stable r t z out.
  eapply (fiber_coverage ∅ _ _ derive stable r t z); [set_solver|exact out].
Qed.

End ChoiceRanges.

Ltac simplify_choice_image :=
  cbn [ChoiceRanges.candidate ChoiceRanges.candidate_with ChoiceRanges.candidate_using
       ChoiceRanges.candidate_with_draw ChoiceRanges.synth_point ChoiceRanges.interval_candidate
       ChoiceRanges.fixed_point_candidate] in *;
  unfold ChoiceRanges.interval_candidate, ChoiceRanges.fixed_point_candidate,
         ChoiceRanges.partial_candidate in *;
  cbn [ChoiceRanges.return_offsets ChoiceRanges.expression_offsets app map] in *;
  repeat rewrite List.Exists_cons in *; try rewrite List.Exists_nil in *;
  cbn [sample_choice source_allows integer_denote operand_denote] in *;
  repeat (
    let test := match goal with
      | |- context [ChoiceRanges.uses_sample ?x ?e] => constr:(ChoiceRanges.uses_sample x e)
      | H : context [ChoiceRanges.uses_sample ?x ?e] |- _ => constr:(ChoiceRanges.uses_sample x e)
      end in
    let used := eval vm_compute in test in
    change test with used in *; cbv beta iota in *);
  (* A failed arithmetic VC must not backtrack over permutations of
     the same decidable name comparisons. *)
  unfold bind_integer in *; once reduce_name_tests.

Ltac solve_choice_arithmetic :=
  simplify_choice_image;
  try assumption;
  (* A member of the candidate image needs just one witness. Split that
     disjunction before considering the guards of its individual paths. *)
  repeat match goal with
  | H : (_ /\ _ = Some _) \/ _ |- _ => destruct H as [[? ?]|?]; try contradiction
  end;
  repeat match goal with
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | H : context [Z.ltb ?a ?b] |- _ => destruct (Z.ltb_spec a b)
  end;
  repeat rewrite (inj_iff Some) in *;
  first [assumption | reflexivity | exact I | lia | solve [intuition (congruence || lia)]].

Ltac check_choice_node :=
  lazymatch goal with
  | |- ChoiceRanges.checks _ (Emit _) _ =>
      apply ChoiceRanges.CheckEmit; intro; solve_choice_arithmetic
  | |- ChoiceRanges.checks _ Block _ =>
      apply ChoiceRanges.CheckBlock; intro; solve_choice_arithmetic
  | |- ChoiceRanges.checks _ (WhenLess _ _ _ _) _ =>
      apply ChoiceRanges.CheckWhen; intro; check_choice_node
  | |- ChoiceRanges.checks _ (BindChoice _ (NaturalInput _) _) _ =>
      apply ChoiceRanges.CheckInput; check_choice_node
  | |- ChoiceRanges.checks ?r (BindChoice ?x ?src ?body) ?Q =>
      let point := eval cbn [ChoiceRanges.synth_point] in (ChoiceRanges.synth_point body) in
      lazymatch point with Some ?e =>
        apply (ChoiceRanges.CheckDraw r x src body e Q);
        [reflexivity
        |intros; solve_choice_arithmetic
        |let z := fresh "result" in intros z ?;
         let offset := constr:(integer_denote (bind_integer r x 0%Z) e) in
         let inverse := constr:(ChoiceRanges.partial_point_witness r x src body e z eq_refl) in
         first [apply inverse; assumption
               |exists z; split; solve_choice_arithmetic
               |exists (z - offset)%Z; split; solve_choice_arithmetic
               |exists (offset - z)%Z; split; solve_choice_arithmetic
               |apply inverse; solve_choice_arithmetic]]
      | None =>
        let B := constr:(fun d z => sample_choice (bind_integer r x d) body [] = Some z) in
        apply (ChoiceRanges.CheckDrawImage r x src body B Q);
        [intros; check_choice_node
        |intros; solve_choice_arithmetic
        |intros; apply ChoiceRanges.partial_candidate_witness; solve_choice_arithmetic]
      end
  end.

(* Simplify a shared image once before passing it to the subgoals. Keep
   branch candidates intact so membership can supply the inverse directly. *)
Ltac derive_choice_range :=
  lazymatch goal with |- ChoiceRanges.checks _ ?p ?Q =>
    let tree := choice_tree p in change p with tree;
    lazymatch Q with
    | context [ChoiceRanges.partial_candidate] => idtac
    | _ => simplify_choice_image
    end
  end; check_choice_node.

Ltac check_choice_image_with tree image :=
  lazymatch goal with
  | |- choice_coverage_vc _ => apply (ChoiceRanges.coverage tree image)
  | |- fiber_coverage_vc ?L _ => apply (ChoiceRanges.fiber_coverage L tree image)
  end;
  [intro; derive_choice_range
  |let r := fresh "r" in let t := fresh "t" in
   let public := fresh "public" in let member := fresh "member" in
   intros r t ? public member; simplify_choice_image;
   repeat multimatch type of member with context [t ?x] =>
     let E := fresh "public_eq" in assert (E : r x = t x) by
       (apply public; apply (bool_decide_unpack _); vm_compute; reflexivity);
     rewrite <- E in member; clear E end;
   solve_choice_arithmetic].

(** Different policies can yield the same proposal, in particular for
    partial draws. Only check each distinct image once. *)
Ltac check_choice_image :=
  let tree := lazymatch goal with
    | |- choice_coverage_vc ?p => choice_tree p
    | |- fiber_coverage_vc _ ?p => choice_tree p
    end in
  let rec seen image images :=
    lazymatch images with
    | ?previous :: ?rest => first [constr_eq image previous | seen image rest]
    end in
  let rec search policies images :=
    lazymatch policies with
    | ?policy :: ?rest =>
        let image := eval cbn [ChoiceRanges.candidate ChoiceRanges.candidate_with
          ChoiceRanges.candidate_using ChoiceRanges.candidate_with_draw ChoiceRanges.synth_point
          ChoiceRanges.interval_candidate ChoiceRanges.fixed_point_candidate] in (fun r => policy r tree) in
        tryif seen image images then search rest images else
          first [check_choice_image_with tree image | search rest constr:(image :: images)]
    end in
  search constr:([ChoiceRanges.candidate;
                  ChoiceRanges.candidate_with true ChoiceRanges.uses_sample;
                  ChoiceRanges.candidate_with true (fun _ _ => false);
                  ChoiceRanges.candidate_using true ChoiceRanges.fixed_point_candidate;
                  ChoiceRanges.candidate_with_draw true ChoiceRanges.partial_candidate])
         constr:(@nil ((atom -> Z) -> Z -> Prop)).

Ltac check_choice_separation :=
  lazymatch goal with
  | |- completed_nat_separation ?G ?e ?X =>
      let p := open_constr:(_ : integer_choice) in unify e (choice_term p);
      apply (choice_separates G p X)
  | |- completed_fiber_separation ?G ?e ?L ?X =>
      let p := open_constr:(_ : integer_choice) in unify e (choice_term p);
      apply (choice_fiber_separates G p L X)
  end;
  [integer_typing_wf|numeric_environment|choice_scope|check_choice_image].

#[export] Hint Extern 0 (ModeChecking CompletedExecutions ?G ?e ?T) =>
  (lazymatch eval hnf in T with
   | CTResultSep _ _ => apply verified_answer, CheckedCompletedNat
   | CTDot _ (CTResultSep _ _) => apply verified_answer, CheckedCompletedFiber
   end; check_choice_separation) : typeclass_instances.
