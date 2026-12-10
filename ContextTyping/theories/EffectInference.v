From CoreLang Require Import Syntax Sugar SmallStep Instantiation InstantiationProps LocallyNamelessProps OperationalProps.
From ContextTyping Require Import RelationalEffects.
From ContextBase Require Import BaseTactics.

(** Relational annotations decorate erased types. Predicate names refer
    to relations on *pairs* of values supplied by a specification. Arrow
    application consumes just its precondition and produces its result
    contract, including the actual updated state returned by a callback. *)
Inductive effect_type :=
| PublicNat
| SecretNat
| EffectData (erasure : ty) (predicate : positive)
| EffectArrow (argument result : effect_type)
| SameUnit
| PreservingArrow (state : ty) (invariant : positive)
| ExactNat (n : nat)
| PublicBool.
#[global] Instance effect_type_eq_dec : EqDecision effect_type.
Proof. solve_decision. Defined.
Fixpoint erase_effect A :=
  match A with
  | PublicNat | SecretNat | ExactNat _ => TBase TNat | SameUnit => TBase TUnit
  | PublicBool => TBase TBool
  | PreservingArrow T _ => TArrow T T
  | EffectData T _ => T | EffectArrow a b => TArrow (erase_effect a) (erase_effect b)
  end.

Definition effect_model := positive -> value -> value -> Prop.
Definition closed_argument v := fv_value v = ∅ /\ lc_value v.
Definition preserves_left (P : value -> value -> Prop) f :=
  forall x y u, P x y -> steps (tapp f x) (tret u) -> P u y.
Definition preserves_right (P : value -> value -> Prop) g :=
  forall x y v, P x y -> steps (tapp g y) (tret v) -> P x v.
Fixpoint related_value (M : effect_model) T a b : Prop :=
  closed_argument a /\ closed_argument b /\
  match T with
  | PublicNat => exists n, a = vnat n /\ b = vnat n
  | PublicBool => exists flag, a = vconst (cbool flag) /\ b = vconst (cbool flag)
  | ExactNat n => a = vnat n /\ b = vnat n
  | SameUnit => a = vconst cunit /\ b = vconst cunit
  | SecretNat => (exists n, a = vnat n) /\ (exists n, b = vnat n)
  | PreservingArrow _ i => preserves_left (M i) a /\ preserves_right (M i) b
  | EffectData _ i => M i a b
  | EffectArrow A B => forall x y, related_value M A x y -> forall u v,
      steps (tapp a x) (tret u) -> steps (tapp b y) (tret v) -> related_value M B u v
  end.
Lemma related_closed M T a b : related_value M T a b -> closed_argument a /\ closed_argument b.
Proof. destruct T; intros [? [? _]]; auto. Qed.

Lemma returned_closed f a v : closed_argument f -> closed_argument a ->
  steps (tapp f a) (tret v) -> closed_argument v.
Proof.
  intros [F Lf] [A La] R. split.
  - pose proof (steps_fv_subset _ _ R) as H. change (fv_value v ⊆ fv_value f ∪ fv_value a) in H. set_solver.
  - apply lc_ret_iff_value, (steps_regular2 _ _ R).
Qed.

Definition effect_inputs (M : effect_model) (G : gmap atom effect_type) (s t : env) :=
  forall x T, G !! x = Some T -> exists a b,
    s !! x = Some a /\ t !! x = Some b /\ related_value M T a b.

Definition variable_effect (G : gmap atom effect_type) a :=
  match a with vfvar x => G !! x | vconst (cnat n) => Some (ExactNat n) | vconst cunit => Some SameUnit | _ => None end.
(** Orientation switches at arrow domains. Recursion always descends the
    first syntax tree, including in contravariant calls. *)
Fixpoint effect_inclusion (forward : bool) (A B : effect_type) {struct A} :=
  if decide (A = B) then true else match A,B with
  | EffectArrow d r,EffectArrow d' r' =>
      effect_inclusion (negb forward) d d' && effect_inclusion forward r r'
  | ExactNat _,PublicNat | ExactNat _,SecretNat | PublicNat,SecretNat => forward
  | PublicNat,ExactNat _ | SecretNat,ExactNat _ | SecretNat,PublicNat => negb forward
  | _,_ => false end.
Definition contract_subtype := effect_inclusion true.
Lemma effect_inclusion_sound M A B forw : effect_inclusion forw A B = true ->
  forall a b, if forw then related_value M A a b -> related_value M B a b
              else related_value M B a b -> related_value M A a b.
Proof.
  induction A in B,forw |- *; destruct B; cbn [effect_inclusion]; destruct decide as [eq|neq];
    try solve [injection eq; intros; subst; destruct forw; auto | inversion eq; subst; destruct forw; auto | discriminate].
  all: destruct forw; cbn [negb]; try discriminate.
  all: intros OK a b [Ca [Cb rel]]; split; [exact Ca|]; split; [exact Cb|].
  all: tryif match type of OK with context [andb _ _] => idtac end then idtac else (cbn in rel |- *; firstorder).
  all: apply andb_true_iff in OK as [D R]; intros x y arg u v U V.
  - apply (IHA2 _ true R u v). eapply rel; [apply (IHA1 _ false D x y); exact arg|exact U|exact V].
  - apply (IHA2 _ false R u v). eapply rel; [apply (IHA1 _ true D x y); exact arg|exact U|exact V].
Qed.
Lemma contract_subtype_sound M A B a b : contract_subtype A B = true ->
  related_value M A a b -> related_value M B a b.
Proof. intro H; exact (effect_inclusion_sound M A B true H a b). Qed.

Definition infer_call G f a :=
  match variable_effect G f, variable_effect G a with
  | Some (EffectArrow A B), Some C => if contract_subtype C A then Some B else None
  | Some (PreservingArrow T i), Some C =>
      if decide (EffectData T i = C) then Some C else None
  | _, _ => None
  end.

(** These contracts factor into separate left and right obligations.
    A secret guard may select different implementations in the two runs. *)
Definition independent_contract T :=
  match T with PreservingArrow _ _ | ExactNat _ | SecretNat | SameUnit => true | _ => false end.
Lemma independent_cross M T a b c d :
  independent_contract T = true -> related_value M T a b -> related_value M T c d ->
  related_value M T a d.
Proof. destruct T; try discriminate; cbn; tauto. Qed.

Definition infer_selection G yes no :=
  match yes,no with
  | tret a,tret b => match variable_effect G a,variable_effect G b with
    | Some A,Some B => if decide (A = B) then if independent_contract A then Some A else None else None
    | _,_ => None end
  | _,_ => None end.

Lemma selection_value guard a b w : steps (tmatch guard (tret a) (tret b)) (tret w) ->
  w = a \/ w = b.
Proof.
  intro R. destruct (steps_inv _ _ R) as [[E _]|[e [edge rest]]]; [discriminate|].
  inversion edge; subst. inversion H; subst; apply value_steps_self in rest; injection rest; auto.
Qed.

Fixpoint infer_effect fuel (G : gmap atom effect_type) e :=
  match fuel with
  | O => None
  | S n => match e with
    | tret v => variable_effect G v
    | tapp f a => infer_call G f a
    | tmatch (vconst (cbool b)) yes no => infer_effect n G (if b then yes else no)
    | tmatch (vfvar x) yes no =>
      if decide (G !! x = Some PublicBool) then
        let A := infer_effect n G yes in if decide (A = infer_effect n G no) then A else None
      else infer_selection G yes no
    | tprim op a => if decide (variable_effect G a = Some PublicNat) then
      match op with op_eq0 => Some PublicBool | op_plus1 | op_minus1 => Some PublicNat | _ => None end else None
    | tlete rhs body =>
        match infer_effect n G rhs with
        | None => None
        | Some A => let x := fresh_for (dom G ∪ fv_tm body) in
          infer_effect n (<[x := A]> G) (open_tm 0 (vfvar x) body)
        end
    | _ => None end
  end.

Lemma variable_effect_sound M G s t a T :
  closed_env s -> closed_env t -> effect_inputs M G s t -> variable_effect G a = Some T ->
  related_value M T (msubst s a) (msubst t a).
Proof.
  intros Cs Ct inputs. destruct a as [c|x|i|A b|A f]; try discriminate.
  - destruct c; try discriminate. intro E. injection E as <-.
    all: try (intro H; injection H as <-).
    all: repeat match goal with |- context [msubst ?σ (vconst ?c)] =>
      rewrite (msubst_fresh σ (vconst c)) by (change (dom σ ∩ ∅ = ∅); set_solver) end;
      repeat split; try reflexivity; constructor.
  - intro E. destruct (inputs x T E) as [l [r [L [R rel]]]].
  rewrite (msubst_fvar_lookup_closed s x l Cs L), (msubst_fvar_lookup_closed t x r Ct R). exact rel.
Qed.

Lemma effect_inputs_insert M G s t x A a b :
  effect_inputs M G s t -> related_value M A a b ->
  effect_inputs M (<[x := A]> G) (<[x := a]> s) (<[x := b]> t).
Proof.
  intros rows rel y T. rewrite (lookup_insert_Some G x y A). intros [[-> <-]|[Hxy Ht]].
  - exists a,b. split; [apply lookup_insert_eq|]. split; [apply lookup_insert_eq|exact rel].
  - destruct (rows y T Ht) as [u [v [Hu [Hv related]]]]. exists u,v.
    rewrite (lookup_insert_ne s x y a), (lookup_insert_ne t x y b) by congruence. auto.
Qed.

Theorem infer_effect_sound fuel G e T : infer_effect fuel G e = Some T -> lc_tm e ->
  forall M s t, dom s ⊆ dom G -> dom t ⊆ dom G -> closed_env s -> closed_env t -> lc_env s -> lc_env t ->
    effect_inputs M G s t -> forall u v, steps (msubst s e) (tret u) -> steps (msubst t e) (tret v) ->
    related_value M T u v.
Proof.
  induction fuel as [|n IH] in G,e,T |- *; [discriminate|].
  destruct e as [a|rhs body|op a|f a|b p q]; cbn [infer_effect]; try discriminate;
    intros E L M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv.
  - rewrite msubst_ret in Ru,Rv. apply value_steps_self in Ru,Rv. injection Ru as Eu. injection Rv as Ev. subst u v.
    exact (variable_effect_sound M G s t a T Cs Ct rows E).
  - destruct (infer_effect n G rhs) as [A|] eqn:Er; [|discriminate].
    set (x := fresh_for (dom G ∪ fv_tm body)) in *.
    assert (fresh : x ∉ dom G ∪ fv_tm body) by (unfold x; apply fresh_for_not_in).
    destruct (proj1 (lc_lete_iff_body _ _) L) as [Lrhs Lbody].
    rewrite msubst_lete in Ru,Rv. apply reduction_lete in Ru as [a [Ra Rest]].
    apply reduction_lete in Rv as [b [Rb Rest']].
    pose proof (IH G rhs A Er Lrhs M s t Ds Dt Cs Ct Ls Lt rows _ _ Ra Rb) as R.
    destruct (related_closed _ _ _ _ R) as [[CLa LCa] [CLb LCb]].
    rewrite <- (msubst_intro_open_tm body 0 a x s) in Rest by (assumption || set_solver).
    rewrite <- (msubst_intro_open_tm body 0 b x t) in Rest' by (assumption || set_solver).
    eapply (IH _ _ _ E); [apply body_open_tm; [exact Lbody|constructor]| | | | | | | |exact Rest|exact Rest'].
    + rewrite (dom_insert_L s x a), (dom_insert_L G x A); set_solver.
    + rewrite (dom_insert_L t x b), (dom_insert_L G x A); set_solver.
    + now apply map_Forall_insert_2.
    + now apply map_Forall_insert_2.
    + now apply map_Forall_insert_2.
    + now apply map_Forall_insert_2.
    + exact (effect_inputs_insert M G s t x A a b rows R).
  - destruct decide as [Ha|]; try discriminate.
    destruct (variable_effect_sound M G s t a PublicNat Cs Ct rows Ha) as [_ [_ [k [left right]]]].
    rewrite msubst_tprim,left in Ru. rewrite msubst_tprim,right in Rv.
    apply reduction_prim_const in Ru as [c [P ->]]. apply reduction_prim_const in Rv as [d [Q ->]].
    destruct op; try discriminate; injection E as <-; inversion P; inversion Q; subst.
    all: cbn [related_value]; repeat split; first [reflexivity|apply LC_const|eexists; auto].
  - unfold infer_call in E.
    destruct (variable_effect G f) as [[| |Y i|A B| |Y i|k|]|] eqn:F; try discriminate;
      destruct (variable_effect G a) as [C|] eqn:Ha; try discriminate.
    + destruct (contract_subtype C A) eqn:sub; [|discriminate]. injection E as <-.
      destruct (variable_effect_sound M G s t f (EffectArrow A B) Cs Ct rows F) as [_ [_ call]].
      rewrite msubst_tapp in Ru,Rv. eapply call; [eapply contract_subtype_sound; [exact sub|exact (variable_effect_sound M G s t a C Cs Ct rows Ha)]|exact Ru|exact Rv].
    + destruct decide as [<-|]; [|discriminate]. injection E as <-.
      destruct (variable_effect_sound M G s t f (PreservingArrow Y i) Cs Ct rows F) as [Cf [Cg [Pl Pr]]].
      destruct (variable_effect_sound M G s t a (EffectData Y i) Cs Ct rows Ha) as [Ca [Cb P]].
      rewrite msubst_tapp in Ru,Rv. split; [exact (returned_closed _ _ _ Cf Ca Ru)|].
      split; [exact (returned_closed _ _ _ Cg Cb Rv)|]. eapply Pr; [eapply Pl; eassumption|exact Rv].
  - destruct b as [c|guard| | | ]; try discriminate.
    2: { destruct decide as [shared|different].
      { destruct decide as [both|]; try discriminate.
        destruct (variable_effect_sound M G s t (vfvar guard) PublicBool Cs Ct rows shared) as [_ [_ [flag [K J]]]].
        rewrite msubst_tmatch,K in Ru. rewrite msubst_tmatch,J in Rv.
        apply lc_match_iff_parts in L as [_ [Lp Lq]]. destruct flag.
        - apply reduction_match_true in Ru,Rv. exact (IH G p T E Lp M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv).
        - apply reduction_match_false in Ru,Rv. rewrite both in E. exact (IH G q T E Lq M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv). }
      destruct p as [a| | | | ], q as [b| | | | ]; try discriminate.
      unfold infer_selection in E. destruct (variable_effect G a) as [A|] eqn:Ha; try discriminate.
      destruct (variable_effect G b) as [B|] eqn:Hb; try discriminate. destruct decide as [<-|]; try discriminate.
      destruct (independent_contract A) eqn:I; try discriminate. injection E as <-.
      pose proof (variable_effect_sound M G s t a A Cs Ct rows Ha) as P.
      pose proof (variable_effect_sound M G s t b A Cs Ct rows Hb) as Q.
      rewrite msubst_tmatch, !msubst_ret in Ru,Rv. apply selection_value in Ru,Rv.
      destruct Ru as [->| ->], Rv as [->| ->]; eauto using independent_cross. }
    destruct c as [|flag| ]; try discriminate.
    rewrite msubst_tmatch, (msubst_fresh s (vconst (cbool flag))) in Ru by (change (dom s ∩ ∅ = ∅); set_solver).
    rewrite msubst_tmatch, (msubst_fresh t (vconst (cbool flag))) in Rv by (change (dom t ∩ ∅ = ∅); set_solver).
    apply lc_match_iff_parts in L as [_ [Lp Lq]]. destruct flag.
    + apply reduction_match_true in Ru,Rv. exact (IH G p T E Lp M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv).
    + apply reduction_match_false in Ru,Rv. exact (IH G q T E Lq M s t Ds Dt Cs Ct Ls Lt rows u v Ru Rv).
Qed.

Definition state_call f arg store := tlete (tapp f arg) (tapp (vbvar 0) store).
Lemma state_call_intro f a s fn v : lc_value s ->
  steps (tapp f a) (tret fn) -> steps (tapp fn s) (tret v) ->
  steps (state_call f a s) (tret v).
Proof.
  intros L R S. unfold state_call. eapply reduction_lete_intro.
  - exists ∅. intros x _. change (lc_tm (tapp (vfvar x) (open_value 0 (vfvar x) s))).
    rewrite open_rec_lc_value by exact L. auto.
  - exact R.
  - cbn [open_tm open_value]. now rewrite open_rec_lc_value by exact L.
Qed.

(** Introduce the curried relational arrow from the existing state/effect
    specification. Partial closures can differ across calls. The proof
    composes the reductions through the actual intermediate functions. *)
Lemma effect_contract_arrow {S A R} (spec : state_effect_contract S A R) M arg_ty state_ty result_ty
    (arg : A -> value) (state : S -> value) (pack : S -> R -> value) f :
  closed_argument f ->
  (forall a b s t, related_value M arg_ty a b -> related_value M state_ty s t ->
    exists i j u v, a = arg i /\ b = arg j /\ s = state u /\ t = state v /\ effect_pre spec u i v j) ->
  (forall s i t j u r v q, effect_post spec s i t j u r v q ->
    related_value M result_ty (pack u r) (pack v q)) ->
  realizes_effect spec pack (fun s a => state_call f (arg a) (state s)) ->
  related_value M (EffectArrow arg_ty (EffectArrow state_ty result_ty)) f f.
Proof.
  intros cf pre post calls. split; [exact cf|]. split; [exact cf|].
  intros a b args g h Rg Rh. destruct (related_closed _ _ _ _ args) as [ca cb].
  split; [exact (returned_closed _ _ _ cf ca Rg)|]. split; [exact (returned_closed _ _ _ cf cb Rh)|].
  intros s t states u v Ru Rv. destruct (related_closed _ _ _ _ states) as [[_ ls] [_ lt]].
  destruct (pre _ _ _ _ args states) as [i [j [p [q [-> [-> [-> [-> P]]]]]]]].
  destruct (calls _ _ _ _ _ _ P (state_call_intro _ _ _ _ _ ls Rg Ru)
       (state_call_intro _ _ _ _ _ lt Rh Rv)) as [l [r [k [o [-> [-> E]]]]]].
  eapply post. exact E.
Qed.

Lemma curried_results M A B R f g : closed_argument f -> closed_argument g ->
  (forall a b x y u v, related_value M A a b -> related_value M B x y ->
   steps (state_call f a x) (tret u) -> steps (state_call g b y) (tret v) -> related_value M R u v) ->
  related_value M (EffectArrow A (EffectArrow B R)) f g.
Proof.
  intros F G calls. split; [exact F|]. split; [exact G|]. intros a b args l r L E.
  destruct (related_closed _ _ _ _ args) as [Aa Ab].
  split; [exact (returned_closed _ _ _ F Aa L)|]. split; [exact (returned_closed _ _ _ G Ab E)|].
  intros x y uxy u v U V. destruct (related_closed _ _ _ _ uxy) as [[_ X] [_ Y]].
  exact (calls _ _ _ _ _ _ args uxy (state_call_intro _ _ _ _ _ X L U) (state_call_intro _ _ _ _ _ Y E V)).
Qed.
