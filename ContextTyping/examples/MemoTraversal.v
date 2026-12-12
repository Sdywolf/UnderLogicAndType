From ContextTyping Require Import IterationContracts ObservationTyping RelationalEffects.
From ContextTypingExamples Require Import HigherOrderNI MemoRecords.
From ContextTypeLanguage Require Import Syntax.
From CoreLang Require Import StateExpressions RecordOperations RegisterIteration Sugar NatIteration IndexedList IntegerOperations IntegerExpressions
  BranchSteps ErasedInference BasicTypingProps Instantiation InstantiationProps.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import ListNotations StateExpressions MemoRecords.
Module MemoTraversal.
Definition num := CTOver TNat qual_top.
Definition array := CTArrow num num.
Definition acc := EffectData cache_ty 1%positive.
Definition answer := EffectData cache_ty 2%positive.
Definition state := EffectData TNat 3%positive.
Definition args : list (atom * (context_ty * effect_type)) :=
 [(1%positive,(CTArrow array num,EffectArrow acc PublicNat)); (2%positive,(CTArrow array num,EffectArrow acc PublicNat));
  (3%positive,(CTArrow array num,EffectArrow acc state)); (4%positive,(CTArrow num num,EffectArrow PublicNat PublicNat));
  (5%positive,(CTArrow num (CTArrow num array), EffectArrow PublicNat (EffectArrow state answer)));
  (6%positive,(CTArrow array array,EffectArrow acc answer));
  (7%positive,(CTArrow num (CTArrow num (CTOver TBool qual_top)), EffectArrow PublicNat (EffectArrow PublicNat PublicBool)));
  (8%positive,(CTArrow array (CTArrow num (CTArrow array array)), EffectArrow acc (EffectArrow PublicNat (EffectArrow answer acc))));
  (9%positive,(array,acc)); (10%positive,(num,PublicNat)); (11%positive,(CTArrow array num,EffectArrow acc PublicNat));
  (12%positive,(num,PublicNat))].
Definition environment := fold_right (fun '(x,(T,_)) G => CtxComma (CtxBind x T) G) CtxEmpty args.
Definition declarations : gmap atom effect_type := fold_right (fun '(x,(_,T)) G => <[x:=T]>G) ∅ args.

Definition cache_step stage key store lookup cb hit equal save :=
  let n := Apply (Given stage) Current in
  let initial := Primitive op_eq0 n in
  let old := Apply (Given key) Current in
  let q := Choose initial old (Apply (Given lookup) (Primitive op_minus1 n)) in
  let miss := app2 (Given cb) q (Apply (Given store) Current) in
  let result := Choose initial miss (Choose (app2 (Given equal) q old) (Apply (Given hit) Current) miss) in
  Apply (app2 (Given save) Current q) result.
Definition client a b c d f g h p seed n obs := tlete
  (tapp (iterate cache_ty seed (reader cache_ty (cache_step a b c d f g h p))) n) (tapp obs (vbvar 0)).
Definition program := client (vfvar 1%positive) (vfvar 2%positive) (vfvar 3%positive) (vfvar 4%positive)
  (vfvar 5%positive) (vfvar 6%positive) (vfvar 7%positive) (vfvar 8%positive) (vfvar 9%positive)
  (vfvar 10%positive) (vfvar 11%positive).
Definition target := CTDot {[LVFree 12%positive]} (CTPersist num).
Inductive same_history : list nat -> list nat -> Prop :=
| histories_empty : same_history [] []
| histories_frame n k a s t l r : same_history l r ->
    same_history (frame n k a s l) (frame n k a t r).

Section Cache.
Context {S : Type} `{Countable S}.
Definition encoded_cache n k a (s : S) tail := cache n k a (encode_nat s) tail.
Definition encoded_response a (s : S) := reply a (encode_nat s).
Definition state_pair a b := exists s t : S, a = vnat (encode_nat s) /\ b = vnat (encode_nat t).
Definition answer_pair a b := exists z s t, a = encoded_response z s /\ b = encoded_response z t.
Definition history_pair a b := exists n k z s t l r, a = encoded_cache n k z s l /\ b = encoded_cache n k z t r /\ same_history l r.
Definition model : effect_model := fun i => match i with xH => history_pair | xO xH => answer_pair | _ => state_pair end.
Definition annotated := public_nat_context environment declarations model.
Example component_checked : check_security_type CompletedExecutions annotated program target = Verified.
Proof. reflexivity. Qed.
Example component_total : check_security_type TotalCorrectness annotated program target = Unknown.
Proof. reflexivity. Qed.
Definition unframed := public_nat_context environment
  (<[5%positive := EffectArrow PublicNat (EffectArrow state (EffectData cache_ty 4%positive))]> declarations) model.
Example missing_response_contract :
  check_security_type CompletedExecutions unframed program target = Unknown.
Proof. reflexivity. Qed.
Definition projection := RegisterIteration.field.
Lemma encoded_closed xs : closed_argument (list_reader xs).
Proof. split; [apply list_reader_closed|apply list_reader_lc]. Qed.
Lemma public_value n : related_value model PublicNat (vnat n) (vnat n).
Proof. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto. Qed.
Lemma field_closed k : closed_argument (projection k).
Proof. split; [reflexivity|apply record_field_scope]. Qed.
Definition public_index len k := if Nat.ltb k len then k else Datatypes.S (Datatypes.S len).
Definition history_field k := 4*k+2.
Lemma history_agrees l r : same_history l r -> forall k, nth (history_field k) l 0 = nth (history_field k) r 0.
Proof.
  intro related. induction related; intro j; [reflexivity|]. destruct j; [reflexivity|].
  replace (history_field (Datatypes.S j)) with (4+history_field j) by (unfold history_field; lia).
  apply IHrelated.
Qed.
Lemma projected_cache n k a (s t : S) l r field : same_history l r ->
  field = 0 \/ field = 1 \/ (exists j, field = history_field j) ->
  nth field (frame n k a (encode_nat s) l) 0 = nth field (frame n k a (encode_nat t) r) 0.
Proof. intros R [->|[->|[j ->]]]; try reflexivity. now apply history_agrees, histories_frame. Qed.
Lemma public_projection field : (field = 0 \/ field = 1 \/ (exists j, field = history_field j)) ->
  related_value model (EffectArrow acc PublicNat) (projection field) (projection field).
Proof.
  intros P. split; [apply field_closed|]. split; [apply field_closed|].
  intros u v [_ [_ [n [k [a [s [t [l [r [-> [-> Hhist]]]]]]]]]]] x y R T.
  apply record_field_run in R,T. subst x y.
  rewrite (projected_cache n k a s t l r field Hhist P). apply public_value.
Qed.
Lemma state_projection : related_value model (EffectArrow acc state) (projection 3) (projection 3).
Proof.
  split; [apply field_closed|]. split; [apply field_closed|].
  intros u v [_ [_ [n [k [a [s [t [l [r [-> [-> Hhist]]]]]]]]]]] x y R T.
  apply record_field_run in R,T. subst x y. split; [split; [reflexivity|constructor]|].
  split; [split; [reflexivity|constructor]|]. exists s,t; auto.
Qed.
Definition keys (qs : list Z) := map (fun q : Z => encode_nat q) qs.
Lemma request_reader qs : related_value model (EffectArrow PublicNat PublicNat) (list_reader (keys qs)) (list_reader (keys qs)).
Proof.
  split; [apply encoded_closed|]. split; [apply encoded_closed|]. intros a b [_ [_ [n [-> ->]]]] u v U V.
  apply read_list in U,V. subst; apply public_value.
Qed.
Lemma equality_binding : related_value model (EffectArrow PublicNat (EffectArrow PublicNat PublicBool)) equal_integers equal_integers.
Proof.
  apply curried_results; [split; [reflexivity|apply equal_scope]|split; [reflexivity|apply equal_scope]|].
  intros a b x y u v [_ [_ [i [-> ->]]]] [_ [_ [j [-> ->]]]] U V.
  rewrite <- (int_value_of_nat i), <- (int_value_of_nat j) in U,V. apply equal_integers_run in U,V.
  subst u v. split; [split; [reflexivity|constructor]|]. split; [split; [reflexivity|constructor]|]. eexists; auto.
Qed.
Lemma hit_binding : related_value model (EffectArrow acc answer) cached cached.
Proof.
  split; [apply cached_scope|]. split; [apply cached_scope|].
  intros u v [_ [_ [n [k [a [s [t [l [r [-> [-> Hhist]]]]]]]]]]] x y R T.
  apply cached_run in R,T. subst x y. split; [apply encoded_closed|]. split; [apply encoded_closed|]. exists a,s,t; auto.
Qed.
Lemma write_binding : related_value model (EffectArrow acc (EffectArrow PublicNat (EffectArrow answer acc))) writer writer.
Proof.
  split; [apply writer_scope|]. split; [apply writer_scope|].
  intros u v [_ [_ [n [k [a [s [t [l [r [-> [-> Hhist]]]]]]]]]]] x y R T.
  apply writer_first in R,T; try apply encoded_closed. subst x y. split; [apply partial_closed,encoded_closed|].
  split; [apply partial_closed,encoded_closed|]. intros u v [_ [_ [key [-> ->]]]] x y R T.
  apply writer_second in R,T; try apply encoded_closed. subst x y. split; [apply save_closed,encoded_closed|].
  split; [apply save_closed,encoded_closed|]. intros u v [_ [_ [z [s' [t' [-> ->]]]]]] x y R T.
  apply save_run in R,T. subst x y. split; [apply encoded_closed|]. split; [apply encoded_closed|].
  exists (Datatypes.S n),key,z,s',t', (frame n k a (encode_nat s) l),(frame n k a (encode_nat t) r).
  repeat split; now constructor.
Qed.

Variable source : Z -> S -> computation (Z*S).
Definition implements cb := forall q s w,
  steps (state_call cb (int_value q) (vnat (encode_nat s))) (tret w) <->
  exists a t, image (source q s) (a,t) /\ w = encoded_response (encode_nat a) t.
Lemma callback_binding cb (g : Z -> Z) : closed_argument cb -> implements cb ->
  (forall q s a t, image (source q s) (a,t) -> a = g q) ->
  related_value model (EffectArrow PublicNat (EffectArrow state answer)) cb cb.
Proof.
  intros C calls graph. apply curried_results; try exact C.
  intros a b x y u v [_ [_ [n [-> ->]]]] [_ [_ [s [t [-> ->]]]]] U V.
  rewrite <- (int_value_of_nat n) in U,V. apply calls in U as [l [s' [L ->]]].
  apply calls in V as [r [t' [R ->]]]. rewrite (graph _ _ _ _ L),(graph _ _ _ _ R).
  split; [apply encoded_closed|]. split; [apply encoded_closed|]. eexists; exists s',t'; auto.
Qed.
Definition seed s := encoded_cache 0 0 0 s [].
Definition observer len k := projection (history_field (public_index len k)).
Definition row cb qs s k : env := <[1%positive := projection 0]> (<[2%positive := projection 1]>
  (<[3%positive := projection 3]> (<[4%positive := list_reader (keys qs)]> (<[5%positive := cb]>
  (<[6%positive := cached]> (<[7%positive := equal_integers]> (<[8%positive := writer]>
  (<[9%positive := seed s]> (<[10%positive := vnat (Datatypes.S (length qs))]>
  (<[11%positive := observer (length qs) k]> {[12%positive := vnat (encode_nat (qs,k))]})))))))))).
Lemma source_rows cb qs s t k : related_value model (EffectArrow PublicNat (EffectArrow state answer)) cb cb ->
  effect_inputs model declarations (row cb qs s k) (row cb qs t k).
Proof.
  intro C. unfold row,declarations,args; cbn [fold_right]. repeat apply effect_inputs_insert.
  - intros x T Hx. rewrite lookup_empty in Hx; discriminate.
  - apply public_value.
  - apply public_projection; right; right; eauto.
  - apply public_value.
  - split; [apply encoded_closed|]. split; [apply encoded_closed|]. exists 0,0,0,s,t,[],[]; repeat split; constructor.
  - apply write_binding.
  - apply equality_binding.
  - apply hit_binding.
  - exact C.
  - apply request_reader.
  - apply state_projection.
  - apply public_projection; auto.
  - apply public_projection; auto.
Qed.
Definition step qs cb := cache_step (projection 0) (projection 1) (projection 3) (list_reader (keys qs))
    cb cached equal_integers writer.
Definition update qs cb := reader cache_ty (step qs cb).
Lemma step_scope qs cb : lc_value cb -> scoped (step qs cb).
Proof.
  intro C. unfold step,cache_step. cbn [app2 scoped]. repeat split;
  first [exact C|apply field_closed|apply list_reader_lc|apply writer_scope|apply cached_scope|apply equal_scope].
Qed.
Definition started n q key saved s : computation (Z*S) :=
  if Nat.eqb n 0 then source q s else if Z.eqb q key then finish (saved,s) else source q s.
Definition request n key (qs : list Z) := if Nat.eqb n 0 then key else nth (Nat.pred n) qs 0%Z.
Lemma step_results cb qs n key saved s tail w : closed_argument cb -> implements cb ->
  let old := encoded_cache n (encode_nat key) (encode_nat saved) s tail in
  let q := request n key qs in
  (steps (tapp (update qs cb) old) (tret w) <->
   exists a t, image (started n q key saved s) (a,t) /\
    w = encoded_cache (Datatypes.S n) (encode_nat q) (encode_nat a) t (frame n (encode_nat key) (encode_nat saved) (encode_nat s) tail)).
Proof.
  intros C calls old q. unfold update. rewrite reader_exact by (apply encoded_closed || apply step_scope,C).
  set (stage := Apply (Given (projection 0)) Current).
  set (initial := Primitive op_eq0 stage).
  set (last := Apply (Given (projection 1)) Current).
  set (read := Apply (Given (list_reader (keys qs))) (Primitive op_minus1 stage)).
  set (ask := Choose initial last read).
  set (store := Apply (Given (projection 3)) Current).
  set (miss := app2 (Given cb) ask store).
  set (hit := Apply (Given cached) Current).
  set (cmp := app2 (Given equal_integers) ask last).
  set (result := Choose initial miss (Choose cmp hit miss)).
  match goal with |- _ <-> ?rhs => change (outputs old (Apply (app2 (Given writer) Current ask) result) w <-> rhs) end.
  assert (N : returns old stage (vnat n)) by (eapply app_returns; [apply given_returns|apply current_returns|apply record_field_run]).
  assert (I : returns old initial (bool_value (Nat.eqb n 0))) by now apply zero_returns.
  assert (K : returns old last (int_value key)) by (eapply app_returns; [apply given_returns|apply current_returns|apply record_field_run]).
  assert (P : returns old store (vnat (encode_nat s))) by (eapply app_returns; [apply given_returns|apply current_returns|apply record_field_run]).
  assert (A : returns old ask (int_value q)).
  { intro u. unfold ask. rewrite (choosing _ _ _ _ _ _ I). unfold q,request. destruct (Nat.eqb n 0); [apply K|].
    assert (rd : runs_to (tapp (list_reader (keys qs)) (vnat (Nat.pred n))) (int_value (nth (Nat.pred n) qs 0%Z))).
    { intro z. rewrite (read_list _ _ z). unfold keys,int_value.
      change (z = vnat (nth (Nat.pred n) (map (fun x : Z => encode_nat x) qs) (encode_nat 0%Z)) <-> z = vnat (encode_nat (nth (Nat.pred n) qs 0%Z))).
      now rewrite map_nth. }
    eapply app_returns; [apply given_returns|now apply pred_returns|exact rd]. }
  assert (D : returns old cmp (bool_value (Z.eqb q key))).
  { intro u. unfold cmp. rewrite (app2_outputs _ _ _ _ _ _ _ _ (given_returns _ _) A K (LC_const _)).
    apply equal_integers_run. }
  assert (M : forall v, outputs old miss v <-> exists a t, image (source q s) (a,t) /\ v = encoded_response (encode_nat a) t).
  { intro v. unfold miss. rewrite (app2_outputs _ _ _ _ _ _ _ _ (given_returns _ _) A P (LC_const _)). apply calls. }
  assert (B : returns old hit (encoded_response (encode_nat saved) s)).
  { eapply app_returns; [apply given_returns|apply current_returns|apply cached_run]. }
  assert (step_answer : forall v, outputs old result v <-> exists a t, image (started n q key saved s) (a,t) /\ v = encoded_response (encode_nat a) t).
  { intro v. unfold result,started. rewrite (choosing _ _ _ _ _ _ I). destruct (Nat.eqb n 0); [apply M|].
    rewrite (choosing _ _ _ _ _ _ D). destruct (Z.eqb q key); [|apply M]. rewrite (B v).
    split; [intros ->; exists saved,s; split; reflexivity|intros [a [t [R ->]]]; inversion R; reflexivity]. }
  assert (W : returns old (app2 (Given writer) Current ask) (save old (int_value q))).
  { eapply app_returns; [eapply app_returns; [apply given_returns|apply current_returns|apply writer_first,encoded_closed]|exact A|
     apply writer_second,encoded_closed]. }
  split.
  - intros [f [v [F [V R]]]]. apply W in F. subst f. apply step_answer in V as [a [t [D' ->]]]. apply save_run in R.
    exists a,t; auto.
  - intros [a [t [D' ->]]]. exists (save old (int_value q)),(encoded_response (encode_nat a) t).
    split; [apply W; reflexivity|]. split; [apply step_answer; eauto|apply save_run; reflexivity].
Qed.
Lemma instantiate_client (σ : env) a b c d f g h p seed0 n obs :
  msubst σ (client a b c d f g h p seed0 n obs) =
  client (msubst σ a) (msubst σ b) (msubst σ c) (msubst σ d) (msubst σ f) (msubst σ g)
    (msubst σ h) (msubst σ p) (msubst σ seed0) (msubst σ n) (msubst σ obs).
Proof.
  pattern σ. match goal with |- ?P σ => refine (fin_maps.map_fold_ind P _ _ σ) end; cbv beta; unfold msubst.
  - reflexivity.
  - intros x v r Hfresh Hfold IH. rewrite !Hfold. exact (f_equal (fun t : tm => tm_subst x v t) IH).
Qed.
Lemma source_instantiation cb qs s k : closed_argument cb ->
  msubst (row cb qs s k) program =
  tlete (tapp (iterate cache_ty (seed s) (update qs cb)) (vnat (Datatypes.S (length qs)))) (tapp (observer (length qs) k) (vbvar 0)).
Proof.
  intros [C L]. assert (E : closed_env (row cb qs s k)).
  { unfold row,closed_env. repeat apply map_Forall_insert_2; first [exact C|apply list_reader_closed|
    apply (proj1 (encoded_closed _))|reflexivity|apply map_Forall_empty]. }
  unfold program. rewrite instantiate_client. repeat match goal with |- context [msubst ?σ (vfvar ?x)] =>
    rewrite (msubst_fvar_lookup_closed σ x _ E eq_refl) end. reflexivity.
Qed.

Definition reads_history fields answers :=
  forall k, nth (history_field k) fields 0 = nth k answers 0.
Lemma read_frame n k a s tail suffix : reads_history tail suffix -> reads_history (frame n k a s tail) (a :: suffix).
Proof.
  intros reads [|j]; [reflexivity|]. replace (history_field (Datatypes.S j)) with (4+history_field j) by (unfold history_field; lia).
  apply reads.
Qed.
Lemma seeded s : reads_history (frame 0 0 0 (encode_nat (s:S)) []) [0].
Proof. apply read_frame. intros k. destruct k; reflexivity. Qed.
Definition observes_index k v w := steps (tapp (projection (history_field k)) v) (tret w).
Lemma traverse cb qs prefix rest key saved s tail suffix idx w : closed_argument cb -> implements cb ->
  qs = prefix ++ rest ->
  let n := Datatypes.S (length prefix) in
  let words := frame n (encode_nat key) (encode_nat saved) (encode_nat s) tail in
  reads_history words suffix ->
  ((exists v, iterates (update qs cb) (list_reader words) (length rest) v /\ observes_index idx v w) <->
    exists ys, image (Memo.requests source rest key saved s) ys /\ w = vnat (nth idx (rev (keys ys) ++ suffix) 0)).
Proof.
  intros C calls. induction rest as [|next rest IH] in prefix,key,saved,s,tail,suffix |- *; intros whole n words read.
  - split.
    + intros [v [R O]]. inversion R; subst. exists []; split; [reflexivity|]. apply record_field_run in O.
      change (w = vnat (nth idx suffix 0)). now rewrite <- read.
    + intros [ys [R ->]]. change ([] = ys) in R. subst ys. exists (list_reader words); split; [constructor|].
      apply record_field_run. change (vnat (nth idx suffix 0) = vnat (nth (history_field idx) words 0)). now rewrite read.
  - assert (at_pos : request n key qs = next).
    { unfold n, request. cbn [Nat.eqb Nat.pred]. rewrite whole,app_nth2 by lia. now rewrite Nat.sub_diag. }
    assert (list_next : qs = (prefix ++ [next]) ++ rest) by (rewrite <- app_assoc; exact whole).
    assert (count_next : Datatypes.S (length (prefix ++ [next])) = Datatypes.S n) by (unfold n; rewrite length_app; cbn; lia).
    assert (go : forall a t, (exists v, iterates (update qs cb) (encoded_cache (Datatypes.S n) (encode_nat next) (encode_nat a) t words) (length rest) v /\ observes_index idx v w) <->
      exists ys, image (Memo.requests source rest next a t) ys /\ w = vnat (nth idx (rev (keys ys) ++ encode_nat a :: suffix) 0)).
    { intros a t. specialize (IH (prefix ++ [next]) next a t words (encode_nat a::suffix) list_next).
      cbv zeta in IH. rewrite count_next in IH. apply IH. now apply read_frame. }
    split.
    + intros [v [R O]]. apply iterates_cons in R as [u [first later]].
      apply (step_results cb qs n key saved s tail u C calls) in first. cbv zeta in first. rewrite at_pos in first.
      destruct first as [a [t [R ->]]]. destruct (proj1 (go a t) (ex_intro _ v (conj later O))) as [ys [tail_run out]].
      exists (a :: ys). split.
      * cbn [Memo.requests]. apply image_bind. exists (a,t); split; [unfold started,n in R; cbn [Nat.eqb] in R; destruct (Z.eqb next key); exact R|]. apply image_bind. exists ys; split; [exact tail_run|reflexivity].
      * unfold keys in *. cbn [map rev]. rewrite <- app_assoc. exact out.
    + intros [ys [R out]]. cbn [Memo.requests] in R. apply image_bind in R as [[a t] [R later]].
      apply image_bind in later as [ys' [Y result]]. change (a :: ys' = ys) in result. subst ys.
      unfold keys in out. cbn [map rev] in out. rewrite <- app_assoc in out.
      destruct (proj2 (go a t) (ex_intro _ ys' (conj Y out))) as [v [later obs]].
      exists v; split; [apply iterates_cons|exact obs].
      exists (encoded_cache (Datatypes.S n) (encode_nat next) (encode_nat a) t words); split; [|exact later].
      apply (step_results cb qs n key saved s tail _ C calls). cbv zeta. rewrite at_pos. exists a,t; split; [unfold started,n; cbn [Nat.eqb]; destruct (Z.eqb next key); exact R|reflexivity].
Qed.
Lemma request_length qs key saved s ys : image (Memo.requests source qs key saved s) ys -> length ys = length qs.
Proof.
  induction qs as [|q qs IH] in key,saved,s,ys |- *; cbn [Memo.requests].
  - intros <-; reflexivity.
  - intro R. apply image_bind in R as [[a t] [_ R]]. apply image_bind in R as [rest [R <-]]. cbn. f_equal; eapply IH; exact R.
Qed.
Definition list_view ys k := nth k (rev (keys ys)) 0.
Lemma final_read (qs ys : list Z) init k : length ys = length qs ->
  nth (public_index (length qs) k) (rev (keys ys) ++ [init;0]) 0 = list_view ys k.
Proof.
  intros len. unfold public_index,list_view. assert (lengths : length (rev (keys ys)) = length qs).
  { unfold keys. now rewrite length_rev,length_map. }
  destruct (Nat.ltb_spec k (length qs)).
  - apply app_nth1; lia.
  - rewrite !nth_overflow; [reflexivity|lia|rewrite length_app; cbn; lia].
Qed.
Theorem source_observations cb qs s k w : closed_argument cb -> implements cb ->
  (steps (msubst (row cb qs s k) program) (tret w) <->
   exists ys, image (Memo.program source qs s) ys /\ w = vnat (list_view ys k)).
Proof.
  intros C calls. rewrite source_instantiation by exact C. rewrite reduction_lete_iff.
  2: { exists ∅; intros x _. change (lc_tm (tapp (observer (length qs) k) (vfvar x))). apply LC_app; [apply field_closed|constructor]. }
  set (idx := public_index (length qs) k).
  assert (L : lc_value (update qs cb)) by (apply reader_scoped,step_scope,C).
  assert (first : forall v, steps (tapp (update qs cb) (seed s)) (tret v) <->
    exists a t, image (source 0%Z s) (a,t) /\ v = encoded_cache 1 0 (encode_nat a) t (frame 0 0 0 (encode_nat s) [])).
  { intro v. exact (step_results cb qs 0 0%Z 0%Z s [] v C calls). }
  assert (rest : forall a t, (exists v, iterates (update qs cb) (encoded_cache 1 0 (encode_nat a) t (frame 0 0 0 (encode_nat s) [])) (length qs) v /\
     observes_index idx v w) <-> exists ys, image (Memo.requests source qs 0%Z a t) ys /\ w = vnat (list_view ys k)).
  { intros a t. rewrite (traverse cb qs [] qs 0%Z a t (frame 0 0 0 (encode_nat s) []) [encode_nat a;0] idx w C calls eq_refl
      (read_frame _ _ _ _ _ _ (seeded s))).
    split; intros [ys [R V]]; exists ys; split; try assumption.
    all: unfold idx in *; rewrite (final_read qs ys _ k (request_length _ _ _ _ _ R)) in *; exact V. }
  split.
  - intros [f [R V]]. apply iterate_completions in R; [|apply encoded_closed|exact L]. apply iterates_cons in R as [v [F R]].
    apply first in F as [a [t [F ->]]]. destruct (proj1 (rest a t) (ex_intro _ f (conj R V))) as [ys [Y out]].
    exists ys; split; [apply image_bind; exists (a,t); auto|exact out].
  - intros [ys [R out]]. apply image_bind in R as [[a t] [F Y]].
    destruct (proj2 (rest a t) (ex_intro _ ys (conj Y out))) as [v [R V]].
    exists v; split; [|exact V]. apply iterate_completions; [apply encoded_closed|exact L|].
    apply iterates_cons. eexists; split; [apply first; eauto|exact R].
Qed.
Lemma all_answers ys zs : length ys = length zs -> (forall k, list_view ys k = list_view zs k) <-> ys = zs.
Proof.
  intro len. split; [|intros -> k; reflexivity]. intro agree.
  assert (E : rev (keys ys) = rev (keys zs)).
  { apply (@nth_ext nat _ _ 0 0); [unfold keys; rewrite !length_rev,!length_map; exact len|intros k _; apply agree]. }
  apply (f_equal (@rev nat)) in E. rewrite !rev_involutive in E.
  induction ys as [|a ys IH] in zs,len,E |- *; destruct zs as [|b zs]; try reflexivity; try discriminate.
  injection E as Eq Es. apply (inj encode_nat) in Eq. subst b. f_equal. apply IH; [now injection len|exact Es].
Qed.

(** The component-wise proof above checks public data flow through the
    whole expression. At the iterator boundary we also check the graph
    relating the key and answer of each actual cache update. *)
Variable g : Z -> Z.
Definition entry_ok (n : nat) (key saved : Z) (l r : list nat) :=
  match n with
  | 0 => key = 0%Z /\ saved = 0%Z /\ l = [] /\ r = []
  | Datatypes.S _ => saved = g key
  end.
Definition cache_pair a b :=
  exists n key saved s t l r,
    a = encoded_cache n (encode_nat key) (encode_nat saved) s l /\
    b = encoded_cache n (encode_nat key) (encode_nat saved) t r /\
    same_history l r /\ entry_ok n key saved l r.
Definition invariant_model : effect_model := fun _ => cache_pair.
Definition loop_env := CtxComma (CtxBind 1%positive (CTArrow array array))
  (CtxComma (CtxBind 9%positive array) (CtxComma (CtxBind 10%positive num)
  (CtxComma (CtxBind 11%positive (CTArrow array num)) (CtxBind 12%positive num)))).
Definition loop_types : gmap atom effect_type :=
  <[1%positive := EffectArrow acc acc]> (<[9%positive := acc]> (<[10%positive := PublicNat]>
  (<[11%positive := EffectArrow acc PublicNat]> {[12%positive := PublicNat]}))).
Definition checked_cache := public_nat_context loop_env loop_types invariant_model.
Definition loop_program := tlete
  (tapp (iterate cache_ty (vfvar 9%positive) (vfvar 1%positive)) (vfvar 10%positive))
  (tapp (vfvar 11%positive) (vbvar 0)).
Example cache_checked : check_security_type CompletedExecutions checked_cache loop_program target = Verified.
Proof. reflexivity. Qed.
Example total_result : check_security_type TotalCorrectness checked_cache loop_program target = Unknown.
Proof. reflexivity. Qed.
Example unpreserved_step : check_security_type CompletedExecutions
  (public_nat_context loop_env (<[1%positive := EffectArrow acc answer]> loop_types) invariant_model)
  loop_program target = Unknown.
Proof. reflexivity. Qed.

Lemma update_closed qs cb : closed_argument cb -> closed_argument (update qs cb).
Proof.
  intros [F L]. split; [|apply reader_scoped,step_scope,L].
  unfold update,step,cache_step,reader.
  cbn [code app2 fv_value fv_tm at_slot deeper]. rewrite F, list_reader_closed. reflexivity.
Qed.
Lemma answer_graph n key saved s q a t l r :
  (forall q s a t, image (source q s) (a,t) -> a = g q) ->
  entry_ok n key saved l r -> image (started n q key saved s) (a,t) -> a = g q.
Proof.
  intros graph valid. unfold started. destruct n as [|n]; cbn [Nat.eqb].
  - apply graph.
  - destruct (Z.eqb_spec q key) as [->|different]; [|apply graph].
    change ((saved,s) = (a,t) -> a = g key). intros E; inversion E; subst. exact valid.
Qed.
Lemma update_contract cb qs : closed_argument cb -> implements cb ->
  (forall q s a t, image (source q s) (a,t) -> a = g q) ->
  related_value invariant_model (EffectArrow acc acc) (update qs cb) (update qs cb).
Proof.
  intros C calls graph. split; [now apply update_closed|]. split; [now apply update_closed|].
  intros u v [_ [_ [n [key [saved [s [t [l [r [-> [-> [hist valid]]]]]]]]]]]] x y U V.
  apply (step_results cb qs n key saved s l x C calls) in U.
  apply (step_results cb qs n key saved t r y C calls) in V.
  destruct U as [a [s' [L ->]]]. destruct V as [b [t' [R ->]]].
  pose proof (answer_graph _ _ _ _ _ _ _ _ _ graph valid L) as Ea.
  pose proof (answer_graph _ _ _ _ _ _ _ _ _ graph valid R) as Eb.
  subst a b. split; [apply encoded_closed|]. split; [apply encoded_closed|].
  exists (Datatypes.S n), (request n key qs), (g (request n key qs)), s',t',
    (frame n (encode_nat key) (encode_nat saved) (encode_nat s) l),
    (frame n (encode_nat key) (encode_nat saved) (encode_nat t) r).
  repeat split; now constructor.
Qed.

Definition loop_row cb qs s k : env := <[1%positive := update qs cb]> (<[9%positive := seed s]>
  (<[10%positive := vnat (Datatypes.S (length qs))]> (<[11%positive := observer (length qs) k]>
    {[12%positive := vnat (encode_nat (qs,k))]}))).
Lemma valid_loop_rows cb qs s t k : closed_argument cb -> implements cb ->
  (forall q s a t, image (source q s) (a,t) -> a = g q) ->
  effect_inputs invariant_model loop_types (loop_row cb qs s k) (loop_row cb qs t k).
Proof.
  intros C calls graph. unfold loop_row,loop_types. repeat apply effect_inputs_insert.
  - intros x T Hx. rewrite lookup_empty in Hx; discriminate.
  - apply public_value.
  - split; [apply field_closed|]. split; [apply field_closed|].
    intros u v [_ [_ [n [key [saved [a [b [l [r [-> [-> [hist _]]]]]]]]]]]] x y U V.
    unfold observer in U,V. apply record_field_run in U,V. subst x y.
    rewrite (projected_cache n _ _ a b l r _ hist ltac:(right;right;eauto)). apply public_value.
  - apply public_value.
  - split; [apply encoded_closed|]. split; [apply encoded_closed|].
    exists 0,0%Z,0%Z,s,t,[],[]. repeat split; constructor.
  - now apply update_contract.
Qed.
Lemma same_loop cb qs s k : closed_argument cb ->
  msubst (loop_row cb qs s k) loop_program = msubst (row cb qs s k) program.
Proof.
  intro C. rewrite source_instantiation by exact C.
  assert (closed : closed_env (loop_row cb qs s k)).
  { unfold loop_row,closed_env. repeat apply map_Forall_insert_2;
      first [exact (proj1 (update_closed qs cb C))|apply list_reader_closed|reflexivity|apply map_Forall_empty]. }
  unfold loop_program. rewrite msubst_lete, !msubst_tapp, instantiate_iteration.
  repeat match goal with |- context [msubst ?σ (vfvar ?x)] =>
    rewrite (msubst_fvar_lookup_closed σ x _ closed eq_refl) end.
  rewrite (msubst_fresh _ (vbvar 0)) by set_solver.
  reflexivity.
Qed.
End Cache.

Example wrong_cached_answer :
  let bad := encoded_cache 1 (encode_nat 0%Z) (encode_nat 1%Z) tt (frame 0 0 0 (encode_nat tt) []) in
  ~ cache_pair (S:=unit) (fun _ => 0%Z) bad bad.
Proof.
  cbv zeta. intros [n [key [saved [s [t [l [r [E [_ [_ valid]]]]]]]]]].
  injection E as En Ek Ea Et. subst n. cbn [entry_ok] in valid. subst saved. discriminate.
Qed.

End MemoTraversal.
