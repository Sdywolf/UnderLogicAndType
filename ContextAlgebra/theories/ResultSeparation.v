From Stdlib Require Import Setoids.Setoid.

(** Output projections of a relation of completed executions. Predicates are
    compared extensionally, so none of the equivalences requires choice,
    functional extensionality or a decision procedure for reachability. *)
Section ResultSeparation.
  Context {K V : Type} (F : K -> V -> Prop).

  Definition completed_key (a : K) := exists v, F a v.
  Definition observed_result (v : V) := exists a, F a v.

  Definition result_product (domain : K -> Prop) :=
    forall a v, F a v <-> domain a /\ observed_result v.

  Definition result_fibers_agree (domain : K -> Prop) :=
    forall a, domain a -> forall v, F a v <-> observed_result v.

  Definition result_exchange :=
    forall a b x y, F a x -> F b y -> F a y.

  Theorem result_product_iff_fibers domain
      (scoped : forall a v, F a v -> domain a) :
    result_product domain <-> result_fibers_agree domain.
  Proof.
    split.
    - intros product a Ha v. specialize (product a v). tauto.
    - intros fibers a v. split.
      + intro Hv. split; [exact (scoped a v Hv)|exists a; exact Hv].
      + intros [Ha Hv]. apply (proj2 (fibers a Ha v)), Hv.
  Qed.

  Theorem completed_product_iff_exchange :
    result_product completed_key <-> result_exchange.
  Proof.
    split.
    - intros product a b x y Hx Hy. apply (proj2 (product a y)).
      split; [exists x|exists b]; assumption.
    - intros exchange a v. split.
      + intro H. split; [exists v|exists a]; assumption.
      + intros [[x Hx] [b Hb]]. exact (exchange a b x v Hx Hb).
  Qed.

  Theorem total_completed_product domain
      (scoped : forall a v, F a v -> domain a)
      (completes : forall a, domain a -> completed_key a) :
    result_product domain <-> result_product completed_key.
  Proof.
    assert (same : forall a, domain a <-> completed_key a).
    { intro a. split; [apply completes|intros [v Hv]; exact (scoped a v Hv)]. }
    unfold result_product. split; intros product a v; specialize (product a v); specialize (same a); tauto.
  Qed.

  (** Exactly one output capability occurs. Inhabitation excludes the case
      of zero capabilities. Equality of capabilities is pointwise. *)
  Definition singleton_result_capabilities :=
    exists representative, completed_key representative /\
      forall a, completed_key a -> forall v, F a v <-> F representative v.

  Theorem singleton_capabilities_iff :
    singleton_result_capabilities <->
    (exists a, completed_key a) /\ result_product completed_key.
  Proof.
    rewrite completed_product_iff_exchange. split.
    - intros [r [Hr same]]. split; [now exists r|].
      intros a b x y Hx Hy.
      apply (proj2 (same a (ex_intro _ x Hx) y)).
      apply (proj1 (same b (ex_intro _ y Hy) y)), Hy.
    - intros [[r Hr] exchange]. exists r. split; [exact Hr|].
      intros a [x Hx] v. destruct Hr as [y Hy]. split; intro Hv.
      + exact (exchange r a y v Hy Hv).
      + exact (exchange a r x v Hx Hv).
  Qed.

  (** A uniform upper bound and a covering lower bound may be supplied by
      different contracts. Coverage is required in every completed fiber. *)
  Theorem result_separation_over_under (P : V -> Prop)
      (upper : forall a v, F a v -> P v)
      (cover : forall a, completed_key a -> forall v, P v -> F a v) :
    result_product completed_key.
  Proof.
    apply completed_product_iff_exchange. intros a b x y Hx Hy.
    apply cover; [now exists x|exact (upper b y Hy)].
  Qed.

  Theorem unmatched_result_refutes a b x y :
    F a x -> F b y -> ~ F a y -> ~ result_product completed_key.
  Proof.
    intros Hx Hy missing product.
    exact (missing (proj1 completed_product_iff_exchange product a b x y Hx Hy)).
  Qed.
End ResultSeparation.
