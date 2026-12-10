From ContextTypeLanguage Require Import Syntax.
From ContextAlgebra Require Import ResultSeparation.
From ContextTyping Require Import ObservationContexts CompletedChecking ContextSynthesis.
From Stdlib Require Import Bool.

(** The true input diverges. The false input can complete with either
    boolean. Checking the input domain instead of the completed domain
    would lose this positive GNI result. *)
Module SeparationModes.
Definition partial (secret : bool) : computation bool :=
  if secret then diverge else choose (finish true) (finish false).
Definition completed secret out := observable (partial secret) out.

Lemma partial_completed secret out : completed secret out <-> secret = false.
Proof.
  unfold completed. rewrite observable_exact. destruct secret, out; cbn; intuition discriminate.
Qed.

Example partial_separated : result_product completed (completed_key completed).
Proof.
  apply completed_product_iff_exchange. intros a b x y Hax _.
  apply partial_completed. now apply partial_completed in Hax.
Qed.

Example full_input_product_fails : ~ result_product completed (fun _ => True).
Proof.
  intro product. assert (observed_result completed false) as seen.
  { exists false. now apply partial_completed. }
  pose proof (proj2 (product true false) (conj I seen)) as H.
  apply partial_completed in H. discriminate.
Qed.

Example shared_capability_has_two_values :
  singleton_result_capabilities completed /\ completed false true /\ completed false false.
Proof.
  split.
  - apply singleton_capabilities_iff. split; [|exact partial_separated].
    exists false, true. now apply partial_completed.
  - split; now apply partial_completed.
Qed.

Example empty_completed_product :
  result_product (fun _ _ : bool => False) (completed_key (fun _ _ : bool => False)).
Proof. apply completed_product_iff_exchange. intros a b x y []. Qed.

Example empty_has_no_capability :
  ~ singleton_result_capabilities (fun _ _ : bool => False).
Proof. intros [a [[v []] _]]. Qed.

(** A merged Under bound sees both booleans, although each secret has only
    one. A validated missing output refutes the product. *)
Example merged_under_is_insufficient :
  (forall v : bool, observed_result (@eq bool) v) /\
  ~ result_product (@eq bool) (completed_key (@eq bool)).
Proof.
  split; [intro v; now exists v|].
  apply (unmatched_result_refutes (@eq bool) true false true false);
    congruence.
Qed.

(** The total guard rejects divergence. The completed mode can certify
    separation without deriving an Under guarantee or an execution witness. *)
Definition divergent_target := CTResultSep ∅ (CTOver TNat qual_top).
Example no_completed_observations :
  check_security_type CompletedExecutions CtxEmpty ObservationTyping.bottom divergent_target = Verified.
Proof. reflexivity. Qed.
Example no_total_certificate :
  check_security_type TotalCorrectness CtxEmpty ObservationTyping.bottom divergent_target = Unknown.
Proof. reflexivity. Qed.
End SeparationModes.
