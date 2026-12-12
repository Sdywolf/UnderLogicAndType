From CoreLang Require Import Syntax SmallStep.
From CoreLang Require Import OperationalProps.

(** Input states and arguments belong to the two independent executions.
    [encode] packs an observation and the final state into a CoreLang value.
    A contract specifies only a relational postcondition on completed calls. *)
Record state_effect_contract (S A R : Type) := {
  effect_pre : S -> A -> S -> A -> Prop;
  effect_post : S -> A -> S -> A -> S -> R -> S -> R -> Prop
}.
Arguments effect_pre {_ _ _} _.
Arguments effect_post {_ _ _} _.

Definition realizes_effect {S A R}
    (C : state_effect_contract S A R) (encode : S -> R -> value)
    (call : S -> A -> tm) : Prop :=
  forall s a s' a' u u', effect_pre C s a s' a' ->
    steps (call s a) (tret u) -> steps (call s' a') (tret u') ->
    exists t r t' r', u = encode t r /\ u' = encode t' r' /\
      effect_post C s a s' a' t r t' r'.

(** The continuation receives the actual callback result through the CoreLang
    binder. Its precondition may use the first postcondition, including the
    identity of captured values and the state produced by each execution. *)
Theorem effect_let_sound {S A B R}
    (first : state_effect_contract S A B) (whole : state_effect_contract S A R)
    pack_first pack_whole call body
    (first_valid : realizes_effect first pack_first call)
    (body_lc : forall s a, body_tm (body s a))
    (entry : forall s a s' a', effect_pre whole s a s' a' -> effect_pre first s a s' a')
    (next : forall s a s' a' t b t' b' u u',
      effect_pre whole s a s' a' -> effect_post first s a s' a' t b t' b' ->
      steps (open_tm 0 (pack_first t b) (body s a)) (tret u) ->
      steps (open_tm 0 (pack_first t' b') (body s' a')) (tret u') ->
      exists z r z' r', u = pack_whole z r /\ u' = pack_whole z' r' /\
        effect_post whole s a s' a' z r z' r') :
  realizes_effect whole pack_whole (fun s a => tlete (call s a) (body s a)).
Proof.
  intros s a s' a' u u' Hpre Hr Hr'.
  apply reduction_lete_iff in Hr as [v [Hcall Hbody]]; [|apply body_lc].
  apply reduction_lete_iff in Hr' as [v' [Hcall' Hbody']]; [|apply body_lc].
  destruct (first_valid _ _ _ _ _ _ (entry _ _ _ _ Hpre) Hcall Hcall')
    as [t [b [t' [b' [-> [-> Hpost]]]]]].
  eapply next; eassumption.
Qed.
