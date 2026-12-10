From ContextTyping Require Import EffectInference.
From CoreLang Require Import RecordOperations StateExpressions RegisterIteration IndexedList IntegerExpressions IntegerOperations
  NatIteration ErasedInference BasicTypingProps LocallyNamelessExtra InstantiationProps Sugar.
From ContextBase Require Import BaseTactics.
From Stdlib Require Import List ZArith Lia.
Import ListNotations StateExpressions.
Module MemoRecords.
Definition cache_ty := TArrow TNat TNat.
Definition reply saved private := list_reader [saved;private].
Definition frame (stage key saved private : nat) tail := stage::key::saved::private::tail.
Definition cache stage key saved private tail := list_reader (frame stage key saved private tail).
Definition save_fields old key := prefix_values [Primitive op_plus1 (peek (Given old) 0);Given key;peek Current 0;peek Current 1] (Given old).
Definition save old key := reader cache_ty (save_fields old key).
Definition key_arg old := named 52%positive TNat (tret (save old (vfvar 52%positive))).
Definition writer := named 51%positive cache_ty (tret (key_arg (vfvar 51%positive))).
Definition cached_fields := prefix_values [peek Current 2;peek Current 3] (Given nil_reader).
Definition cached := reader cache_ty cached_fields.
Local Ltac fields_scope := cbn [save_fields cached_fields prefix_values app2 peek scoped];
  repeat split; first [assumption|exact RegisterIteration.prepend_scoped|exact (list_reader_lc [])|constructor].
Lemma save_scoped old key : lc_value old -> lc_value key -> scoped (save_fields old key).
Proof. intros; fields_scope. Qed.
Lemma key_scope old : lc_value old -> lc_value (key_arg old).
Proof. intros L. apply named_scope,LC_ret,reader_scoped,save_scoped; auto. Qed.
Lemma writer_scope : closed_argument writer.
Proof. split; [reflexivity|apply named_scope,LC_ret,key_scope; constructor]. Qed.
Lemma cached_scope : closed_argument cached.
Proof. split; [reflexivity|apply reader_scoped; fields_scope]. Qed.
Lemma sub_save x v old key : value_subst x v (save old key) = save (value_subst x v old) (value_subst x v key).
Proof. unfold save. rewrite substitute_reader. reflexivity. Qed.
Lemma save_run n k a s tail k' b t : runs_to (tapp (save (cache n k a s tail) (vnat k')) (reply b t))
    (cache (S n) k' b t (frame n k a s tail)).
Proof.
  intro w. unfold save. rewrite reader_exact by (apply list_reader_lc || (apply save_scoped; [apply list_reader_lc|constructor])).
  apply (prefix_cons_returns _ _ _ _ _); [apply plus_one_returns, (peek_returns _ _ (frame n k a s tail)),given_returns|].
  apply prefix_cons_returns; [apply given_returns|]. apply prefix_cons_returns; [apply (peek_returns _ _ [b;t]),current_returns|].
  apply prefix_cons_returns; [apply (peek_returns _ _ [b;t]),current_returns|apply given_returns].
Qed.
Lemma cached_run n k a s tail : runs_to (tapp cached (cache n k a s tail)) (reply a s).
Proof.
  intro w. unfold cached. rewrite reader_exact by (apply list_reader_lc || fields_scope).
  apply prefix_cons_returns; [apply (peek_returns _ _ (frame n k a s tail)),current_returns|].
  apply prefix_cons_returns; [apply (peek_returns _ _ (frame n k a s tail)),current_returns|apply given_returns].
Qed.
Lemma writer_first old : closed_argument old -> runs_to (tapp writer old) (key_arg old).
Proof.
  intros [C L]. pose proof (named_ret_run 51%positive cache_ty old (key_arg (vfvar 51%positive)) (key_scope _ (LC_fvar _)) L) as R.
  assert (E : value_subst 51%positive old (key_arg (vfvar 51%positive)) = key_arg old).
  { unfold key_arg,named; cbn [value_subst]. rewrite <- subst_close_tm by (try discriminate; rewrite C; set_solver).
    change (vlam TNat (close_tm 52%positive 0 (tret (value_subst 51%positive old (save (vfvar 51%positive) (vfvar 52%positive))))) = key_arg old).
    rewrite sub_save. reflexivity. }
  now rewrite E in R.
Qed.
Lemma writer_second old k : closed_argument old -> runs_to (tapp (key_arg old) (vnat k)) (save old (vnat k)).
Proof.
  intros [C L]. pose proof (named_ret_run 52%positive TNat (vnat k) (save old (vfvar 52%positive))
    (reader_scoped _ _ (save_scoped _ _ L (LC_fvar _))) (LC_const _)) as R.
  rewrite sub_save, (subst_fresh_value_proven 52%positive (vnat k) old) in R by (rewrite C; set_solver). exact R.
Qed.
Lemma partial_closed old : closed_argument old -> closed_argument (key_arg old).
Proof.
  intro C. eapply (returned_closed writer old); [apply writer_scope|exact C|apply (writer_first old C); reflexivity].
Qed.
Lemma save_closed old k : closed_argument old -> closed_argument (save old (vnat k)).
Proof. intro C. eapply (returned_closed (key_arg old) (vnat k)); [now apply partial_closed|split; [reflexivity|constructor]|apply (writer_second old k C); reflexivity]. Qed.
End MemoRecords.
