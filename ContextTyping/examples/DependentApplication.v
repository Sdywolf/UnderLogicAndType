From ContextTyping Require Import ProgramInference.
From ContextTypeLanguage Require Import Syntax.

(** An abstract callback returns its symbolic argument. The contract has
    separate binders for the return value (#0) and the argument (#1). *)
Module DependentApplication.
Definition argument := CTOver TNat qual_top.
Definition result := CTOver TNat (mk_q_eq (vbvar 0) (vbvar 1)).
Definition signature := CTArrow argument result.
Definition environment := CtxComma (CtxBind 1%positive signature)
                                   (CtxBind 2%positive argument).
Definition body := tapp (vfvar 1%positive) (vfvar 2%positive).

Example inferred :
  infer_context_type environment body = Some (cty_open 0 2%positive result).
Proof. reflexivity. Qed.

Example checked :
  check_context_type environment body (cty_open 0 2%positive result) = true.
Proof. reflexivity. Qed.

Example different_argument :
  check_context_type environment body (cty_open 0 3%positive result) = false.
Proof. reflexivity. Qed.
End DependentApplication.

(** The callback implementation is abstract. Its argument selects the key of
    the native result contract, and opening that contract must keep the key. *)
Module SeparatedApplication.
Definition argument := CTOver TNat qual_top.
Definition signature := CTArrow argument (CTResultSep {[LVBound 0]} argument).
Definition environment := CtxComma (CtxBind 1%positive signature)
                                   (CtxBind 2%positive argument).
Definition call := tapp (vfvar 1%positive) (vfvar 2%positive).
Definition target := cty_open 0 2%positive (CTResultSep {[LVBound 0]} argument).

Example check_instantiated_contract : check_context_type environment call target = true.
Proof. reflexivity. Qed.

Example inferred_separation :
  has_context_type concrete_Φ ∅ environment call target.
Proof. exact (check_context_type_sound environment call target check_instantiated_contract). Qed.

Example check_named_key :
  check_context_type environment call (CTResultSep {[LVFree 2%positive]} argument) = true.
Proof. reflexivity. Qed.

Example use_inner_contract :
  check_context_type environment call (cty_open 0 2%positive argument) = true.
Proof. reflexivity. Qed.

Example unrelated_key :
  check_context_type environment call (CTResultSep {[LVFree 3%positive]} argument) = false.
Proof. reflexivity. Qed.
End SeparatedApplication.

Module UniformClient.
Definition nat_ty := CTOver TNat qual_top.
Definition environment := CtxComma (CtxBind 1%positive (CTArrow nat_ty nat_ty))
                                   (CtxBind 2%positive nat_ty).
Definition program := tlete (tapp (vfvar 1%positive) (vfvar 2%positive))
                            (tret (vconst (cnat 7))).
Definition target := CTResultSep {[LVFree 2%positive]} (const_precise_ty (cnat 7)).

Example direct_result_check : check_context_type environment program target = true.
Proof. reflexivity. Qed.

Example direct_result_derivation : has_context_type concrete_Φ ∅ environment program target.
Proof. exact (check_context_type_sound environment program target direct_result_check). Qed.

Example wrong_return : check_context_type environment program
    (CTResultSep {[LVFree 2%positive]} (const_precise_ty (cnat 8))) = false.
Proof. reflexivity. Qed.
End UniformClient.

Module DotApplication.
Definition argument := CTOver TNat qual_top.
Definition signature := CTArrow argument (CTDot {[LVBound 0]} argument).
Definition environment := CtxComma (CtxBind 1%positive signature)
                                   (CtxBind 2%positive argument).
Definition call := tapp (vfvar 1%positive) (vfvar 2%positive).

Example named_argument :
  check_context_type environment call (CTDot {[LVFree 2%positive]} argument) = true.
Proof. reflexivity. Qed.

Example different_in_scope_key :
  check_context_type environment call (CTDot {[LVFree 1%positive]} argument) = false.
Proof. reflexivity. Qed.

Example introduce_nested_empty_key :
  check_context_type environment call (CTDot ∅ (CTDot {[LVFree 2%positive]} argument)) = true.
Proof. reflexivity. Qed.
End DotApplication.

Module IndependentResults.
Definition environment := CtxBind 1%positive (CTOver TNat qual_top).
Definition generator := tprim op_natGen (vconst cunit).
Definition target := CTResultSep {[LVFree 1%positive]} (range_type every_nat).

(** The result capability is infinite for each secret input. *)
Example arbitrary_natural : check_context_type environment generator target = true.
Proof. reflexivity. Qed.

Example wrong_range : check_context_type environment generator
    (CTResultSep {[LVFree 1%positive]} (range_type (listed (0 :: nil)))) = false.
Proof. reflexivity. Qed.
End IndependentResults.

Module CoveredCallbackClient.
Definition generator := tprim op_natGen (vconst cunit).
Definition program := tlete (tapp (vfvar 1%positive) (vfvar 2%positive)) generator.
Definition target := CTResultSep {[LVFree 2%positive]} (range_type every_nat).

Example open_total_check :
  check_context_type UniformClient.environment program target = true.
Proof. reflexivity. Qed.
End CoveredCallbackClient.
