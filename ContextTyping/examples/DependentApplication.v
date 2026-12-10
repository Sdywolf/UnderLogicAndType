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
