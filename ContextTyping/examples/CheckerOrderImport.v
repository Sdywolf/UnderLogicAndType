(** The standard order contracts must be available to clients without
    importing the implementation modules used by the example itself. *)
From ContextTyping Require Import SecurityChecker.
From ContextTypingExamples Require Import ReviewerNotifications.

Module R := ReviewerNotifications.ReviewerNotifications.
Example public_order_import :
  SecurityChecker.verdict CompletedExecutions R.environment R.safe R.target = Verified.
Proof. reflexivity. Qed.

#[local] Existing Instance R.swap_inputs.
Example private_order_import :
  SecurityChecker.verdict CompletedExecutions R.environment R.leaking R.target = Refuted.
Proof. reflexivity. Qed.
