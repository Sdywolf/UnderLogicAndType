From ContextTypeLanguage Require Import WF.
From ContextBase Require Import BaseTactics.

Section IndexOperations.
  Context (X Y : lvset) (τ : context_ty).

  Example nested_erasure :
    erase_ty (CTResultSep Y (CTResultSep X τ)) = erase_ty τ.
  Proof. reflexivity. Qed.

  Example nested_open k a :
    cty_open k a (CTResultSep Y (CTResultSep X τ)) =
    CTResultSep (lvars_open k a Y) (CTResultSep (lvars_open k a X) (cty_open k a τ)).
  Proof. reflexivity. Qed.

  Example nested_shift k :
    cty_shift k (CTResultSep Y (CTResultSep X τ)) =
    CTResultSep (lvars_shift_from k Y) (CTResultSep (lvars_shift_from k X) (cty_shift k τ)).
  Proof. reflexivity. Qed.

  Example nested_substitute (s : gmap atom value) :
    context_ty_msubst_store s (CTResultSep Y (CTResultSep X τ)) =
    CTResultSep (Y ∖ lvars_of_atoms (dom s))
      (CTResultSep (X ∖ lvars_of_atoms (dom s)) (context_ty_msubst_store s τ)).
  Proof. reflexivity. Qed.

  Example separation_beneath_arrow k a :
    cty_open k a (CTArrow τ (CTResultSep X (CTResultSep Y τ))) =
    CTArrow (cty_open k a τ)
      (CTResultSep (lvars_open (S k) a X)
        (CTResultSep (lvars_open (S k) a Y) (cty_open (S k) a τ))).
  Proof. reflexivity. Qed.

  Example nested_well_formed d D :
    wf_context_ty_at d D (CTResultSep Y (CTResultSep X τ)) <->
    lvars_wf_at d D Y /\ lvars_wf_at d D X /\ wf_context_ty_at d D τ.
  Proof. reflexivity. Qed.
End IndexOperations.

Module DotOperations.
Section IndexOperations.
  Context (X Y : lvset) (τ : context_ty).

  Example conditional_erasure :
    erase_ty (CTDot Y (CTResultSep X τ)) = erase_ty τ.
  Proof. reflexivity. Qed.

  Example conditional_open k a :
    cty_open k a (CTDot Y (CTResultSep X τ)) =
    CTDot (lvars_open k a Y) (CTResultSep (lvars_open k a X) (cty_open k a τ)).
  Proof. reflexivity. Qed.

  Example conditional_shift k :
    cty_shift k (CTDot Y (CTResultSep X τ)) =
    CTDot (lvars_shift_from k Y) (CTResultSep (lvars_shift_from k X) (cty_shift k τ)).
  Proof. reflexivity. Qed.

  Example dot_substitute (s : gmap atom value) :
    context_ty_msubst_store s (CTDot Y (CTResultSep X τ)) =
    CTDot (Y ∖ lvars_of_atoms (dom s))
      (CTResultSep (X ∖ lvars_of_atoms (dom s)) (context_ty_msubst_store s τ)).
  Proof. reflexivity. Qed.

  Example dot_beneath_arrow k a :
    cty_open k a (CTArrow τ (CTDot X (CTDot Y τ))) =
    CTArrow (cty_open k a τ)
      (CTDot (lvars_open (S k) a X)
        (CTDot (lvars_open (S k) a Y) (cty_open (S k) a τ))).
  Proof. reflexivity. Qed.

  Example conditional_well_formed d D :
    wf_context_ty_at d D (CTDot Y (CTResultSep X τ)) <->
    lvars_wf_at d D Y /\ lvars_wf_at d D X /\ wf_context_ty_at d D τ.
  Proof. reflexivity. Qed.
End IndexOperations.
End DotOperations.
