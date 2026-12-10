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
