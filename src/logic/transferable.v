
From iris.proofmode Require Import base proofmode.
From iris.algebra Require Import gset.
From iris.bi.lib Require Export fixpoint_mono.

From parcas.utils Require Import graph more_iris more_maps_and_sets.
From parcas.lang Require Import syntax semantics.
From parcas.logic Require Import dominator pureinv interp.

Section go.
Context `{!interpGS Σ}.

Definition transferable_pre (fixed: (prodO timestamp timestamp) -> iProp Σ) '((t1,t2):(prodO timestamp timestamp)) : iProp Σ :=
  (⌜t1=t2⌝ ∨ (∃ t3, fixed (t1,t3) ∗ fixed (t3,t2)) ∨
  (∃ t1l t1r t2l t2r,
  isfork t1 t1l t1r ∗ isjoin t2l t2r t2 ∗
  fixed (t1l,t2l) ∗ fixed (t1r,t2r)))%I.

Definition transferable (t1 t2:timestamp) : iProp Σ :=
  bi_least_fixpoint transferable_pre (t1,t2).

Local Instance transferable_pre_mono : BiMonoPred transferable_pre.
Proof.
  constructor.
  { iIntros (wp1 wp2 ??) "#H". iIntros ([]).
    iIntros "[X | X]"; [iLeft | iRight].
    { done. }
    iDestruct "X" as "[ (%&X1&X2) | (%&%&%&%&A&B&X1&X2)]"; [iLeft | iRight].
    { iExists _. iSplitL "X1".
      iApply ("H" with "X1").
      iApply ("H" with "X2"). }
    { iFrame. iSplitL "X1".
      iApply ("H" with "X1").
      iApply ("H" with "X2"). } }
  { solve_proper. }
Qed.

Lemma transferable_unfold t1 t2 :
  transferable t1 t2 ⊣⊢ transferable_pre (fun '(x,y) => transferable x y) (t1,t2).
Proof. rewrite {1}/transferable least_fixpoint_unfold //. Qed.

Lemma transferable_refl t :
  ⊢ transferable t t.
Proof. iApply transferable_unfold. iLeft. done. Qed.

Lemma transferable_trans t1 t2 t3 :
  transferable t1 t2 -∗
  transferable t2 t3 -∗
  transferable t1 t3.
Proof.
  iIntros. iApply transferable_unfold.
  iRight. iLeft. iFrame.
Qed.

Lemma transferable_diamond t1 t2 t1l t1r t2l t2r:
  isfork t1 t1l t1r -∗ isjoin t2l t2r t2 -∗
  transferable t1l t2l -∗ transferable t1r t2r -∗
  transferable t1 t2.
Proof.
  iIntros. iApply transferable_unfold.
  iRight. iRight. iFrame "#∗".
Qed.

Lemma transferable_persistent t1 t2 :
  Persistent (transferable t1 t2).
Proof.
  rewrite /Persistent.
  rewrite {1}/transferable.
  remember (t1,t2) as x.
  iIntros "X".
  iRevert (t1 t2 Heqx).
  iRevert "X". iRevert (x).
  iApply least_fixpoint_iter.
  { solve_proper. }
  iModIntro.
  iIntros ((t1',t2')) "Hor".
  iIntros (t1 t2 Heq). inversion Heq. subst. simpl.
  iDestruct "Hor" as "[X | [X | X]]".
  { iDestruct "X" as "->". iModIntro. iApply transferable_refl. }
  { iDestruct "X" as "[% (X1&X2)]".
    iDestruct ("X1" with "[%//]") as "#X1".
    iDestruct ("X2" with "[%//]") as "#X2".
    iModIntro. iApply (transferable_trans with "X1 X2"). }
  { iDestruct "X" as "(%&%&%&%&#A&#B&X1&X2)".
    iDestruct ("X1" with "[%//]") as "#X1".
    iDestruct ("X2" with "[%//]") as "#X2".
    iModIntro. iApply (transferable_diamond with "A B X1 X2"). }
Qed.

Local Lemma interp_transferable_use g t1 t2 :
  interp_forks g -∗
  interp_joins g -∗
  transferable t1 t2 -∗
  ⌜Transferable g t1 t2⌝.
Proof.
  iIntros "Hf Hj Hleast".
  rewrite /transferable.
  remember (t1,t2) as x.
  iRevert (t1 t2 Heqx) "Hf Hj".
  iRevert "Hleast". iRevert (x).
  iApply least_fixpoint_iter.
  { solve_proper. }
  iModIntro. iIntros ((t1',t2')) "Hor".
  iIntros (t1 t2 Heq) "Hf Hj". inversion Heq. subst.
  iDestruct "Hor" as "[X | [X | X]]".
  { iDestruct "X" as "->". eauto using Transferable. }
  { iDestruct "X" as "[% (X1&X2)]".
    iDestruct ("X1" with "[%//] Hf Hj") as "%X1".
    iDestruct ("X2" with "[%//] Hf Hj") as "%X2".
    eauto using Transferable. }
  { iDestruct "X" as "(%&%&%&%&A&B&X1&X2)".
    iDestruct (interp_forks_use with "Hf A") as "%A".
    iDestruct (interp_joins_use with "Hj B") as "%B".
    iDestruct ("X1" with "[%//] Hf Hj") as "%X1".
    iDestruct ("X2" with "[%//] Hf Hj") as "%X2".
    eauto using Transferable. }
Qed.

Lemma transferable_use t1 t2 σ c g :
  interp σ c g -∗
  transferable t1 t2 -∗
  ⌜Transferable g t1 t2⌝.
Proof.
  iIntros "Hi ?". destruct_interp "Hi".
  iApply (interp_transferable_use with "[$][$][$]").
Qed.

Lemma transferable_alloc t1 t2 σ c g:
  Transferable g t1 t2 ->
  interp σ c g ==∗
  interp σ c g ∗ transferable t1 t2.
Proof.
  iIntros (Hpjob) "Hi".
  iInduction Hpjob as [] "IH".
  { iFrame. iModIntro. iApply transferable_refl. }
  { iMod ("IH" with "Hi") as "(Hi&X1)".
    iMod ("IH1" with "Hi") as "(Hi&X2)".
    iFrame. iModIntro. iApply (transferable_trans with "X1 X2"). }
  { iMod ("IH" with "Hi") as "(Hi&X1)".
    iMod ("IH1" with "Hi") as "(Hi&X2)".
    iMod (isfork_alloc with "Hi") as "(Hi&?)". done.
    iMod (isjoin_alloc with "Hi") as "(Hi&?)". done.
    iFrame. iModIntro.
    iApply (transferable_diamond with "[$] [$] X1 X2"). }
Qed.

End go.
