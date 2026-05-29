From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Export fancy_updates gen_heap.
From iris.program_logic Require Import weakestpre.
From iris.algebra Require Import gset gmap frac.

From parcas.utils Require Import graph.
From parcas.lang Require Import syntax semantics reducible invert_step.
From parcas.logic Require Import wpg interp wpg_more.

Section wpg_par.
Context `{!interpGS Σ}.

(* ------------------------------------------------------------------------ *)

Lemma reducible_join σ α G T1 T2 (v1 v2:val):
  comptree (Node T1 T2) (Par v1 v2) ->
  reducible σ α G (Node T1 T2) (Par v1 v2).
Proof.
  intros Hcomp.
  apply comptree_join in Hcomp.
  destruct Hcomp as (?,(?,(?&?))); subst.
  solve_reducible. apply SchedJoin.
  1,3:apply is_fresh.
  all:reflexivity.
Qed.

(* A definitely strange lemma, allowing to give yourself a Plain assertion without consuming
   resources. I was not able to do without it. Maybe there is a simpler path. *)
Lemma give_plain E1 E2 Φ P (Ψ:iProp Σ) :
  Plain P ->
  (Φ ={E1,E2}=∗ P) -∗
   Φ ∗ (Φ ={E1,E2}=∗ P -∗ Ψ)
  ={E1,E2}=∗ Ψ.
Proof.
  iIntros (?) "E (H1&H2)".

  rewrite /fupd /bi_fupd_fupd /uPred_fupd. simpl.
  rewrite /uPred_fupd seal_eq /fancy_updates.uPred_fupd_def. simpl.
  iIntros "X".

  iAssert (◇ P)%I as "#P".
  { iMod ("E" with "H1 X") as "R". iMod "R" as "(?&?&?)". by iFrame. }
  iMod ("H2" with "[$][$]") as ">(?&?&Z)". iModIntro. iMod "P". iModIntro.
  iFrame. by iApply "Z".
Qed.

Local Lemma is_val_false1 e :
  ¬ is_val e ->
  to_val e = None.
Proof. intros. by apply is_val_false. Qed.

Lemma pureinv_inv_par G x T1 T2 e1 e2 :
  pureinv G x (Node T1 T2) (Par e1 e2) ->
  pureinv G x T1 e1 /\ pureinv G x T2 e2.
Proof.
  intros [X1 X2 X3 X4 X5].
  apply comptree_inv_par in X1. destruct X1 as (?&?&?).
  split; constructor; eauto. all:set_solver.
Qed.

Lemma wpg_par_ctx E T1 T2 (e1 e2:expr) Q1 Q2:
  wpg E T1 e1 (fun t1 v => Q1 t1 v) -∗
  wpg E T2 e2 (fun t2 v => Q2 t2 v) -∗
  wpg E (Node T1 T2) (Par e1 e2)
  (fun t' v => ∃ (l:loc) (t1 t2:timestamp) (v1 v2:val),
       ⌜v=VLoc l⌝ ∗ l ↦ [v1;v2] ∗ Q1 t1 v1 ∗ Q2 t2 v2).
Proof.
  iIntros "H1 H2".
  iLöb as "IH" forall (T1 T2 e1 e2). iApply wpg_unfold.
  wpg_intros. simpl.

  iDestruct "Hi" as "(%Hcomp&?)".
  edestruct pureinv_inv_par. done.

  (* Are we going to join? *)
  destruct_decide (decide (is_val e1 /\ is_val e2)) as Hdec.
  { intros_mod. iClear "IH".
    rewrite !is_val_true in Hdec.
    destruct Hdec as ((v1,->)&(v2,->)).

    iSplitR.
    { inversion Hcomp. eauto using reducible_join. }

    intros_post.
    edestruct invert_step_join as (t1,(t2,(t3,(l,(?&?&?&?&?&?&?&?&?))))); first done; subst.

    rewrite !wpg_unfold. do 2 iModIntro.
    iMod "Hclose" as "_".
    iMod ("H1" with "[-H2]") as ">[% (%E1&(_&?)&X1)]".
    { by iFrame. }
    iMod ("H2" with "[-X1]") as ">[% (%E2&(_&Hi)&X2)]".
    { by iFrame. }
    symmetry in E1,E2. inversion E1; subst. inversion E2; subst.
    rewrite /wpg_pre. simpl.
    iMod (interp_alloc l [v1;v2] with "[$]") as "(?&?&?)". done.
    unfold winterp.
    inversion Hcomp as [X1 X2 X3 X4 X5].
    apply comptree_inv_par in X1.
    iMod (interp_join t1 t2 t3 with "[$]") as "?".
    1-6:set_solver.
    iFrame. iModIntro.
    iSplitR. { eauto using step_preserves_pureinv. }
    iIntros. intros_mod. iMod "Hclose". iModIntro.
    iExists t3. iSplitR; first eauto. by iFrame. }

  (* We use [give_plain] to give "reducible" in the post, without consuming [interp]. *)
  iApply (give_plain _ _ (wpg E T1 e1 Q1 ∗ interp σ c G)%I (⌜¬ is_val e1 -> reducible σ c G T1 e1⌝%I )).
  { iIntros "(H1&Hi)". rewrite !wpg_unfold.
    destruct_decide (decide (is_val e1)).
    { intros_mod. iPureIntro. naive_solver. }
    { iMod ("H1" with "[Hi]") as "X". by iFrame. rewrite is_val_false1; last by naive_solver.
      iDestruct "X" as "(%&_)". iModIntro. iPureIntro. eauto. } }
  iFrame. iIntros "(H1&?)".

  iApply (give_plain _ _ (wpg E T2 e2 Q2 ∗ interp σ c G)%I (⌜¬ is_val e2 -> reducible σ c G T2 e2⌝%I )).
  { iIntros "(H1&Hi)". rewrite !wpg_unfold.
    destruct_decide (decide (is_val e2)).
    { intros_mod. iPureIntro. naive_solver. }
    { iMod ("H1" with "[Hi]") as "X". by iFrame. rewrite is_val_false1; last by naive_solver.
      iDestruct "X" as "(%&_)". iModIntro. iPureIntro. eauto. } }
  iFrame. iIntros "(H2&Hi)".

  intros_mod. iIntros (H1 H2). iSplitR.
  { iPureIntro. eapply RedPar; eauto.
    destruct (is_val e1), (is_val 2); naive_solver. }

  intros_post.

  (* The step tells us where to reduce. *)
  edestruct invert_step_par as  [ (?&?&?&?&?) | (?&?&?&?&?) ]; only 1,2:done; subst.
  { rewrite {1}wpg_unfold /wpg_pre.
    iSpecialize  ("H1" with "[Hi]"). by iFrame.
    rewrite is_val_false1; last by eapply step_no_val.
    iMod "Hclose". iMod "H1" as "(_&H1)".
    iMod ("H1" with "[%//]") as "H1". do 2 iModIntro.
    iMod "H1" as "((%&Hi)&?)". iModIntro.
    iFrame. iSplit.
    { eauto using step_preserves_pureinv. }
    { iApply ("IH" with "[$][$]"). } }
  { rewrite (wpg_unfold E T2) /wpg_pre.
    iSpecialize ("H2" with "[Hi]"). by iFrame.
    rewrite is_val_false1; last by eapply step_no_val.
    iMod "Hclose". iMod "H2" as "(_&H2)". iMod ("H2" with "[%//]") as "H2". do 2 iModIntro.
    iMod "H2" as "((%&?)&?)". iModIntro.
    iFrame. iSplit.
    { eauto using step_preserves_pureinv. }
    { iApply ("IH" with "[$][$]"). } }
Qed.

Lemma wpg_fork E t n e1 e2 Q :
  scredits t n -∗
  ▷ (∀ t1 t2, scredits t1 n -∗ scredits t2 n -∗ wpg E (Node (Leaf t1) (Leaf t2)) (Par e1 e2) Q) -∗
  wpg E (Leaf t) (Par e1 e2) Q.
Proof.
  iIntros "Hcred Hwp". iApply wpg_unfold.
  wpg_intros. intros_mod.

  iSplitR.
  { eauto using reducible_fork. }

  intros_post.
  edestruct invert_step_fork as (t1&t2&?&?&?&?&?&?&?&?). done. subst.
  iDestruct "Hi" as "(%Hpure&?)".
  inversion Hpure.

  unfold winterp.

  iMod (interp_fork t t1 t2 with "[$][$]") as "(?&?&?)".
  1,3,4,5:done.
  { set_solver. }

  do 2 iModIntro.
  iMod "Hclose" as "_". iFrame.
  iModIntro. iSplitR.
  { eauto using step_preserves_pureinv. }
  { iApply ("Hwp" $! t1 t2 with "[$][$]"). }
Qed.

Lemma wpg_par E t n e1 e2 Q1 Q2 :
  scredits t n -∗
  (∀ t1 t2,
      scredits t1 n ∗ scredits t2 n -∗
      (wpg E (Leaf t1) e1 Q1) ∗ wpg E (Leaf t2) e2 Q2) -∗
  wpg E (Leaf t) (Par e1 e2)
  (fun t' v => ∃ (l:loc) (t1 t2:timestamp) (v1 v2:val),
       ⌜v=VLoc l⌝ ∗ l ↦ [v1;v2] ∗ Q1 t1 v1 ∗ Q2 t2 v2 ).
Proof.
  iIntros "Hcred Hwp".
  iApply (wpg_fork with "Hcred"). iModIntro.
  iIntros (t1 t2) "Ht1 Ht2".
  iDestruct ("Hwp" $! t1 t2 with "[$]") as "(X1&X2)".
  iApply (wpg_par_ctx with "X1 X2").
Qed.

End wpg_par.
