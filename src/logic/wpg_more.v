From iris.proofmode Require Import base proofmode.

From parcas.utils Require Import graph more_iris.
From parcas.lang Require Import syntax semantics reducible invert_step atomic.
From parcas.logic Require Import dominator wpg interp.
From parcas.logic Require Export transferable.

Section wpg_more.
Context `{!interpGS Σ}.

(* ------------------------------------------------------------------------ *)
(* Toward [wpg_transfer] *)

(* the timestamp is the oldest one at this position in the task_tree *)
Inductive etree :=
| ELeaf : timestamp -> etree
| ENode : timestamp -> etree -> etree -> etree.

Definition root (T:etree) :=
  match T with
  | ELeaf t | ENode t _ _ => t end.

Fixpoint interp_tree (T':etree) (T:task_tree) : iProp Σ :=
  match T',T with
  | ELeaf t1, Leaf t2 => transferable t1 t2
  | ENode t0 T1' T2', Node T1 T2 =>
      ∃ t1, transferable t0 t1 ∗
      isfork t1 (root T1') (root T2') ∗
      interp_tree T1' T1 ∗ interp_tree T2' T2
  | _,_ => False
end.

Lemma step_preserves_transferable HT σ c G T e σ' c' G' T' e' :
  vertices G ⊆ dom c ->
  leaves T ## sources G ->
  step σ c G T e σ' c' G' T' e' ->
  interp_tree HT T -∗
  interp σ' c' G' ==∗
  ∃ HT', ⌜root HT' = root HT⌝ ∗ interp σ' c' G' ∗ interp_tree HT' T'.
Proof.
  iIntros (Hvert Hsources Hstep) "HH Hi".
  iInduction Hstep as [] "IH" forall (HT) "HH".
  { inversion H; subst.
    { iExists HT. by iFrame. }
    { iExists HT. by iFrame. }
    { destruct HT; last done. simpl.
      iExists (ENode t (ELeaf t1) (ELeaf t2)).
      iSplitR; first done. simpl.

      iDestruct (transferable_refl t1) as "?".
      iDestruct (transferable_refl t2) as "?".

      iMod (isfork_alloc t0 t1 t2 with "[$]") as "(?&?)".
      { apply is_fork_fork. all:set_solver. }

      by iFrame "#∗". }

    { destruct HT; first done. simpl.
      iDestruct "HH" as "[%t0 (Hp1&?&X1&X2)]".
      destruct HT1; last done. destruct HT2; last done. simpl.

      iExists (ELeaf t). iSplitR; first done.

      iDestruct (transferable_use with "Hi Hp1") as "%Hp1".

      iAssert (⌜Transferable (graph_join G t1 t2 t3) t0 t3⌝)%I as "%".
      { iDestruct (transferable_use with "Hi X1") as "%Hp2".
        iDestruct (transferable_use with "Hi X2") as "%Hp3".
        iDestruct (isfork_use with "Hi [$]") as "%".
        iPureIntro. eapply Tdiamond. done. 2,3:done.
        apply is_join_join. all:set_solver. }

      iMod (transferable_alloc t t3 with "[$]") as "(?&?)".
      { eauto using Transferable. }
      by iFrame.  } }
  { iApply ("IH" with "[%//][%//][$][$]"). }
  { destruct HT; first done. simpl.
    iDestruct "HH" as "[%tx (?&?&?&?)]".
    iMod ("IH" with "[%//][%][$][$]") as "(%T'&%Heq&?&?)".
    { set_solver. }
    iExists (ENode t T' HT2). simpl. rewrite Heq. by iFrame. }
  { destruct HT; first done. simpl.
    iDestruct "HH" as "[%tx (?&?&?&?)]".
    iMod ("IH" with "[%//][%][$][$]") as "(%T'&%Heq&?&?)".
    { set_solver. }
    iExists (ENode t HT1 T'). simpl. rewrite Heq. by iFrame. }
Qed.

Local Lemma wpg_transferable_aux E T T' e Q :
  interp_tree T' T -∗
  wpg E T e (fun t v => transferable (root T') t -∗ Q t v) -∗
  wpg E T e Q.
Proof.
  iIntros "HT Hwp".
  iLöb as "IH" forall (T T' e).
  rewrite !wpg_unfold /wpg_pre.
  iIntros (???) "(%Hpure&Hi)".
  iMod ("Hwp" with "[Hi]") as "Hwp". by iFrame. iModIntro.
  destruct (to_val e) eqn:Hv.
  { apply to_val_Some_inv in Hv. subst.
    iMod "Hwp" as "[% (->&?&Hpost)]". iModIntro. iFrame.
    iExists _. iSplitR; first done.
    iApply "Hpost". by destruct T'. }
  { iDestruct "Hwp" as "(?&Hwp)". iFrame.
    iIntros (????? Hstep).
    iMod ("Hwp" with "[%//]") as "Hwp".
    do 2 iModIntro.
    iMod "Hwp" as "((%&?)&?)".
    iMod (step_preserves_transferable with "[$][$]") as "(%T''&%Heq&Hi&?)".
    3:done.
    { inversion Hpure. done. }
    { inversion Hpure. done. }
    iModIntro.
    iSplitL "Hi". by iFrame.
    iApply ("IH" with "[$]").
    iApply (wpg_mono with "[$]").
    iIntros (??) "?". rewrite Heq //. }
Qed.

Lemma wpg_transferable E t e Q :
  wpg E (Leaf t) e (fun t' v => transferable t t' -∗ Q t' v) -∗
  wpg E (Leaf t) e Q.
Proof.
  iIntros. iApply (wpg_transferable_aux _ (Leaf t) (ELeaf t)).
  { by iApply transferable_refl. }
  done.
Qed.

Lemma wpg_primitive_transfer t0 E t n e Q :
  scredits t0 n -∗
  transferable t0 t -∗
  (scredits t n -∗ wpg E (Leaf t) e Q) -∗
  wpg E (Leaf t) e Q.
Proof.
  iIntros "Hcred Hpjob Hwp".
  rewrite !wpg_unfold.
  iIntros (???) "(%Hpure&Hi)".
  iDestruct (transferable_use with "Hi [$]") as "%".

  inversion Hpure.
  iMod (scredits_transport _ t with "[$][$]") as "(?&?)".
  1,2:done.
  { set_solver. }
  { eauto using Transferable_reachable. }
  { eapply Transferable_dominator; try done. set_solver. }
  iApply ("Hwp" with "[$]"). by iFrame.
Qed.

Local Lemma reducible_bind_inv σ α G T K e :
  ¬ is_val e ->
  reducible σ α G T (fill_item K e) ->
  reducible σ α G T e.
Proof.
  inversion 2; subst; elim_ctx.
  { exfalso. by eapply sched_step_no_ctx. }
  { apply fill_item_inj in H1; eauto using reducible_no_val. naive_solver. }
Qed.

Lemma pureinv_ctx G x T K e :
  (is_val e -> is_leaf T) ->
  pureinv G x T e ->
  pureinv G x T (fill_item K e).
Proof.
  intros ? [X1 X2 X3 X4]. constructor; try done.
  eauto using comptree.
Qed.

Local Lemma wpg_bind_inv_pre E T e K Q :
  (is_val e -> is_leaf T) ->
  wpg E T (fill_item K e) Q -∗
  wpg E T e (fun t' v => wpg E (Leaf t') (fill_item K v) Q ).
Proof.
  iIntros (HT) "Hwp".
  iLöb as "IH" forall (T e HT).
  iApply wpg_unfold. wpg_intros.
  destruct (to_val e) eqn:He.
  { apply to_val_Some_inv in He. rewrite He. subst.
    destruct T; last (exfalso; naive_solver).
    intros_mod. iMod "Hclose".
    iModIntro. iExists _. by iFrame. }
  { rewrite wpg_unfold.
    iDestruct "Hi" as "(%Hc&Hi)".
    iSpecialize ("Hwp" with "[Hi]").
    { iFrame. iPureIntro. eauto using pureinv_ctx. }
    rewrite to_val_fill_item.
    iMod "Hwp" as "(%&Hwp)".
    iModIntro. iSplitR.
    { iPureIntro. eapply reducible_bind_inv; eauto. destruct e; naive_solver. }
    intros_post. pose proof (StepBind _ _ _ _ _ _ _ _ _ _ K Hstep).
    mod_all "Hwp" "((%Hc'&Hi)&?)".
    iSpecialize ("IH" with "[%][$]").
    { eauto using val_inv_final_tree. }
    iFrame. iModIntro. iPureIntro.
    eauto using val_inv_final_tree, pureinv_inv_ctx. }
Qed.

Lemma wpg_bind_inv E t e K Q :
  wpg E (Leaf t) (fill_item K e) Q -∗
  wpg E (Leaf t) e (fun t' v => wpg E (Leaf t') (fill_item K v) Q ).
Proof. by apply wpg_bind_inv_pre. Qed.

End wpg_more.
