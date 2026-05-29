From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Export fancy_updates gen_heap.
From iris.program_logic Require Import weakestpre.
From iris.algebra Require Import gset gmap frac.

From parcas.lang Require Import syntax semantics reducible invert_step atomic.
From parcas Require Export wpg interp.

Section go.

Context `{interpGS Σ}.

Lemma wpg_alloc E t (i:Z) (v:val) :
  (0 < i)%Z ->
  ⊢ wpg E (Leaf t) (Alloc i v)
      (fun _ w => ∃ l, ⌜w=VLoc l⌝ ∗ l ↦ (replicate (Z.to_nat i) v) ∗ meta_token l ⊤).
Proof.
  iIntros.
  rewrite wpg_unfold. wpg_intros. intros_mod.
  iDestruct "Hi" as "(%Hc&?)". inversion Hc.

  iSplitR. { eauto using reducible_alloc. }
  intros_post.
  apply invert_step_alloc in Hstep.
  destruct Hstep as (l,(?&?&?&?&?&?)); subst.

  iMod (interp_alloc l (init_block i v) with "[$]") as "(?&?&?)".
  1,2:eauto. do 2 iModIntro.
  iMod "Hclose" as "_". iModIntro. iFrame.

  iSplitR. { eauto using pureinv_update_leaf. }
  iApply wpg_val. iExists _. iFrame. eauto.
Qed.

Lemma wpg_load E t bs q (i:Z) (v:val) (l:loc) :
  (0 <= i < Z.of_nat (length bs))%Z ->
  bs !! (Z.to_nat i) = Some v ->
  l ↦{q} bs -∗
  wpg E (Leaf t) (Load l i) (fun _ w => ⌜w=v⌝ ∗ l ↦{q} bs).
Proof.
  iIntros (? Hi) "?".
  rewrite wpg_unfold /wpg_pre. wpg_intros. intros_mod.
  iDestruct "Hi" as "(%Hcomp&?)".
  iDestruct (interp_exploit_mapsto with "[$][$]") as "%Hl".
  iSplitR. { eauto using reducible_load. }
  intros_post.
  eapply invert_step_load in Hstep.
  destruct Hstep as (?,(?,(Hl'&Hi'&?&?&?&?&?))); subst.
  rewrite Hl' in Hl. injection Hl. intros ->.
  rewrite Hi' in Hi. injection Hi. intros ->.
  close_mod. iFrame.
  iSplitR. { eauto using pureinv_update_leaf. }
  iApply wpg_val. eauto.
Qed.

Lemma wpg_store E t (bs:list val) (l:loc) (i:Z) (v:val) :
  (0 <= i < length bs)%Z ->
  l ↦ bs -∗
  wpg E (Leaf t) (Store l i v) (fun _ w => ⌜w=VUnit⌝ ∗ l ↦ (<[Z.to_nat i:=v]> bs)).
Proof.
  iIntros.
  iApply wpg_unfold. wpg_intros. iDestruct "Hi" as "(%Hc&Hi)".
  iDestruct (interp_exploit_mapsto with "[$][$]") as "%Hl".
  intros_mod.
  iSplitR. { eauto using reducible_store. }
  intros_post.
  eapply invert_step_store in Hstep.
  destruct Hstep as (?,(Hl'&?&?&?&?&?)); subst.
  rewrite Hl' in Hl. injection Hl. intros ->.
  iMod (interp_store with "[$][$]") as "(?&?)". iFrame.
  close_mod.
  iSplitR. { eauto using pureinv_update_leaf. }
  iApply wpg_val. eauto.
Qed.

Lemma wpg_call E t self args body (v:val) Q :
  ▷ (wpg E (Leaf t) (substs' [(self, VCode self args body); (args, v)] body) Q) -∗
  wpg E (Leaf t) (Call (VCode self args body) (Val v)) Q.
Proof.
  iIntros "Hwp".

  iApply wpg_unfold.
  wpg_intros. intros_mod. iDestruct "Hi" as "(%Hcomp&?)". simpl.
  iSplitR. { eauto using reducible_call. }
  intros_post. close_mod.
  eapply invert_step_call in Hstep; eauto.
  destruct Hstep as (?&?&?&?&?). subst.
  iFrame. iPureIntro. eauto using pureinv_update_leaf.
Qed.

Lemma eval_call_prim_inj p v1 v2 x1 x2 :
  eval_call_prim p v1 v2 = Some x1 ->
  eval_call_prim p v1 v2 = Some x2 ->
  x1 = x2.
Proof. intros. destruct p,v1,v2; naive_solver. Qed.

Lemma wpg_call_prim E t (p:prim) v1 v2 v :
  eval_call_prim p v1 v2 = Some v ->
  ⊢ wpg E (Leaf t) (CallPrim p v1 v2) (fun _ v' => ⌜v'=v⌝)%I.
Proof.
  iIntros (?).
  iApply wpg_unfold.
  wpg_intros. intros_mod.
  iDestruct "Hi" as "(%Hcomp&?)".
  iSplitR.
  { eauto using reducible_call_prim. }
  intros_post. close_mod.
  eapply invert_step_call_prim in Hstep; eauto.
  destruct Hstep as (?&?&?&?&?&?&?). subst.
  replace x with v by eauto using eval_call_prim_inj.
  iFrame. iSplitR. { eauto using pureinv_update_leaf. }
  iApply wpg_val. eauto.
Qed.

Lemma wpg_cas E t (l:loc) (i:Z) (v1 v1' v2:val) bs q :
  (v1 = v1' -> q=DfracOwn 1%Qp) ->
  (0 ≤ i < length bs)%Z ->
  bs !! Z.to_nat i = Some v1' ->
  l ↦{q} bs -∗
  wpg E (Leaf t) (CAS l i v1 v2)
    (fun _ v => ⌜v=VBool (bool_decide (v1=v1'))⌝ ∗
       l ↦{q} (if decide (v1=v1') then <[Z.to_nat i:=v2]> bs else bs)).
Proof.
  iIntros (Hq ??) "?".

  iApply wpg_unfold. wpg_intros. intros_mod. iDestruct "Hi" as "(%Hcomp&?)".
  iDestruct (interp_exploit_mapsto with "[$][$]") as "%".

  iSplitR. { eauto using reducible_cas. }
  intros_post. apply invert_step_cas in Hstep.
  destruct Hstep as (?&?&bs'&v1''&?&?&?&?&?&?). subst.
  assert (bs' = bs) by naive_solver. subst bs'.
  assert (v1'' = v1') by naive_solver. subst v1''.
  destruct_decide (decide (v1=v1')) as eqv.
  { rewrite Hq // eqv. simpl. rewrite bool_decide_eq_true_2//.
    iMod (interp_store _ _ _ _ _ i v2 with "[$][$]") as "(?&?)".
    close_mod. iFrame.
    iSplitR. { eauto using pureinv_update_leaf. }
    iApply wpg_val. iFrame. eauto. }
  { rewrite bool_decide_eq_false_2 //.
    close_mod. iFrame.
    iSplitR. { eauto using pureinv_update_leaf. }
    iApply wpg_val. iFrame. eauto. }
Qed.

Lemma wpg_length E t bs (l:loc) q :
  l ↦{q} bs -∗
  wpg E (Leaf t) (Length l) (fun _ w => ⌜w=length bs⌝ ∗ l ↦{q} bs).
Proof.
  iIntros.
  iApply wpg_unfold. wpg_intros. intros_mod. iDestruct "Hi" as "(%Hc&?)".
  iDestruct (interp_exploit_mapsto with "[$][$]") as "%Hl".
  iSplitR. { eauto using reducible_length. }
  intros_post.
  eapply invert_step_length in Hstep.
  destruct Hstep as (?,(Hl'&?&?&?&?&?)); subst.
  rewrite Hl' in Hl. injection Hl. intros ->. iFrame.

  close_mod. iSplitR. { iPureIntro. eauto using pureinv_update_leaf. }
  iApply wpg_val. eauto.
Qed.

Lemma wpg_tick E t :
  wcredits 1 -∗
  scredits t 1 -∗
  wpg E (Leaf t) Tick (fun _ v => ⌜v=VUnit⌝).
Proof.
  iIntros.
  iApply wpg_unfold. wpg_intros. intros_mod. iDestruct "Hi" as "(%Hc&?)".
  iSplitR. { eauto using reducible_tick. }
  intros_post.
  apply invert_step_tick in Hstep.
  destruct Hstep as (?&?&?&?&?). subst.
  iDestruct (scredits_in_dom with "[$][$]") as "%".
  iDestruct (interp_spend_credits with "[$][$][$]") as "?".
  close_mod. iFrame.
  iSplitR.
  { iPureIntro. rewrite dom_insert_L.
    replace ({[t]} ∪ dom c) with (dom c) by set_solver.
    eauto using pureinv_update_leaf. }
  by iApply wpg_val.
Qed.

Lemma wpg_code E t self arg body :
  ⊢ wpg E (Leaf t) (Code self arg body) (fun _ v => ⌜v=VCode self arg body⌝).
Proof.
  iStartProof.
  iApply wpg_unfold. wpg_intros. intros_mod. iDestruct "Hi" as "(%Hc&?)".
  iSplitR. { eauto using reducible_closure. }
  intros_post.
  apply invert_step_closure in Hstep.
  destruct Hstep as (?&?&?&?&?). subst.
  close_mod. iFrame. iSplitR. { eauto using pureinv_update_leaf. }
  iApply wpg_val. eauto.
Qed.

Lemma tempus_atomic E t e Q :
  Atomic e ->
  wpg E (Leaf t) e (fun t' v => ⌜t'=t⌝ -∗ Q t v) -∗
  wpg E (Leaf t) e Q.
Proof.
  iIntros (?) "Hwp".
  rewrite !wpg_unfold /wpg_pre.
  wpg_intros. rewrite Atomic_no_val //.
  iMod ("Hwp" with "[$]") as "(?&Hwp)". iModIntro. iFrame.
  intros_post.
  mod_all "Hwp" "(?&Hwp)".
  apply Atomic_correct in Hstep; eauto. destruct Hstep as (->&(?,->)).
  rewrite wpg_unfold /wpg_pre. simpl.

  iMod ("Hwp" with "[$]") as ">[% (%&?&HP)]". iModIntro.
  iFrame "%∗". inversion H1. subst. iApply wpg_val. by iApply "HP".
Qed.

End go.
