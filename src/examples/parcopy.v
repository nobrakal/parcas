From iris.proofmode Require Import proofmode.
From iris.bi.lib Require Import atomic.
From iris Require Import ghost_map cancelable_invariants.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.
From parcas.examples Require Import tactics log_utils parfor slice split_array.

Definition parcopy : val :=
  λ: "s" "t" "n",
    let: "f" := λ: "k", slice_store "t" "k" (slice_load "s" "k") in
    parfor 0 "n" "f".


Class parcopyG Σ := ParCopyG {
  parcopy_cinv : cinvG Σ;
  parcopy_mapG : split_arrayG Σ val;
}.

#[local] Existing Instance parcopy_mapG.
#[local] Existing Instance parcopy_cinv.

Section go.
Context `{!interpGS Σ, sliceG Σ, parcopyG Σ}.

Local Definition inv_inner γ p1 p2 l1 l2 xs : iProp Σ :=
  slice_inner p1 l1 xs ∗ ∃ vs, slice_inner p2 l2 vs ∗ split_array γ vs ∗ ⌜length xs =length vs⌝.


Lemma deduce_valid_mapstoa i ρ q γ ps pt s t xs v :
  cinv (nroot.@"cp") ρ (inv_inner γ ps pt s t xs) -∗
  cinv_own ρ q -∗
  mapstoa γ i v ={⊤}=∗
  cinv_own ρ q ∗ mapstoa γ i v ∗ ⌜i < length xs⌝.
Proof.
  iIntros "#Hinv Hown Hmap".
  iInv "Hinv" as "((?&(%&?&>?&>%))&?)".
  iDestruct (mapstoa_use with "[$] [$]") as "%Hv".
  iFrame.
  iModIntro. iSplitR; first done. iPureIntro.
  apply lookup_lt_Some in Hv. lia.
Qed.

Lemma parcopy_spec t0 ps pt xs ys (s t:loc) n :
  n = length xs ->
  length xs = length ys ->
  wcredits (parfor_work n) -∗
  scredits t0 (Nat.log2_up n) -∗
  slice ps s xs -∗
  slice pt t ys -∗
  wp ⊤ t0 (parcopy s t n)%T
    (fun _ _ => slice ps s xs ∗ slice pt t xs).
Proof.
  iIntros (Hn Hl) "Hwc Hsc (#?&Hs) (#?&Ht)".

  gocall 2.

  iApply wp_let.
  iApply wp_mono. iApply wp_code.
  iIntros (??) "(->&->)".

  destruct_decide (decide (n = 0)) as Hxs.
  { subst; simpl.
    iApply (wp_mono with "[-Hs Ht]").
    { iApply (parfor_spec _ _ _ _ 0 _ (fun _ => emp%I) with "[Hwc] [Hsc]").
      { rewrite right_id_L //. }
      { rewrite !right_id_L //. }
    rewrite Hxs. by iApply big_sepN_0. }
    iIntros. rewrite (nil_length_inv xs) // (nil_length_inv ys).
    iFrame "Hs Ht #". lia. }

  iMod (split_array_alloc ys) as (γ) "[Helems Hnone]".
  iMod (cinv_alloc _ (nroot.@"cp") (inv_inner γ ps pt s t xs) with "[Ht Hs Helems]") as "[%ρ (#Hinv&Hρ)]".
  { by iFrame. }

  iAssert ([∗ nat] i ∈ [0; n], (cinv_own ρ (1/nat_to_Qp n)))%I with "[Hρ]" as "X1".
  { iApply (fractional_split_n_times (cinv_own ρ) n 1%Qp _ ltac:(lia)). iFrame. }

  iDestruct (big_sepL_to_big_sepN with "Hnone") as "X2".
  rewrite -Hl -Hn.
  iCombine "X1 X2" as "X".
  rewrite -big_sepN_sep.

  pose (Q := fun (i:nat) => (cinv_own ρ (1 / nat_to_Qp n) ∗ mapstoa γ i (xs !!! i))%I).

  iApply wp_fupd.
  iApply (wp_mono with "[-]").
  { iApply (parfor_spec _ _ _ _ 0 _ Q with "[Hwc] [Hsc] [X]").
    { rewrite right_id_L //. }
    { rewrite !right_id_L //. }
    iApply (big_sepN_impl with "X").
    iModIntro. iIntros (i v) "[Hρ He]".
    iIntros (t') "_".
    gocall 0.

    iApply (wp_bind (CtxCall1 _)).
    iMod (deduce_valid_mapstoa with "Hinv Hρ He") as "(Hρ & Hmap & %Hlt)".
    apply lookup_lt_is_Some_2 in Hlt.
    destruct Hlt as (x&Hx).

    iApply (slice_load_spec_atomic _ ps).
    2:{ rewrite Nat2Z.id //. }
    { lia. }
    { done. }

    iAuIntro.
    iInv "Hinv" as "(>(Hs&X)&Hρ)".
    iAaccIntro with "Hs".
    { iIntros. iFrame. iModIntro. by iIntros. }

    iIntros. iFrame "#". iModIntro.
    iSplitR "Hmap Hρ"; first iFrame.
    iIntros (??) "(->&->)". simpl.

    iApply (slice_store_spec_atomic _ pt ).
    { done. }

    iAuIntro.
    iInv "Hinv" as "(>(Hs&(%vs&X1&X2&%))&Hρ)".
    unshelve iAaccIntro with "[X1]"; first (by exists vs); simpl.
    { iFrame. iPureIntro. lia. }
    { iIntros "(_&?)". by iFrame. }

    iMod (mapstoa_update with "[$][$]") as "(X2&Hmap)".

    iIntros "X1". iModIntro. rewrite Nat2Z.id.
    iSplitR "Hmap Hρ".
    { iModIntro. iFrame. rewrite length_insert //. }

    iIntros. subst Q. iFrame.
    rewrite list_lookup_total_alt Hx //. }

  iIntros (??) "H". subst Q.
  rewrite big_sepN_sep.
  iDestruct "H" as "[Hρ Hmaps]".

  rewrite -fractional_split_n_times //.
  iMod (cinv_cancel with "[$][$]") as ">X". set_solver.
  iClear "Hinv".
  iDestruct "X" as "(Hs&(%vs&Ht&Helems&%))".
  iFrame "#∗".

  iAssert (⌜forall i, vs !! i = xs !! i⌝)%I as %Ok.
  { iIntros (i).
    destruct_decide (decide (i < n)).
    { iDestruct (big_sepN_elem_of_acc _ _ i with "Hmaps") as "(Hmap&_)"; first lia.
      iDestruct (mapstoa_use with "[$] [$]") as "%Hv".
      rewrite Hv. iPureIntro. rewrite list_lookup_lookup_total_lt //. lia. }
    { iPureIntro. rewrite !lookup_ge_None_2 //; lia. } }
  assert (vs = xs) as -> by (eauto using list_eq).
  done.
Qed.

End go.

