From iris.proofmode Require Import proofmode.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.
From parcas.examples Require Import log_utils tactics.

(* The parallel for loop, as in MaPLe
   https://github.com/MPLLang/mpl/blob/f10dab421626e4da2c289c4fa1ce5520808b45de/basis-library/schedulers/shh/Scheduler.sml
 *)

Definition ignore (e:expr) : expr := (e ;; VUnit).

Definition parfor : val :=
  μ: "self" "i" "j" "f",
    if: "j" '≤ "i" then VUnit else
      let: "diff" := "j" '- "i" in
      if: "diff" '== 1 then "f" "i" else
      let: "mid" := "i" '+ ("diff" '/ 2) in
      ignore (Tick ;; Par ("self" "i" "mid" "f") ("self" "mid" "j" "f")).

Section go.
Context `{interpGS Σ}.

(* (n*2 - 1) is the number of nodes in a perfect tree of size n. *)
Definition parfor_work n :=
  (n - 1).

Lemma parfor_work_split_unfold (m n mid:nat) :
  n ≤ mid ≤ m ->
  2 ≤ m-n ->
  mid = (n + Nat.div2 (m-n)) ->
  (m - n) - 1 = 1 + ((mid - n) - 1) + ((m - mid) - 1).
Proof.
  intros E1 E2 E3.
  replace (m-n) with ((mid -n) + (m - mid)) by lia.
  assert (mid - n ≠ 0).
  { intros ?. assert (mid = n) by lia.
    assert (Nat.div2 (m - n) = 0) as F by lia.
    apply div2_eq_0_inv in F. lia. }
  assert (m - mid ≠ 0).
  { intros ?. assert (mid = m) by lia.
    pose proof (Nat.lt_div2 (m-n)). lia. }
  lia.
Qed.

Lemma parfor_work_split (m n mid:nat) :
  n ≤ mid ≤ m ->
  2 ≤ m-n ->
  mid = (n + Nat.div2 (m-n)) ->
  parfor_work (m-n) = 1 + parfor_work (mid - n) + parfor_work (m - mid) .
Proof. intros. by apply parfor_work_split_unfold. Qed.

Lemma parfor_spec E t n m C (f:val) (Q:nat -> iProp Σ) :
  wcredits (parfor_work (m-n)) -∗
  scredits t (Nat.log2_up (m-n) + C) -∗
  ([∗ nat] i ∈ [n;m], ∀ t', scredits t' C -∗ wp E t' (f i)%T (fun _ _ => Q i)) -∗
  wp E t (parfor n m f)%T
    (fun _ _  => [∗ nat] i ∈ [n;m], Q i).
Proof.
  iIntros "Hw Hcred Hwp".

  iLöb as "IH" forall (t n m).

  gocall 2.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl.

  iApply wp_if.
  destruct (m <=? n)%Z eqn:Hleq.
  { apply Z.leb_le in Hleq.
    iApply wp_val. iApply big_sepN_0. lia. done. }

  assert (n < m) by lia.

  iApply wp_let.
  wp_call_prim. simpl.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl.

  iApply wp_if.
  case_bool_decide as Heq1.
  { inversion Heq1. clear Heq1.
    iDestruct (big_sepN_S with "Hwp") as "(Hwp&_)". lia.
    iDestruct "Hcred" as "(?&?)".
    iSpecialize ("Hwp" with "[$]").
    iApply (wp_mono with "Hwp"). iIntros.
    iApply big_sepN_S. lia. iFrame. iApply big_sepN_0. lia. done. }
  assert (m-n ≠ 1).
  { intros X. apply Heq1. f_equal. lia. }

  iApply wp_let.
  iApply (wp_bind (CtxCallPrim1 _ _)).
  wp_call_prim. simpl. wp_call_prim. simpl.

  pose (mid := (n + Nat.div2 (m-n)) : nat).
  replace (VInt (n + (m - n) `div` 2%nat)) with (VInt mid).
  2:{ f_equal. subst mid. rewrite Nat.div2_div. rewrite Nat2Z.inj_add Nat2Z.inj_div Nat2Z.inj_sub //. lia. }
  assert (n <= mid <= m) as Hmid.
  { subst mid. rewrite Nat.div2_div. split; try lia.
    rewrite {2}(Nat.le_add_sub n m) //.
    apply Nat.add_le_mono_l. apply Nat.Div0.div_le_upper_bound; lia. lia. }

  rewrite (big_sepN_add mid); last eauto.
  iDestruct "Hwp" as "(X1&X2)".

  remember (m-n) as x.

  iDestruct (scredits_le ((1 + Nat.log2_up (Nat.div2 x + x `mod` 2))+ C) with "Hcred") as "Hcred".
  { pose proof (log2_up_ineq_we_need x). lia. }

  replace ((1 + Nat.log2_up (Nat.div2 x + x `mod` 2)) + C) with
    (1 + (Nat.log2_up (Nat.div2 x + x `mod` 2) + C)) by lia.

  iDestruct "Hcred" as "(H1&Hcred)".

  subst x. rewrite (parfor_work_split _ _ mid). 2-4:lia.
  iDestruct "Hw" as "((Hw&Hwl)&Hwr)".

  iApply wp_let. iApply wp_let.
  iApply (wp_mono with "[H1 Hw]").
  { iApply (wp_tick with "Hw H1"). }
  iIntros (??) "(->&->)". simpl.

  iApply (wp_mono with "[-]").
  { iApply (wp_par with "[$]").
    iIntros (t1 t2) "(C1 & C2)".
    iSplitL "Hwl X1 C1".
    { iApply ("IH" with "[$][C1][$]").
      iApply (scredits_le with "[$]").
      apply Nat.add_le_mono_r.
      apply Nat.log2_up_le_mono.
      subst mid. rewrite Nat.div2_div.
      lia. }
    { iApply ("IH" with "[$][C2][$]").
      iApply (scredits_le with "[$]").
      apply Nat.add_le_mono_r.
      apply Nat.log2_up_le_mono.
      rewrite Nat.sub_add_distr.
      rewrite {1}(Nat.div_mod_eq (m-n) 2) Nat.div2_div. simpl.
      lia. } }
  iIntros (? v) "(%&%&%&%&%&->&?&?&?)".
  iApply wp_val.
  iApply (big_sepN_add mid); first eauto.
  iFrame.
Qed.

End go.
