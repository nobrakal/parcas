From iris.proofmode Require Import proofmode.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.
From parcas.examples Require Import tactics.

Section example.
Context {k:nat}.

Definition repeat_tick : val :=
  μ: "f" "x",
  if: ("x" '≤ 0) then VUnit else Tick ;; "f" ("x" '- 1).

Definition f : val :=
  λ: "x",
  (if: ("x" '≤ 3) then repeat_tick (2 '* k) else repeat_tick k);;
  "x".

Definition small : expr :=
  let: "a" := f 1 in
  let: "left" := λ: BAnon, f 2 in
  let: "right" := λ: BAnon, Tick ;; (Par (f 3) (f 4)) in
  let: "r" := Par ("left" VUnit) ("right" VUnit) in
  let: "b" := "r".[0] in
  let: "r" := "r".[1] in
  let: "c" := "r".[0] in
  let: "d" := "r".[1] in
  let: "e" := f 5 in
  "a" '+ "b" '+ "c" '+ "d" '+ "e".

Section proof.
Context `{!interpGS Σ}.

Lemma repeat_tick_spec t n :
  wcredits n -∗
  scredits t n -∗
  wp ⊤ t (repeat_tick n) (fun t' v => ⌜t'=t /\ v=VUnit⌝).
Proof.
  iIntros "Hw Hs".

  iLöb as "IH" forall (n).

  gocall 0. fold repeat_tick.
  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl. iApply wp_if.
  destruct ((n <=? 0%nat)%Z) eqn:Hle.
  { iApply wp_val. done. }
  apply Z.leb_gt in Hle.
  replace n with (1 + (n-1)) by lia.
  iDestruct "Hw" as "(Hw1&Hw2)".
  iDestruct "Hs" as "(Hs1&Hs2)".

  iApply wp_let.
  iApply (wp_mono with "[Hw1 Hs1]").
  { iApply (wp_tick with "Hw1 Hs1"). }
  iIntros (??) "(->&->)". simpl.

  iApply (wp_bind (CtxCall1 _)). wp_call_prim. simpl.
  rewrite -Nat2Z.inj_sub; last lia.
  replace (S (n - 1) - 1) with (n - 1) by lia.
  iApply ("IH" with "Hw2 Hs2").
Qed.

Lemma f_spec t n :
  wcredits (if decide (n ≤ 3) then 2 * k else k) -∗
  scredits t (if decide (n ≤ 3) then 2 * k else k) -∗
  wp ⊤ t (f n) (fun t' v => ⌜t'=t /\ v=n⌝).
Proof.
  iIntros "Hw Hs".
  gocall 0.
  iApply wp_let.
  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl. iApply wp_if.
  destruct ((n <=? 3%nat)%Z) eqn:Hle.
  { apply Zle_bool_imp_le in Hle.
    rewrite decide_True; last lia.
    iApply (wp_bind (CtxCall1 _)). wp_call_prim. simpl.
    rewrite -Nat2Z.inj_mul.
    iApply (wp_mono with "[Hw Hs]").
    { iApply (repeat_tick_spec with "Hw Hs"). }
    iIntros (??) "(->&->)". iApply wp_val. done. }
  { apply Z.leb_gt in Hle.
    rewrite decide_False; last lia.
    iApply (wp_mono with "[Hw Hs]").
    { iApply (repeat_tick_spec with "Hw Hs"). }
    iIntros (??) "(->&->)". iApply wp_val. done. }
Qed.

Lemma small_spec t :
  wcredits (k*8 + 1) -∗
  scredits t (k*5 + 1) -∗
  wp ⊤ t small (fun _ v => ⌜v=15⌝).
Proof.
  iIntros "Hw Hs".
  rewrite /small.

  replace (k*8 + 1) with (2*k + (k*6 + 1)) by lia.
  replace (k*5 + 1) with (2*k + (k*3 + 1)) by lia.
  iDestruct "Hw" as "(Hw1&Hw2)".
  iDestruct "Hs" as "(Hs1&Hs2)".
  iApply wp_let.
  iApply (wp_mono with "[Hw1 Hs1]").
  { iApply (f_spec with "[Hw1] [Hs1]"); simpl; done. }
  iIntros (??) "(->&->)". simpl.

  iApply wp_let.
  iApply wp_mono. iApply wp_code.
  iIntros (??) "(->&->)". simpl.

  iApply wp_let.
  iApply wp_mono. iApply wp_code.
  iIntros (??) "(->&->)". simpl.

  iApply wp_let.
  replace (k*6 + 1) with (k*2 + k * 2 + k + k + 1) by lia.
  rewrite -!assoc_L.
  iDestruct "Hw2" as "(Hw2&Hw3&Hw4&Hw5&Hw)".
  replace (k * 3 + 1) with (k + (k*2 + 1)) by lia.
  iDestruct "Hs2" as "(Hs1&Hs2)".
  iApply (wp_transfer with "Hs1").

  iApply (wp_mono with "[-Hw5]").
  { iApply (wp_par _ _ _ _ _ (fun _ v => ⌜v=2⌝%I) (fun _ v => ∃ l, ⌜v=VLoc l⌝ ∗ l ↦ [VInt 3;VInt 4])%I with "Hs2").
    iIntros (t1 t2) "(Hs1&Hs2)".
    iSplitL "Hs1 Hw2".
    { gocall 0.
      iApply (wp_mono with "[-]").
      { iApply (f_spec with "[Hw2]").
        iApply (wcredits_le with "[$]"); simpl; lia.
        iApply (scredits_le with "[$]"); simpl; lia. }
      iIntros (??) "(->&->)". done. }
    { gocall 0.
      iApply wp_let.
      iDestruct "Hs2" as "(Hs2&Hs)".
      iApply (wp_mono with "[Hw Hs]").
      { iApply (wp_tick with "Hw Hs"). }
      iIntros (??) "(->&->)". simpl.

      iApply (wp_mono with "[-]").
      { iApply (wp_par _ _ _ _ _ (fun _ v => ⌜v=3⌝%I) (fun _ v => ⌜v=4⌝%I) with "Hs2").
        iIntros (t1' t2') "(Hs1&Hs2)".
        iSplitL "Hw3 Hs1".
        { iApply (wp_mono with "[-]").
          iApply (f_spec with "[Hw3][Hs1]").
          iApply (wcredits_le with "[$]"); simpl; lia.
          iApply (scredits_le with "[$]"); simpl; lia.
          iIntros (??) "(->&->)". done. }
        { iApply (wp_mono with "[-]").
          iApply (f_spec with "[Hw4][Hs2]").
          iApply (wcredits_le with "[$]"); simpl; lia.
          iApply (scredits_le with "[$]"); simpl; lia.
          iIntros (??) "(->&->)". done. } }
      iIntros (??) "(%&%&%&%&%&->&?&->&->)".
      by iFrame. } }
  iIntros (??) "(%&%&%&%&%&->&Hl&->&%l'&->&Hl') Hs". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hl]").
  iApply (wp_load with "Hl"). 1,2:done.
  iIntros (??) "((->&->)&Hl)". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hl]").
  iApply (wp_load with "Hl"). 1,2:done.
  iIntros (??) "((->&->)&Hl)". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hl']").
  iApply (wp_load with "Hl'"). 1,2:done.
  iIntros (??) "((->&->)&Hl')". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hl']").
  iApply (wp_load with "Hl'"). 1,2:done.
  iIntros (??) "((->&->)&Hl')". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hw5 Hs]").
  iApply (f_spec with "[Hw5][Hs]").
  iApply (wcredits_le with "[$]"); simpl; lia.
  iApply (scredits_le with "[$]"); simpl; lia.
  iIntros (??) "(->&->)". simpl.
  do 3 iApply (wp_bind (CtxCallPrim2 _ _)).
  do 4 wp_call_prim. simpl.
  iPureIntro. done.
Qed.

End proof.
End example.
