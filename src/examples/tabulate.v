From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import cancelable_invariants ghost_map.
From iris.algebra Require Import auth.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.

From parcas.examples Require Import tactics parfor.

Definition tabulate : val :=
  λ: "f" "n",
    let: "x" := Alloc "n" VUnit in
    let: "k" := λ: "i", "x".["i"] <- ("f" "i") in
    parfor 0 "n" "k";;
    "x".

Class tabulateG (A:Type) Σ :=
  CCounterG {
      tabulate_inG : ghost_mapG Σ nat A;
      tabulate_cinv : cinvG Σ
    }.
Local Existing Instance tabulate_inG.
Local Existing Instance tabulate_cinv.

Definition tabulateΣ A : gFunctors :=
  #[ghost_mapΣ nat A; cinvΣ ].

Global Instance subG_tabulateΣ A {Σ} : subG (tabulateΣ A) Σ → tabulateG A Σ.
Proof. solve_inG. Qed.

Section go.

Context `{interpGS Σ}.
Context `{tabulateG val Σ}.

Definition ghost_array γ (xs:list val) : iProp Σ :=
  ghost_map_auth γ 1 (map_seq 0 xs).

Lemma ghost_array_rebuild γ n xs xs' :
  length xs = n ->
  length xs' = n ->
  ([∗ nat] i ∈ [0; n], i ↪[γ] (xs !!! i)) -∗
  ghost_array γ xs' -∗
  ⌜xs'=xs⌝.
Proof.
  iIntros (??) "H1 H2".
  iAssert (⌜∀ i, xs' !! i = xs !! i⌝)%I as "%".
  2:eauto using list_eq.
  iIntros (i).
  destruct_decide (decide (i < n)).
  { iDestruct (big_sepN_elem_of_acc _ _ i with "H1") as "(?&_)". lia.
    iDestruct (ghost_map_lookup with "[$][$]") as "%X".
    iPureIntro. rewrite lookup_map_seq_0 in X.
    rewrite X. destruct (lookup_lt_is_Some_2 xs i) as (v&Hv). lia.
    rewrite list_lookup_total_alt !Hv //. }
  { iPureIntro. rewrite !lookup_ge_None_2 //. all:lia. }
Qed.

Lemma tabulate_spec C t (f:val) n Q :
  n ≠ 0 ->
  wcredits (parfor_work n) -∗
  scredits t (Nat.log2_up n + C) -∗
  ([∗ nat] i ∈ [0;n], ∀ t', scredits t' C -∗ wp ⊤ t' (f i)%T (fun _ => Q i)) -∗
  wp ⊤ t (tabulate f n)%T
    (fun _ v => ∃ l vs, ⌜v=VLoc l /\ length vs = n⌝ ∗ l ↦ vs ∗ [∗ list] i ↦ v ∈ vs, Q i v).
Proof.
  iIntros (Hn) "Hw HC Hwp".

  gocall 1.

  iApply wp_let.
  iApply wp_mono. iApply wp_alloc. lia.
  iIntros (??) "(->&[%l (->&Hl&_)] )".
  simpl. rewrite Nat2Z.id.

  iApply wp_let.

  iApply wp_mono. iApply wp_code.
  iIntros (??) "(->&->)". simpl.

  iApply wp_let.

  iMod (ghost_map_alloc (map_seq 0 (replicate n VUnit))) as "[%γ (Hm&Hf)]".
  unshelve iMod (cinv_alloc ⊤ nroot (∃ xs, l ↦ xs ∗ ghost_array γ xs ∗ ⌜length xs=n⌝) with "[Hl Hm]") as "[%γ' (#I&Hk)]".
  { iModIntro. iFrame. rewrite length_replicate //. }

  iAssert ([∗ nat] i ∈ [0; n], i ↪[γ] VUnit)%I with "[Hf]" as "Hf".
  { iDestruct (big_sepM_map_seq with "Hf") as "Hf".
    iDestruct (big_sepL_to_big_sepN with "Hf") as "Hf".
    rewrite length_replicate.
    iApply (big_sepN_mono with "Hf"). iIntros (i Hi) "H".
    rewrite lookup_total_replicate_2; last lia. iFrame. }

  rewrite (fractional_split_n_times (cinv_own γ') n) //.
  iCombine "Hk Hf" as "Hk".
  rewrite -big_sepN_sep.

  iApply (wp_mono with "[-]").
  { iApply (parfor_spec _ _ 0 n C _ (fun i => ∃ v,  cinv_own γ' (1 / nat_to_Qp n) ∗ i ↪[γ] v ∗ Q i v)%I with "[Hw] [HC]").
    1,2:rewrite right_id_L //.
    iApply (big_sepN_impl with "[-]").
    { iApply big_sepN_sep. iFrame. }
    iModIntro. iIntros (i Hi) "((Hk&Hi)&Hwp)".
    iIntros (t') "Hcred".
    iSpecialize ("Hwp" with "Hcred").

    gocall 0.
    iApply (wp_bind (CtxStore1 _ _)).
    iApply (wp_mono with "[$]").
    iIntros (??) "?". simpl.

    iInv "I" as "(>[%xs (Hl&Hxs&%Hlength)]&Hk)". constructor.
    iApply (wp_mono with "[Hl]").
    iApply (wp_store with "Hl"). lia.
    iIntros (??) "((->&->)&?)".

    iMod (ghost_map_update with "Hxs Hi") as "(?&?)". iFrame.
    do 2 iModIntro.
    rewrite insert_map_seq_0. 2:lia. rewrite Nat2Z.id. iFrame.
    iPureIntro. rewrite length_insert. lia. }

  iIntros (??) "H". simpl.

  rewrite big_sepN_exists_from_zero.
  iDestruct "H" as "[%xs (%Hxs&H)]".
  rewrite !big_sepN_sep.
  iDestruct "H" as "(H1&H2&H3)".
  rewrite -(fractional_split_n_times (cinv_own γ') n) //.
  iMod (cinv_cancel with "[$][$]") as ">[%xs' (?&?&%)]". set_solver.
  iClear "I".

  iApply wp_val. iFrame. iSplitR; first done.
  iDestruct (ghost_array_rebuild with "[$][$]") as "->". 1,2:lia.
  iApply (big_sepN_to_list with "[$]"). done.
Qed.

End go.
