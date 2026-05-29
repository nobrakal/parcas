From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import cancelable_invariants ghost_map gen_heap.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.examples Require Import tactics.

From parcas.logic Require Import wp wp_logatom.


(* A slice is a tuple (loc * off * length) *)

Definition slice_make : val :=
  λ: "l",
    let: "r" := Alloc 3 0 in
    "r".[0] <- "l";;
    "r".[2] <- (Length "l");;
    "r".

Definition slice_length : val :=
  λ: "x", "x".[2].

Definition slice_load : val :=
  λ: "x" "i", "x".[0].["x".[1] '+ "i"].

Definition slice_store : val :=
  λ: "x" "i" "v", "x".[0].["x".[1] '+ "i"] <- "v".

Definition slice_split : val :=
  λ: "s" "n1" "n2",
    let: "off" := "s".[1] '+ "n1" in
    let: "len" := "n2" '- "n1" in
    let: "r" := Alloc 3 ("s".[0]) in
    "r".[1] <- "off";;
    "r".[2] <- "len";;
    "r".

Class sliceG Σ :=
  CSliceG {
      slice_inG : ghost_mapG Σ nat val;
      slice_cinv : cinvG Σ
    }.
Local Existing Instance slice_inG.
Local Existing Instance slice_cinv.

Definition sliceΣ : gFunctors :=
  #[ghost_mapΣ nat val; cinvΣ ].

Global Instance subG_sliceΣ {Σ} : subG sliceΣ Σ → sliceG Σ.
Proof. solve_inG. Qed.

Section go.

Context `{interpGS Σ, sliceG Σ}.

Record params :=
  mk_params {
      support : loc;
      sz : nat;
      gm : gname;
      gi : gname
    }.

Definition gnm : namespace := nroot .@ "slice".

Definition ghost_array p : iProp Σ :=
  cinv gnm p.(gi) (∃ xs, p.(support) ↦ xs ∗ ghost_map_auth p.(gm) 1 (map_seq 0 xs) ∗ ⌜sz p = length xs⌝).

Definition access p n : iProp Σ :=
  if decide (n = 0) then True%I else cinv_own p.(gi) (nat_to_Qp n / nat_to_Qp p.(sz)).

Global Instance access_timeless p n :
  Timeless (access p n).
Proof.
  rewrite /access.
  case_decide; apply _.
Qed.

Definition slice_inner p l xs : iProp Σ :=
  ∃ (off:nat),
    l ↦ [VLoc p.(support); VInt off; VInt (length xs)] ∗
    meta l nroot off ∗
    access p (length xs) ∗
    [∗ list] i ↦ x ∈ xs, (off + i) ↪[p.(gm)] x.

Definition slice p l xs : iProp Σ :=
  ghost_array p ∗ slice_inner p l xs.

Definition slice_open l p (off:nat) len : iProp Σ :=
  ghost_array p ∗ meta l nroot off ∗ l ↦ [VLoc p.(support); VInt off; VInt len].

Definition slice_part_owned p off xs : iProp Σ :=
  access p (length xs) ∗ [∗ list] i ↦ x ∈ xs, (off + i) ↪[p.(gm)] x.

Lemma open_slice l p xs :
  slice p l xs -∗ ∃ (off:nat), slice_open l p off (length xs) ∗ slice_part_owned p off xs ∗ meta l nroot off.
Proof.
  iIntros "(?&[% (?&#?&?)])". iFrame "∗#".
Qed.

Lemma close_slice l p xs n (off:nat) :
  n = length xs ->
  slice_open l p off n -∗
  slice_part_owned p off xs -∗
  slice p l xs.
Proof.
  iIntros (->) "(?&?&?) (?&?)". iFrame.
Qed.

Lemma nat_to_Qp_add n1 n2 :
  n1 ≠ 0 ->
  n2 ≠ 0 ->
  nat_to_Qp (n1 + n2) = (nat_to_Qp n1 + nat_to_Qp n2)%Qp.
Proof.
  intros.
  rewrite /nat_to_Qp Nat2Pos.inj_add // pos_to_Qp_add //.
Qed.

Local Lemma access_split p n1 n2 :
  access p (n1 + n2) ⊣⊢ access p n1 ∗ access p n2.
Proof.
  rewrite /access.
  case_decide.
  { rewrite !decide_True. rewrite left_id //. all:lia. }
  case_decide.
  { rewrite left_id. rewrite decide_False. 2:lia.
    subst. done. }
  case_decide.
  { rewrite right_id. subst. rewrite right_id_L. done. }
  rewrite nat_to_Qp_add // Qp.div_add_distr.
  iSplit.
  { iIntros "(?&?)". iFrame. }
  { iIntros "(X1&X2)". iCombine "X1 X2" as "X". done. }
Qed.

Lemma slice_open_split xs1 xs2 p off xs :
  xs = xs1 ++ xs2 ->
  slice_part_owned p off xs -∗
  slice_part_owned p off xs1 ∗ slice_part_owned p (off + length xs1) xs2.
Proof.
  iIntros (->) "(Hacc&Hxs)".
  rewrite big_sepL_app length_app.
  rewrite access_split.
  iDestruct "Hacc" as "(Hacc1&Hacc2)".
  iDestruct "Hxs" as "(Hxs1&Hxs2)". iFrame.
  iApply (big_sepL_impl with "Hxs2"). iModIntro. iIntros (k x Hk) "Hx".
  rewrite assoc_L //.
Qed.

Lemma slice_open_join xs1 xs2 p off :
  slice_part_owned p off xs1 -∗
  slice_part_owned p (off + length xs1) xs2 -∗
  slice_part_owned p off (xs1 ++ xs2).
Proof.
  iIntros "(X11&X12) (X21&X22)".
  rewrite /slice_part_owned.
  rewrite big_sepL_app length_app.
  rewrite access_split. iFrame.
  iApply (big_sepL_impl with "[$]"). iModIntro. iIntros (k x Hk) "Hx".
  rewrite assoc_L //.
Qed.

Lemma big_sepM_map_seq_big_sepL {A} (P:nat -> A -> iProp Σ) i xs :
  ([∗ map] k ↦ v ∈ map_seq i xs, P k v) -∗
  [∗ list] k ↦ v ∈ xs, P (i+k) v.
Proof.
  iIntros "X".
  iInduction xs as [] "IH" forall (i). done. simpl.
  rewrite big_sepM_insert.
  2:{ apply map_seq_cons_disjoint. }
  iDestruct "X" as "(?&?)".
  rewrite right_id_L.
  iDestruct ("IH" with "[$]") as "?". iFrame.
  iApply (big_sepL_impl with "[$]"). iModIntro. iIntros.
  replace (S i + k) with (i + S k) by lia. done.
Qed.

Lemma slice_make_spec t (l:loc) (xs:list val) :
  l ↦ xs -∗
  wp ⊤ t (slice_make l)%T (fun t' v => ∃ p l, ⌜t'=t /\ v=VLoc l⌝ ∗ slice p l xs).
Proof.
  iIntros "Hl".

  gocall 0.

  iApply wp_let.
  iApply wp_mono. iApply wp_alloc. lia.
  iIntros (??) "(->&[%l' (->&Hl'&Htok)])". simpl.
  iMod (meta_set _ _ 0 nroot with "Htok") as "#?". set_solver.

  iApply wp_let.
  iApply (wp_mono with "[Hl']").
  iApply (wp_store with "Hl'"). compute_done.
  iIntros (??) "((->&->)&Hl')". simpl.

  iApply wp_let.
  iApply (wp_bind (CtxStore1 _ _)).
  iApply (wp_mono with "[Hl]").
  iApply (wp_length with "Hl").
  iIntros (??) "((->&->)&Hl)".

  iApply (wp_mono with "[Hl']").
  iApply (wp_store with "Hl'"). compute_done.
  iIntros (??) "((->&->)&?)". simpl.

  iMod (ghost_map_alloc (map_seq 0 xs)) as "[%γ1 (Hm&Hf)]".

  iMod (cinv_alloc _ _ (∃ xs', l ↦ xs' ∗ ghost_map_auth γ1 1 (map_seq 0 xs') ∗ ⌜length xs = length xs'⌝)%I with "[Hl Hm]") as "[%γ2 (#?&?)]".
  by iFrame.
  iApply wp_val. iExists (mk_params l (length xs) γ1 γ2), l'.
  iSplitR; first done.
  iSplitR. iFrame "#".
  iExists 0. simpl.
  unfold ghost_array. simpl. iFrame "#∗".
  iSplitR "Hf".
  { rewrite /access Qp.div_diag. iFrame. case_decide; done. }
  { iDestruct (big_sepM_map_seq_big_sepL with "Hf") as "?".
    done. }
Qed.

Local Open Scope atriple_scope.

Lemma slice_load_spec_atomic t p xs (i:Z) (v:val) (l:loc) :
  (0 <= i < Z.of_nat (length xs))%Z ->
  xs !! (Z.to_nat i) = Some v ->
  ATRIPLE (slice_load l i)%T
  TIMESTAMP t
  WITH ⊤, ↑gnm
  <<< ▷ ghost_array p | slice_inner p l xs >>>
  <<< slice_inner p l xs | fun t' w => ⌜t' = t /\ w=v⌝ >>>.
Proof.
  iIntros (??) "X2".
  iIntros (P) "AU".

  gocall 1.

  iApply (wp_bind (CtxLoad1 _)).
  iApply (wp_bind (CtxCallPrim2 _ _)).

  iMod "AU" as "[[%off (X1&#Hm&X3&X4)] [AU _]]".
  constructor.

  iApply (wp_mono with "[X1]").
  iApply (wp_load with "X1"). compute_done. reflexivity.
  iIntros (??) "((->&->)&X1)". simpl.

  iMod ("AU" with "[X1 X3 X4]") as "AU".
  { iExists off. iFrame "#∗". }
  iModIntro.

  wp_call_prim. simpl.

  iApply (wp_bind (CtxLoad2 _)).

  iMod "AU" as "[[%off' (X1&#Hm'&X3&X4)] [AU _]]".
  constructor.

  iDestruct (meta_agree with "Hm' Hm") as "->".
  iClear "Hm'".

  iApply (wp_mono with "[X1]").
  iApply (wp_load with "X1"). compute_done. reflexivity.
  iIntros (??) "((->&->)&X1)". simpl.

  iMod ("AU" with "[X1 X3 X4]") as "AU".
  { iExists off. iFrame "#∗". }
  iModIntro.

  iMod "AU" as "[[%off' (X1&Hm'&X3&X4)] [_ AU]]".
  constructor.
  iDestruct (meta_agree with "Hm' Hm") as "->".
  iClear "Hm'".

  assert (length xs ≠ 0)%nat as Hlen.
  { lia. }
  rewrite /access decide_False //.

  iInv "X2" as "(>[%xs' (Hl&Ha&%)]&X3)".
  constructor.

  iDestruct (big_sepL_lookup_acc with "X4") as "(Hx&X4)". done.
  iDestruct (ghost_map_lookup with "Ha Hx") as "%Hx'".
  rewrite lookup_map_seq_0 in Hx'.
  iSpecialize ("X4" with "Hx").

  iApply (wp_mono with "[Hl]").
  iApply (wp_load with "Hl").
  { apply lookup_lt_Some in Hx'. lia. }
  { rewrite Z2Nat.inj_add. 2,3:lia. rewrite Nat2Z.id //. }
  iIntros (??) "((->&->)&Hl)".

  iModIntro. iFrame. iSplitR; first done.
  iApply ("AU" with "[-]"); last done.
  iExists off. iFrame "#∗".
  rewrite /access decide_False //.
Qed.

Lemma slice_load_spec t p xs (i:Z) (v:val) (l:loc) :
  (0 <= i < Z.of_nat (length xs))%Z ->
  xs !! (Z.to_nat i) = Some v ->
  slice p l xs -∗
  wp ⊤ t (slice_load l i)%T (fun t' w => ⌜t' = t /\ w=v⌝ ∗ slice p l xs).
Proof.
  iIntros (??) "(#?&Hs)".
  iApply slice_load_spec_atomic. 1,2:done. done.
  iAuIntro. iAaccIntro with "Hs".
  { by iIntros. }
  { iIntros. iFrame. iModIntro. iIntros. by iFrame "#". }
Qed.

Lemma slice_store_spec_atomic t p (i:Z) (v:val) (l:loc) :
  ATRIPLE (slice_store l i v)%T
  TIMESTAMP t
  WITH ⊤, ↑gnm
  <<< ▷ ghost_array p | ∀∀ xs, ⌜(0 <= i < Z.of_nat (length xs))%Z⌝ ∗ slice_inner p l xs >>>
  <<< slice_inner p l (<[Z.to_nat i:=v]> xs) | fun t' w => ⌜t' = t /\ w=VUnit⌝ >>>.
Proof.
  iIntros "X2".
  iIntros (P) "AU".

  gocall 2.

  iApply (wp_bind (CtxStore2 _ _)).
  iApply (wp_bind (CtxCallPrim2 _ _)).

  iMod "AU" as (xs) "[ (%&[%off (X1&#Hm&X3&X4)]) [AU _]]".
  constructor.

  iApply (wp_mono with "[X1]").
  iApply (wp_load with "X1"). compute_done. reflexivity.
  iIntros (??) "((->&->)&X1)". simpl.

  iMod ("AU" with "[X1 X3 X4]") as "AU".
  { iSplitR; first done. iExists off. iFrame "#∗". }
  iModIntro. clear dependent xs.

  wp_call_prim. simpl.

  iApply (wp_bind (CtxStore3 _ _)).

  iMod "AU" as (xs) "[ (%&[%off' (X1&#Hm'&X3&X4)]) [AU _]]".
  constructor.
  iDestruct (meta_agree with "Hm' Hm") as "->".
  iClear "Hm'".

  iApply (wp_mono with "[X1]").
  iApply (wp_load with "X1"). compute_done. reflexivity.
  iIntros (??) "((->&->)&X1)". simpl.

  iMod ("AU" with "[X1 X3 X4]") as "AU".
  { iSplitR; first done. iExists off. iFrame "#∗". }
  iModIntro. clear dependent xs.

  iMod "AU" as (xs) "[ (%&[%off' (X1&#Hm'&X3&X4)]) [_ AU]]".
  constructor.
  iDestruct (meta_agree with "Hm' Hm") as "->".
  iClear "Hm'".

  assert (length xs ≠ 0)%nat as Hlen.
  { lia. }
  rewrite /access decide_False //.

  iInv "X2" as "(>[%xs' (Hl&Ha&%)]&X3)".
  constructor.

  assert (is_Some (xs !! Z.to_nat i)) as [x Hx].
  { apply lookup_lt_is_Some_2. lia. }

  iDestruct (big_sepL_insert_acc with "X4") as "(Hx&X4)". done.
  iDestruct (ghost_map_lookup with "Ha Hx") as "%Hx'".

  rewrite lookup_map_seq_0 in Hx'.

  iApply (wp_mono with "[Hl]").
  iApply (wp_store with "Hl").
  { apply lookup_lt_Some in Hx'. lia. }
  iIntros (??) "((->&->)&Hl)".

  iMod (ghost_map_update with "Ha Hx") as "(Ha&Hx)".
  iSpecialize ("X4" $! v with "Hx").

  iFrame "∗#". iModIntro.
  rewrite !length_insert.
  iSplitL "Ha".
  { iSplitL; last done. iModIntro.
    rewrite Z2Nat.inj_add. 2,3:lia. rewrite Nat2Z.id //.
    rewrite -insert_map_seq_0 //.
    apply lookup_lt_Some in Hx'. lia. }
  iApply ("AU" with "[-]"); last done.
  iFrame "#∗".
  rewrite /access decide_False.
  2:{ rewrite length_insert //. }
  rewrite !length_insert. iFrame.
Qed.

Lemma slice_store_spec t p xs (i:Z) (v:val) (l:loc) :
  (0 <= i < Z.of_nat (length xs))%Z ->
  slice p l xs -∗
  wp ⊤ t (slice_store l i v)%T (fun t' w => ⌜t'=t /\ w=VUnit⌝ ∗ slice p l (<[Z.to_nat i:=v]> xs)).
Proof.
  iIntros (?) "(#?&Hs)".
  iApply slice_store_spec_atomic. done.
  iAuIntro.
  unshelve iAaccIntro with "[Hs]"; first (by exists xs); simpl.
  { eauto. }
  { iIntros "(?&?)". by iFrame. }
  { iIntros. iFrame. iModIntro. iIntros. by iFrame "#". }
Qed.

Lemma slice_length_spec t p xs (l:loc) :
  slice p l xs -∗
  wp ⊤ t (slice_length l)%T (fun t' v => ⌜t' = t /\ v=length xs⌝ ∗ slice p l xs).
Proof.
  iIntros "(X2&[%off (X1&X3&X4)])".
  gocall 0.

  iApply (wp_mono with "[X1]").
  iApply (wp_load with "[$]"). 1,2:done.
  iIntros (??) "((->&->)&?)". iSplitR; first done. iFrame "#∗".
Qed.

Lemma slice_split_spec t l p len (off n1 n2:nat) xs:
  n2 = n1 + length xs ->
  slice_open l p off len -∗
  slice_part_owned p (off + n1) xs -∗
  wp ⊤ t (slice_split l n1 n2)%T (fun t' v => ∃ l', ⌜t'=t /\ v=VLoc l'⌝ ∗ slice_open l p off len ∗ slice p l' xs ∗ meta l' nroot (off+n1)).
Proof.
  iIntros (->) "(#Ha&#?&Hl) X".
  gocall 2.

  iApply wp_let.
  iApply (wp_bind (CtxCallPrim2 _ _)).
  iApply (wp_mono with "[Hl]").
  iApply (wp_load with "[$]"). 1,2:done.
  iIntros (??) "((->&->)&Hl)". simpl.

  wp_call_prim. simpl.
  iApply wp_let. wp_call_prim. simpl.

  iApply wp_let.
  iApply (wp_bind (CtxAlloc1 _)).
  iApply (wp_mono with "[Hl]").
  iApply (wp_load with "[$]"). 1,2:done.
  iIntros (??) "((->&->)&Hl)". simpl.

  iApply wp_mono.
  iApply wp_alloc. lia.
  iIntros (??) "(->&[%l' (->&Hl'&Htok)])". simpl.
  iMod (meta_set _ _ (off + n1) nroot with "Htok") as "#?". set_solver.

  iApply wp_let.
  iApply (wp_mono with "[Hl']").
  iApply (wp_store with "Hl'"). compute_done.
  iIntros (??) "((->&->)&Hl')". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hl']").
  iApply (wp_store with "Hl'"). compute_done.
  iIntros (??) "((->&->)&Hl')". simpl.

  iApply wp_val. iFrame "#∗".
  iSplitR; first done.

  rewrite -Nat2Z.inj_add.
  replace ((n1 + length xs)%nat - n1)%Z with (Z.of_nat (length xs))%Z by lia.
  iFrame.
Qed.

End go.
