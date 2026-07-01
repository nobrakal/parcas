From Stdlib Require Import Sorting.Sorting Orders.
From Equations Require Import Equations Signature.

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import cancelable_invariants.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.

From parcas.examples Require Import tactics parfor slice merge_seq merge log_utils merge_closed.

(* From https://github.com/MPLLang/mpllib/blob/b0a478b060e20ca715c26dd564a127ac8dcc3a24/lib/github.com/mpllang/mpllib/Mergesort.sml#L35

  [sort true  s t] destructively sort s, writing the result in t.
  [sort false s t] in-place sort s, using t as a temporary array if needed
 *)

Definition negbool : val :=
  λ: "x", if: "x" then false else true.

Definition sort (g:nat) : val :=
  μ: "self" "b" "s" "t",
    let: "n" := slice_length "s" in
    if: "n" '== 0 then VUnit else
      if: "n" '== 1 then
        if: "b" then
          slice_store "t" 0 (slice_load "s" 0)
        else
          VUnit else
    let: "mid" := "n" '/ 2 in
    let: "sl" := slice_split "s" 0 "mid" in
    let: "sr" := slice_split "s" "mid" "n" in
    let: "tl" := slice_split "t" 0 "mid" in
    let: "tr" := slice_split "t" "mid" "n" in
    let: "b'" := negbool "b" in
    Tick;; Par ("self" "b'" "sl" "tl") ("self" "b'" "sr" "tr");;
    if: "b" then
      write_merge g "sl" "sr" "t"
    else
      write_merge g "tl" "tr" "s".

Section go.

Context `{interpGS Σ, sliceG Σ, parcopy.parcopyG Σ}.

Definition sorted xs xs' :=
  Sorted Z.le xs' /\ Permutation xs xs'.

Lemma sorted_length xs ys :
  sorted xs ys -> length xs = length ys.
Proof.
  intros [Hsorted Hperm].
  apply Permutation_length in Hperm. done.
Qed.

Equations sort_span (g n:nat) : nat by wf n lt :=
  sort_span g n :=
    if (decide (n ≤ 1))
    then 0
    else 1 + merge_span_closed g (Nat.div2 n) (n-Nat.div2 n) + (sort_span g (Nat.div2 n) `max` sort_span g (n-Nat.div2 n)).
Next Obligation. intros. apply Nat.lt_div2. lia. Qed.
Next Obligation. intros. apply orig_minus_div2_lt. lia. Qed.

Definition sort_span_closed g n :=
  g + (merge_span_closed g n n + 1) * Nat.log2_up n.

Lemma sort_span_closed_unfold g n :
  2 <= n ->
  1 + merge_span_closed g (Nat.div2 n) (n-Nat.div2 n) + (sort_span_closed g (Nat.div2 n) `max` sort_span_closed g (n-Nat.div2 n)) <= sort_span_closed g n.
Proof.
  intros Hn.

  assert (Nat.div2 n ≠ 0).
  { apply div2_neq2_0. lia. }

  rewrite {3}/sort_span_closed.
  etrans.
  2:{ apply Nat.add_le_mono_l. apply Nat.mul_le_mono_l.
      apply log2_up_ineq_we_need'. lia. }

  pose proof (orig_minus_div2_le_div2 n) as Hdiv2.
  pose proof (Nat.le_div2_diag_l n) as Hdiv2_diag_l.
  pose proof (orig_minus_div2_eq n).
  pose proof (Nat.log2_up_le_mono (Nat.div2 n) (n - Nat.div2 n) ltac:(lia)) as Hlog2_up.

  assert (merge_span_closed g (Nat.div2 n) (n- Nat.div2 n) <= merge_span_closed g n n).
  { apply merge_span_closed_le_mono; lia. }
  assert (merge_span_closed g (Nat.div2 n) (Nat.div2 n) <= merge_span_closed g n n).
  { apply merge_span_closed_le_mono; lia. }
  assert (merge_span_closed g (n - Nat.div2 n) (n - Nat.div2 n) <= merge_span_closed g n n).
  { apply merge_span_closed_le_mono; lia. }
  assert (sort_span_closed g (Nat.div2 n) `max` sort_span_closed g (n-Nat.div2 n) <= g + (merge_span_closed g n n + 1) * (Nat.log2_up (n - Nat.div2 n))).
  { apply Nat.max_lub.
    { rewrite /sort_span_closed. nia. }
    { rewrite /sort_span_closed. nia. } }

  remember (Nat.div2 n) as d.
  remember (n - Nat.div2 n) as d'.
  nia.
Qed.

Lemma sort_span_closed_spec g n :
  sort_span g n ≤ sort_span_closed g n.
Proof.
  induction n as [n IH] using (well_founded_induction PeanoNat.Nat.lt_wf_0).
  rewrite sort_span_equation_1.
  case_decide; first lia.
  etrans. 2:apply sort_span_closed_unfold; last lia.
  apply Nat.add_le_mono_l. apply Nat.max_le_compat.
  { apply IH. apply Nat.lt_div2. lia. }
  { apply IH. apply orig_minus_div2_lt. lia. }
Qed.

Lemma sort_span_super_closed g n :
  sort_span_closed g n <= g + (g + 5) * Nat.pow (Nat.log2_up n + 1) 3.
Proof.
  rewrite /sort_span_closed.
  apply Nat.add_le_mono_l.
  pose proof (merge_span_super_closed_spec g n n) as Hm.
  rewrite /merge_span_super_closed in Hm.
  remember (Nat.log2_up n + 1) as L eqn:HL.
  assert (Nat.log2_up n <= L) by lia.
  assert (1 <= L) by lia.
  replace (Nat.pow L 3) with (L * L * L) by (simpl; lia).
  nia.
Qed.

Equations sort_work (g n:nat) : nat by wf n lt :=
  sort_work g n :=
    if (decide (n ≤ 1))
    then 0
    else 1 + merge_work g (Nat.div2 n) (n-Nat.div2 n) + sort_work g (Nat.div2 n) + sort_work g (n-Nat.div2 n).
Next Obligation. intros. apply Nat.lt_div2. lia. Qed.
Next Obligation. intros. apply orig_minus_div2_lt. lia. Qed.

Definition sort_work_closed n := (12 * n) * Nat.log2_up n.

Lemma sort_work_closed_spec g :
  forall n, sort_work g n <= sort_work_closed n.
Proof.
  induction n as [n IH] using (well_founded_induction PeanoNat.Nat.lt_wf_0).
  rewrite sort_work_equation_1.
  case_decide as Hn; first lia.
  (* Bound merge_work by cn * n *)
  assert (merge_work g (Nat.div2 n) (n - Nat.div2 n) ≤ 11 * n) as Hm.
  { etrans. apply merge_work_closed_spec.
    pose proof (Nat.le_div2_diag_l n).
    rewrite /merge_work_closed. nia. }
  (* Inductive hypotheses *)
  pose proof (IH (Nat.div2 n) (Nat.lt_div2 n ltac:(lia))) as IH1.
  pose proof (IH (n - Nat.div2 n) (orig_minus_div2_lt n ltac:(lia))) as IH2.
  (* log2_up inequalities *)
  pose proof (log2_up_ineq_div2 n ltac:(lia)) as Hlog1.
  pose proof (log2_up_ineq_we_need' n ltac:(lia)) as Hlog2.
  pose proof (Nat.le_div2_diag_l n) as Hdiv.

  etrans.
  2:{ apply Nat.mul_le_mono_l. apply log2_up_ineq_we_need'. nia. }

  assert (sort_work g (Nat.div2 n) + sort_work g (n - Nat.div2 n) <= 12 * n * (Nat.log2_up (n - Nat.div2 n))); last nia.
  rewrite (comm_L _ _ n) -(assoc_L _ n).
  assert (n = Nat.div2 n + (n - Nat.div2 n)) as E by lia.
  rewrite {4}E.
  rewrite Nat.mul_add_distr_r.

  assert (Nat.log2_up (Nat.div2 n) <= Nat.log2_up (n - Nat.div2 n)).
  { apply Nat.log2_up_le_mono. rewrite orig_minus_div2_eq. lia. }
  apply Nat.add_le_mono.
  { etrans. apply IH1.
    rewrite /sort_work_closed.
    rewrite assoc_L (comm_L _ 12).
    apply Nat.mul_le_mono_l. done. }
  { etrans. apply IH2. rewrite /sort_work_closed. nia. }
Qed.

Lemma sorted_refl xs :
  Sorted Z.le xs ->
  sorted xs xs.
Proof.
  constructor. done. reflexivity.
Qed.

Lemma sorted_merge xs xsl xsr mid :
  mid ≤ length xs ->
  sorted (take mid xs) xsl ->
  sorted (drop mid xs) xsr ->
  sorted xs (ZSort.merge xsl xsr).
Proof.
  intros ? [X1 X2] [Y1 Y2].
  constructor.
  { eauto using merge_sorted. }
  { rewrite -ZSort.Permuted_merge -X2 -Y2.
    rewrite take_drop //. }
Qed.

Lemma close_slice l p o ll lr xsl xsr (mid n:nat) :
  mid ≤ n ->
  length xsl = mid ->
  length xsr  = n - mid ->
  slice_open l p o n -∗
  gen_heap.meta ll nroot o -∗
  gen_heap.meta lr nroot (o + mid) -∗
  slice p ll xsl -∗
  slice p lr xsr -∗
  slice p l (xsl ++ xsr).
Proof.
  iIntros (? E1 E2) "Ht1 #? #? T1 T2".

  iDestruct (open_slice with "T1") as "[%of (_&T1&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iDestruct (open_slice with "T2") as "[%of (_&T2&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iDestruct (slice_open_join with "T1 [T2]") as "Ht".
  { rewrite E1 //. }
  iApply (close_slice with "Ht1 Ht").
  rewrite length_app. lia.
Qed.

Lemma negbool_spec t (b:bool) :
  ⊢ wp ⊤ t (negbool b)%T (fun t' v => ⌜t'=t /\ v=negb b⌝).
Proof.
  iIntros.
  gocall 0.
  iApply wp_if. destruct b; by iApply wp_val.
Qed.

Lemma sort_spec g p t0 s xs p' t ys (b:bool) :
  length xs = length ys ->
  wcredits (sort_work g (length xs)) -∗
  scredits t0 (sort_span g (length xs)) -∗
  slice p s (VInt <$> xs) -∗
  slice p' t ys -∗
  wp ⊤ t0 (sort g b s t)%T (fun _ _ => ∃ xs' zs, ⌜sorted xs xs' /\ length zs = length ys⌝ ∗ slice p s (if b then zs else VInt <$> xs') ∗ slice p' t (if b then VInt <$> xs' else zs)). (* zs is garbage *)
Proof.
  iIntros (Hle) "Hw Hc Hs Ht".

  iLöb as "IH" forall (t0 b s t xs ys Hle).

  gocall 2. fold (sort g).

  iApply wp_let.
  iApply (wp_mono with "[Hs]").
  iApply (slice_length_spec with "Hs").
  iIntros (??) "((->&->)&Hs)". rewrite length_fmap. simpl.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl.
  iApply wp_if.
  destruct_decide (decide (length xs = 0)) as Hxs0.
  { apply nil_length_inv in Hxs0. subst. simpl in *.
    symmetry in Hle. apply nil_length_inv in Hle. subst. simpl in *.
    iApply wp_val. iExists nil,nil.
    iSplitR; last (destruct b; iFrame).
    iPureIntro. split_and !; try done. }
  rewrite bool_decide_false. 2:naive_solver.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl.
  iApply wp_if.
  destruct_decide (decide (length xs = 1)) as Hxs1.
  { rewrite bool_decide_eq_true_2. 2:rewrite Hxs1 //.
    destruct xs as [|x xs]; first done. destruct xs; last done.
    destruct ys as [|y ys]; first done. destruct ys; last done.
    simpl.
    iApply wp_if.
    destruct b.
    { iApply (wp_bind (CtxCall1 _)).
      iApply (wp_mono with "[Hs]").
      iApply (slice_load_spec with "Hs"). compute_done. done.
      iIntros (??) "((->&->)&Hs)". simpl.

      iApply (wp_mono with "[Ht]").
      iApply (slice_store_spec with "Ht"). compute_done.
      iIntros (??) "((->&->)&Ht)". simpl.
      iExists [x], _. iFrame. iPureIntro.
      split_and !; try done. apply sorted_refl. do 2 constructor. }
    { iApply wp_val. iExists [x],_. iFrame.
      iPureIntro.
      split_and !; try done. apply sorted_refl. do 2 constructor. } }

  rewrite bool_decide_false. 2:naive_solver.

  iApply wp_let.
  wp_call_prim. simpl. rewrite -Nat2Z.inj_div.

  remember (length xs `div` 2) as mid.
  assert (mid < length xs).
  { subst. apply Nat.div_lt; lia. }

  iDestruct (open_slice with "Hs") as "[%os (Hs1&Hs2&_)]".
  rewrite length_fmap.
  rewrite -{4}(take_drop mid xs).
  iDestruct (slice_open_split with "Hs2") as "(S1&S2)".
  { rewrite fmap_app //. }
  rewrite length_fmap length_take Nat.min_l; last lia.

  iApply wp_let.
  iApply (wp_mono with "[Hs1 S1]").
  { iApply (slice_split_spec with "Hs1 [S1]").
    2:rewrite right_id_L //. rewrite length_fmap length_take. lia. }
  iIntros (??) "(%sl&((->&->)&Hs1&S1&#Hsl))". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hs1 S2]").
  { iApply (slice_split_spec with "Hs1 [S2]").
    2:rewrite right_id_L //. rewrite length_fmap length_drop. lia. }
  iIntros (??) "(%sr&((->&->)&Hs1&S2&#Hsr))". simpl.
  rewrite right_id_L.


  iDestruct (open_slice with "Ht") as "[%ot (Ht1&Ht2&_)]".
  rewrite -{2}(take_drop mid ys).
  iDestruct (slice_open_split with "Ht2") as "(T1&T2)".
  { reflexivity. }
  rewrite length_take Nat.min_l; last lia.

  iApply wp_let.
  iApply (wp_mono with "[Ht1 T1]").
  { iApply (slice_split_spec with "Ht1 [T1]").
    2:rewrite right_id_L //. rewrite length_take. lia. }
  iIntros (??) "(%tl&((->&->)&Ht1&T1&#Htl))". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Ht1 T2]").
  { iApply (slice_split_spec with "Ht1 [T2]").
    2:rewrite right_id_L //. rewrite length_drop. lia. }
  iIntros (??) "(%tr&((->&->)&Ht1&T2&#Htr))". simpl.
  rewrite right_id_L.

  iApply wp_let.
  iApply wp_mono. iApply negbool_spec. iIntros (??) "(->&->)". simpl.

  rewrite sort_span_equation_1.
  rewrite decide_False; last lia.
  iDestruct "Hc" as "((C1&C2)&C3)".

  rewrite sort_work_equation_1.
  rewrite decide_False; last lia.
  iDestruct "Hw"  as "(((Hw11&Hw1)&Hw2)&Hw3)".

  iApply wp_let.
  iApply (wp_mono with "[Hw11 C1]").
  iApply (wp_tick with "Hw11 C1").
  iIntros (??) "(->&->)". simpl.

  iApply wp_let.

  iApply (wp_transfer with "C2").
  fold ((length xs) `mod` 2).

  iApply (wp_mono with "[-Hs1 Ht1 Hw1]").
  { iApply (wp_par with "C3").
    iIntros (t1 t2) "(C1&C2)".
    iSplitL "C1 T1 S1 Hw2".
    { iApply ("IH" with "[%] [Hw2] [C1] S1 T1").
      { rewrite !length_take !Nat.min_l //; lia. }
      { rewrite length_take Nat.min_l Heqmid -Nat.div2_div //.
        rewrite Nat.div2_div. lia. }
      { iApply (scredits_le with "C1").
        rewrite length_take Nat.min_l Heqmid -Nat.div2_div //.
        rewrite Nat.div2_div. lia. apply Nat.le_div2_diag_l. } }
    { iApply ("IH" with "[%] [Hw3] [C2] S2 T2").
      { rewrite !length_drop //. lia. }
      { rewrite !length_drop // Heqmid -Nat.div2_div //. }
      { iApply (scredits_le with "C2").
        rewrite length_drop Heqmid -Nat.div2_div.
        lia. } } }

  iIntros (??) "(%&%&%&%&%&->&_&H1&H2) HS". simpl.
  iDestruct "H1" as "(%xsl&%zsl&(%Hxsl&%Hll)&S1&T1)".
  iDestruct "H2" as "(%xsr&%zsr&(%Hxsr&%Hlr)&S2&T2)".

  pose proof (sorted_length _ _ Hxsl) as Hll'.
  pose proof (sorted_length _ _ Hxsr) as Hlr'.

  rewrite length_take Nat.min_l in Hll; last lia.
  rewrite length_take Nat.min_l in Hll'; last lia.
  rewrite length_drop in Hlr.
  rewrite length_drop in Hlr'.

  iApply wp_if. destruct b.
  { iDestruct (close_slice with "Ht1 Htl Htr T1 T2") as "Ht".
    1-3:lia.

    iApply (wp_mono with "[-Hs1]").
    { iApply (write_merge_spec with "[Hw1] [HS] S1 S2 Ht").
      { rewrite length_app. lia. }
      { by destruct Hxsl. }
      { by destruct Hxsr. }
      { rewrite -Hlr' Nat.div2_div -Heqmid Hll' //. }
      { rewrite -Hlr' Nat.div2_div -Heqmid Hll' //.
        iApply (scredits_le with "HS"). apply merge_span_closed_spec. } }

    simpl. iIntros (??) "(S1&S2&Ht)".
    iDestruct (close_slice with "Hs1 Hsl Hsr S1 S2") as "Hs".
    1-3:rewrite ?length_fmap; lia.
    iFrame.
    iPureIntro. split_and !.
    { eapply sorted_merge. 2,3:done. lia. }
    { rewrite length_app !length_fmap. lia. } }
  { iDestruct (close_slice with "Hs1 Hsl Hsr S1 S2") as "Hs".
    1-3:lia.

    iApply (wp_mono with "[-Ht1]").
    { iApply (write_merge_spec with "[Hw1] [HS] T1 T2 Hs").
      { rewrite length_app. lia. }
      { by destruct Hxsl. }
      { by destruct Hxsr. }
      { rewrite -Hlr' Nat.div2_div -Heqmid Hll' //. }
      { rewrite -Hlr' Nat.div2_div -Heqmid Hll' //.
        iApply (scredits_le with "HS"). apply merge_span_closed_spec. } }

    simpl. iIntros (??) "(T1&T2&Hs)".
    iDestruct (close_slice with "Ht1 Htl Htr T1 T2") as "Ht".
    1-3:rewrite ?length_fmap; lia.
    iFrame.
    iPureIntro. split_and !.
    { eapply sorted_merge. 2,3:done. lia. }
    { rewrite length_app !length_fmap. lia. } }
Qed.

Lemma sort_spec' g p t0 s xs p' t ys (b:bool) :
  length xs = length ys ->
  wcredits (sort_work_closed (length xs)) -∗
  scredits t0 (sort_span_closed g (length xs)) -∗
  slice p s (VInt <$> xs) -∗
  slice p' t ys -∗
  wp ⊤ t0 (sort g b s t)%T (fun _ _ => ∃ xs' zs, ⌜sorted xs xs' /\ length zs = length ys⌝ ∗ slice p s (if b then zs else VInt <$> xs') ∗ slice p' t (if b then VInt <$> xs' else zs)). (* zs is garbage *)
Proof.
  iIntros (?) "X1 X2 X3 X4".
  iApply (sort_spec with "[X1] [X2] X3 X4").
  done.
  { iApply (wcredits_le with "X1"). apply sort_work_closed_spec. }
  { iApply (scredits_le with "X2"). apply sort_span_closed_spec. }
Qed.

End go.

