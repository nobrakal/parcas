From Stdlib Require Import Sorting.Sorting Orders.
From Equations Require Import Equations Signature.

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import cancelable_invariants.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.

From parcas.examples Require Import tactics parfor slice merge_seq binsearch log_utils parcopy.

(* From https://github.com/MPLLang/mpllib/blob/b0a478b060e20ca715c26dd564a127ac8dcc3a24/lib/github.com/mpllang/mpllib/Merge.sml
fun writeMerge cmp (s1, s2) t =
  if AS.length t <= serialGrain then
    writeMergeSerial cmp (s1, s2) t
  else if AS.length s1 = 0 then
    Util.foreach s2 (fn (i, x) => AS.update (t, i, x))
  else
    let
      val n1 = AS.length s1
      val n2 = AS.length s2
      val mid1 = n1 div 2
      val pivot = AS.sub (s1, mid1)
      val mid2 = BinarySearch.search cmp s2 pivot

      val l1 = sliceIdxs s1 0 mid1
      val r1 = sliceIdxs s1 (mid1 + 1) n1
      val l2 = sliceIdxs s2 0 mid2
      val r2 = sliceIdxs s2 mid2 n2

      val _ = AS.update (t, mid1 + mid2, pivot)
      val tl = sliceIdxs t 0 (mid1 + mid2)
      val tr = sliceIdxs t (mid1 + mid2 + 1) (AS.length t)
    in
      par (fn _ => writeMerge cmp (l1, l2) tl, fn _ =>
        writeMerge cmp (r1, r2) tr);
      ()
    end

  fun merge cmp (s1, s2) =
    let val out = AS.full (allocate (AS.length s1 + AS.length s2))
    in writeMerge cmp (s1, s2) out; out
    end
 *)

Definition write_merge : val :=
  μ: "self" "grain" "s1" "s2" "t",
    if: slice_length "t" '≤ "grain"
    then merge_seq "s1" "s2" "t"
    else
      let: "n1" := slice_length "s1" in
      let: "n2" := slice_length "s2" in
      if: "n1" '== 0 then
        parcopy "s2" "t" "n2"
      else
        let: "mid1" := "n1" '/ 2 in
        let: "pivot" := slice_load "s1" "mid1" in
        let: "mid2" := binsearch "s2" "pivot" in

        let: "l1" := slice_split "s1" 0 "mid1" in
        let: "r1" := slice_split "s1" ("mid1" '+ 1) "n1" in
        let: "l2" := slice_split "s2" 0 "mid2" in
        let: "r2" := slice_split "s2" "mid2" "n2" in

        slice_store "t" ("mid1" '+ "mid2") "pivot";;
        let: "nt" := slice_length "t" in
        let: "tl" := slice_split "t" 0 ("mid1" '+ "mid2") in
        let: "tr" := slice_split "t" ("mid1" '+ "mid2" '+ 1) "nt" in
        Tick;;
        Par ("self" "grain" "l1" "l2" "tl") ("self" "grain" "r1" "r2" "tr");; VUnit.

Definition merge : val :=
  λ: "g" "s1" "s2",
    let: "t" := slice_make (Alloc ((slice_length "s1") '+ (slice_length "s2")) (VInt 0)) in
    write_merge "g" "s1" "s2" "t";;
    "t".

Section arith.

Definition binsearch_work n :=
  S (Nat.log2_up n).

Fixpoint max_under f n : nat :=
  match n with
  | 0 => f 0
  | S n' => f n `max` max_under f n' end.

Equations merge_work (g n m:nat) : nat by wf n lt :=
  merge_work g n m :=
    if (decide (n+m ≤ g))
    then n+m
    else if (decide (n = 0))
    then parfor_work m
    else
      1 + binsearch_work m + max_under (fun p => merge_work g (Nat.div2 n) p + merge_work g (n-S (Nat.div2 n)) (m-p)) m.
Next Obligation.
  intros. apply Nat.lt_div2. lia.
Qed.
Next Obligation.
  intros. apply Nat.sub_lt.
  { apply Nat.le_succ_l. apply Nat.lt_div2. lia. }
  { apply Nat.lt_0_succ. }
Qed.

Lemma max_under_ge f x n :
  x ≤ n ->
  f x ≤ max_under f n.
Proof.
  intros.
  induction n; simpl.
  { replace x with 0 by lia. reflexivity. }
  { destruct_decide (decide (x = S n)); subst; lia. }
Qed.

Lemma max_under_le f x n :
  (forall p, p <= n -> f p <= x) ->
  max_under f n <= x.
Proof.
  intros Hx.
  induction n; simpl.
  { apply Hx. lia. }
  { apply Nat.max_lub.
    { apply Hx. lia. }
    { apply IHn. intros. apply Hx. lia. } }
Qed.

Equations merge_span (g n m:nat) : nat by wf n lt :=
  merge_span g n m :=
    if (decide (n+m ≤ g))
    then n+m
    else if (decide (n = 0))
    then Nat.log2_up m
    else
      (S (Nat.log2_up m) + 1) + max_under (fun p => merge_span g (Nat.div2 n) p `max` merge_span g (n-S (Nat.div2 n)) (m-p)) m.
Next Obligation.
  intros. apply Nat.lt_div2. lia.
Qed.
Next Obligation.
  intros. apply Nat.sub_lt.
  { apply Nat.le_succ_l. apply Nat.lt_div2. lia. }
  { apply Nat.lt_0_succ. }
Qed.

End arith.

Section pure.

Lemma length_merge xs1 xs2 :
  length (ZSort.merge xs1 xs2) = length xs1 + length xs2.
Proof.
  remember (length xs1 + length xs2) as l eqn:Hl.
  revert xs1 xs2 Hl.
  induction l as [l IH] using (well_founded_induction PeanoNat.Nat.lt_wf_0).
  intros xs1 xs2 Hl.
  destruct xs1 as [|x1 xs1].
  { rewrite merge_nil_l. simpl in *. lia. }
  destruct xs2 as [|x2 xs2].
  { rewrite merge_nil_r. simpl in *. lia. }
  destruct l.
  { simpl in Hl. lia. }
  destruct_decide (decide (x1 ≤ x2)%Z).
  { erewrite merge_cons_l. 2,3:done.
    rewrite length_cons. erewrite IH. reflexivity. lia. simpl in *. lia. }
  { erewrite merge_cons_r. 2:done. 2:lia.
    rewrite length_cons. erewrite IH. reflexivity. lia. simpl in *. lia. }
Qed.

Lemma Sorted_middle_rem xs1 x xs2 :
  Sorted Z.le (xs1 ++ x :: xs2) ->
  Sorted Z.le (xs1 ++ xs2).
Proof.
  revert xs2. induction xs1; intros xs2.
  { rewrite !left_id_L. inversion 1. done. }
  { rewrite -!app_comm_cons. inversion 1 as [|? ? Hsorted Hhdrel]. subst.
    constructor.
    { eapply IHxs1. done. }
    { destruct xs1; simpl in *.
      { inversion Hhdrel as [|? ? Hle]. subst.
        destruct xs2; first constructor. constructor.
        inversion Hsorted as [|? ? Hsorted' Hhdrel']. inversion Hhdrel' as [|? ? Hle']. subst. lia. }
      { inversion Hhdrel as [|? ? Hle]. constructor. done. } } }
Qed.

Lemma Sorted_cons_inv_forall `{Transitive A P} x xs :
  Sorted P (x :: xs) ->
  Forall (λ y, P x y) xs.
Proof.
 revert x. induction xs; intros x Hs.
  { constructor. }
  inversion Hs as [|? ? Hsorted Hhdrel]. subst.
  inversion Hhdrel as [|? ? Hle]. subst.
  constructor. done.
  eapply Forall_impl. eauto. simpl. intros. by etrans.
Qed.

Lemma Sorted_snoc_inv_forall x xs :
  Sorted Z.le (xs ++ [x]) ->
  Forall (λ y, (y ≤ x)%Z) xs.
Proof.
  induction xs; intros Hs.
  { constructor. }
  rewrite -app_comm_cons in Hs.
  inversion Hs as [|? ? Hsorted Hhdrel]. subst.
  apply IHxs in Hsorted. constructor; last done.
  destruct xs.
  { inversion Hhdrel as [|? ? Hle]. done. }
  { rewrite -app_comm_cons in Hhdrel. inversion Hhdrel as [|? ? Hle]. subst.
    inversion Hsorted as [|? ? Hforall]. subst. lia. }
Qed.

Lemma Sorted_app_inv_1 xs1 xs2 :
  Sorted Z.le (xs1 ++ xs2) ->
  Sorted Z.le xs1.
Proof.
  induction xs1.
  { rewrite left_id_L //. }
  { rewrite -app_comm_cons. inversion 1 as [|? ? Hsorted Hhdrel]. subst.
    constructor. eauto. destruct xs1. done.
    rewrite -app_comm_cons in Hhdrel. inversion Hhdrel as [|? ? Hle].
    constructor. done. }
Qed.

Lemma Sorted_app_inv_2 xs1 xs2 :
  Sorted Z.le (xs1 ++ xs2) ->
  Sorted Z.le xs2.
Proof.
  induction xs1.
  { rewrite left_id_L //. }
  { rewrite -app_comm_cons. inversion 1. subst. eauto. }
Qed.

Lemma two_sorted_permutations_are_equal xs1 xs2 :
  Sorted Z.le xs1 ->
  Sorted Z.le xs2 ->
  Permutation xs1 xs2 ->
  xs1 = xs2.
Proof.
  revert xs2.
  induction xs1; intros xs2 Hs1 Hs2 Hperm.
  { apply Permutation_nil in Hperm. done. }
  { apply Permutation_cons_inv_l in Hperm.
    destruct Hperm as (k1&k2&->&Hperm).
    eapply IHxs1 in Hperm.
    2:{ by inversion Hs1. }
    2:{ eauto using Sorted_middle_rem. }
    rewrite cons_middle assoc_L.
    replace (k1 ++ [a]) with (a::k1).
    { rewrite -app_comm_cons -Hperm //. }
    replace k1 with (replicate (length k1) a).
    { rewrite -replicate_cons_app -replicate_S //. }
    apply replicate_as_Forall_2. done.

    apply Sorted_cons_inv_forall in Hs1.
    rewrite Hperm in Hs1. apply Forall_app in Hs1. destruct Hs1 as (Hs1&_).
    rewrite cons_middle assoc_L in Hs2.
    apply Sorted_app_inv_1 in Hs2.
    apply Sorted_snoc_inv_forall in Hs2.
    apply Forall_forall. rewrite !Forall_forall in Hs1,Hs2.
    intros x Hx.
    specialize (Hs1 _ Hx). specialize (Hs2 _ Hx). lia. }
Qed.

Lemma LocallySorted_replace {A} P1 P2 (xs:list A) :
  (∀ x y, P1 x y <-> P2 x y) ->
  LocallySorted P1 xs ↔ LocallySorted P2 xs.
Proof.
  intros HP.
  induction xs.
  { split; constructor. }
  split; inversion 1; subst; constructor; naive_solver.
Qed.

Lemma merge_sorted xs1 xs2 :
  Sorted Z.le xs1 ->
  Sorted Z.le xs2 ->
  Sorted Z.le (ZSort.merge xs1 xs2).
Proof.
  intros Hs1 Hs2.
  assert (∀ x y : Z, is_true (x <=? y)%Z ↔ (x ≤ y)%Z).
  { intros x y. rewrite Zle_is_le_bool //. }
  apply Sorted_LocallySorted_iff.
  rewrite LocallySorted_replace.
  { apply ZSort.Sorted_merge.
    { rewrite LocallySorted_replace; first by apply Sorted_LocallySorted_iff.
      done. }
    { rewrite LocallySorted_replace; first by apply Sorted_LocallySorted_iff.
      done. } }
  { done. }
Qed.

Definition lastlehead (xs1 xs2:list Z) :=
  forall x1 xs1' x2 xs2', xs1 = xs1' ++ [x1] -> xs2=x2::xs2' -> (x1 ≤ x2)%Z.

Lemma laslehead_cons x1 xs1 xs2 :
  lastlehead (x1::xs1) xs2 ->
  lastlehead xs1 xs2.
Proof.
  intros Hl x1' xs1' x2 xs2' E1 E2.
  eapply Hl; last done.
  rewrite E1 app_comm_cons //.
Qed.

Lemma Sorted_app xs1 xs2 :
  Sorted Z.le xs1 ->
  Sorted Z.le xs2 ->
  lastlehead xs1 xs2 ->
  Sorted Z.le (xs1 ++ xs2).
Proof.
  induction xs1; intros X1 X2 Hl.
  { rewrite left_id_L //. }
  rewrite -app_comm_cons.
  inversion X1 as [|? ? Hsorted Hhdrel]; subst.
  constructor.
  { apply IHxs1; eauto using laslehead_cons. }
  { destruct xs1; simpl in *.
    { destruct xs2. constructor. constructor. by eapply (Hl _ nil). }
    { rewrite app_comm_cons. constructor. inversion Hhdrel as [|? ? Hle]. done. } }
Qed.

Lemma Sorted_take i xs :
  Sorted Z.le xs ->
  Sorted Z.le (take i xs).
Proof.
  rewrite -{1}(take_drop i xs).
  apply Sorted_app_inv_1.
Qed.

Lemma Sorted_drop i xs :
  Sorted Z.le xs ->
  Sorted Z.le (drop i xs).
Proof.
  rewrite -{1}(take_drop i xs).
  apply Sorted_app_inv_2.
Qed.

Lemma hddrel_use `{Transitive A P} xs i x y :
  Sorted P xs ->
  HdRel P x xs ->
  xs !! i = Some y ->
  P x y.
Proof.
  intros Hsort HHd. revert i x y HHd.
  induction Hsort.
  { done. }
  { intros i x y; inversion 1; subst. destruct i; simpl.
    all:naive_solver. }
Qed.

Lemma Sorted_lookup_take `{Transitive A P} xs i x :
  Sorted P xs ->
  xs !! i = Some x ->
  Forall (fun i => P i x) (take i xs).
Proof.
  intros Hsort Hxs.
  revert i Hxs.
  induction Hsort. done.
  intros []; simpl; intros.
  { constructor.  }
  { apply Forall_cons. split; last eauto.
    by eapply hddrel_use. }
Qed.

Lemma Sorted_lookup_drop `{Reflexive A P, Transitive A P} xs i x :
  Sorted P xs ->
  xs !! i = Some x ->
  Forall (fun i => P x i) (drop i xs).
Proof.
  intros Hsort Hxs.
  revert i Hxs.
  induction Hsort. done.
  intros []; simpl; intros.
  { inversion Hxs. subst. constructor. reflexivity.
    eapply Sorted_cons_inv_forall. by constructor. }
  { eauto. }
Qed.

Lemma elem_of_merge x xs1 xs2 :
  x ∈ ZSort.merge xs1 xs2 ->
  x ∈ xs1 \/ x ∈ xs2.
Proof.
  remember (length xs1 + length xs2) as l eqn:Hl.
  revert xs1 xs2 Hl.
  induction l as [l IH] using (well_founded_induction PeanoNat.Nat.lt_wf_0).
  intros xs1 xs2 Hl.
  destruct xs1 as [|x1 xs1].
  { rewrite merge_nil_l. simpl in *. eauto. }
  destruct xs2 as [|x2 xs2].
  { rewrite merge_nil_r. simpl in *. eauto. }
  destruct_decide (decide (x1 ≤ x2)%Z).
  { erewrite merge_cons_l; eauto.
    rewrite elem_of_cons. intros [| Hx].
    { set_solver. }
    { eapply IH in Hx. set_solver. 2:reflexivity. simpl in *. lia. } }
  { erewrite merge_cons_r; eauto; last lia.
    rewrite elem_of_cons. intros [| Hx].
    { set_solver. }
    { eapply IH in Hx. set_solver. 2:reflexivity. simpl in *. lia. } }
Qed.

Lemma singleton_eq_snoc {A} (x1 x2:A) (xs:list A) :
  xs ++ [x1] = [x2] ->
  xs = [] /\ x1 = x2.
Proof.
  destruct xs; first naive_solver.
  intros Hxs. exfalso.
  apply (@f_equal _ _ length) in Hxs.
  rewrite length_app in Hxs. simpl in Hxs. lia.
Qed.

Lemma elem_of_drop_S {A} (x:A) xs i :
  x ∈ drop (S i) xs ->
  x ∈ drop i xs.
Proof.
  revert i. induction xs; intros i.
  { rewrite drop_nil //. set_solver. }
  { simpl. destruct i; simpl; set_solver. }
Qed.

Lemma merge_split_middle xs1 xs2 mid1 mid2 x1 :
  mid2 ≤ length xs2 ->
  Sorted Z.le xs1 ->
  Sorted Z.le xs2 ->
  xs1 !! mid1 = Some x1 ->
  Forall (λ i, (i ≤ x1)%Z) (take mid2 xs2) ->
  Forall (λ i, (x1 ≤ i)%Z) (drop mid2 xs2) ->
  ZSort.merge (take mid1 xs1) (take mid2 xs2) ++ [x1] ++ ZSort.merge (drop (S mid1) xs1) (drop mid2 xs2) = ZSort.merge xs1 xs2.
Proof.
  intros Hmid2 Hs1 Hs2 Hx1 Hl1 Hl2.

  eapply two_sorted_permutations_are_equal.
  { apply Sorted_app.
    { apply merge_sorted. all:eauto using Sorted_take. }
    2:{ simpl. intros r rs t ts Hrs. inversion 1. subst. clear H.
        eapply Sorted_lookup_take in Hs1; last done.
        assert (r ∈ (take mid1 xs1) \/ r ∈ (take mid2 xs2)) as Hr.
        { eapply elem_of_merge. rewrite Hrs. set_solver. }
        rewrite !Forall_forall in Hl1 Hs1.
        naive_solver. }
    apply Sorted_app.
    { constructor. done. done. }
    { apply merge_sorted. all:eauto using Sorted_drop. }
    { intros r rs t ts Hrs Hts.
      symmetry in Hrs. apply singleton_eq_snoc in Hrs. destruct Hrs as (->&->).

      eapply Sorted_lookup_drop in Hs1; last done.
      assert (t ∈ (drop (S mid1) xs1)\/ t ∈ (drop mid2 xs2)) as Hr.
      { eapply elem_of_merge. rewrite Hts. set_solver. }
      rewrite !Forall_forall in Hl2 Hs1.
      destruct Hr; last eauto. apply Hs1. eauto using elem_of_drop_S. } }
  { eauto using merge_sorted. }
  { rewrite -!ZSort.Permuted_merge. simpl.
    rewrite app_comm_cons. erewrite <- drop_S; last done.
    rewrite (Permutation_app_comm (take _ _) (take _ _)).
    rewrite assoc_L -(assoc_L _ (take mid2 xs2)).
    rewrite take_drop.
    rewrite (Permutation_app_comm (take _ _)).
    rewrite -assoc_L.
    rewrite take_drop //. }
Qed.

End pure.

Section go.

Context `{interpGS Σ, sliceG Σ, parcopyG Σ}.

Lemma write_merge_spec t0 p1 s1 xs1 p2 s2 xs2 p3 t xs (g:nat) :
  length xs = length xs1 + length xs2 ->
  Sorted Z.le xs1 ->
  Sorted Z.le xs2 ->
  wcredits (merge_work g (length xs1) (length xs2)) -∗
  scredits t0 (merge_span g (length xs1) (length xs2)) -∗
  slice p1 s1 (VInt <$> xs1) -∗
  slice p2 s2 (VInt <$> xs2) -∗
  slice p3 t xs -∗
  wp ⊤ t0 (write_merge g s1 s2 t)%T (fun _ v => slice p1 s1 (VInt <$> xs1) ∗ slice p2 s2 (VInt <$> xs2) ∗ slice p3 t (VInt <$> ZSort.merge xs1 xs2) ).
Proof.
  iIntros (Hlen Hxs1 Hxs2) "Hw Hc Hs1 Hs2 Ht".

  iLöb as "IH" forall (t0 t s1 s2 xs xs1 xs2 Hlen Hxs1 Hxs2).

  gocall 3. fold write_merge. simpl.

  iApply (wp_bind (CtxIf _ _)).
  iApply (wp_bind (CtxCallPrim2 _ _)).
  iApply (wp_mono with "[Ht]").
  iApply (slice_length_spec with "Ht").
  iIntros (??) "((->&->)&Ht)". simpl.

  wp_call_prim. iApply wp_if. simpl.
  destruct_decide (decide (length xs <= g)%Z) as Hgrain.
  { apply Z.leb_le in Hgrain.
    rewrite Hgrain.
    iApply (wp_mono with "[-]").
    { iApply (merge_seq_spec with "[Hw Hc] Hs1 Hs2 Ht").
      { lia. }
      { rewrite merge_work_equation_1 merge_span_equation_1.
        rewrite !decide_True; try lia. iFrame. } }
    iIntros (??) "(->&?&?&?)". by iFrame. }
  assert (g < length xs)%Z as Hg' by lia.
  apply Z.leb_gt in Hg'. rewrite Hg'. clear Hg'.

  iApply wp_let.
  iApply (wp_mono with "[Hs1]").
  iApply (slice_length_spec with "Hs1").
  iIntros (??) "((->&->)&Hs1)". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hs2]").
  iApply (slice_length_spec with "Hs2").
  iIntros (??) "((->&->)&Hs2)". simpl.

  rewrite !length_fmap.
  iApply (wp_bind (CtxIf _ _)). wp_call_prim. simpl.
  iApply wp_if.
  case_bool_decide as Hxs1nil.
  { assert (length xs1 = 0) as Hlxs1.
    { inversion Hxs1nil. lia. }

    iApply (wp_mono with "[Hw Hc Hs2 Ht]").
    { iApply (parcopy_spec with "[Hw] [Hc] Hs2 Ht"); try lia.
      { rewrite length_fmap //. }
      { rewrite length_fmap //. lia. }
      { rewrite merge_work_equation_1.
        rewrite !(@decide_False _ (length xs1 + length xs2 ≤ g)); try lia.
        rewrite !decide_True //; try lia. }
      { rewrite merge_span_equation_1.
        rewrite !(@decide_False _ (length xs1 + length xs2 ≤ g)); try lia.
        rewrite !decide_True //; try lia. } }
    simpl. iIntros (_ _) "(Hs2&Ht)".
    apply nil_length_inv in Hlxs1. subst.
    rewrite merge_nil_l. by iFrame. }
  assert (length xs1 ≠ 0) as Hlxs1.
  { intros X. apply Hxs1nil. rewrite X //. }
  clear Hxs1nil.

  iApply wp_let. wp_call_prim. simpl.
  rewrite -Nat2Z.inj_div.

  remember (length xs1 `div` 2) as mid.

  assert (mid < length xs1).
  { subst. apply Nat.div_lt; lia. }

  assert (is_Some (xs1 !! mid)) as (x1&Hx1).
  { apply lookup_lt_is_Some_2. done. }

  iApply wp_let.
  iApply (wp_mono with "[Hs1]").
  { iApply (slice_load_spec with "Hs1"). rewrite length_fmap. lia.
    rewrite Nat2Z.id. rewrite list_lookup_fmap Hx1 //. }
  iIntros (??) "((->&->)&Hs1)". simpl.

  iDestruct (scredits_le with "Hc") as "((Hc1&Hc2)&Hc3)".
  { rewrite merge_span_equation_1.
    do 2 (rewrite decide_False; last lia). done. }

  iDestruct (wcredits_le with "Hw") as "((Hw1&Hw2)&Hw3)".
  { rewrite merge_work_equation_1.
    do 2 (rewrite decide_False; last lia). done. }

  iApply wp_let.
  iApply (wp_mono with "[Hc1 Hs2 Hw2]").
  { iApply (binsearch_spec with "Hw2 Hc1 Hs2"). }
  iIntros (??) "((->&%mid2&->&%Hmid2&%Hmid2valid)&Hs2)". simpl.

  iDestruct (wcredits_le with "Hw3") as "(Hw3&Hw4)".
  { etrans. 2:apply max_under_ge; last apply Hmid2. reflexivity. }

  iApply wp_let.
  iDestruct (open_slice with "Hs1") as "[%o1 (Hs11&Hs12&_)]".
  rewrite length_fmap.
  rewrite -(take_drop mid (VInt <$> xs1)) -fmap_take -fmap_drop.
  iDestruct (slice_open_split with "Hs12") as "(X1&X2)". done.
  rewrite length_fmap length_take Nat.min_l; last lia.

  iApply (wp_mono with "[Hs11 X1]").
  iApply (slice_split_spec with "Hs11 [X1]"). 2:rewrite right_id_L //.
  rewrite length_fmap length_take Nat.min_l; lia.
  iIntros (??) "[%l1 ((->&->)&X1&Hl1&#Hl1off)]". rewrite right_id_L. simpl.

  rewrite (drop_S _ _ _ Hx1). rewrite fmap_cons.
  iDestruct (slice_open_split [VInt x1] with "X2") as "(X&X2)". reflexivity.
  simpl.

  iApply wp_let.
  iApply (wp_bind (CtxCall2 _)). iApply (wp_bind (CtxCall1 _)).
  wp_call_prim. simpl. rewrite -Nat2Z.inj_add.

  iApply (wp_bind_inv (CtxCall2 _)). simpl.

  iApply (wp_mono with "[X1 X2]").
  { iApply (slice_split_spec with "X1 [X2]"). 2:rewrite assoc_L //.
    rewrite length_fmap length_drop. lia. }
  iIntros (??) "[%l2 ((->&->)&Hs11&Hl2&#Hl2off)]". rewrite assoc_L.

  iDestruct (open_slice with "Hs2") as "[%o2 (Hs21&Hs22&_)]".
  rewrite length_fmap.
  rewrite -(take_drop mid2 (VInt <$> xs2)) -fmap_take -fmap_drop.
  iDestruct (slice_open_split with "Hs22") as "(X1&X2)". done.
  rewrite length_fmap length_take Nat.min_l; last lia.

  iApply wp_let.
  iApply (wp_mono with "[Hs21 X1]").
  iApply (slice_split_spec with "Hs21 [X1]"). 2:rewrite right_id_L //.
  rewrite length_fmap length_take Nat.min_l; lia.
  iIntros (??) "[%r1 ((->&->)&X1&Hr1&#Hr1off)]". rewrite right_id_L. simpl.

  iApply wp_let.
  iApply (wp_mono with "[X1 X2]").
  iApply (slice_split_spec with "X1 X2").
  rewrite length_fmap length_drop; lia.
  iIntros (??) "[%r2 ((->&->)&X2&Hr2&#Hr2off)]". simpl.

  iApply wp_let.

  iApply (wp_bind (CtxCall2 _)). iApply (wp_bind (CtxCall1 _)).
  wp_call_prim. simpl. rewrite -Nat2Z.inj_add.
  iApply (wp_bind_inv (CtxCall2 _)).
  iApply (wp_mono with "[Ht]").
  iApply (slice_store_spec with "Ht"). lia.
  iIntros (??) "((->&->)&Ht)". simpl.
  rewrite Nat2Z.id.

  iApply wp_let.
  iApply (wp_mono with "[Ht]").
  iApply (slice_length_spec with "Ht").
  iIntros (??) "((->&->)&Ht)". simpl.

  iApply wp_let.
  iApply (wp_bind (CtxCall1 _)).
  wp_call_prim. simpl. rewrite -Nat2Z.inj_add.

  iDestruct (open_slice with "Ht") as "[%ot (Hst1&Hst2&_)]".
  rewrite length_insert.
  assert (<[mid + mid2:=(^x1)%V]> xs = (take (mid + mid2) xs) ++ [VInt x1] ++ (drop (mid + mid2 + 1) xs)) as Hxt.
  { rewrite -{1}(take_drop (mid+mid2) xs).
    rewrite insert_app_r_alt. f_equal. rewrite length_take.
    replace (mid + mid2 - (mid + mid2) `min` length xs) with 0%nat by lia. simpl.
    replace 0 with ((mid + mid2) - (mid + mid2)) by lia.
    rewrite -drop_insert_ge //. 2:rewrite length_take; lia.
    erewrite drop_S. 2:rewrite list_lookup_insert_eq //.
    f_equal. rewrite drop_insert_lt. 2,3:lia. f_equal. lia. }

  rewrite Hxt.
  iDestruct (slice_open_split with "Hst2") as "(U1&U2)". done.
  rewrite length_take Nat.min_l; last lia.
  iDestruct (slice_open_split with "U2") as "(U&U2)". done.

  iApply (wp_mono with "[Hst1 U1]").
  iApply (slice_split_spec with "Hst1 [U1]"). 2:rewrite right_id_L //.
  rewrite length_take Nat.min_l; lia.
  iIntros (??) "[%tl ((->&->)&U1&Htl&#Htloff)]". rewrite right_id_L. simpl.

  iApply wp_let.
  iApply (wp_bind (CtxCall2 _)). iApply (wp_bind (CtxCall1 _)).
  iApply (wp_bind (CtxCallPrim2 _ _)).
  wp_call_prim. simpl. wp_call_prim. simpl.
  rewrite -!Nat2Z.inj_add.
  iApply (wp_bind_inv (CtxCall2 _)).

  iApply (wp_mono with "[U1 U2]").
  iApply (slice_split_spec with "U1 [U2]").
  2:rewrite !assoc_L //. rewrite length_drop; lia.
  iIntros (??) "[%tr ((->&->)&U1&Htr&#Htroff)]". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hw1 Hc2]"). iApply (wp_tick with "Hw1 Hc2").
  iIntros (??) "(->&->)". simpl.

  assert (length (take mid xs1) = mid) as X1.
  { rewrite length_take; lia. }
  assert (length (take mid2 xs2) = mid2) as X2.
  { rewrite length_take; lia. }

  iApply wp_let.
  iApply (wp_mono with "[-X U X2 U1 Hs11]").
  { iApply (wp_par with "Hc3").
    iIntros (t1 t2) "(C1&C2)".
    iSplitL "C1 Hl1 Hr1 Htl Hw3".
    { iApply ("IH" with "[%] [%] [%] [Hw3] [C1] Hl1 Hr1 Htl").
      { rewrite !length_take. lia. }
      { eauto using Sorted_take. }
      { eauto using Sorted_take. }
      { rewrite X1 X2 Heqmid Nat.div2_div //. }
      { iApply (scredits_le with "C1").
        etrans.
        2:{ apply max_under_ge. done. }
        rewrite X1 X2 Heqmid Nat.div2_div; lia. } }
    { iApply ("IH" with "[%] [%] [%] [Hw4] [C2] Hl2 Hr2 Htr").
      { rewrite !length_drop. lia. }
      { eauto using Sorted_drop. }
      { eauto using Sorted_drop. }
      { rewrite Heqmid Nat.div2_div !length_drop //. }
      { iApply (scredits_le with "C2").
        etrans.
        2:{ apply max_under_ge. done. }
        rewrite !length_drop Heqmid Nat.div2_div; lia. } } }

  iIntros (??) "(%l&%&%&%v1&%v2&->&_&(Hl1&Hr1&Htl)&(Hl2&Hr2&Htr))". simpl.
  iApply wp_val.

  iDestruct (open_slice with "Hl1") as "[%of (_&Hl1&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iDestruct (open_slice with "Hl2") as "[%of (_&Hl2&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iDestruct (open_slice with "Hr1") as "[%of (_&Hr1&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iDestruct (open_slice with "Hr2") as "[%of (_&Hr2&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iDestruct (open_slice with "Htl") as "[%of (_&Htl&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iDestruct (open_slice with "Htr") as "[%of (_&Htr&M)]".
  iDestruct (gen_heap.meta_agree with "M [$]") as "->". iClear "M".
  iClear "Hl1off Hl2off Hr1off Hr2off Htloff Htroff IH".

  iDestruct (slice_open_join with "Hl1 [X]") as "Hl1".
  { rewrite length_fmap length_take Nat.min_l; last lia. done. }
  iDestruct (slice_open_join with "Hl1 [Hl2]") as "Hl".
  { rewrite length_app length_fmap length_take Nat.min_l; last lia. simpl.
    rewrite -assoc_L //. }

  iDestruct (slice_open_join with "Hr1 [Hr2]") as "Hr".
  { rewrite length_fmap length_take Nat.min_l; last lia. done. }

  iDestruct (slice_open_join with "Htl [U]") as "Htl".
  { rewrite length_fmap length_merge !length_take !Nat.min_l; try lia. done. }
  iDestruct (slice_open_join with "Htl [Htr]") as "Ht".
  { rewrite length_app length_fmap length_merge !length_take !Nat.min_l; try lia.
    simpl. done. }

  iDestruct (close_slice with "Hs11 Hl") as "Hl".
  { rewrite !length_app !length_fmap length_take length_drop. simpl. lia. }
  iDestruct (close_slice with "X2 Hr") as "Hr".
  { rewrite !length_app !length_fmap length_take length_drop. lia. }
  rewrite -!app_assoc. iFrame.

  iDestruct (close_slice with "U1 Ht") as "Ht".
  { rewrite !length_app !length_fmap !length_merge !length_take !length_drop.
    simpl. lia. }
  replace ((VInt <$> ZSort.merge (take mid xs1) (take mid2 xs2)) ++ [(^x1)%V] ++ (VInt <$> ZSort.merge (drop (S mid) xs1) (drop mid2 xs2))) with (VInt <$> ZSort.merge xs1 xs2). done.

  replace ([(^x1)%V]) with (VInt <$> [x1]).
  rewrite -!fmap_app. f_equal.

  assert (Forall (fun i => i ≤ x1) (take mid2 xs2))%Z.
  { destruct Hmid2valid as [|(Hprev&_)].
    { by eapply Sorted_lookup_take. }
    { destruct mid2. constructor.
      simpl in *. destruct Hprev as (y&Hy1&Hy2).
      erewrite take_S_r. 2:done. apply Forall_app. split.
      { eapply Forall_impl.
        by eapply (@Sorted_lookup_take _ Z.le _). simpl. intros. lia. }
      { apply Forall_singleton. lia. } } }
  assert (Forall (fun i => x1 ≤ i) (drop mid2 xs2))%Z.
  { destruct Hmid2valid as [|(_&Hnow)].
    { by eapply Sorted_lookup_drop. }
    { destruct_decide (decide (mid2 = length xs2)).
      { rewrite drop_ge. done. lia. }
      { destruct Hnow as (y&Hy1&Hy2). lia.
        eapply Forall_impl.
        {  eapply (@Sorted_lookup_drop _ Z.le _). apply _. done. done. }
        { simpl. intros. lia. } } } }

  rewrite merge_split_middle //. done.
Qed.

Lemma merge_spec t0 p1 s1 xs1 p2 s2 xs2 (g:nat) :
  xs1 ≠ [] \/ xs2 ≠ [] ->
  Sorted Z.le xs1 ->
  Sorted Z.le xs2 ->
  wcredits (merge_work g (length xs1) (length xs2)) -∗
  scredits t0 (merge_span g (length xs1) (length xs2)) -∗
  slice p1 s1 (VInt <$> xs1) -∗
  slice p2 s2 (VInt <$> xs2) -∗
  wp ⊤ t0 (merge g s1 s2)%T (fun _ v => ∃ p3 l, ⌜v=VLoc l⌝ ∗ slice p1 s1 (VInt <$> xs1) ∗ slice p2 s2 (VInt <$> xs2) ∗ slice p3 l (VInt <$> ZSort.merge xs1 xs2) ).
Proof.
  iIntros (Hne ??) "Hw Hc Hs1 Hs2".

  gocall 2.

  iApply wp_let.
  iApply (wp_bind (CtxCall1 _)).
  iApply (wp_bind (CtxAlloc2 _)).

  iApply (wp_bind (CtxCallPrim1 _ _)).
  iApply (wp_mono with "[Hs2]").
  iApply (slice_length_spec with "Hs2").
  iIntros (??) "((->&->)&Hs2)". simpl.

  iApply (wp_bind (CtxCallPrim2 _ _)).
  iApply (wp_mono with "[Hs1]").
  iApply (slice_length_spec with "Hs1").
  iIntros (??) "((->&->)&Hs1)". simpl.
  wp_call_prim. simpl.
  rewrite !length_fmap -Nat2Z.inj_add.

  iApply wp_mono.
  iApply wp_alloc.
  { destruct Hne as [ Hne | Hne ];
    rewrite -length_zero_iff_nil in Hne; lia. }
  iIntros (??) "(->&(%&->&Hl&_))".

  iApply (wp_mono with "[Hl]").
  iApply (slice_make_spec with "Hl").
  iIntros (??) "(%&%&(->&->)&Hl)".

  iApply wp_let.
  iApply (wp_mono with "[-]").
  { iApply (write_merge_spec with "Hw [Hc] Hs1 Hs2 Hl"); try done; try lia.
    rewrite length_replicate. lia. }

  iIntros (??) "(?&?&?)".
  iApply wp_val. by iFrame.
Qed.

End go.
