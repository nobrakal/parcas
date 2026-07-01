From Stdlib Require Import Sorting.Sorting Orders.

From iris.proofmode Require Import proofmode.

From parcas.lang Require Import notations.
From parcas.logic Require Import wp.
From parcas.examples Require Import tactics slice.

(*
fun writeMergeSerial cmp (s1, s2) t =
  let
    fun write i x = AS.update (t, i, x)

    val n1 = AS.length s1
    val n2 = AS.length s2

    (* i1 index into s1
     * i2 index into s2
     * j index into output *)
    fun loop i1 i2 j =
      if i1 = n1 then
        Util.foreach (sliceIdxs s2 i2 n2) (fn (i, x) => write (i + j) x)
      else if i2 = n2 then
        Util.foreach (sliceIdxs s1 i1 n1) (fn (i, x) => write (i + j) x)
      else
        let
          val x1 = AS.sub (s1, i1)
          val x2 = AS.sub (s2, i2)
        in
          case cmp (x1, x2) of
            LESS => (write j x1; loop (i1 + 1) i2 (j + 1))
          | _ => (write j x2; loop i1 (i2 + 1) (j + 1))
        end
  in
    loop 0 0 0
  end
 *)

Definition copy_seq : val :=
  μ: "self" "s" "t" "n" "j" "i",
    if: "n" '≤ "i" then VUnit
    else
      let: "ij" := "i" '+ "j" in
      let: "x" := slice_load "s" "i" in
      slice_store "t" "ij" "x";;
      let: "i'" := 1 '+ "i" in
      Tick ;; "self" "s" "t" "n" "j" "i'".

Definition merge_seq_inner s1 s2 n1 n2 t : expr :=
  if: "i1" '== n1 then
    copy_seq s2 t n2 n1 "i2"
  else
    if: "i2" '== n2 then
      copy_seq s1 t n1 n2 "i1"
    else
      let: "x1" := slice_load s1 "i1" in
      let: "x2" := slice_load s2 "i2" in
      let: "j'" := 1 '+ "j" in
      Tick;;
      if: "x1" '≤ "x2" then
        slice_store t "j" "x1";;
        let: "i1'" := 1 '+ "i1" in
        "loop" "i1'" "i2" "j'"
      else
        slice_store t "j" "x2";;
        let: "i2'" := 1 '+ "i2" in
        "loop" "i1" "i2'" "j'".

Definition merge_seq_inner_val s1 s2 n1 n2 t : val :=
  μ: "loop" "i1" "i2" "j", merge_seq_inner s1 s2 n1 n2 t.

Definition merge_seq : val :=
  λ: "s1" "s2" "t",
    let: "n1" := slice_length "s1" in
    let: "n2" := slice_length "s2" in
    let: "loop" :=
      μ: "loop" "i1" "i2" "j", merge_seq_inner "s1" "s2" "n1" "n2" "t" in
    "loop" 0 0 0.

Module ZOrder <: TotalLeBool.
  Definition t := Z.
  Definition leb := Z.leb.
  Lemma leb_total : forall (a1 a2:t), leb a1 a2 = true \/ leb a2 a1 = true.
  Proof.
    intros. unfold leb.
    destruct (a1 <=? a2)%Z eqn:X1. by left. right.
    intros. destruct (a2 <=? a1)%Z eqn:X2. done.
    apply Z.leb_gt in X1,X2. lia.
  Qed.
End ZOrder.

Module ZSort := Sort ZOrder.

(* XXX make these parametric *)
Lemma merge_nil_l xs :
  ZSort.merge [] xs = xs.
Proof. destruct xs; naive_solver. Qed.

Lemma merge_nil_r xs :
  ZSort.merge xs [] = xs.
Proof. induction xs; naive_solver. Qed.

Lemma merge_cons_l x xs y ys :
  ys !! 0 = Some y ->
  (x ≤ y)%Z ->
  ZSort.merge (x::xs) ys = x :: ZSort.merge xs ys.
Proof.
  intros X1 X2. destruct ys; first done. simpl in *.
  inversion X1. subst. apply Z.leb_le in X2. rewrite X2 //.
Qed.

Lemma merge_cons_r x xs y ys :
  xs !! 0 = Some x ->
  (y < x)%Z ->
  ZSort.merge xs (y::ys) = y :: ZSort.merge xs ys.
Proof.
  intros X1 X2. destruct xs; first done. simpl in *.
  inversion X1. subst. apply Z.leb_gt in X2. rewrite X2 //.
Qed.

Section go.

Context `{interpGS Σ, sliceG Σ}.

Definition wscredits t n : iProp Σ :=
  wcredits n ∗ scredits t n.

Lemma wscredits_split x1 x2 t n :
  x1 + x2 ≤ n ->
  wscredits t n -∗ wcredits x1 ∗ scredits t x1 ∗ wscredits t x2.
Proof.
  iIntros (Hle) "(Hw & Hs)".
  iDestruct (wcredits_le with "Hw") as "(Hw1 & Hw2)". exact Hle.
  iDestruct (scredits_le with "Hs") as "(Hs1 & Hs2)". exact Hle.
  iFrame.
Qed.

Lemma wscredits_le t n m :
  n ≤ m ->
  wscredits t m -∗ wscredits t n.
Proof.
  iIntros (Hle) "(Hw & Hs)".
  iSplitL "Hw".
  iApply (wcredits_le with "Hw"). lia.
  iApply (scredits_le with "Hs"). lia.
Qed.

Lemma copy_seq_spec t0 ps pt xs ys (s t:loc) n (j i:nat) :
  n = length xs ->
  i ≤ n ->
  j + n = length ys ->
  wscredits t0 (n - i) -∗
  slice ps s xs -∗
  slice pt t ys -∗
  wp ⊤ t0 (copy_seq s t n j i)%T
    (fun t0' v => ⌜t0'=t0 /\ v=VUnit⌝ ∗ slice ps s xs ∗ slice pt t (take (j + i) ys ++ drop i xs)).
Proof.
  iIntros (Hn X1 X2) "Hc Hs Ht".
  iLöb as "IH" forall (ys i X1 X2).

  gocall 4.

  iApply (wp_bind (CtxIf _ _)). wp_call_prim. simpl.
  iApply wp_if.
  destruct_decide (decide (n ≤ i)%Z) as Hni.
  { assert (n=i) by lia. subst.
    apply Z.leb_le in Hni. rewrite Hni.
    iApply wp_val. iSplitR; first done. iFrame.
    rewrite take_ge. 2:lia.
    rewrite drop_ge. 2:lia.
    rewrite right_id_L //. }
  { assert (i < n)%Z as Hni' by lia.
    apply Z.leb_gt in Hni'. rewrite Hni'.
    iApply wp_let. wp_call_prim. simpl.

    assert (is_Some (xs !! i)) as (x&Hx).
    { apply lookup_lt_is_Some_2. lia. }

    iApply wp_let.
    iApply (wp_mono with "[Hs]").
    iApply (slice_load_spec with "Hs"). lia. rewrite Nat2Z.id //.
    iIntros (??) "((->&->)&Hs)". simpl.

    iApply wp_let.
    iApply (wp_mono with "[Ht]").
    iApply (slice_store_spec with "Ht"). lia.
    iIntros (??) "((->&->)&Ht)". simpl.
    iApply wp_let. wp_call_prim. simpl.
    rewrite -!Nat2Z.inj_add.

    iDestruct (wscredits_split 1 (n - i - 1) with "Hc") as "(X2 & X1 & X)". { lia. }

    iApply wp_let.
    iApply (wp_mono with "[X1 X2]").
    iApply (wp_tick with "X2 X1").
    iIntros (??) "(->&->)". simpl.

    iApply (wp_mono with "[-]").
    iApply ("IH" $! (<[i + j:=x]> ys) (1 + i) with "[%][%] [X] [Hs] [Ht]").
    { lia. }
    { rewrite length_insert. lia. }
    { iApply (wscredits_le with "X"). lia. }
    { done. }
    { rewrite Nat2Z.id //. }
    iIntros (??) "((->&->)&Hs&Ht)".
    iSplitR; first done. iFrame.
    replace (take (j + (1 + i)) (<[i + j:=x]> ys) ++ drop (1 + i) xs) with (take (j + i) ys ++ drop i xs). done.
    replace (j + (1 + i)) with (S (i + j)) by lia.
    erewrite take_S_r. 2:rewrite list_lookup_insert_eq //. 2:lia.
    rewrite take_insert_ge; last lia.
    erewrite drop_S. 2:done. simpl.
    rewrite -assoc_L comm_L //. }
Qed.

Lemma merge_seq_aux_spec i1 i2 j t0 p1 s1 xs1 p2 s2 xs2 p3 t xs :
  j = i1 + i2 ->
  length xs = length xs1 + length xs2 ->
  i1 ≤ length xs1 ->
  i2 ≤ length xs2 ->
  wscredits t0 (length xs1 + length xs2 - i1 - i2) -∗
  slice p1 s1 (VInt <$> xs1) -∗
  slice p2 s2 (VInt <$> xs2) -∗
  slice p3 t xs -∗
  wp ⊤ t0 ((merge_seq_inner_val s1 s2 (length xs1) (length xs2) t) i1 i2 j)%T (fun t' v => ⌜t'=t0 /\ v=VUnit⌝ ∗ slice p3 t (take j xs ++ (VInt <$> (ZSort.merge (drop i1 xs1) (drop i2 xs2)))) ∗ slice p1 s1 (VInt <$> xs1) ∗ slice p2 s2 (VInt <$> xs2)).
Proof.
  iIntros (Hj Hl Hi1 Hi2) "Hc Hs1 Hs2 Ht".
  iLöb as "IH" forall (xs i1 i2 j Hj Hl Hi1 Hi2).

  gocall 2.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl.
  iApply wp_if.
  destruct (decide (i1 = length xs1)) as [->|Hi1neq]; simpl.
  { rewrite bool_decide_eq_true_2 //.
    iApply (wp_mono with "[Hc Hs2 Ht]").
    iApply (copy_seq_spec with "[Hc] Hs2 Ht").
    { rewrite length_fmap. lia. }
    { lia. }
    { lia. }
    { iApply (wscredits_le with "Hc"). lia. }
    iIntros (??) "((->&->)&Hs&Ht)".
    iSplitR; first done. rewrite (drop_ge _ (length xs1)). 2:lia.
    rewrite merge_nil_l. subst j. rewrite fmap_drop //. iFrame. }
  rewrite bool_decide_eq_false_2; last naive_solver.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl.
  iApply wp_if.

  destruct (decide (i2 = length xs2)) as [->|Hi2neq]; simpl.
  { rewrite bool_decide_eq_true_2 //.
    iApply (wp_mono with "[Hc Hs1 Ht]").
    iApply (copy_seq_spec with "[Hc] Hs1 Ht").
    { rewrite length_fmap. lia. }
    { lia. }
    { lia. }
    { iApply (wscredits_le with "Hc"). lia. }

    iIntros (??) "((->&->)&Hs&Ht)".
    iSplitR; first done. rewrite (drop_ge _ (length xs2)). 2:lia.
    rewrite merge_nil_r. subst j. iClear "IH".
    rewrite Nat.add_comm fmap_drop //. iFrame. }

  rewrite bool_decide_eq_false_2; last naive_solver.

  assert (is_Some (xs1 !! i1)) as [x1 Hx1].
  { apply lookup_lt_is_Some_2. lia. }

  assert (is_Some (xs2 !! i2)) as [x2 Hx2].
  { apply lookup_lt_is_Some_2. lia. }

  iApply wp_let.
  iApply (wp_mono with "[Hs1]").
  iApply (slice_load_spec with "Hs1").
  { rewrite length_fmap. lia. }
  { rewrite list_lookup_fmap Nat2Z.id Hx1 //. }
  iIntros (??) "((->&->)&Hs1)". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hs2]").
  iApply (slice_load_spec with "Hs2").
  { rewrite length_fmap. lia. }
  { rewrite list_lookup_fmap Nat2Z.id Hx2 //. }
  iIntros (??) "((->&->)&Hs2)". simpl.

  iApply wp_let. wp_call_prim. simpl.

  iDestruct (wscredits_split 1 (length xs1 + length xs2 - i1 - i2 - 1) with "Hc") as "(Hw & Hs & Hc)". { lia. }
  iApply wp_let.
  iApply (wp_mono with "[Hw Hs]").
  iApply (wp_tick with "Hw Hs").
  iIntros (??) "(->&->)". simpl.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl.
  iApply wp_if.

  destruct (decide (x1 ≤ x2)%Z) as [Hle|Hgt]; simpl.
  { apply Z.leb_le in Hle. rewrite Hle.
    iApply wp_let.
    iApply (wp_mono with "[Ht]").
    iApply (slice_store_spec with "Ht").
    lia.
    iIntros (??) "((->&->)&Ht)".

    iApply wp_let. wp_call_prim. simpl.
    rewrite -!Nat2Z.inj_add.
    fold (merge_seq_inner_val s1 s2 (length xs1) (length xs2) t).
    iApply (wp_mono with "[-]").
    iApply ("IH" with "[%][%][%][%] [Hc] Hs1 Hs2 Ht").
    { lia. }
    { rewrite length_insert. lia. }
    { lia. }
    { lia. }
    { iApply (wscredits_le with "Hc"). lia. }
    iIntros (??) "((->&->)&?)".
    iSplitR; first done. rewrite Nat2Z.id. simpl.
    replace (take (S j) (<[j:=(^x1)%V]> xs) ++ (VInt <$> ZSort.merge (drop (S i1) xs1) (drop i2 xs2))) with (take j xs ++ (VInt <$> ZSort.merge (drop i1 xs1) (drop i2 xs2))). done.
    rewrite (drop_S _ _ _ Hx1).
    erewrite take_S_r. 2:rewrite list_lookup_insert_eq //; last lia.
    rewrite take_insert_ge; last lia.
    rewrite -assoc_L.
    erewrite merge_cons_l.
    2:{ rewrite lookup_drop right_id_L //. }
    2:lia.
    rewrite fmap_cons //. }
  { assert (x2 < x1)%Z as Hgt' by lia.
    apply Z.leb_gt in Hgt'.
    rewrite Hgt'.

        iApply wp_let.
    iApply (wp_mono with "[Ht]").
    iApply (slice_store_spec with "Ht").
    lia.
    iIntros (??) "((->&->)&Ht)".

    iApply wp_let. wp_call_prim. simpl.
    rewrite -!Nat2Z.inj_add.
    fold (merge_seq_inner_val s1 s2 (length xs1) (length xs2) t).
    iApply (wp_mono with "[-]").
    iApply ("IH" with "[%][%][%][%] [Hc] Hs1 Hs2 Ht").
    { lia. }
    { rewrite length_insert. lia. }
    { lia. }
    { lia. }
    { iApply (wscredits_le with "Hc"). lia. }
    iIntros (??) "((->&->)&?)".
    iSplitR; first done. rewrite Nat2Z.id. simpl.
    replace (take (S j) (<[j:=(^x2)%V]> xs) ++ (VInt <$> ZSort.merge (drop i1 xs1) (drop (S i2) xs2))) with (take j xs ++ (VInt <$> ZSort.merge (drop i1 xs1) (drop i2 xs2))). done.
    rewrite (drop_S _ _ _ Hx2).
    erewrite take_S_r. 2:rewrite list_lookup_insert_eq //; last lia.
    rewrite take_insert_ge; last lia.
    rewrite -assoc_L.
    erewrite merge_cons_r.
    2:{ rewrite lookup_drop right_id_L //. }
    2:lia.
    rewrite fmap_cons //. }
Qed.

Lemma merge_seq_aux_spec' t0 p1 s1 xs1 p2 s2 xs2 p3 t xs :
  length xs = length xs1 + length xs2 ->
  wscredits t0 (length xs1 + length xs2) -∗
  slice p1 s1 (VInt <$> xs1) -∗
  slice p2 s2 (VInt <$> xs2) -∗
  slice p3 t xs -∗
  wp ⊤ t0 ((merge_seq_inner_val s1 s2 (length xs1) (length xs2) t) 0 0 0)%T (fun t' v => ⌜t'=t0 /\ v=VUnit⌝ ∗ slice p3 t (VInt <$> (ZSort.merge xs1 xs2)) ∗ slice p1 s1 (VInt <$> xs1) ∗ slice p2 s2 (VInt <$> xs2)).
Proof.
  iIntros (?) "Hc X1 X2 X3".
  iApply (wp_mono with "[-]").
  iApply (merge_seq_aux_spec 0 0 0 with "[Hc] X1 X2 X3"). 1-4:lia.
  { iApply (wscredits_le with "Hc"). lia. }
  iIntros (??) "((->&->)&?)".
  iSplitR; first done. rewrite take_0 !drop_0 left_id_L //.
Qed.

Lemma merge_seq_spec t0 p1 s1 xs1 p2 s2 xs2 p3 t xs :
  length xs = length xs1 + length xs2 ->
  wscredits t0 (length xs1 + length xs2) -∗
  slice p1 s1 (VInt <$> xs1) -∗
  slice p2 s2 (VInt <$> xs2) -∗
  slice p3 t xs -∗
  wp ⊤ t0 (merge_seq s1 s2 t)%T (fun _ v => ⌜v=VUnit⌝ ∗ slice p3 t (VInt <$> ZSort.merge xs1 xs2) ∗ slice p1 s1 (VInt <$> xs1) ∗ slice p2 s2 (VInt <$> xs2) ).
Proof.
  iIntros (?) "Hc Hs1 Hs2 Ht ".

  gocall 2.

  iApply wp_let.
  iApply (wp_mono with "[Hs1]").
  iApply (slice_length_spec with "Hs1").
  iIntros (??) "((->&->)&Hs1)". simpl.

  iApply wp_let.
  iApply (wp_mono with "[Hs2]").
  iApply (slice_length_spec with "Hs2").
  iIntros (??) "((->&->)&Hs2)". simpl.

  iApply wp_let. iApply wp_mono. iApply wp_code.
  iIntros (??) "(->&->)". simpl.
  rewrite !length_fmap.
  iApply (wp_mono with "[-]").
  iApply (merge_seq_aux_spec' with "Hc Hs1 Hs2 Ht"). done.
  iIntros (??) "((->&->)&?)". by iFrame.
Qed.

End go.
