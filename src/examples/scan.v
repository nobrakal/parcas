From Equations Require Import Equations Signature.

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import cancelable_invariants.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.

From parcas.examples Require Import tactics tabulate log_utils.

(* Note: assumes the input is power-of-two length

fun contraction_prefix_sums(s: int Seq.t) =
  if Seq.length s = 0 then Seq.singleton 0
  else if Seq.length s = 1 then
    Seq.fromList [0, Seq.nth s 0]
  else
    let
    val n = Seq.length s
    val contracted =
      Seq.tabulate (fn i => Seq.nth s (2*i) + Seq.nth s (2*i + 1)) (n div 2)
    val recursive_sums =
    contraction_prefix_sums(contracted)
    fun expanded_elem(i) =
      if i mod 2 = 0 then Seq.nth recursive_sums (i div 2)
      else Seq.nth recursive_sums (i div 2) + Seq.nth s (i-1)
    in Seq.tabulate expanded_elem (n+1)
  end
 *)

(* We suppose the length of the argument is a non-zero power of a 2 *)
Definition prefix_sum : val :=
  μ: "self" "s",
    let: "n" := Length "s" in
    if: "n"  '== 1 then
      let: "r" := Alloc 2 0 in
      "r".[1] <- ("s".[0]);; "r" else
    let: "contracted" :=
      let: "f" := λ: "i", ("s".[2 '* "i"]) '+ ("s".[(2 '* "i") '+ 1]) in
      let: "m" := "n" '/ 2 in
      tabulate "f" "m" in
    let: "sum" := Tick;; "self" "contracted" in
    let: "expand" :=
      λ: "i",
        let: "j" := "i" '/ 2 in
        if: ("i" 'mod 2) '== 0
        then "sum".["j"] else "sum".["j"] '+ ("s".["i" '- 1]) in
    let: "m" := "n" '+ 1  in
    tabulate "expand" "m".

Section go.

Context `{interpGS Σ, tabulateG val Σ}.

Definition list_sum := foldr Z.add 0.

Lemma list_sum_app xs ys :
  list_sum (xs ++ ys) = (list_sum xs + list_sum ys)%Z.
Proof.
  revert ys; induction xs; intros ys; first done.
  rewrite -app_comm_cons. simpl. rewrite IHxs //. lia.
Qed.

Definition scanned (xs ys : list Z) :=
  length ys = length xs + 1 /\
  (forall i, i ≤ length xs -> ys !! i = Some (list_sum (take i xs))).

Lemma scaned_singleton x :
  scanned [x] [0%Z; x].
Proof.
  split. simpl. lia.
  simpl. intros i Hi.
  destruct i; simpl. done.
  destruct i; simpl. rewrite right_id_L //.
  exfalso. lia.
Qed.

Definition sum_one (xs:list Z) i : Z :=
  xs !!! (2*i) + xs !!! (2*i + 1).

Definition expand_one' (xs ys:list Z) (i:nat) : Z :=
  xs !!! (i `div` 2) + ys !!! (i - 1).

Definition expand_one (xs ys:list Z) (i:nat) : Z :=
  if decide (i `mod` 2 = 0)
  then xs !!! (i `div` 2)
  else expand_one' xs ys i.

Local Lemma rebuild_from_func func (xs:list val) (xs':list Z) :
  (∀ k x, xs !! k = Some x → x = VInt (func xs' k)) ->
  exists (ys:list Z), xs = (VInt <$> ys) /\ (forall i, i < length ys -> ys !! i = Some (func xs' i)).
Proof.
  intros X.
  pose (f:= fun x => match x with VInt i => i | _ => 0%Z end).
  exists (f <$> xs). split.
  { apply list_eq.
    intros i. rewrite !list_lookup_fmap.
    destruct (xs !! i) eqn:Hi. 2:done.
    apply X in Hi. rewrite Hi //. }
  { intros i. rewrite length_fmap list_lookup_fmap.
    intros Hi. apply lookup_lt_is_Some_2 in Hi.
    destruct Hi as (x&Hx). rewrite Hx. apply X in Hx. rewrite Hx.
    done. }
Qed.

Local Lemma list_inv_r {A:Type} (xs:list A) :
  xs = [] \/ exists ys y, xs = ys ++ [y].
Proof.
  induction xs using rev_ind; eauto.
Qed.

Lemma sum_one_app_l xs ys i :
  2 * i + 1 < length xs ->
  sum_one (xs ++ ys) i = sum_one xs i.
Proof.
  intros.
  rewrite /sum_one !lookup_total_app_l //.
  all:lia.
Qed.

Lemma sum_one_even xs ys :
  length xs = length ys * 2 ->
  (∀ i, i < length ys → ys !! i = Some (sum_one xs i)) ->
  list_sum ys = list_sum xs.
Proof.
  revert xs.
  pattern ys. apply rev_ind; clear ys.
  { intros xs X1 X2. simpl in *.
    apply nil_length_inv in X1. subst. done. }
  intros y ys IH. rewrite length_app.
  intros xs X1 X2. simpl in X1.
  destruct (list_inv_r xs) as [ | (zs&x1&Hzs)]; subst.
  { simpl in X1. lia. }
  destruct (list_inv_r zs) as [ | (xs&x2&Hxs)]; subst.
  { simpl in X1. lia. }
  rewrite -assoc_L. rewrite -assoc_L in X2. simpl in *.
  rewrite !length_app in X1. simpl in X1.
  rewrite list_sum_app. simpl. rewrite right_id_L.
  rewrite (IH xs). 2:lia.
  2:{ intros. specialize (X2 i).
      rewrite lookup_app_l // in X2. rewrite X2. 2:lia.
      rewrite sum_one_app_l //. lia. }
  rewrite !list_sum_app. f_equal.
  specialize (X2 (length ys)).
  rewrite lookup_app_r in X2. 2:lia.
  rewrite Nat.sub_diag in X2. simpl in X2.
  rewrite /sum_one in X2.
  rewrite !lookup_total_app_r in X2. 2,3:lia.
  replace (2 * length ys - length xs)%nat with 0 in X2 by lia.
  replace (2 * length ys + 1 - length xs)%nat with 1 in X2 by lia.
  simpl in X2. naive_solver by lia.
Qed.

Local Lemma an_eq i n :
  (n = 0 -> i ≤ 1) ->
  i `mod` 2 = 0 ->
  i `min` (Nat.pow 2 n) = (i `div` 2) `min` (Nat.pow 2 (n - 1)) * 2.
Proof.
  intros. rewrite -Nat.mul_min_distr_r.
  replace (i `div` 2 * 2)  with (2 * i `div` 2 + i `mod` 2) by lia.
  rewrite -(Nat.div_mod i 2) //.
  destruct_decide (decide (n=0)).
  { subst. simpl. lia. }
  f_equal. rewrite comm_L -Nat.pow_succ_r' //. f_equal. lia.
Qed.

Local Lemma sum_one_take i j xs :
  2 * j + 1 < i ->
  sum_one xs j = sum_one (take i xs) j.
Proof.
  intros. rewrite /sum_one.
  rewrite !lookup_total_take_lt //. lia.
Qed.

Local Lemma take_snoc `{Inhabited A} (xs:list A) i :
  i ≠ 0 ->
  i ≤ length xs ->
  take i xs = take (i-1) xs ++ [xs !!! (i-1)].
Proof.
  intros.
  replace [xs !!! (i-1)] with (take 1 (drop (i-1) xs)).
  { rewrite take_take_drop. f_equal. lia. }
  { apply list_eq. intros j. destruct j; simpl.
    { rewrite lookup_take_lt. 2:lia. rewrite lookup_drop.
      rewrite right_id_L list_lookup_lookup_total_lt //. lia. }
    { rewrite lookup_take_ge //. lia. } }
Qed.

Local Lemma technical n xs xs' ys zs :
  length xs = Nat.pow 2 n ->
  length ys = Nat.pow 2 (n - 1) ->
  length zs = Nat.pow 2 n + 1 ->
  (∀ i, i < length ys → ys !! i = Some (sum_one xs i)) ->
  scanned ys xs' ->
  (∀ i, i < length zs → zs !! i = Some (expand_one xs' xs i)) ->
  scanned xs zs.
Proof.
  intros I1 I2 I3 X1 (I4&X2) X3.
  split; first lia.

  intros i Hi.
  rewrite (X3 i). 2:lia. f_equal.
  rewrite /expand_one /expand_one' !list_lookup_total_alt.
  rewrite !(X2 (i `div` 2)); cbn [default id].
  2:{ rewrite I2. rewrite I1 in Hi.
      apply (Nat.mul_le_mono_pos_l _ _ 2). lia.
      etrans. apply Nat.Div0.mul_div_le.
      rewrite -Nat.pow_succ_r'.
      destruct_decide (decide (n=0)).
      { subst. simpl in *. lia. }
      replace (S (n - 1)) with n by lia. lia. }

  assert (i `div` 2 ≤ length ys) as Hiys.
  { rewrite I2. rewrite I1 in Hi.
    destruct_decide (decide (n=0)).
    { subst. simpl in Hi. destruct i. simpl in *. lia.
      destruct i; simpl in *. lia. lia. }
    rewrite -pow_div //. apply Nat.Div0.div_le_mono. done. }

  case_decide as Hmod.
  { apply sum_one_even.
    { rewrite !length_take. rewrite I1 I2.
      rewrite an_eq //. intros ->. simpl in *. lia. }
    { intros j Hj. rewrite length_take in Hj. rewrite lookup_take_lt. 2:lia.
      rewrite X1. 2:lia. rewrite -sum_one_take //.
      rewrite Nat.min_l // in Hj.
      rewrite (Nat.div_mod i 2) // Hmod right_id_L. lia. } }
  { assert (i `mod` 2 = 1) as Hmod'.
    { pose proof (Nat.mod_upper_bound i 2). lia. }
    assert ((i - 1 )`mod` 2 = 0).
    { destruct (Nat.Even_or_Odd i) as [X | X].
      { exfalso. apply even_modulo in X. congruence. }
      destruct i; first done.
      apply Nat.Odd_succ in X.
      replace (S i - 1) with i by lia.
      eauto using even_modulo. }

    assert (i `div` 2 = (i - 1) `div` 2) as Hdiv.
    { apply (Nat.mul_cancel_l _ _ 2). done.
      replace (2 * (i - 1) `div` 2) with (2 * (i - 1) `div` 2 +(i - 1) `mod` 2 ) by lia.
      rewrite -Nat.div_mod //.
      replace (2 * i `div` 2) with ((2 * i `div` 2 + i `mod` 2)  - 1) by lia.
      rewrite -Nat.div_mod //. }

    rewrite (sum_one_even (take (i-1) xs)).
    { rewrite (take_snoc xs i). 3:lia.
      2:{ intros ->. simpl in *. lia. }
      rewrite list_sum_app //. simpl. rewrite right_id_L //.
      f_equal. rewrite list_lookup_total_alt //. }
    { rewrite !length_take I1 I2.
      rewrite Hdiv an_eq //.
      { intros ->. simpl in *. lia. } }
    { intros j Hj. rewrite length_take in Hj.
      rewrite lookup_take_lt. 2:lia. rewrite X1. 2:lia.
      rewrite -sum_one_take //.
      rewrite Nat.min_l // in Hj.
      rewrite (Nat.div_mod i 2) // Hmod'. lia. } }
Qed.

(* This is the immediate equation *)
Equations scan_span (n:nat) : nat by wf n lt :=
  scan_span n :=
    if (decide (n <= 1))
    then 0
    else 1 + Nat.log2_up (Nat.div2 n) + scan_span (Nat.div2 n) + Nat.log2_up (n+1).
Next Obligation.
intros. apply Nat.lt_div2. lia.
Qed.

Equations scan_work (n:nat) : nat by wf n lt :=
  scan_work n :=
    if (decide (n <= 1))
    then 0
    else 1 + parfor.parfor_work (Nat.div2 n) + scan_work (Nat.div2 n) + parfor.parfor_work (n + 1).
Next Obligation.
intros. apply Nat.lt_div2. lia.
Qed.

Lemma scan_spec t (l:loc) (xs:list Z) (n:nat) :
  length xs = Nat.pow 2 n ->
  wcredits (scan_work (Nat.pow 2 n)) -∗
  scredits t (scan_span (Nat.pow 2 n)) -∗
  l ↦ (VInt <$> xs) -∗
  wp ⊤ t (prefix_sum l)%T
    (fun _ v => ∃ l' xs', ⌜v=VLoc l' /\ scanned xs xs'⌝ ∗ l' ↦  (VInt <$> xs') ∗ l ↦ (VInt <$> xs)).
Proof.
  iIntros (Hpow) "Hw HS Hl".

  iLöb as "IH" forall (t l xs n Hpow).

  gocall 0.

  iApply wp_let.
  iApply (wp_mono with "[Hl]").
  iApply (wp_length with "Hl"). iIntros (??) "((->&->)&Hl)".
  rewrite length_fmap. simpl.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim.

  iApply wp_if. case_bool_decide as E1.
  { inversion E1. destruct xs as [| x [ | ] ].
    1,3:exfalso; simpl in *; try lia. simpl.

    iApply wp_let.
    iApply (wp_mono with "[]").
    iApply wp_alloc. lia.
    iIntros (??) "(->&[%l' (->&Hl'&_)])". simpl.

    iApply wp_let.

    iApply (wp_bind (CtxStore1 _ _)).
    iApply (wp_mono with "[Hl]").
    iApply (wp_load with "Hl"). simpl;lia. reflexivity.
    iIntros (??) "((->&->)&Hl)".

    iApply (wp_mono with "[Hl']").
    iApply (wp_store with "Hl'"). simpl. lia.
    iIntros (??) "((->&->)&?)". simpl.

    iApply wp_val.
    iExists l', [0%Z;x]. iFrame.
    iPureIntro. split. done. eauto using scaned_singleton. }

  iApply wp_let.
  iApply wp_let.
  iApply (wp_mono with "[]").
  iApply wp_code. iIntros (??) "(->&->)". simpl.

  iApply wp_let.
  wp_call_prim.
  simpl. rewrite Hpow -Nat2Z.inj_div pow_div //.
  2:{ intros ->. apply E1. f_equal. rewrite Hpow. done. }

  assert ((Nat.pow 2 (n - 1) ≠ 0)).
  { apply Nat.pow_nonzero. done. }

  rewrite {1}(fractional_split_n_times (fun q => l ↦{#q} (VInt <$> xs))%I (Nat.pow 2 (n - 1))) //.

  assert (n ≠ 0).
  { intros ?. destruct n; last lia.
    apply E1. rewrite Hpow //. }
  assert (¬ Nat.pow 2 n ≤ 1).
  { intros X. apply nat_pow_ge_1 in X. lia. }

  rewrite scan_span_equation_1 decide_False //.
  rewrite scan_work_equation_1 decide_False //.
  rewrite nat_div2_pow; last lia.

  iDestruct "HS" as "(((S0&S1)&S2)&S3)".
  iApply (wp_transfer with "S0").
  iApply (wp_transfer with "S2").
  iApply (wp_transfer with "S3").

  iDestruct "Hw" as "(((Hw0&Hw1)&Hw2)&Hw3)".

  iApply (wp_mono with "[-Hw0 Hw2 Hw3]").
  { iApply (tabulate_spec 0 _ _ _ (fun i v => ⌜v=VInt (sum_one xs i)⌝ ∗ l ↦{#1 / nat_to_Qp (Nat.pow 2 (n - 1))} (VInt <$> xs))%I with "Hw1 [S1] [Hl]").
    { done. }
    { rewrite right_id_L // . }

    iApply (big_sepN_impl with "[$]").
    iModIntro. iIntros (i Hi) "Hl".
    iIntros (t') "?".

    gocall 0.

    destruct Hi as (_&Hi).
    apply (Nat.mul_lt_mono_pos_l 2) in Hi. 2:lia.
    rewrite -Nat.pow_succ_r in Hi. 2:lia.

    destruct_decide (decide (n=0)).
    { subst. simpl in *. destruct i. simpl in *. exfalso. apply E1.
      rewrite Hpow //. lia. }
    replace (S (n - 1)) with n in Hi by lia.

    assert (2 * i + 1 < Nat.pow 2 n).
    { destruct_decide (decide (2 * i + 1 = Nat.pow 2 n)) as X. 2:lia.
      exfalso.
      eapply (Nat.Even_Odd_False (Nat.pow 2 n)).
      { eauto using pow_2_even. }
      { rewrite -X. apply Nat.Odd_add_r.
        apply Nat.Even_mul_l. by apply Nat.even_spec.
        by apply Nat.odd_spec. } }

    assert (is_Some (xs !! (2*i))) as (x1&Hx1).
    { apply lookup_lt_is_Some_2. lia. }
    assert (is_Some (xs !! (2*i + 1))) as (x2&Hx2).
    { apply lookup_lt_is_Some_2. lia. }

    iApply (wp_bind (CtxCallPrim1 _ _)).
    iApply (wp_bind (CtxLoad1 _)).
    iApply (wp_bind (CtxCallPrim2 _ _)).
    wp_call_prim. simpl. wp_call_prim. simpl.
    iApply (wp_mono with "[Hl]").
    { iApply (wp_load with "Hl"). rewrite length_fmap. lia.
      rewrite Z2Nat.inj_add. 2,3:lia.
      rewrite Z2Nat.inj_mul. 2,3:lia.
      rewrite Nat2Z.id.
      rewrite list_lookup_fmap Hx2 //. }
    iIntros (??) "((->&->)&Hl)".

    iApply (wp_bind (CtxCallPrim2 _ _)).
    iApply (wp_bind (CtxLoad1 _)).
    wp_call_prim. simpl.
    iApply (wp_mono with "[Hl]").
    { iApply (wp_load with "Hl"). rewrite length_fmap. lia.
      rewrite (Z2Nat.inj_mul 2 i). 2,3:lia.
      rewrite Nat2Z.id list_lookup_fmap Hx1 //. }
    iIntros (??) "((->&->)&Hl)".
    wp_call_prim.
    iFrame. simpl. iPureIntro.
    f_equal. rewrite /sum_one.
    rewrite !list_lookup_total_alt Hx1 Hx2 //. }

  iIntros (??) "[%l' [%xs' ((->&%Hlength)&Hl'&X)]] S2 S1 S0".
  rewrite big_sepL_sep.
  iDestruct "X" as "(X1&X2)".

  rewrite big_sepL_pure_1.
  iDestruct "X1" as "%Hp1".
  apply rebuild_from_func in Hp1.
  destruct Hp1 as (ys&->&Hys). rewrite length_fmap in Hlength.

  iApply wp_let.
  iApply wp_let.
  iApply (wp_mono with "[Hw0 S0]").
  { iApply (wp_tick with "Hw0 S0"). }
  iIntros (? ?) "(->&->)". simpl.

  iApply (wp_transfer with "S2").
  iApply (wp_mono with "[Hl' Hw2 S1]").
  { iApply ("IH" with "[%] Hw2 S1 Hl'"). done. }
  iIntros (??) "[%l'' [% ((->&%Hscan1)&X1&X3)]] S2". simpl.

  iClear "IH X3". clear t t0.

  iApply wp_let.
  iApply (wp_mono with "[]").
  iApply wp_code. iIntros (??) "(->&->)". simpl.

  iApply wp_let. wp_call_prim.
  simpl. rewrite -Nat2Z.inj_add.

  clear l'. rename l'' into l'.

  rewrite (fractional_split_n_times (fun q => l' ↦{#q} (VInt <$> xs'))%I (Nat.pow 2 n + 1)) //.
  2:{ lia. }

  iDestruct (big_sepL_to_sepN with "X2") as "X2".
  rewrite length_fmap Hlength.
  rewrite -(fractional_split_n_times (fun q => l ↦{#q} (VInt <$> xs))%I (Nat.pow 2 (n - 1))) //.
  rewrite {1}(fractional_split_n_times (fun q => l ↦{#q} (VInt <$> xs))%I (Nat.pow 2 n + 1)). 2:lia.

  iCombine "X1 X2" as "X". rewrite -big_sepN_sep.

  iApply (wp_mono with "[S2 Hw3 X]").
  { iApply (tabulate_spec 0 _ _ _ (fun i v => ⌜v=VInt (expand_one xs' xs i)⌝ ∗ l' ↦{#1 / nat_to_Qp (Nat.pow 2 n + 1)} (VInt <$> xs') ∗  l ↦{#1 / nat_to_Qp (Nat.pow 2 n + 1)} (VInt <$> xs))%I with "Hw3 [S2] [X]").
    { lia. }
    { rewrite right_id_L //. }

    iApply (big_sepN_impl with "[$]").
    iModIntro. iIntros (i Hi) "(Hl'&Hl)".
    iIntros (t') "?".

    gocall 0.

    iApply wp_let. wp_call_prim.
    simpl. rewrite -Nat2Z.inj_div -Nat.div2_div.

    iApply (wp_bind (CtxIf _ _)).
    iApply (wp_bind (CtxCallPrim2 _ _)).
    wp_call_prim.
    simpl. rewrite -Nat2Z.inj_mod.

    wp_call_prim.

    iApply wp_if.

    assert (Nat.div2 i < length xs').
    { destruct Hscan1 as (->&_).
      rewrite Hlength. rewrite Nat.div2_div.
      apply (Nat.mul_lt_mono_pos_l 2). lia.
      eapply Nat.le_lt_trans.
      { apply Nat.Div0.mul_div_le. }
      rewrite Nat.mul_add_distr_l.
      rewrite -Nat.pow_succ_r'.
      destruct_decide (decide (n=0)).
      { subst. simpl in *. lia. }
      { replace (S (n - 1)) with n by lia. lia. } }

    assert (is_Some (xs' !! (Nat.div2 i))) as (x'&Hx').
    { apply lookup_lt_is_Some_2. done. }

    assert (0 ≤ Nat.div2 i).
    { rewrite Nat.div2_div.
      destruct_decide (decide (i `div` 2 = 0)) as Hi2; last lia.
      apply Nat.div_small_iff in Hi2. 2:done. lia. }

    case_bool_decide as E2.
    { iApply (wp_mono with "[Hl']").
      iApply (wp_load with "Hl'").
      { rewrite length_fmap. lia. }
      { rewrite list_lookup_fmap Nat2Z.id Hx' //. }
      iIntros (??) "((->&->)&Hl')". iFrame.
      iPureIntro. f_equal. rewrite /expand_one.
      rewrite decide_True.
      { rewrite list_lookup_total_alt -Nat.div2_div Hx' //. }
      { naive_solver. } }
    { iApply (wp_bind (CtxCallPrim1 _ _)).
      iApply (wp_bind (CtxLoad1 _)).
      wp_call_prim. simpl.

      assert (i ≠ 0).
      { intros ->. done. }

      assert (is_Some (xs !! (i - 1))) as (x''&Hx'').
      { apply lookup_lt_is_Some_2. lia. }

      iApply (wp_mono with "[Hl]").
      iApply (wp_load with "Hl").
      { rewrite length_fmap. lia. }
      { rewrite list_lookup_fmap Z2Nat.inj_sub // !Nat2Z.id Hx'' //. }
      iIntros (??) "((->&->)&Hl)".

      iApply (wp_bind (CtxCallPrim2 _ _)).
      iApply (wp_mono with "[Hl']").
      iApply (wp_load with "Hl'").
      { rewrite length_fmap. lia. }
      { rewrite list_lookup_fmap Nat2Z.id Hx' //. }
      iIntros (??) "((->&->)&Hl')".

      wp_call_prim. simpl. iFrame. iPureIntro.
      f_equal. rewrite /expand_one decide_False.
      2:{ intros X. apply E2. rewrite X //. }
      rewrite /expand_one' !list_lookup_total_alt -Nat.div2_div Hx' Hx'' //. } }

  iIntros (??) "[%l'' [%xs'' ((->&%Hlength2)&Hl''&X)]]".
  rewrite !big_sepL_sep.
  iDestruct "X" as "(X1&X2&X3)".

  rewrite big_sepL_pure_1 //.
  iDestruct "X1" as "%Hp2".
  apply rebuild_from_func in Hp2.
  destruct Hp2 as (zs&->&Hzs). rewrite length_fmap in Hlength2.

  iDestruct (big_sepL_to_sepN with "X2") as "X2".
  iDestruct (big_sepL_to_sepN with "X3") as "X3".
  rewrite !length_fmap Hlength2.
  rewrite -(fractional_split_n_times (fun q => l ↦{#q} (VInt <$> xs))%I (Nat.pow 2 n + 1)). 2:lia.
  rewrite -(fractional_split_n_times (fun q => l' ↦{#q} (VInt <$> xs'))%I (Nat.pow 2 n + 1)). 2:lia.
  iExists l'', zs. iFrame. iPureIntro.
  split; first done.
  eauto using technical.
Qed.


Definition scan_span_closed (n:nat) := (Nat.log2_up n+1) * (Nat.log2_up n+1).

Lemma scan_span_closed_nonzero n :
  1 < n ->
  1 + scan_span_closed (Nat.div2 n) + Nat.log2_up (n + 1) + Nat.log2_up (Nat.div2 n) <= scan_span_closed n.
Proof.
  intros.
  rewrite /scan_span_closed.

  assert (Nat.div2 n ≠ 0).
  { apply div2_neq2_0. lia. }

  pose proof (double_div2_le n) as Hle.
  apply Nat.log2_up_le_mono in Hle.
  rewrite Nat.log2_up_double in Hle.
  2:{ remember (Nat.div2 n) as x. lia. }

  assert (Nat.log2_up (n + 1) ≤ Nat.log2_up n + 1) as Hle2.
  { assert (n + 1 ≤ 2 * n) as X by lia.
    apply Nat.log2_up_le_mono in X.
    rewrite Nat.log2_up_double in X; lia. }
  nia.
Qed.

Lemma scan_span_le n :
  scan_span n <= scan_span_closed n.
Proof.
  induction n as [n IH] using (well_founded_induction PeanoNat.Nat.lt_wf_0).
  rewrite scan_span_equation_1.
  case_decide; first lia.
  etrans. 2:apply scan_span_closed_nonzero; last lia.
  assert (Nat.div2 n < n) as Hn.
  { apply Nat.lt_div2. lia. }
  apply IH in Hn. lia.
Qed.

Definition scan_work_closed (n:nat) := 3 * n.

Lemma scan_work_closed_nonzero n :
  n ≠ 0 ->
  1 + parfor.parfor_work (Nat.div2 n) + scan_work_closed (Nat.div2 n) + parfor.parfor_work (n + 1) <= scan_work_closed n.
Proof.
  intros Hn.
  rewrite /parfor.parfor_work /scan_work_closed.
  pose proof (double_div2_le n). lia.
Qed.

Lemma scan_work_le n :
  scan_work n <= scan_work_closed n.
Proof.
  induction n as [n IH] using (well_founded_induction PeanoNat.Nat.lt_wf_0).
  rewrite scan_work_equation_1.
  case_decide; first lia.
  etrans. 2:apply scan_work_closed_nonzero; last lia.
  apply Nat.add_le_mono_r, Nat.add_le_mono_l.
  apply IH. apply Nat.lt_div2. lia.
Qed.

Lemma scan_spec' t (l:loc) (xs:list Z) (n:nat) :
  length xs = Nat.pow 2 n ->
  wcredits (scan_work_closed (length xs)) -∗
  scredits t (scan_span_closed (length xs)) -∗
  l ↦ (VInt <$> xs) -∗
  wp ⊤ t (prefix_sum l)%T
    (fun _ v => ∃ l' xs', ⌜v=VLoc l' /\ scanned xs xs'⌝ ∗ l' ↦  (VInt <$> xs') ∗ l ↦ (VInt <$> xs)).
Proof.
  iIntros (Hpow) "Hw Hs Hl".
  iApply (scan_spec with "[Hw] [Hs] Hl").
  { done. }
  { iApply (wcredits_le with "Hw"). rewrite -Hpow. apply scan_work_le. }
  { iApply (scredits_le with "Hs"). rewrite -Hpow. apply scan_span_le. }
Qed.

End go.
