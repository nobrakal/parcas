From Stdlib Require Import Sorting.Sorting Orders.

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import cancelable_invariants.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.

From parcas.examples Require Import tactics log_utils slice.

(* From https://github.com/MPLLang/mpllib/blob/b0a478b060e20ca715c26dd564a127ac8dcc3a24/lib/github.com/mpllang/mpllib/BinarySearch.sml#L4 *)
(*
fun search cmp s x =
    let
      fun loop lo hi =
        case hi - lo of
          0 => lo
        | n =>
          let
            val mid = lo + n div 2
            val pivot = ArraySlice.sub (s, mid)
          in
            case cmp (x, pivot) of
              LESS    => loop lo mid
            | EQUAL   => mid
            | GREATER => loop (mid+1) hi
          end
    in
      loop 0 (ArraySlice.length s)
    end
 *)

Definition loop_body s x (loop lo hi:string) : expr :=
  let: "n" := hi '- lo in
  if: "n" '≤ 0
  then lo
  else
    let: "mid" := lo '+ ("n" '/ 2) in
    let: "pivot" := slice_load s "mid" in
    if: x '== "pivot"
    then "mid"
    else
      Tick ;;
      if: x '≤ "pivot"
      then loop lo "mid"
      else let: "mid'" := "mid" '+ 1 in loop "mid'" hi.

Definition loop_val s x : val :=
  μ: "loop" "lo" "hi", loop_body s x "loop" "lo" "hi".

Definition binsearch : val :=
  λ: "s" "x",
    let: "loop" := μ: "loop" "lo" "hi", loop_body "s" "x" "loop" "lo" "hi" in
    let: "len" := slice_length "s" in
    "loop" 0 "len".

Section proof.

Context `{interpGS Σ, sliceG Σ}.

Definition current_is_gt (x:Z) (i:nat) (xs:list Z) :=
  i < length xs -> exists y, xs !! i = Some y /\ (x < y)%Z.

Definition prev_is_lt (x:Z) (i:nat) (xs:list Z) :=
  match i with
  | 0 => True
  | S i => exists y, xs !! i = Some y /\ (y < x)%Z end.

Definition valid_result x i xs :=
  xs !! i = Some x \/ ( prev_is_lt x i xs /\ current_is_gt x i xs).

Lemma Zgt_imp_le_bool (a b:Z) :
  (b < a)%Z -> (a <=? b)%Z = false.
Proof.
  intros. apply Z.leb_gt. lia.
Qed.

Lemma pred_is_lt_cons xs mid x y :
  xs !! mid = Some y ->
  (y < x)%Z ->
  prev_is_lt x (mid + 1) xs.
Proof.
  intros ??. rewrite comm_L. simpl. eauto.
Qed.

Local Lemma twox_subx x :
  2*x - x = x.
Proof. lia. Qed.

Definition binsearch_bound n :=
  if (decide (n = 0)) then 0 else S (Nat.log2_up n).

Lemma binsearch_bound_ineq x :
  1 ≤ x ->
  1 + binsearch_bound (Nat.div2 x) ≤ binsearch_bound x.
Proof.
  intros.
  rewrite /binsearch_bound.
  rewrite (@decide_False _ (x=0)). 2:lia.
  case_decide as X.
  { apply div2_eq_0_inv in X. assert (x=1) by lia. subst. compute_done. }
  assert (x ≠ 1).
  { intros ?. subst. apply X. done. }
  etrans.
  2:{ apply le_n_S. apply log2_up_ineq_div2. lia. }
  lia.
Qed.

Lemma binsearch_bound_mono x y:
  x ≤ y ->
  binsearch_bound x ≤ binsearch_bound y.
Proof.
  intros. rewrite /binsearch_bound.
  case_decide. lia. case_decide. lia.
  apply le_n_S, Nat.log2_up_le_mono. lia.
Qed.

Lemma loop_val_spec p xs t (s:loc) (x:Z) (lo hi:nat) :
  lo ≤ hi ≤ length xs ->
  prev_is_lt x lo xs ->
  current_is_gt x hi xs ->
  wcredits (binsearch_bound (hi - lo)) -∗
  scredits t (binsearch_bound (hi - lo)) -∗
  slice p s (VInt <$> xs) -∗
  wp ⊤ t ((loop_val s x) lo hi)%T
    (fun t' v => ⌜t'=t /\ exists (i:nat), v=VInt i /\ lo ≤ i ≤ hi /\ valid_result x i xs⌝ ∗ slice p s (VInt <$> xs)).
Proof.
  iIntros (Hlohi Hlo Hhi) "Hw Hc Hs".
  iLöb as "IH" forall (lo hi Hlohi Hlo Hhi).

  gocall 1.

  iApply wp_let. wp_call_prim. simpl.
  iApply (wp_bind (CtxIf _ _)). wp_call_prim. simpl.
  iApply wp_if.
  destruct_decide (decide (hi - lo ≤ 0)) as E1.
  { rewrite Zle_imp_le_bool. 2:lia. iApply wp_val. iFrame.
    assert (lo=hi) by lia. subst.
    iPureIntro. split; first done. eexists. split; first done.
    split; first lia. right. done. }
  { rewrite Zgt_imp_le_bool. 2:lia.
    iApply wp_let.
    iApply (wp_bind (CtxCallPrim1 _ _)).
    wp_call_prim. wp_call_prim. simpl.
    rewrite -Nat2Z.inj_sub. 2:lia.
    rewrite -Nat2Z.inj_div -Nat2Z.inj_add.
    remember (lo + (hi - lo) `div` 2) as mid.

    assert (mid < hi).
    { subst mid. rewrite {2}(Nat.le_add_sub lo hi) //. 2:lia.
      apply Nat.add_lt_mono_l. apply Nat.Div0.div_lt_upper_bound; lia. }

    assert (is_Some (xs !! mid)) as (y&Hy).
    { apply lookup_lt_is_Some. lia. }

    iApply wp_let.
    iApply (wp_mono with "[Hs]").
    { iApply (slice_load_spec with "Hs"). rewrite length_fmap. lia.
      rewrite Nat2Z.id list_lookup_fmap Hy //. }
    iIntros (??) "((->&->)&Hs)". simpl.

    iApply (wp_bind (CtxIf _ _)). wp_call_prim. simpl.
    iApply wp_if.
    destruct_decide (decide (x=y)).
    { subst y. rewrite bool_decide_eq_true_2 //.
      iApply wp_val. iFrame. iPureIntro. split; first done.
      eexists. split; first done. split; first lia. left. done. }
    rewrite bool_decide_eq_false_2; last naive_solver.

    iApply wp_let.

    iDestruct (wcredits_le with "Hw") as "(W&Hw)".
    { apply binsearch_bound_ineq. lia. }
    iDestruct (scredits_le with "Hc") as "(S&Hc)".
    { apply binsearch_bound_ineq. lia. }

    iApply (wp_mono with "[W S]").
    iApply (wp_tick with "W S").
    iIntros (??) "(->&->)". simpl.

    iApply (wp_bind (CtxIf _ _)). wp_call_prim. simpl.
    iApply wp_if.
    destruct_decide (decide (x ≤ y)%Z) as Hxy.
    { rewrite Zle_imp_le_bool //.
      assert (mid - lo ≤ Nat.div2 (hi - lo)).
      { rewrite Nat.div2_div. lia. }
      iApply (wp_mono with "[-]").
      { iApply ("IH" with "[%][%//][%] [Hw] [Hc] Hs"). lia.
        { intros _. eexists. split; first done. lia. }
        { iApply (wcredits_le with "Hw").
          apply binsearch_bound_mono. lia. }
        { iApply (scredits_le with "Hc").
          apply binsearch_bound_mono. lia. } }
      iIntros (??) "((->&(%i&->&%&%Hrec))&?)". iFrame.
      iPureIntro. naive_solver by lia. }
    { rewrite Zgt_imp_le_bool. 2:lia.
      iApply wp_let. wp_call_prim. simpl.
      rewrite -Nat2Z.inj_add.
      assert (hi - (mid + 1) ≤ Nat.div2 (hi - lo)).
      { rewrite Heqmid -Nat.div2_div.
        assert ((hi - lo) `mod` 2 < 2).
        { by apply Nat.mod_upper_bound. }
        rewrite !Nat.sub_add_distr.
        rewrite {1}(Nat.div_mod_eq (hi-lo) 2) -Nat.div2_div.
        transitivity (2 * Nat.div2 (hi - lo) - Nat.div2 (hi - lo)).
        lia. rewrite twox_subx. reflexivity. }
      iApply (wp_mono with "[-]").
      { iApply ("IH" with "[%][%][%//] [Hw] [Hc] Hs"). lia.
        { eapply pred_is_lt_cons. done. lia. }
      { iApply (wcredits_le with "Hw").
        apply binsearch_bound_mono. lia. }
      { iApply (scredits_le with "Hc").
        apply binsearch_bound_mono. lia. } }
    iIntros (??) "((->&(%i&->&%Hrec))&?)". iFrame.
      iPureIntro. naive_solver by lia. } }
Qed.

Lemma binsearch_spec p xs t (s:loc) (x:Z) :
  wcredits (S (Nat.log2_up (length xs))) -∗
  scredits t (S (Nat.log2_up (length xs))) -∗
  slice p s (VInt <$> xs) -∗
  wp ⊤ t (binsearch s x)%T
    (fun t' v => ⌜t'=t /\ exists (i:nat), v=VInt i /\ i ≤ length xs /\ valid_result x i xs⌝ ∗ slice p s (VInt <$> xs)).
Proof.
  iIntros "Hw Hc Hs".
  gocall 1.

  iApply wp_let. iApply wp_mono. iApply wp_code.
  iIntros (??) "(->&->)". simpl.
  iApply wp_let.
  iApply (wp_mono with "[Hs]").
  iApply (slice_length_spec with "Hs").
  iIntros (??) "((->&->)&Hs)". rewrite length_fmap. simpl.

  iApply (wp_mono with "[-]").
  iApply (loop_val_spec with "[Hw][Hc][$]"). lia.
  { done. }
  { intros ?. exfalso. lia. }
  { iApply (wcredits_le with "Hw"). rewrite /binsearch_bound.
    case_decide. lia. rewrite right_id_L //. }
  { iApply (scredits_le with "Hc"). rewrite /binsearch_bound.
    case_decide. lia. rewrite right_id_L //. }
  iIntros (??) "((->&%)&?)". iFrame. iPureIntro. naive_solver.
Qed.

End proof.
