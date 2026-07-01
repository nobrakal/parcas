Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.Arith.Wf_nat.
Require Import Stdlib.micromega.Lia.
From Equations Require Import Equations.
Import ListNotations.

(* ==================================================================== *)
(* PHASE 1: BASIC LIST DEFINITIONS                                      *)
(* ==================================================================== *)

Fixpoint sum_list (l : list nat) : nat :=
  match l with
  | [] => 0
  | x :: xs => x + sum_list xs
  end.

Fixpoint prod_list (l : list nat) : nat :=
  match l with
  | [] => 1
  | x :: xs => x * prod_list xs
  end.

Fixpoint sum_squares (l : list nat) : nat :=
  match l with
  | [] => 0
  | x :: xs => x * x + sum_squares xs
  end.

Fixpoint sum_log2 (l : list nat) : nat :=
  match l with
  | [] => 0
  | x :: xs => Nat.log2_up x + sum_log2 xs
  end.

(* ==================================================================== *)
(* PHASE 2: THE ROBIN HOOD ALGEBRA (DISCRETE SMOOTHING)                 *)
(* ==================================================================== *)

(* PROOF STRATEGY:
   Moving two distant numbers closer together strictly increases their product.
   Proof: (x+1)*(y-1) = xy + y - x - 1. Since y >= x + 2, this is > xy.
   Solve with `nia`. *)
Lemma robin_hood_product : forall x y,
  x + 2 <= y ->
  x * y < (x + 1) * (y - 1).
Proof.
  intros x y H.
  nia.
Qed.

(* PROOF STRATEGY:
   Moving numbers closer together strictly decreases their sum of squares.
   Proof: (x+1)^2 + (y-1)^2 = x^2 + y^2 + 2x - 2y + 2.
   Since y >= x + 2, 2x - 2y <= -4. The total change is negative.
   Solve with `nia`. *)
Lemma robin_hood_squares : forall x y,
  x + 2 <= y ->
  (x + 1) * (x + 1) + (y - 1) * (y - 1) < x * x + y * y.
Proof.
  intros x y H.
  nia.
Qed.

(* ==================================================================== *)
(* PHASE 3: LIST SMOOTHING AND TERMINATION                              *)
(* ==================================================================== *)

(* ---------- Helper functions for finding min/max ---------- *)

(* Find minimum element in a non-empty list *)
Fixpoint list_min (default : nat) (l : list nat) : nat :=
  match l with
  | [] => default
  | [x] => x
  | x :: xs => Nat.min x (list_min x xs)
  end.

(* Find maximum element in a non-empty list *)
Fixpoint list_max (default : nat) (l : list nat) : nat :=
  match l with
  | [] => default
  | [x] => x
  | x :: xs => Nat.max x (list_max x xs)
  end.

(* Replace the first occurrence of 'old' with 'new' in the list *)
Fixpoint replace_first (old new : nat) (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: xs => if Nat.eqb x old then new :: xs else x :: replace_first old new xs
  end.

(* ---------- The smooth_step function ---------- *)

(* Performs exactly one smoothing step:
   1. Find min and max
   2. If max >= min + 2, replace one occurrence of min with (min+1)
      and one occurrence of max with (max-1)
   3. Otherwise, return the list unchanged *)
Definition smooth_step (l : list nat) : list nat :=
  match l with
  | [] => []
  | h :: t =>
    let mn := list_min h (h :: t) in
    let mx := list_max h (h :: t) in
    if mx <? mn + 2 then l
    else
      let l' := replace_first mn (mn + 1) l in
      replace_first mx (mx - 1) l'
  end.

(* ---------- The is_smoothed predicate ---------- *)

(* A list is smoothed if max - min <= 1 *)
Definition is_smoothed (l : list nat) : bool :=
  match l with
  | [] => true
  | h :: t =>
    let mn := list_min h (h :: t) in
    let mx := list_max h (h :: t) in
    mx <? mn + 2
  end.

(* ---------- Helper lemmas about list_min and list_max ---------- *)

Lemma list_min_In : forall l d,
  l <> [] -> In (list_min d l) l.
Proof.
  intros l d Hne.
  induction l as [|h t IH].
  - contradiction.
  - simpl. destruct t as [|h' t'].
    + left. reflexivity.
    + destruct (Nat.min_dec h (list_min h (h' :: t'))) as [Hmin | Hmin].
      * rewrite Hmin. left. reflexivity.
      * rewrite Hmin. right. apply IH. discriminate.
Qed.

Lemma list_max_In : forall l d,
  l <> [] -> In (list_max d l) l.
Proof.
  intros l d Hne.
  induction l as [|h t IH].
  - contradiction.
  - simpl. destruct t as [|h' t'].
    + left. reflexivity.
    + destruct (Nat.max_dec h (list_max h (h' :: t'))) as [Hmax | Hmax].
      * rewrite Hmax. left. reflexivity.
      * rewrite Hmax. right. apply IH. discriminate.
Qed.

Lemma list_min_le : forall l d x,
  In x l -> list_min d l <= x.
Proof.
  intros l d x Hin.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct t as [|h' t'].
    + destruct Hin as [Heq | Hfalse]; [subst; lia | inversion Hfalse].
    + destruct Hin as [Heq | Hin'].
      * subst. apply Nat.le_min_l.
      * transitivity (list_min h (h' :: t')).
        -- apply Nat.le_min_r.
        -- apply IH. exact Hin'.
Qed.

Lemma list_max_ge : forall l d x,
  In x l -> x <= list_max d l.
Proof.
  intros l d x Hin.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct t as [|h' t'].
    + destruct Hin as [Heq | Hfalse]; [subst; lia | inversion Hfalse].
    + destruct Hin as [Heq | Hin'].
      * subst. apply Nat.le_max_l.
      * transitivity (list_max h (h' :: t')).
        -- apply IH. exact Hin'.
        -- apply Nat.le_max_r.
Qed.

(* ---------- Helper lemmas about replace_first ---------- *)

Lemma replace_first_length : forall old new l,
  length (replace_first old new l) = length l.
Proof.
  intros old new l.
  induction l as [|h t IH].
  - reflexivity.
  - simpl. destruct (Nat.eqb h old); simpl; auto.
Qed.

Lemma In_le_sum_list : forall x l,
  In x l -> x <= sum_list l.
Proof.
  intros x l Hin.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct Hin as [Heq | Hin'].
    + subst. lia.
    + specialize (IH Hin'). lia.
Qed.

Lemma replace_first_sum : forall old new l,
  In old l ->
  sum_list (replace_first old new l) = sum_list l - old + new.
Proof.
  intros old new l Hin.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct (Nat.eqb h old) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. simpl. lia.
    + apply Nat.eqb_neq in Heq.
      destruct Hin as [Hhd | Htl].
      * contradiction.
      * simpl. rewrite IH by assumption.
        assert (old <= sum_list t) by (apply In_le_sum_list; auto).
        lia.
Qed.

Lemma replace_first_preserves_others : forall old new l x,
  In x l -> x <> old -> In x (replace_first old new l).
Proof.
  intros old new l x Hin Hne.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct (Nat.eqb h old) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst.
      destruct Hin as [Hx | Hin'].
      * subst. contradiction.
      * right. exact Hin'.
    + destruct Hin as [Hx | Hin'].
      * left. auto.
      * right. apply IH; auto.
Qed.

(* ---------- Main lemmas about smooth_step ---------- *)

Lemma smooth_preserves_length : forall L, length (smooth_step L) = length L.
Proof.
  intros L.
  destruct L as [|h t].
  - reflexivity.
  - unfold smooth_step.
    destruct (list_max h (h :: t) <? list_min h (h :: t) + 2) eqn:Hcond.
    + reflexivity.
    + rewrite replace_first_length. rewrite replace_first_length. reflexivity.
Qed.

Lemma smooth_preserves_sum : forall L, sum_list (smooth_step L) = sum_list L.
Proof.
  intros L.
  destruct L as [|h t].
  - reflexivity.
  - unfold smooth_step.
    set (mn := list_min h (h :: t)).
    set (mx := list_max h (h :: t)).
    destruct (mx <? mn + 2) eqn:Hcond.
    + reflexivity.
    + apply Nat.ltb_ge in Hcond.
      assert (Hmn_in : In mn (h :: t)) by (apply list_min_In; discriminate).
      assert (Hmx_in : In mx (h :: t)) by (apply list_max_In; discriminate).

      (* After first replacement: mn becomes mn+1 *)
      set (L1 := replace_first mn (mn + 1) (h :: t)).
      assert (Hsum1 : sum_list L1 = sum_list (h :: t) - mn + (mn + 1)).
      { apply replace_first_sum. exact Hmn_in. }

      (* mx is still in L1 (since mx <> mn when mx >= mn + 2) *)
      assert (Hmx_ne_mn : mx <> mn) by lia.
      assert (Hmx_in_L1 : In mx L1).
      { apply replace_first_preserves_others; auto. }

      (* After second replacement: mx becomes mx-1 *)
      assert (Hsum2 : sum_list (replace_first mx (mx - 1) L1) = sum_list L1 - mx + (mx - 1)).
      { apply replace_first_sum. exact Hmx_in_L1. }

      rewrite Hsum2. rewrite Hsum1.
      (* sum - mn + (mn + 1) - mx + (mx - 1) = sum *)
      assert (Hmx_ge : mx >= 2) by lia.
      assert (Hmn_le_sum : mn <= sum_list (h :: t)) by (apply In_le_sum_list; auto).
      assert (Hmx_le_L1 : mx <= sum_list L1).
      { apply In_le_sum_list. exact Hmx_in_L1. }
      lia.
Qed.

(* ---------- is_smoothed specification ---------- *)

Lemma is_smoothed_spec : forall L,
  is_smoothed L = true <-> (forall x y, In x L -> In y L -> x <= y + 1).
Proof.
  intros L. split.
  - (* is_smoothed L = true -> all pairs close *)
    intros Hsmooth x y Hx Hy.
    destruct L as [|h t].
    + inversion Hx.
    + unfold is_smoothed in Hsmooth.
      apply Nat.ltb_lt in Hsmooth.
      set (mn := list_min h (h :: t)) in *.
      set (mx := list_max h (h :: t)) in *.
      (* x <= mx and mn <= y, so x <= mx < mn + 2 <= y + 2, hence x <= y + 1 *)
      assert (Hx_le : x <= mx) by (apply list_max_ge; auto).
      assert (Hy_ge : mn <= y) by (apply list_min_le; auto).
      lia.
  - (* all pairs close -> is_smoothed L = true *)
    intros Hall.
    destruct L as [|h t].
    + reflexivity.
    + unfold is_smoothed.
      apply Nat.ltb_lt.
      set (mn := list_min h (h :: t)).
      set (mx := list_max h (h :: t)).
      assert (Hmn_in : In mn (h :: t)) by (apply list_min_In; discriminate).
      assert (Hmx_in : In mx (h :: t)) by (apply list_max_In; discriminate).
      specialize (Hall mx mn Hmx_in Hmn_in).
      lia.
Qed.

(* ---------- Product increase lemma ---------- *)

(* Helper: if 0 is in the list, the product is 0 *)
Lemma prod_list_zero : forall l,
  In 0 l -> prod_list l = 0.
Proof.
  intros l Hin.
  induction l as [|x xs IH].
  - inversion Hin.
  - simpl. destruct Hin as [Heq | Hin'].
    + subst. lia.
    + rewrite IH by auto. lia.
Qed.

(* Helper: product with one element changed *)
Lemma prod_replace_first : forall old new l,
  In old l -> old > 0 ->
  prod_list (replace_first old new l) * old = prod_list l * new.
Proof.
  intros old new l Hin Hold.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct (Nat.eqb h old) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. simpl. lia.
    + apply Nat.eqb_neq in Heq.
      destruct Hin as [Hx | Hin'].
      * subst. contradiction.
      * simpl.
        (* Goal: (h * prod_list (replace_first old new t)) * old = (h * prod_list t) * new *)
        (* IH: prod_list (replace_first old new t) * old = prod_list t * new *)
        assert (IH' := IH Hin').
        nia.
Qed.

Lemma smooth_increases_prod : forall L, prod_list L <= prod_list (smooth_step L).
Proof.
  intros L.
  destruct L as [|h t].
  - simpl. lia.
  - unfold smooth_step.
    set (mn := list_min h (h :: t)).
    set (mx := list_max h (h :: t)).
    destruct (mx <? mn + 2) eqn:Hcond.
    + lia.
    + apply Nat.ltb_ge in Hcond.
      assert (Hmn_in : In mn (h :: t)) by (apply list_min_In; discriminate).
      assert (Hmx_in : In mx (h :: t)) by (apply list_max_In; discriminate).
      assert (Hmx_ne_mn : mx <> mn) by lia.

      set (L1 := replace_first mn (mn + 1) (h :: t)).

      (* If mn = 0, the product is 0 and stays 0 or increases *)
      destruct (Nat.eq_dec mn 0) as [Hmn0 | Hmn_pos].
      * (* mn = 0: original product is 0 *)
        subst mn.
        assert (Hprod0 : prod_list (h :: t) = 0).
        { apply prod_list_zero. rewrite Hmn0 in Hmn_in. exact Hmn_in. }
        rewrite Hprod0. lia.

      * (* mn > 0: use robin_hood_product *)
        assert (Hmx_in_L1 : In mx L1).
        { apply replace_first_preserves_others; auto. }

        (* Product after first replacement *)
        assert (Hprod1 : prod_list L1 * mn = prod_list (h :: t) * (mn + 1)).
        { apply prod_replace_first; auto. lia. }

        (* mx > 0 since mx >= mn + 2 and mn >= 0 *)
        assert (Hmx_pos : mx > 0) by lia.

        (* Product after second replacement *)
        assert (Hprod2 : prod_list (replace_first mx (mx - 1) L1) * mx = prod_list L1 * (mx - 1)).
        { apply prod_replace_first; auto. }

        (* From robin_hood: mn * mx < (mn + 1) * (mx - 1) *)
        assert (Hrh : mn * mx < (mn + 1) * (mx - 1)).
        { apply robin_hood_product. lia. }

        destruct (Nat.eq_dec (prod_list (h :: t)) 0) as [Hprod_zero | Hprod_nz].
        -- rewrite Hprod_zero. lia.
        -- assert (Hdiv_mn : Nat.divide mn (prod_list (h :: t))).
           { clear -Hmn_in Hmn_pos.
             remember mn as m eqn:Hm.
             clear Hm.
             generalize dependent Hmn_in.
             generalize (h :: t) as l.
             intros l Hin.
             induction l as [|x xs IH].
             - inversion Hin.
             - simpl. destruct Hin as [Heq | Hin'].
               + subst. exists (prod_list xs). lia.
               + destruct (IH Hin') as [k Hk].
                 exists (x * k). lia. }

           destruct Hdiv_mn as [k1 Hk1].

           assert (Hprod_L1 : prod_list L1 = k1 * (mn + 1)).
           { assert (H : prod_list L1 * mn = k1 * mn * (mn + 1)).
             { rewrite Hprod1. rewrite Hk1. lia. }
             nia. }

           assert (Hdiv_mx : Nat.divide mx (prod_list L1)).
           { clear -Hmx_in_L1 Hmx_pos.
             remember mx as m eqn:Hm.
             clear Hm.
             generalize dependent Hmx_in_L1.
             generalize L1 as l.
             intros l Hin.
             induction l as [|x xs IH].
             - inversion Hin.
             - simpl. destruct Hin as [Heq | Hin'].
               + subst. exists (prod_list xs). lia.
               + destruct (IH Hin') as [k Hk].
                 exists (x * k). lia. }

           destruct Hdiv_mx as [k2 Hk2].

           assert (Hprod_result : prod_list (replace_first mx (mx - 1) L1) = k2 * (mx - 1)).
           { assert (H : prod_list (replace_first mx (mx - 1) L1) * mx = k2 * mx * (mx - 1)).
             { rewrite Hprod2. rewrite Hk2. lia. }
             nia. }

           rewrite Hprod_result.
           rewrite Hk1.

           assert (Hk2_eq : k2 * mx = k1 * (mn + 1)).
           { rewrite <- Hk2. rewrite Hprod_L1. lia. }

           destruct (Nat.eq_dec k1 0) as [Hk1_zero | Hk1_nz].
           ++ rewrite Hk1_zero in Hk1. simpl in Hk1. lia.
           ++ assert (Hineq : (mn + 1) * (mx - 1) >= mn * mx) by nia.
              assert (H : k2 * mx * (mx - 1) >= k1 * mn * mx).
              { rewrite Hk2_eq. nia. }
              nia.
Qed.

(* ---------- Sum of squares decrease lemma ---------- *)

Lemma In_le_sum_squares : forall x l,
  In x l -> x * x <= sum_squares l.
Proof.
  intros x l Hin.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct Hin as [Heq | Hin'].
    + subst. lia.
    + specialize (IH Hin'). lia.
Qed.

(* Helper for sum_squares with replacement *)
Lemma sum_squares_replace_first : forall old new l,
  In old l ->
  sum_squares (replace_first old new l) = sum_squares l - old * old + new * new.
Proof.
  intros old new l Hin.
  induction l as [|h t IH].
  - inversion Hin.
  - simpl. destruct (Nat.eqb h old) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. simpl. lia.
    + apply Nat.eqb_neq in Heq.
      destruct Hin as [Hx | Hin'].
      * subst. contradiction.
      * simpl. rewrite IH by auto.
        assert (old * old <= sum_squares t) by (apply In_le_sum_squares; auto).
        lia.
Qed.

Lemma smooth_decreases_squares : forall L,
  is_smoothed L = false ->
  sum_squares (smooth_step L) < sum_squares L.
Proof.
  intros L Hnot_smooth.
  destruct L as [|h t].
  - simpl in Hnot_smooth. discriminate.
  - unfold smooth_step.
    set (mn := list_min h (h :: t)).
    set (mx := list_max h (h :: t)).
    unfold is_smoothed in Hnot_smooth.
    apply Nat.ltb_ge in Hnot_smooth.
    fold mn in Hnot_smooth. fold mx in Hnot_smooth.

    (* mx >= mn + 2 *)
    destruct (mx <? mn + 2) eqn:Hcond.
    + apply Nat.ltb_lt in Hcond. lia.
    + assert (Hmn_in : In mn (h :: t)) by (apply list_min_In; discriminate).
      assert (Hmx_in : In mx (h :: t)) by (apply list_max_In; discriminate).
      assert (Hmx_ne_mn : mx <> mn) by lia.

      set (L1 := replace_first mn (mn + 1) (h :: t)).

      assert (Hmx_in_L1 : In mx L1).
      { apply replace_first_preserves_others; auto. }

      (* Sum of squares after first replacement *)
      assert (Hsq1 : sum_squares L1 = sum_squares (h :: t) - mn * mn + (mn + 1) * (mn + 1)).
      { apply sum_squares_replace_first. exact Hmn_in. }

      (* Sum of squares after second replacement *)
      assert (Hsq2 : sum_squares (replace_first mx (mx - 1) L1) =
                     sum_squares L1 - mx * mx + (mx - 1) * (mx - 1)).
      { apply sum_squares_replace_first. exact Hmx_in_L1. }

      rewrite Hsq2. rewrite Hsq1.

      (* By robin_hood_squares: (mn+1)^2 + (mx-1)^2 < mn^2 + mx^2 *)
      assert (Hrh : (mn + 1) * (mn + 1) + (mx - 1) * (mx - 1) < mn * mn + mx * mx).
      { apply robin_hood_squares. lia. }

      (* Bounds needed for lia *)
      assert (Hmn_sq_bound : mn * mn <= sum_squares (h :: t)).
      { apply In_le_sum_squares. exact Hmn_in. }
      assert (Hmx_sq_bound : mx * mx <= sum_squares L1).
      { apply In_le_sum_squares. exact Hmx_in_L1. }

      lia.
Qed.

(* Now we use `Equations` to repeatedly smooth the list until it terminates.
   The termination measure is strictly the sum of squares! *)
#[local] Obligation Tactic := idtac.
Equations fully_smooth (L : list nat) : list nat by wf (sum_squares L) lt :=
  fully_smooth L :=
    match is_smoothed L as b return (is_smoothed L = b -> list nat) with
    | true => fun _ => L
    | false => fun Heq => fully_smooth (smooth_step L)
    end eq_refl.
Next Obligation.
  intros L rec Heq.
  apply smooth_decreases_squares.
  exact Heq.
Qed.

(* ==================================================================== *)
(* PHASE 4: THE GENERALIZED DISCRETE AM-GM LIST BOUND                   *)
(* ==================================================================== *)

(* PROOF STRATEGY:
   When `fully_smooth` terminates, max and min differ by at most 1.
   Therefore, every element is bounded by (Sum / Length) + 1. *)

Lemma smoothed_min_max_close : forall L x y,
  is_smoothed L = true ->
  In x L -> In y L ->
  x <= y + 1.
Proof.
  intros L x y Hsmooth Hx Hy.
  pose proof (is_smoothed_spec L) as [H _].
  apply H; assumption.
Qed.

Lemma sum_list_ge_min_times_length : forall L min,
  (forall x, In x L -> min <= x) ->
  min * length L <= sum_list L.
Proof.
  intros L min H.
  induction L as [|h t IH].
  - simpl. lia.
  - simpl.
    assert (min <= h) by (apply H; left; auto).
    assert (min * length t <= sum_list t).
    { apply IH. intros x Hx. apply H. right. auto. }
    nia.
Qed.

Lemma smoothed_elements_bounded : forall L M K x,
  length L = K ->
  K > 0 ->
  sum_list L <= M ->
  is_smoothed L = true ->
  In x L ->
  x <= M / K + 1.
Proof.
  intros L M K x Hlen HK Hsum Hsmooth Hin.
  destruct L as [|h t].
  - simpl in Hlen. lia.
  - assert (Hge : forall y, In y (h :: t) -> x - 1 <= y).
    { intros y Hy.
      assert (Hxy: x <= y + 1) by (apply smoothed_min_max_close with (L := h :: t); auto).
      lia. }

    assert (Hbound : (x - 1) * K <= sum_list (h :: t)).
    { rewrite <- Hlen. apply sum_list_ge_min_times_length.
      intros y Hy. apply Hge. auto. }

    assert (sum_list (h :: t) <= M) by auto.
    assert ((x - 1) * K <= M) by lia.

    destruct (Nat.eq_dec x 0).
    + subst. lia.
    + assert (x - 1 <= M / K).
      { apply Nat.div_le_lower_bound; lia. }
      lia.
Qed.

(* Helper: fully_smooth preserves length *)
Lemma fully_smooth_preserves_length : forall L,
  length (fully_smooth L) = length L.
Proof.
  intros L.
  remember (sum_squares L) as n eqn:Hn.
  generalize dependent L.
  induction n as [n IH] using lt_wf_ind.
  intros L Hn.
  rewrite fully_smooth_equation_1.
  destruct (is_smoothed L) eqn:Hsmooth.
  - reflexivity.
  - rewrite IH with (m := sum_squares (smooth_step L)).
    + apply smooth_preserves_length.
    + rewrite Hn. apply smooth_decreases_squares. exact Hsmooth.
    + reflexivity.
Qed.

(* Helper: fully_smooth preserves sum *)
Lemma fully_smooth_preserves_sum : forall L,
  sum_list (fully_smooth L) = sum_list L.
Proof.
  intros L.
  remember (sum_squares L) as n eqn:Hn.
  generalize dependent L.
  induction n as [n IH] using lt_wf_ind.
  intros L Hn.
  rewrite fully_smooth_equation_1.
  destruct (is_smoothed L) eqn:Hsmooth.
  - reflexivity.
  - rewrite IH with (m := sum_squares (smooth_step L)).
    + apply smooth_preserves_sum.
    + rewrite Hn. apply smooth_decreases_squares. exact Hsmooth.
    + reflexivity.
Qed.

(* Helper: fully_smooth increases product (uses smooth_increases_prod iteratively) *)
Lemma fully_smooth_increases_prod : forall L,
  prod_list L <= prod_list (fully_smooth L).
Proof.
  intros L.
  remember (sum_squares L) as n eqn:Hn.
  generalize dependent L.
  induction n as [n IH] using lt_wf_ind.
  intros L Hn.
  rewrite fully_smooth_equation_1.
  destruct (is_smoothed L) eqn:Hsmooth.
  - lia.
  - transitivity (prod_list (smooth_step L)).
    + apply smooth_increases_prod.
    + apply IH with (m := sum_squares (smooth_step L)).
      * rewrite Hn. apply smooth_decreases_squares. exact Hsmooth.
      * reflexivity.
Qed.

(* Helper: the fully smoothed list is actually smoothed *)
Lemma fully_smooth_is_smoothed : forall L,
  is_smoothed (fully_smooth L) = true.
Proof.
  intros L.
  remember (sum_squares L) as n eqn:Hn.
  generalize dependent L.
  induction n as [n IH] using lt_wf_ind.
  intros L Hn.
  rewrite fully_smooth_equation_1.
  destruct (is_smoothed L) eqn:Hsmooth.
  - exact Hsmooth.
  - apply IH with (m := sum_squares (smooth_step L)).
    + rewrite Hn. apply smooth_decreases_squares. exact Hsmooth.
    + reflexivity.
Qed.

(* Helper: product of a list with all elements bounded by B is bounded by B^length *)
Lemma prod_list_bounded : forall L B,
  (forall x, In x L -> x <= B) ->
  prod_list L <= B ^ (length L).
Proof.
  intros L B Hbound.
  induction L as [|h t IH].
  - simpl. lia.
  - simpl.
    assert (Hh : h <= B) by (apply Hbound; left; auto).
    assert (Ht : prod_list t <= B ^ length t).
    { apply IH. intros x Hx. apply Hbound. right. auto. }
    (* Goal: h * prod_list t <= B ^ S (length t) *)
    (* B ^ S n = B * B ^ n *)
    replace (B ^ S (length t)) with (B * B ^ length t) by (simpl; lia).
    apply Nat.mul_le_mono; auto.
Qed.

(* THE CAPSTONE AM-GM LEMMA
   PROOF STRATEGY:
   1. The fully smoothed list has elements all <= M / K + 1.
   2. Therefore, its product is bounded by (M / K + 1)^K.
   3. Since `smooth_increases_prod` guarantees the original list's product
      is <= the smoothed list's product, the theorem holds globally. *)
Lemma am_gm_list : forall (L : list nat) (M K : nat),
  length L = K ->
  K > 0 ->
  sum_list L <= M ->
  prod_list L <= (M / K + 1) ^ K.
Proof.
  intros L M K Hlen HK Hsum.
  (* Step 1: prod_list L <= prod_list (fully_smooth L) *)
  transitivity (prod_list (fully_smooth L)).
  - apply fully_smooth_increases_prod.
  - (* Step 2: bound prod_list (fully_smooth L) *)
    set (L' := fully_smooth L).
    assert (Hlen' : length L' = K).
    { unfold L'. rewrite fully_smooth_preserves_length. auto. }
    assert (Hsum' : sum_list L' <= M).
    { unfold L'. rewrite fully_smooth_preserves_sum. auto. }
    assert (Hsmooth : is_smoothed L' = true).
    { unfold L'. apply fully_smooth_is_smoothed. }

    (* Step 3: all elements of L' are bounded by M/K + 1 *)
    assert (Hbound : forall x, In x L' -> x <= M / K + 1).
    { intros x Hx.
      apply smoothed_elements_bounded with (L := L') (K := K); auto; lia. }

    (* Step 4: product bounded by (M/K + 1)^K *)
    rewrite <- Hlen'.
    apply prod_list_bounded.
    intros x Hx.
    rewrite Hlen'.
    apply Hbound.
    exact Hx.
Qed.

(* ==================================================================== *)
(* PHASE 6: NONZERO VARIANTS                                            *)
(* ==================================================================== *)

(* Variant: multiply only non-zero elements *)
Fixpoint prod_list_nonzero (l : list nat) : nat :=
  match l with
  | [] => 1
  | 0 :: xs => prod_list_nonzero xs
  | x :: xs => x * prod_list_nonzero xs
  end.

(* Helper: prod_list_nonzero is always >= 1 *)
Lemma prod_list_nonzero_pos : forall L, prod_list_nonzero L >= 1.
Proof.
  induction L as [|x xs IH].
  - simpl. lia.
  - simpl. destruct x; [exact IH | lia].
Qed.

(* Helper: count of non-zero elements *)
Fixpoint count_nonzero (l : list nat) : nat :=
  match l with
  | [] => 0
  | 0 :: xs => count_nonzero xs
  | _ :: xs => S (count_nonzero xs)
  end.

(* Variant of log_sum_le_log_prod without the positivity assumption *)
Lemma log_sum_le_log_prod_nonzero : forall (L : list nat),
  sum_log2 L <= Nat.log2_up (prod_list_nonzero L) + length L.
Proof.
  induction L as [|x xs IH].
  - simpl. lia.
  - simpl.
    destruct x as [|x'].
    + (* x = 0: log2_up 0 = 0, skip in product *)
      simpl. lia.
    + (* x = S x' >= 1 *)
      assert (prod_list_nonzero xs >= 1) as Hprod by (apply prod_list_nonzero_pos).
      pose proof (Nat.log2_up_mul_below (S x') (prod_list_nonzero xs) ltac:(lia) ltac:(lia)) as Hmul.
      lia.
Qed.

(* Replace all zeros with ones in a list *)
Fixpoint replace_zeros_with_ones (l : list nat) : list nat :=
  match l with
  | [] => []
  | 0 :: xs => 1 :: replace_zeros_with_ones xs
  | x :: xs => x :: replace_zeros_with_ones xs
  end.

(* Key property: prod_list of replaced list = prod_list_nonzero of original *)
Lemma prod_list_replace_zeros : forall L,
  prod_list (replace_zeros_with_ones L) = prod_list_nonzero L.
Proof.
  induction L as [|x xs IH]; simpl.
  - reflexivity.
  - destruct x; simpl; rewrite IH; lia.
Qed.

(* Length is preserved *)
Lemma length_replace_zeros : forall L,
  length (replace_zeros_with_ones L) = length L.
Proof.
  induction L as [|x xs IH]; simpl.
  - reflexivity.
  - destruct x; simpl; rewrite IH; reflexivity.
Qed.

(* Sum increases by the number of zeros - using addition form to avoid subtraction issues *)
Lemma sum_list_replace_zeros : forall L,
  sum_list (replace_zeros_with_ones L) + count_nonzero L = sum_list L + length L.
Proof.
  induction L as [|x xs IH]; simpl.
  - reflexivity.
  - destruct x; simpl; lia.
Qed.

(* Corollary: sum of replaced list is bounded *)
Lemma sum_list_replace_zeros_bound : forall L,
  sum_list (replace_zeros_with_ones L) <= sum_list L + length L.
Proof.
  intros L.
  pose proof (sum_list_replace_zeros L) as H.
  lia.
Qed.

(* All elements in replaced list are >= 1 *)
Lemma replace_zeros_all_pos : forall L x,
  In x (replace_zeros_with_ones L) -> x >= 1.
Proof.
  induction L as [|h t IH]; intros x Hin.
  - simpl in Hin. contradiction.
  - destruct h as [|h']; simpl in Hin.
    + (* h = 0: list is 1 :: replace_zeros_with_ones t *)
      destruct Hin as [Heq|Hin]; [subst; lia | apply IH; exact Hin].
    + (* h > 0: list is (S h') :: replace_zeros_with_ones t *)
      destruct Hin as [Heq|Hin]; [subst; lia | apply IH; exact Hin].
Qed.

(* Pad a list with n ones *)
Fixpoint pad_ones (l : list nat) (n : nat) : list nat :=
  match n with
  | 0 => l
  | S n' => 1 :: pad_ones l n'
  end.

(* Padding preserves product *)
Lemma prod_list_pad_ones : forall L n,
  prod_list (pad_ones L n) = prod_list L.
Proof.
  intros L n. induction n as [|n' IH]; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

(* Padding adds to length *)
Lemma length_pad_ones : forall L n,
  length (pad_ones L n) = n + length L.
Proof.
  intros L n. induction n as [|n' IH]; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

(* Padding adds to sum *)
Lemma sum_list_pad_ones : forall L n,
  sum_list (pad_ones L n) = n + sum_list L.
Proof.
  intros L n. induction n as [|n' IH]; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

(* All elements in padded list are >= 1 if original elements are >= 1 *)
Lemma pad_ones_all_pos : forall L n x,
  (forall y, In y L -> y >= 1) ->
  In x (pad_ones L n) -> x >= 1.
Proof.
  intros L n x Hall Hin.
  induction n as [|n' IH]; simpl in Hin.
  - apply Hall. exact Hin.
  - destruct Hin as [Heq|Hin].
    + subst. lia.
    + apply IH. exact Hin.
Qed.

(* Generalized version: K can be any value >= length L *)
Lemma am_gm_list_nonzero_general : forall (L : list nat) (M K : nat),
  K >= length L ->
  K > 0 ->
  sum_list L <= M ->
  prod_list_nonzero L <= (M / K + 2) ^ K.
Proof.
  intros L M K HK_ge HK_pos Hsum.
  (* Strategy: replace zeros with ones, then pad with ones to reach length K *)
  set (L' := replace_zeros_with_ones L).
  set (n := length L).
  set (padding := K - n).

  (* Step 1: Create the padded list *)
  set (L'' := pad_ones L' padding).

  (* Step 2: prod_list_nonzero L = prod_list L'' *)
  assert (Hprod_eq : prod_list L'' = prod_list_nonzero L).
  { unfold L'', L'.
    rewrite prod_list_pad_ones.
    apply prod_list_replace_zeros. }
  rewrite <- Hprod_eq.

  (* Step 3: length L'' = K *)
  assert (Hlen'' : length L'' = K).
  { unfold L'', padding, n, L'.
    rewrite length_pad_ones.
    rewrite length_replace_zeros.
    lia. }

  (* Step 4: sum_list L'' <= M + K *)
  assert (Hsum'' : sum_list L'' <= M + K).
  { unfold L'', padding, n, L'.
    rewrite sum_list_pad_ones.
    pose proof (sum_list_replace_zeros_bound L) as Hbound.
    lia. }

  (* Step 5: All elements of L'' are >= 1 *)
  assert (Hall : forall x, In x L'' -> x >= 1).
  { unfold L''. intros x Hin.
    apply pad_ones_all_pos with (L := L') (n := padding); auto.
    unfold L'. apply replace_zeros_all_pos. }

  (* Step 6: Apply am_gm_list to L'' with sum bound M + K *)
  assert (H : prod_list L'' <= ((M + K) / K + 1) ^ K).
  { apply (am_gm_list L'' (M + K) K).
    + exact Hlen''.
    + exact HK_pos.
    + exact Hsum''. }

  (* Step 7: (M + K) / K = M / K + 1 *)
  assert (Hdiv : (M + K) / K = M / K + 1).
  { replace (M + K) with (M + 1 * K) by lia.
    rewrite Nat.div_add; lia. }

  (* Conclude *)
  rewrite Hdiv in H.
  replace (M / K + 1 + 1) with (M / K + 2) in H by lia.
  exact H.
Qed.
