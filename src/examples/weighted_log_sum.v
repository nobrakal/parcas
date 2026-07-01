(** * Weighted Log Sum Linear Bound *)
(** This file outlines the proof that the sum of weighted bit-lengths
    of right-shifted values of m is linearly bounded by 2m + 2(2^D - 1). *)
From stdpp Require Import base ssreflect.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Arith.
From Stdlib Require Import Nat.
From Stdlib Require Import Lia.

From parcas.examples Require Import log_utils.

Instance add_le_mono : Proper (le ++> le ++> le) plus.
Proof.
  (* You'll need to prove that if n1 <= n2 and m1 <= m2, then n1 + m1 <= n2 + m2 *)
  unfold Proper, respectful; intros.
  lia. (* or manual induction *)
Qed.


(* ================================================================= *)
(** ** 1. Core Definitions *)
(* ================================================================= *)

(** We extract the recursive summation from the anonymous fixpoint
    to make induction straightforward. *)
Fixpoint sum_terms (m D : nat) : nat :=
  match D with
  | 0 => 0
  | S d' => 2^d' * Nat.log2_up (m / 2^d' + 1) + sum_terms m d'
  end.

(* ================================================================= *)
(** ** 2. Helper Lemmas *)
(* ================================================================= *)

(** ** Lemma 1: Exponential Bound *)
(** A standard mathematical fact: x <= 2^x for all natural numbers. *)
Lemma exp_bound : forall x, x <= 2^x.
Proof.
  induction x as [| x' IH].
  - (* Base case: 0 <= 1 *)
    simpl. lia.
  - (* Inductive step: S x' <= 2 * 2^x' *)
    simpl. cut (1 <= 2 ^ x'); try lia.
    destruct x'; try auto.
    apply Nat.lt_le_incl.
    apply Nat.pow_gt_1; auto.
Qed.

Lemma log2_step : forall y, 2 <= y -> Nat.log2 y = S (Nat.log2 (y / 2)).
Proof.
  intros y Hy.

  (* Step 1: Decompose y into quotient and remainder *)
  assert (H_two : 2 <> 0) by lia.
  pose proof (Nat.div_mod y 2 H_two) as H_decomp.

  (* Step 2: Establish that the remainder is either 0 or 1 *)
  assert (H_mod : y mod 2 = 0 \/ y mod 2 = 1).
  {
    pose proof (Nat.mod_upper_bound y 2 H_two).
    lia.
  }

  (* Step 3: Establish that y / 2 > 0 (required by both log2 lemmas) *)
  assert (H_pos : 0 < y / 2) by nia.

  (* Step 4: Branch on whether y is even or odd *)
  destruct H_mod as [H_even | H_odd].

  - (* Case 1: y is Even (y mod 2 = 0) *)
    rewrite H_even in H_decomp.
    rewrite Nat.add_0_r in H_decomp.

    (* Replaces the 'y' on the left side of our goal with '2 * (y / 2)' *)
    rewrite {1}H_decomp.

    (* Now it matches the even lemma perfectly *)
    apply Nat.log2_double.
    exact H_pos.

  - (* Case 2: y is Odd (y mod 2 = 1) *)
    rewrite H_odd in H_decomp.

    (* Replaces the 'y' on the left side of our goal with '2 * (y / 2) + 1' *)
    rewrite {1}H_decomp.

    (* Now it matches the odd lemma perfectly! *)
    apply Nat.log2_succ_double.
    exact H_pos.
Qed.


(** ** Helper: The Halving Lemma **)
(** This isolates the core logic: halving an integer and adding 1
    strictly reduces its log2_up by 1. *)
Lemma log2_up_half : forall x,
  Nat.log2_up (x / 2 + 1) = Nat.log2_up (x + 1) - 1.
Proof.
  intros x.
  (* We manually handle the edge cases where x is too small for log2 rules *)
  destruct x as [| x']. { reflexivity. } (* Case x = 0 *)
  destruct x' as [| x'']. { reflexivity. } (* Case x = 1 *)
  assert (0 < S (S x'') / 2 ).
  { replace (S (S x'')) with (x'' + 1 * 2) by lia.
    rewrite Nat.div_add; auto. lia. }

  (* For x >= 2, we can rely on definitional properties.
     By definition in Coq, for any Y >= 1, Nat.log2_up (Y + 1) = S (Nat.log2 Y).
     Since x >= 2, both x and (x / 2) are >= 1. *)
  assert (Nat.log2_up (S (S x'') / 2 + 1) = (S (Nat.log2 (S (S x'') / 2)))) as ->.
  {
    rewrite Nat.log2_up_eqn; last first.
    { lia. }
    assert ((Nat.pred (S (S x'') / 2 + 1) = S (S x'') / 2)) as ->.
    { rewrite Nat.add_comm //=.  }
    auto.
  }
  assert (Nat.log2_up (S (S x'') + 1) = (S (Nat.log2 (S (S x''))))) as ->.
  {
    rewrite Nat.log2_up_eqn; last by lia.
    simpl. do 2 f_equal; lia.
  }

  (* This is a standard property of the base-2 logarithm for any x >= 2. *)
  assert (H_log2_step : Nat.log2 (S (S x'')) = S (Nat.log2 (S (S x'') / 2))).
  { rewrite log2_step; lia. }
  lia.
Qed.

(** ** Main Lemma: Bit-Length Shifting **)
(** Dividing m by 2^i strictly reduces its bit-length by i, bounded at 0. *)
Lemma log2_shift : forall m i,
  Nat.log2_up (m / 2^i + 1) = Nat.log2_up (m + 1) - i.
Proof.
  intros m i.

  (* We proceed by induction on i, entirely avoiding induction on m *)
  induction i as [| i' IHi].

  - (* Base case: i = 0 *)
    simpl (2^0).
    rewrite Nat.div_1_r.
    lia. (* Nat subtraction: X - 0 = X *)

  - (* Inductive step: S i' *)
    (* Coq evaluates 2^(S i') as 2 * 2^i'.
       We commute this to 2^i' * 2 for division purposes. *)
    assert (H_pow: 2 ^ S i' = 2^i' * 2).
    { simpl. ring. }
    rewrite H_pow.

    (* Apply the universal division rule: m / (A * B) = (m / A) / B *)
    (* We use a quick assert to prove the denominator is non-zero *)
    assert (H_nonzero: 2^i' <> 0 /\ 2 <> 0).
    { split.
      * apply Nat.pow_nonzero; auto.
      * lia.
    }
    rewrite -Nat.Div0.div_div.

    (* Now our expression is: Nat.log2_up ((m / 2^i') / 2 + 1).
       We can apply our halving helper lemma! *)
    rewrite log2_up_half.

    (* Substitute using our Inductive Hypothesis *)
    rewrite IHi.

    (* The remaining goal is just natural number subtraction:
       (A - i') - 1 = A - S i'.
       'lia' handles this boundary logic perfectly. *)
    lia.
Qed.

Lemma sum_terms_exact_add : forall m D,
  let B := Nat.log2_up (m + 1) in
  sum_terms m D + B + 2 =
    if decide (D <= B)
    then (B - D + 2) * 2^D
    else 2^(B + 1).
Proof.
  intros m D.
  revert m.
  induction D.
  - intros m B. simpl. lia.
  - intros m B.
    simpl sum_terms.
    rewrite log2_shift.

    destruct (decide (S D <= B)).
    * rewrite /B.
      rewrite -Nat.add_assoc.
      rewrite -Nat.add_assoc.
      rewrite (Nat.add_assoc (sum_terms m D)).
      rewrite IHD.
      rewrite decide_True; last first.
      { rewrite /B in l. lia. }
      rewrite /B in l.
      clear B.
      remember (Nat.log2_up (m + 1)) as B.
      simpl.
      remember (2 ^ D) as P.
      (* 2. Clean up the messy addition on the far right *)
      replace (P + (P + 0)) with (2 * P) by lia.
      nia.
    * simpl.
      rewrite -Nat.add_assoc.
      rewrite -Nat.add_assoc.
      rewrite (Nat.add_assoc (sum_terms m D)).
      rewrite IHD.
      destruct (decide (D = B)).
      { rewrite decide_True; last by lia.
        subst.
        rewrite /B.
        rewrite Nat.sub_diag Nat.mul_0_r.
        ring_simplify.
        rewrite -Nat.pow_succ_r'.
        f_equal. lia.
      }
      rewrite decide_False; last by lia.
      assert (Nat.log2_up (m + 1) - D = 0) as ->.
      { lia. }
      rewrite Nat.mul_0_r.
      rewrite /B.
      lia.
Qed.

Lemma sum_terms_exact : forall m D,
  let B := Nat.log2_up (m + 1) in
  sum_terms m D =
    if decide (D <= B)
    then (B - D + 2) * 2^D - B - 2
    else 2^(B + 1) - B - 2.
Proof.
  intros.
  specialize (sum_terms_exact_add m D). simpl.
  intros.
  rewrite /B.
  destruct (decide (D <= _)); lia.
Qed.


(* ================================================================= *)
(** ** 3. Main Theorem *)
(* ================================================================= *)

(** ** The Linear Bound *)
(** The original lemma stated with the extracted function. *)
Lemma weighted_log_sum_linear_bound : forall m D,
  sum_terms m D <= 2 * m + 2 * (2^D - 1).
Proof.
  intros m D.

  (* Step 1: Replace the summation with its exact algebraic form *)
  pose proof (sum_terms_exact m D) as Hexact.
  set (B := Nat.log2_up (m + 1)) in *.
  rewrite Hexact.

  (* Step 2: Establish the relationship between m and its bit-length B *)
  (* Because B = ceil(log2(m+1)), we know 2^(B-1) <= m, implying 2^B <= 2m + 1. *)
  assert (H_B_bound : 2^B <= 2 * m + 1).
  {
    (* Step 1: Separate the m = 0 edge case because log2_up_spec requires m+1 > 1 *)
    destruct m as [| m'].
    - (* Case: m = 0 *)
      (* B evaluates to log2_up(1) which is 0. 2^0 <= 2(0) + 1 is trivial. *)
      simpl. lia.

    - (* Case: m > 0 (so m = S m') *)
      (* Now m + 1 > 1, perfectly satisfying the specification. *)
      assert (H_gt1 : 1 < S m' + 1) by lia.

      (* Nat.log2_up_spec returns a conjunction of the lower and upper bounds.
         We only need the lower bound: 2^(B-1) < m+1 *)
      pose proof (Nat.log2_up_spec (S m' + 1) H_gt1) as [H_lower _].

      rewrite /B.

      (* Step 2: Destruct B to evaluate the (B - 1) from the specification *)
      destruct (Nat.log2_up (S m' + 1)) as [| B'].
      + (* Subcase: B = 0 *)
        (* 2^0 <= 2*m + 1 is trivially true for all m *)
        simpl. lia.

      + (* Subcase: B = S B' *)
        (* Since B = S B', (B - 1) simplifies exactly to B'.
           H_lower becomes: 2^B' < S m' + 1 (which means 2^B' <= S m').
           Our goal becomes: 2 * 2^B' <= 2 * S m' + 1.
           'lia' easily scales the inequality by 2 to close the goal! *)
        simpl in H_lower.
        rewrite Nat.pow_succ_r'.
        nia.
  }


  (* Step 3: Branch based on D <= B *)
  simpl in Hexact. rewrite -/B in Hexact.
  destruct (decide (D <= B)) eqn:Hcases.

  - (* Case 1: D <= B (Few terms) *)
    (* Goal: (B - D + 2) * 2^D - B - 2 <= 2 * m + 2 * (2^D - 1) *)

    (* Apply the exp_bound lemma to show (B - D) * 2^D <= 2^B *)
    pose proof (exp_bound (B - D)) as Hexp.

    assert (H_pow : 2^B = 2^(B - D) * 2^D).
    {
      (* Rewrite B as (B - D) + D, which is safe since D <= B *)
      replace B with ((B - D) + D) at 1 by lia.
      apply Nat.pow_add_r.
    }

    (* 2. Expose this multiplication inside your upper bound hypothesis *)
    rewrite H_pow in H_B_bound.

    (* 3. Move the math into integers (Z) so Coq doesn't panic about the
       natural number subtractions (- B - 2) and (- 1) in your goal. *)
    zify.

    (* 4. nia can now successfully chain the multiplications and inequalities:
       It knows (B - D) <= 2^(B-D), so multiplying both by 2^D gives
       (B - D)*2^D <= 2^(B-D)*2^D. And it knows that is <= 2*m + 1. *)
    nia.
  - (* 1. Extract the strict inequality since we are in the 'False' branch of D <= B *)
    assert (H_gt : B < D) by lia.

    (* 2. Teach Coq the relationship between 2^(B+1) and 2^D.
       Since B < D, we know D = (B + 1) + k for some k >= 0. *)
    assert (H_pow_le : 2^(B + 1) <= 2 * 2^D).
    {
      (* Rewrite D to explicitly expose the (B + 1) base *)
      replace D with (B + 1 + (D - (B + 1))) by lia.

      (* Split the exponent: 2^(B+1+k) = 2^(B+1) * 2^k *)
      rewrite Nat.pow_add_r.

      (* Prove that the 2^k multiplier is non-zero (meaning >= 1 in nat) *)
      assert (H_nonzero : 2^(D - (B + 1)) <> 0) by (apply Nat.pow_nonzero; lia).

      (* nia can now deduce that X * 1 <= X * Y since Y >= 1 *)
      assert (B + 1 + (D - (B + 1)) = D) as ->.
      { lia.  }
      rewrite -Nat.pow_add_r.
      rewrite -Nat.pow_succ_r'.
      apply Nat.pow_le_mono_r_iff; lia.
    }
    nia.
Qed.
