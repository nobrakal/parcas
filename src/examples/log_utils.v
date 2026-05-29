From stdpp Require Import base ssreflect numbers.

Lemma even_modulo x :
  Nat.Even x ->
  x `mod` 2 = 0.
Proof.
  intros Hev. apply Nat.Even_double in Hev.
  rewrite Hev Nat.double_twice.
  rewrite comm_L Nat.Div0.mod_mul //.
Qed.

Lemma odd_modulo x :
  Nat.Odd x ->
  x `mod` 2 = 1.
Proof.
  intros Hodd. apply Nat.Odd_double in Hodd.
  rewrite Hodd Nat.double_twice.
  rewrite comm_L -Nat.add_1_l.
  rewrite Nat.Div0.mod_add. done.
Qed.

Lemma nat_div2_lt_0 n :
  2 ≤ n →
  0 < Nat.div2 n.
Proof.
  intros. rewrite Nat.div2_div. apply Nat.div_str_pos. lia.
Qed.

Lemma log2_up_ineq x :
  Nat.log2_up (x + 1) ≤ S (Nat.log2 x).
Proof.
  induction x as [? IH] using (well_founded_induction PeanoNat.Nat.lt_wf_0).
  destruct_decide (decide (x < 2)).
  { destruct x. compute_done.
    destruct x. compute_done.
    exfalso. lia. }

  pose proof (nat_div2_lt_0 x ltac:(lia)).

  destruct (Nat.Even_or_Odd x) as [Hev|Hodd].
  { apply Nat.Even_double in Hev.
    rewrite Hev Nat.double_twice.
    rewrite Nat.log2_up_succ_double //.
    rewrite Nat.log2_double //. }
  { apply Nat.Odd_double in Hodd.
    rewrite Hodd Nat.double_twice.
    replace (S (2 * Nat.div2 x) + 1) with (2 * (Nat.div2 x + 1)) by lia.
    rewrite Nat.log2_up_double. 2:lia.
    replace (S (2 * Nat.div2 x)) with ((2 * Nat.div2 x) + 1) by lia.
    rewrite Nat.log2_succ_double //.
    rewrite  -Nat.succ_le_mono.
    apply IH. apply Nat.lt_div2_diag_l. lia. }
Qed.

Lemma log2_up_ineq_we_need x :
  2 ≤ x ->
  1 + Nat.log2_up (Nat.div2 x + x `mod` 2) ≤ Nat.log2_up x.
Proof.
  intros.

  pose proof (nat_div2_lt_0 x ltac:(lia)).

  rewrite {3}(Nat.div_mod_eq x 2) -Nat.div2_div.
  destruct (Nat.Even_or_Odd x) as [Hev|Hodd].
  { rewrite !even_modulo // !right_id_L.
    rewrite Nat.log2_up_double //. }
  { rewrite !odd_modulo //.
    rewrite Nat.log2_up_succ_double //.
    simpl. rewrite -Nat.succ_le_mono.
    apply log2_up_ineq. }
Qed.

Lemma log2_up_ineq_div2 x :
  2 ≤ x ->
  1 + Nat.log2_up (Nat.div2 x) ≤ Nat.log2_up x.
Proof.
  intros Hx.
  etrans. 2:by apply log2_up_ineq_we_need.
  apply Nat.add_le_mono_l.
  apply Nat.log2_up_le_mono.
  lia.
Qed.

Lemma div2_eq_0_inv n :
  Nat.div2 n = 0 ->
  n ≤ 1.
Proof.
  intros E.
  destruct_decide (decide (n ≤ 1)). done.
  exfalso.
  pose proof (Nat.div2_le_lower_bound n 1). lia.
Qed.

Lemma div2_neq2_0 x :
  2 ≤ x ->
  Nat.div2 x ≠ 0.
Proof.
  intros. pose proof (nat_div2_lt_0 x ltac:(lia)). lia.
Qed.

Lemma double_div2_le n :
  2 * Nat.div2 n <= n.
Proof.
  rewrite Nat.div2_div. apply Nat.Div0.mul_div_le.
Qed.

Lemma log2_up_ineq_we_need' x :
  2 ≤ x ->
  1 + Nat.log2_up (x - Nat.div2 x) ≤ Nat.log2_up x.
Proof.
  intros Hx.
  replace (x - Nat.div2 x) with (Nat.div2 x + x `mod` 2).
  { apply log2_up_ineq_we_need. lia. }
  pose proof (Nat.div_mod_eq x 2) as Hmod.
  rewrite -Nat.div2_div in Hmod. lia.
Qed.

Lemma pow_div x y :
  x ≠ 0 ->
  y ≠ 0 ->
  Nat.pow x y `div` x = Nat.pow x (y-1).
Proof.
  intros. destruct y; first congruence.
  simpl. rewrite right_id_L.
  rewrite comm_L Nat.div_mul //.
Qed.

Lemma pow_2_even n :
  n ≠ 0 ->
  Nat.Even (Nat.pow 2 n).
Proof.
  intros. destruct n; first done.
  replace (Nat.pow 2 (S n)) with (2 * Nat.pow 2 n) by (simpl; lia).
  apply Nat.Even_mul_l.
  apply Nat.even_spec. done.
Qed.

Lemma nat_div2_pow n :
  n ≠ 0 ->
  Nat.div2 (Nat.pow 2 n) = Nat.pow 2 (n - 1).
Proof.
  intros.
  destruct n; first done.
  rewrite Nat.pow_succ_r'.
  rewrite Nat.div2_even. f_equal. lia.
Qed.

Lemma nat_pow_ge_1 a b :
  Nat.pow a b <= 1 ->
  a <= 1 \/ b = 0.
Proof.
  intros X.
  destruct_decide (decide (a <= 1)); first lia.
  right.
  replace 1 with (Nat.pow a 0) in X by done.
  apply Nat.pow_le_mono_r_iff in X; lia.
Qed.

Lemma orig_minus_div2_lt n :
  2 <= n ->
  n - Nat.div2 n < n.
Proof.
  intros.
  apply Nat.sub_lt.
  { apply Nat.le_div2_diag_l. }
  { apply nat_div2_lt_0. lia. }
Qed.

Lemma orig_minus_div2_eq n :
  n - Nat.div2 n = Nat.div2 n + n `mod` 2.
Proof.
  rewrite {1}(Nat.div2_odd n).
  replace (Nat.b2n (Nat.odd n)) with (n `mod` 2).
  2:{ rewrite -Nat.bit0_odd Nat.bit0_mod //. }
  remember (Nat.div2 n) as d.
  nia.
Qed.

Lemma orig_minus_div2_le_div2 n :
  n - S (Nat.div2 n) <= Nat.div2 n.
Proof.
  intros.
  rewrite {1}(Nat.div2_odd n).
  pose proof (Nat.b2n_le_1 (Nat.odd n)).
  remember (Nat.div2 n) as d.
  lia.
Qed.


Lemma log2_up_ineq_div2_S n :
  1 ≤ n ->
  1 + Nat.log2_up (S (Nat.div2 n)) ≤ Nat.log2_up (S n).
Proof.
  intros.
  pose proof (log2_up_ineq_we_need (S n) ltac:(lia)) as X.
  replace (Nat.div2 (S n) + S n `mod` 2) with (S (Nat.div2 n)) in X; [done|].
  destruct (Nat.Even_or_Odd n) as [Hev|Hodd].
  { rewrite -Nat.Even_div2 //.
    rewrite odd_modulo; first lia.
    by apply Nat.Odd_succ. }
  { rewrite Nat.Odd_div2 //.
    rewrite even_modulo; first lia.
    by apply Nat.Even_succ. }
Qed.
