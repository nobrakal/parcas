From Stdlib Require Import Sorting.Sorting Orders.
From Equations Require Import Equations Signature.

From iris.proofmode Require Import proofmode.

From parcas.lang Require Import notations.
From parcas.logic Require Import wp.

From parcas.examples Require Import slice log_utils merge_seq merge merge_work_bound.

(* Closed form for merge_span: O(g + log n * log m) *)
Definition merge_span_closed (g n m : nat) : nat :=
  g + (S (Nat.log2_up m) + 1) * (Nat.log2_up (S n) + 1).

Lemma merge_span_closed_le_mono g n1 n2 m1 m2 :
  n1 ≤ n2 ->
  m1 ≤ m2 ->
  merge_span_closed g n1 m1 ≤ merge_span_closed g n2 m2.
Proof.
  intros Hn Hm.
  apply Nat.log2_up_le_mono in Hm.
  apply le_n_S, Nat.log2_up_le_mono in Hn.
  rewrite /merge_span_closed. nia.
Qed.

Lemma merge_span_closed_spec g n m :
  merge_span g n m ≤ merge_span_closed g n m.
Proof.
  unfold merge_span_closed.
  funelim (merge_span g n m). clear Heqcall.
  rename H into Hl. rename H0 into Hr.
  case_decide. lia.
  case_decide.
  { (* n = 0 case *)
    subst. simpl.
    pose proof (Nat.log2_up_le_mono m (S m) ltac:(lia)).
    lia. }

  assert (max_under (λ p, merge_span g (Nat.div2 n) p `max` merge_span g (n - S (Nat.div2 n)) (m - p)) m <= merge_span_closed g (Nat.div2 n) m) as Hmax.
  { apply max_under_le. unfold merge_span_closed.
    intros. apply Nat.max_lub.
    { etrans. apply Hl. 1,2:lia.
      pose proof (Nat.log2_up_le_mono p m ltac:(lia)) as Hlogm.
      nia. }
    { etrans. apply Hr. 1,2:lia.
      pose proof (Nat.log2_up_le_mono (m - p) m ltac:(lia)).
      apply Nat.add_le_mono_l. apply Nat.mul_le_mono. lia.
      apply Nat.add_le_mono_r.
      apply Nat.log2_up_le_mono.
      apply le_n_S. apply orig_minus_div2_le_div2. } }
  clear Hl Hr.

  etrans.
  { apply Nat.add_le_mono_l. apply Hmax. }
  clear Hmax.

  rewrite /merge_span_closed.
  pose proof (log2_up_ineq_div2_S n ltac:(lia)) as Hdiv.
  pose proof (Nat.log2_up_le_mono m (S m) ltac:(lia)).
  nia.
Qed.

Definition merge_span_super_closed (g n m : nat) : nat :=
  g + 4 * (Nat.log2_up m + 1) * (Nat.log2_up n + 1).

Lemma merge_span_super_closed_spec g n m :
  merge_span_closed g n m <= merge_span_super_closed g n m.
Proof.
  rewrite /merge_span_closed /merge_span_super_closed.
  apply Nat.add_le_mono_l.
  assert (Nat.log2_up (S n) <= Nat.log2_up n + 1) as Hn.
  { destruct n as [|n'].
    { change (Nat.log2_up 1) with 0. lia. }
    etrans. apply (Nat.log2_up_le_mono _ (2 * S n')); first lia.
    rewrite Nat.log2_up_double; lia. }
  nia.
Qed.

Definition merge_work_closed (n m : nat) : nat := 11 * (n+m).

Lemma merge_work_closed_spec g n m :
  merge_work g n m ≤ merge_work_closed n m.
Proof.
  etrans. apply merge_work_is_linear.
  rewrite /merge_work_closed. lia.
Qed.

Lemma merge_spec' `{interpGS Σ, sliceG Σ, parcopy.parcopyG Σ} t0 p1 s1 xs1 p2 s2 xs2 (g:nat) :
  xs1 ≠ [] \/ xs2 ≠ [] ->
  Sorted Z.le xs1 ->
  Sorted Z.le xs2 ->
  wcredits (merge_work_closed (length xs1) (length xs2)) -∗
  scredits t0 (merge_span_super_closed g (length xs1) (length xs2)) -∗
  slice p1 s1 (VInt <$> xs1) -∗
  slice p2 s2 (VInt <$> xs2) -∗
  wp ⊤ t0 (merge g s1 s2)%T (fun _ v => ∃ p3 l, ⌜v=VLoc l⌝ ∗ slice p1 s1 (VInt <$> xs1) ∗ slice p2 s2 (VInt <$> xs2) ∗ slice p3 l (VInt <$> ZSort.merge xs1 xs2) ).
Proof.
  iIntros (???) "X1 X2 X3 X4".
  iApply (merge_spec with "[X1] [X2] X3 X4").
  1-3:done.
  { iApply (wcredits_le with "X1"). apply merge_work_closed_spec. }
  { iApply (scredits_le with "X2").
    etrans. apply merge_span_closed_spec. apply merge_span_super_closed_spec. }
Qed.
