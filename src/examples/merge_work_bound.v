Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

From Equations Require Import Equations.
From stdpp Require Import base decidable list.

From parcas.examples Require Import parfor log_utils merge am_gm_list weighted_log_sum.

(* ==================================================================== *)
(* PHASE 1: THE COST TREE ABSTRACTION                                   *)
(* ==================================================================== *)

(* We define a tree structure that captures exactly how the parallel merge
   algorithm splits its inputs. *)


Inductive BinTree : Type :=
  | Leaf : nat -> BinTree
  | Node : BinTree -> BinTree -> BinTree.

Fixpoint sum_leaves (T : BinTree) : nat :=
  match T with
  | Leaf m => m
  | Node l r => sum_leaves l + sum_leaves r
  end.

Fixpoint count_nodes (T : BinTree) : nat :=
  match T with
  | Leaf _ => 0
  | Node l r => count_nodes l + count_nodes r + 1
  end.

(* ==================================================================== *)
(* PHASE 2: EXTRACTING THE LEVELS INTO LISTS                            *)
(* ==================================================================== *)

(* Extracts the 'm' values of internal nodes at depth 'd' *)
Fixpoint level_internal_m (T : BinTree) (d : nat) : list nat :=
  match T, d with
  | Leaf _, _ => []
  | Node L R, 0 => [sum_leaves L + sum_leaves R]
  | Node L R, S d' => level_internal_m L d' ++ level_internal_m R d'
  end.

(* ==================================================================== *)
(* PHASE 3: GLOBAL LIST BOUNDS (THE DETAILED JENSEN'S BOUND)            *)
(* ==================================================================== *)

(* --------------------------------------------------------------------
   STEP 3.1: Structural Bounds on the Tree Levels
   -------------------------------------------------------------------- *)

Lemma sum_list_app : forall l1 l2,
  sum_list (l1 ++ l2) = sum_list l1 + sum_list l2.
Proof.
  induction l1 as [|x xs IH]; intros l2; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

(* PROOF STRATEGY: Standard structural induction on the BinTree. *)
Lemma level_internal_sum_bounded T d :
  sum_list (level_internal_m T d) <= sum_leaves T.
Proof.
  revert d. induction T as [m | L IHL R IHR]; intros d.
  - (* CLeaf case *)
    simpl. lia.
  - (* CNode case *)
    destruct d as [|d'].
    + (* d = 0 *)
      simpl. lia.
    + (* d = S d' *)
      simpl.
      rewrite sum_list_app.
      specialize (IHL d'). specialize (IHR d').
      lia.
Qed.

(* PROOF STRATEGY: Induction on T and d. Maximum nodes at depth d is 2^d. *)
Lemma level_internal_length_bounded T d:
  length (level_internal_m T d) <= 2^d.
Proof.
  revert d.
  induction T as [m' | L IHL R IHR]; intros d.
  - (* CLeaf case *)
    simpl. destruct d; simpl; lia.
  - (* CNode case *)
    destruct d as [|d'].
    + (* d = 0 *)
      simpl. lia.
    + (* d = S d' *)
      simpl.
      rewrite length_app.
      specialize (IHL d'). specialize (IHR d').
      simpl. lia.
Qed.

(* --------------------------------------------------------------------
   STEP 3.2: Jensen's Bound for a Level
   -------------------------------------------------------------------- *)

(* Simple helper: log2(A^K) <= K * log2(A) *)
Lemma log_pow_bound : forall a k,
  Nat.log2_up (a ^ k) <= k * Nat.log2_up a.
Proof.
  intros a k.
  destruct a as [|a'].
  { destruct k; simpl; reflexivity || apply Nat.le_0_l. }
  destruct k as [|k'].
  { simpl. reflexivity. }
  pose proof (Nat.log2_log2_up_spec (S a') ltac:(lia)) as [_ Ha].
  assert (S a' ^ S k' <= (2 ^ Nat.log2_up (S a')) ^ S k') as Hpow.
  { apply Nat.pow_le_mono_l. lia. }
  apply Nat.log2_up_le_pow2.
  { pose proof (Nat.pow_nonzero (S a') (S k')). lia. }
  rewrite Nat.pow_mul_r.
  transitivity ((2 ^ Nat.log2_up (S a')) ^ S k'); [exact Hpow|].
  rewrite <- Nat.pow_mul_r.
  rewrite (Nat.mul_comm (Nat.log2_up (S a')) (S k')).
  rewrite Nat.pow_mul_r.
  reflexivity.
Qed.


Lemma list_jensen_bound_general_no_pos : forall (L : list nat) (M K : nat),
  length L <= K ->
  sum_list L <= M ->
  sum_log2 L <= K * Nat.log2_up (M / K + 2) + K.
Proof.
  intros L M K Hlen Hsum.
  destruct K as [|K'].
  - (* K = 0: L must be empty *)
    assert (length L = 0) by lia.
    destruct L; [simpl; lia | simpl in H; lia].
  - (* K = S K' > 0 *)
    (* Step 1: sum_log2 L <= log2_up(prod_list_nonzero L) + length L *)
    assert (H1 : sum_log2 L <= Nat.log2_up (prod_list_nonzero L) + length L).
    { apply log_sum_le_log_prod_nonzero. }
    (* Step 2: prod_list_nonzero L <= (M / K + 2) ^ K using am_gm_list_nonzero_general *)
    assert (H2 : prod_list_nonzero L <= (M / S K' + 2) ^ S K').
    { apply am_gm_list_nonzero_general; lia. }
    (* Step 3: log2_up is monotonic *)
    assert (H3 : Nat.log2_up (prod_list_nonzero L) <= Nat.log2_up ((M / S K' + 2) ^ S K')).
    { apply Nat.log2_up_le_mono. exact H2. }
    (* Step 4: log2_up(a^k) <= k * log2_up(a) *)
    assert (H4 : Nat.log2_up ((M / S K' + 2) ^ S K') <= S K' * Nat.log2_up (M / S K' + 2)).
    { apply log_pow_bound. }
    (* Combine *)
    lia.
Qed.


(* ==================================================================== *)
(* PHASE 4: SUMMING THE LEVELS                                          *)
(* ==================================================================== *)

Fixpoint tree_log_cost (max_depth : nat) (T:BinTree) : nat :=
  match max_depth with
  | 0 => 0
  | S d' => sum_log2 (level_internal_m T d') + tree_log_cost d' T
  end.

(* PROOF STRATEGY:
   Direct application of `list_jensen_bound_general_no_pos`. Use `level_internal_length_bounded`
   and `level_internal_sum_bounded` to satisfy the hypotheses.
   Note: We use +2 instead of +1 because:
   1. length (level_internal_m T d) <= 2^d (inequality, not equality)
   2. Elements could be 0 (no positivity guarantee) *)
Lemma level_cost_bound (T:BinTree) d:
  sum_log2 (level_internal_m T d) <= 2^d * Nat.log2_up (sum_leaves T / 2^d + 2) + 2^d.
Proof.
  apply list_jensen_bound_general_no_pos.
  - apply level_internal_length_bounded.
  - apply level_internal_sum_bounded.
Qed.

Lemma level_cost_bound_alt : forall T d,
  sum_log2 (level_internal_m T d) <= 2^d * Nat.log2_up (sum_leaves T / 2^d + 1) + 2^d + 2^d.
Proof.
  intros T d.
  (* Use level_cost_bound and show the +2 version implies this *)
  pose proof (level_cost_bound T d) as H.
  (* We need: 2^d * log2_up(m/2^d + 2) + 2^d <= 2^d * log2_up(m/2^d + 1) + 2*2^d *)
  (* i.e., log2_up(m/2^d + 2) <= log2_up(m/2^d + 1) + 1 *)
  set (q := sum_leaves T / 2^d) in *.
  (* Key: q + 2 <= 2 * (q + 1), so log2_up(q+2) <= log2_up(2*(q+1)) = 1 + log2_up(q+1) *)
  assert (Hkey : Nat.log2_up (q + 2) <= Nat.log2_up (q + 1) + 1).
  { (* q + 2 <= 2 * (q + 1) = 2*q + 2 for q >= 0 *)
    assert (q + 2 <= 2 * (q + 1)) as Hle by lia.
    transitivity (Nat.log2_up (2 * (q + 1))).
    - apply Nat.log2_up_le_mono. exact Hle.
    - (* log2_up(2 * n) = 1 + log2_up(n) for n >= 1 *)
      destruct (q + 1) as [|n'] eqn:Hq1.
      + (* q + 1 = 0, impossible since q >= 0 *) lia.
      + (* q + 1 = S n' >= 1 *)
        rewrite Nat.log2_up_double; lia. }
  nia.
Qed.

(* Helper: 2^log2_up(n+1) <= 2*n + 1 *)
Lemma pow2_log2_up_bound : forall n,
  2 ^ Nat.log2_up (n + 1) <= 2 * n + 1.
Proof.
  intros n.
  destruct n.
  - simpl. lia.
  - (* n >= 1: 2^log2_up(n+2) <= 2*(n+1) + 1 = 2n + 3 *)
    pose proof (Nat.log2_up_spec (S n + 1) ltac:(lia)) as [Hlo Hhi].
    (* Hlo: 2 ^ (log2_up(S n + 1) - 1) < S n + 1 *)
    (* So: 2 * 2^(log2_up - 1) < 2*(S n + 1) = 2*n + 4 *)
    (* And: 2^log2_up = 2 * 2^(log2_up - 1) when log2_up > 0 *)
    destruct (Nat.log2_up (S n + 1)) eqn:Hlog.
    + simpl in Hhi. lia.
    + (* log2_up = S n0, so 2^(S n0) = 2 * 2^n0 *)
      (* Hlo: 2^n0 < S n + 1 = n + 2 *)
      simpl in Hlo.
      replace (n0 - 0) with n0 in Hlo by lia.
      (* Now Hlo: 2^n0 < n + 2, so 2^n0 <= n + 1 *)
      (* Goal: 2 * 2^n0 <= 2*n + 3 *)
      simpl. nia.
Qed.


Fixpoint tree_sum_terms m d :=
  match d with
     | 0 => 0
     | S d' => 2^d' * Nat.log2_up (m / 2^d' + 1) + 2 * 2^d' + tree_sum_terms m d'
  end.

(* Corollary using level_cost_bound_alt *)
Lemma tree_log_cost_sum_bound : forall T D,
  tree_log_cost D T <= tree_sum_terms (sum_leaves T) D.
Proof.
  intros T D.
  revert T.
  induction D as [|D' IH]; intros T.
  - simpl. lia.
  - simpl.
    pose proof (level_cost_bound_alt T D') as Hlevel.
    specialize (IH T). lia.
Qed.

(* Split the sum into log terms and geometric terms *)
Lemma sum_split : forall m D,
  tree_sum_terms m D = weighted_log_sum.sum_terms m D + 2 * (2^D - 1).
Proof.
  intros m D.
  induction D as [|D' IH].
  - simpl. lia.
  - simpl. rewrite IH. lia.
Qed.

(* Main theorem with explicit bound *)
Lemma total_tree_log_cost_bounded : forall T,
  tree_log_cost (Nat.log2_up (count_nodes T + 1)) T <= 2 * (sum_leaves T) + 8 * count_nodes T.
Proof.
  intros T.
  set (D := Nat.log2_up (count_nodes T + 1)).

  (* Step 1: Bound using tree_log_cost_sum_bound *)
  pose proof (tree_log_cost_sum_bound T D) as Hbound.

  (* Step 2: Split the sum *)
  rewrite sum_split in Hbound.

  (* Step 3: Bound the log sum *)
  pose proof (weighted_log_sum_linear_bound (sum_leaves T) D) as Hlog.

  (* Step 4: Use pow2_log2_up_bound *)
  pose proof (pow2_log2_up_bound (count_nodes T)) as Hpow.
  fold D in Hpow.

  (* Step 5: Combine *)
  lia.
Qed.


(* ==================================================================== *)
(* PHASE 5: TYING IT BACK TO THE ALGORITHM                              *)
(* ==================================================================== *)

(* Helper: We can always construct a CostTree with arbitrary n and m *)
Lemma costTree_exists n m : exists T, count_nodes T = n /\ sum_leaves T = m.
Proof.
  induction n as [|n' IH].
  - exists(Leaf m). split; done.
  - destruct IH as (T&X1&X2).
    exists (Node T (Leaf 0)). split; simpl; lia.
Qed.

(* Helper: sum_log2 distributes over append *)
Lemma sum_log2_app : forall l1 l2,
  sum_log2 (l1 ++ l2) = sum_log2 l1 + sum_log2 l2.
Proof.
  induction l1 as [|x xs IH]; intros l2; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

(* Key lemma: tree_log_cost of CNode decomposes into children's costs + root contribution *)
Lemma tree_log_cost_cnode : forall d TL TR,
  d >= 1 ->
  tree_log_cost d (Node TL TR) =
    Nat.log2_up (sum_leaves TL + sum_leaves TR) + tree_log_cost (d - 1) TL + tree_log_cost (d - 1) TR.
Proof.
  induction d as [|d' IH]; intros TL TR Hd.
  - lia.
  - destruct d' as [|d''].
    + (* d = 1 *)
      simpl. lia.
    + (* d = S (S d'') *)
      simpl.
      rewrite sum_log2_app.
      specialize (IH TL TR ltac:(lia)).
      simpl in IH.
      replace (d'' - 0) with d'' in IH by lia.
      lia.
Qed.

(* tree_log_cost is monotonic in depth *)
Lemma tree_log_cost_mono : forall d1 d2 T,
  d1 <= d2 ->
  tree_log_cost d1 T <= tree_log_cost d2 T.
Proof.
  intros d1 d2 T Hle.
  revert T.
  induction Hle.
  - reflexivity.
  - intros T.
    simpl.
    specialize (IHHle T).
    lia.
Qed.

Lemma max_under_max_pt f m :
  ∃ n, n <= m ∧ max_under f m = f n.
Proof.
  induction m.
  - exists 0; auto.
  - simpl.
    destruct (Nat.max_dec (f (S m)) (max_under f m)).
    * exists (S m); eauto.
    * edestruct IHm as (n&?&?). exists n; split; auto; lia.
Qed.

Lemma merge_work_to_tree : forall g n m,
  exists T, count_nodes T = n /\ sum_leaves T = m /\
    merge_work g n m <= 3 * n + m + tree_log_cost (Nat.log2_up (n + 1)) T.
Proof.
  (* The proof requires careful handling of the Equations-generated function.
     We use well-founded induction on n directly. *)
  intros g n m.
  revert m.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0).
  intros m.
  rewrite merge_work_equation_1.
  destruct (decide (n + m <= g)) as [Hgrain|Hgrain].
  { destruct (costTree_exists n m) as (T&X1&X2).
    exists T; split_and !; simpl; lia. }
  destruct (decide (n = 0)) as [Hn0|Hn0].
  { (* Case: n = 0 *)
    subst.
    exists (Leaf m).
    unfold parfor_work.
    simpl. lia. }
  edestruct (max_under_max_pt (λ p : nat, merge_work g (Nat.div2 n) p + merge_work g (n - S (Nat.div2 n)) (m - p)) m)
    as (p&Hprange&Hpeq).
  assert (Nat.div2 n < n) as HltL by (apply Nat.lt_div2; lia).
  assert (n - S (Nat.div2 n) < n) as HltR.
  { apply Nat.sub_lt.
    - apply Nat.le_succ_l. apply Nat.lt_div2. lia.
    - apply Nat.lt_0_succ. }
  pose proof (IH (Nat.div2 n) HltL p) as [TL (X1L&X2L&X3L)].
  pose proof (IH (n - S (Nat.div2 n)) HltR (m - p)) as [TR (X1R&X2R&X3R)].
  (* The key type equations *)
  assert (Nat.div2 n + (n - S (Nat.div2 n)) + 1 = n) as HnEq.
  { pose proof (Nat.div2_decr n n ltac:(lia)). lia. }
  assert (p + (m - p) = m) as HmEq by lia.

  exists (Node TL TR).
  split_and !.
  1,2:simpl; lia.

  rewrite Hpeq.
  rewrite X3L.
  rewrite X3R.
  rewrite tree_log_cost_cnode; last first.
  {
    unfold ge.
    transitivity (Nat.log2_up 2).
    { rewrite Nat.log2_up_2; lia. }
    apply Nat.log2_up_le_mono. lia.
  }

  unfold binsearch_work.
  replace (p + (m - p)) with m by lia.
  replace (Nat.log2_up (Nat.div2 n + 1)) with (Nat.log2_up (n / 2 + 1)); last first.
  { rewrite Nat.div2_div. auto. }
  rewrite log2_up_half.

  assert (Hle_half : n - S (Nat.div2 n) <= n/2).
  { rewrite orig_minus_div2_le_div2. rewrite Nat.div2_div. lia. }
  assert (Hle_half_log2: Nat.log2_up (n - S (Nat.div2 n) + 1) <= Nat.log2_up (n/2 + 1)).
  { apply Nat.log2_up_le_mono. lia. }
  transitivity (1 + S (Nat.log2_up m) +
                  (3 * Nat.div2 n + p + tree_log_cost (Nat.log2_up (n + 1) - 1) TL +
                     (3 * (n - S (Nat.div2 n)) + (m - p) + tree_log_cost (Nat.log2_up (n/2 + 1)) TR))).
  { specialize (tree_log_cost_mono _ _ TR Hle_half_log2).
    { intros. lia. }
  }

  clear IH Hpeq X3L X3R.

  rewrite log2_up_half.
  remember (tree_log_cost (Nat.log2_up (n + 1) - 1) TL) as CTL.
  remember (tree_log_cost (Nat.log2_up (n + 1) - 1) TR) as CTR.
  replace (sum_leaves TL + sum_leaves TR) with m by lia. lia.
Qed.

Theorem merge_work_is_linear : forall g n m,
  merge_work g n m <= 11 * n + 3 * m.
Proof.
  intros.
  destruct (merge_work_to_tree g n m) as (T&X1&X2&X3).
  pose proof (total_tree_log_cost_bounded T) as Htotal.
  rewrite X1, X2 in Htotal.
  lia.
Qed.
