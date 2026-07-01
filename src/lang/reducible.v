From Stdlib Require Import ssreflect.
From stdpp Require Import base sets fin_sets.
From parcas Require Import syntax semantics.

(******************************************************************************)
(* Reducible at path relation. *)

Inductive reducible : store -> cmap -> graph -> task_tree -> expr -> Prop :=
| RedHead : forall σ G T e σ' G' T' e' c c',
  sched_step σ c G T e σ' c' G' T' e' ->
  reducible σ c G T e
| RedCtx : forall σ c G T e K,
    reducible σ c G T e ->
    reducible σ c G T (fill_item K e)
| RedPar : forall σ c G T1 T2 e1 e2,
    (¬ (is_val e1) ∨ ¬ (is_val e2)) ->
    (¬ is_val e1 -> reducible σ c G T1 e1) ->
    (¬ is_val e2 -> reducible σ c G T2 e2) ->
    reducible σ c G (Node T1 T2) (Par e1 e2).
#[export] Hint Constructors head_step : reducible.

Ltac solve_step := eauto using reducible, step, head_step, sched_step.
Ltac solve_reducible := try eapply RedHead; solve_step.

Lemma reducible_tick σ c G t :
  reducible σ c G (Leaf t) Tick.
Proof. solve_reducible. Qed.

Lemma reducible_if σ c G t (b:bool) e1 e2 :
  reducible σ c G (Leaf t) (If b e1 e2).
Proof. solve_reducible. Qed.

Lemma reducible_let_val σ c G t x (v:val) e :
  reducible σ c G (Leaf t) (Let x v e).
Proof. solve_reducible. Qed.

Lemma reducible_fork σ c G t e1 e2:
  reducible σ c G (Leaf t) (Par e1 e2).
Proof.
  eapply RedHead.
  remember (fresh (dom c)) as t'.
  unshelve apply SchedFork.
  exact (fresh (dom c)).
  exact (fresh ({[fresh (dom c)]} ∪ dom c)).
  4,5:reflexivity.
  { rewrite -Heqt'. intros X.
    assert (t' ∉ ({[t']} ∪ dom c)).
    { rewrite -{1}X. apply is_fresh. }
    set_solver. }
  { rewrite -Heqt'.
    assert (fresh ({[t']} ∪ dom c) ∉ ({[t']} ∪ dom c)) by apply is_fresh.
    set_solver. }
  { apply is_fresh. }
Qed.

Lemma reducible_alloc σ c G t (i:Z) (v:val) :
  (0 < i)%Z ->
  reducible σ c G (Leaf t) (Alloc i v).
Proof.
  intros ?. eapply RedHead.
  eapply SchedHead. apply HeadAlloc; eauto.
  { apply is_fresh. }
Qed.

Lemma reducible_closure c σ G t a b e :
  reducible σ c G (Leaf t) (Code a b e).
Proof. solve_reducible. Qed.

Lemma reducible_call σ G t ts v a b e c:
  ts = Val v ->
  reducible σ c G (Leaf t) (Call (VCode a b e) ts).
Proof. intros. solve_reducible. Qed.

Ltac conclude_reducible := intros; solve_reducible.

Lemma reducible_load σ c G t (bs:list val) (i:Z) (v:val) (l:loc) :
  σ !! l = Some bs ->
  (0 <= i < (Z.of_nat (length bs)))%Z ->
  bs !! (Z.to_nat i) = Some v ->
  reducible σ c G (Leaf t) (Load l i).
Proof. conclude_reducible. Qed.

Lemma reducible_call_prim σ c G t p v1 v2 v :
  eval_call_prim p v1 v2 = Some v ->
  reducible σ c G (Leaf t) (CallPrim p v1 v2).
Proof. conclude_reducible. Qed.

Lemma reducible_store σ c G t (bs:list val) (i:Z) (v:val) (l:loc) :
  σ !! l = Some bs ->
  (0 <= i < (Z.of_nat (length bs)))%Z ->
  reducible σ c G (Leaf t) (Store l i v).
Proof. conclude_reducible. Qed.

Lemma reducible_length σ c G t (bs:list val) (l:loc) :
  σ !! l = Some bs ->
  reducible σ c G (Leaf t) (Length l).
Proof. conclude_reducible. Qed.

Lemma reducible_cas σ c G t (bs:list val) (i:Z) (l:loc) (v1 v1' v2:val) :
  (0 <= i < Z.of_nat (length bs))%Z ->
  σ !! l = Some bs ->
  bs !! (Z.to_nat i) = Some v1' ->
  reducible σ c G (Leaf t) (CAS l i v1 v2).
Proof. conclude_reducible. Qed.

Lemma reducible_no_val σ c G T e :
  reducible σ c G T e ->
  ¬ is_val e.
Proof.
  inversion 1; subst.
  { eauto using sched_step_no_val. }
  { intros ?; elim_ctx.  }
  { compute_done. }
Qed.
