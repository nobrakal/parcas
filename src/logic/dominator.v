From Coq Require Import ssreflect.
From stdpp Require Import base ssreflect gmap fin_sets.

From parcas.utils Require Import graph more_iris more_maps_and_sets.
From parcas.lang Require Import semantics.
From parcas.logic Require Import pureinv.

(* [x] dominates in [g] if, for every reachable vertex [y]
   from [x], if y has a predecessor [y'], then y' is
   reachable from x too *)

Definition dominator (g:graph) (x:timestamp) :=
  forall y' y,
  y ≠ x ->
  reachable g x y ->
  edge g y' y ->
  reachable g x y'.

(* The issue is that [dominator] is not stable on join.
   We hence develop a theory of "Transferable" which:
   + captures precisely the shape of the computation graph
   + is stable on fork and join
   + allows for deducing dominator.

   Intuitively [Transferable g t1 t2] describes the portion of
   graph between t1 and t2, where t1 and t2 are at the same "deepness".
 *)

Definition predecessor_in (g:graph) (t:timestamp) (X:gset timestamp):=
  forall x, (x,t) ∈ g -> x ∈ X.

Definition successor_in (g:graph) (t:timestamp) (X:gset timestamp) :=
  forall x, (t,x) ∈ g -> x ∈ X.

Definition is_fork (g:graph) x y z :=
  edge g x y /\ edge g x z /\
  successor_in g x {[y;z]} /\
  predecessor_in g y {[x]} /\ predecessor_in g z {[x]}.

Definition is_join (g:graph) x y z :=
  edge g x z /\ edge g y z /\
  predecessor_in g z {[x;y]} /\
  successor_in g x {[z]} /\ successor_in g y {[z]}.

Inductive Transferable (g:graph) : timestamp -> timestamp -> Prop :=
| Trefl : forall t,
  Transferable g t t
| Ttrans : forall t1 t2 t3,
  Transferable g t1 t2 -> Transferable g t2 t3 -> Transferable g t1 t3
| Tdiamond : forall t1 t1l t1r t2l t2r t2,
  is_fork g t1 t1l t1r ->
  is_join g t2l t2r t2 ->
  Transferable g t1l t2l -> Transferable g t1r t2r ->
  Transferable g t1 t2.

(******************************************************************************)
(* predecessors, successors *)

Lemma predecessor_mon_fork g x y z t X :
  t ∈ vertices g ->
  y ∉ vertices g ->
  z ∉ vertices g ->
  predecessor_in g t X ->
  predecessor_in (graph_fork g x y z) t X.
Proof.
  rewrite !elem_of_vertices.
  intros ???? u Hu.
  rewrite graph_fork_alt !elem_of_union !elem_of_singleton in Hu.
  destruct Hu as [ | [ | ]].
  { naive_solver. }
  all:exfalso; set_solver.
Qed.

Lemma successor_mon_fork g x y z t X :
  t ∈ sources g ->
  x ∉ sources g ->
  successor_in g t X ->
  successor_in (graph_fork g x y z) t X.
Proof.
  rewrite !elem_of_sources.
  intros ??? u Hu.
  rewrite graph_fork_alt !elem_of_union !elem_of_singleton in Hu.
  destruct Hu as [ | [ | ]].
  { naive_solver. }
  all:exfalso; naive_solver.
Qed.

Lemma predecessor_mon_join g x y z t X :
  t ∈ vertices g ->
  z ∉ vertices g ->
  predecessor_in g t X ->
  predecessor_in (graph_join g x y z) t X.
Proof.
  intros ??? u Hu.
  rewrite graph_join_alt !elem_of_union !elem_of_singleton in Hu.
  destruct Hu as [ | [ | ]].
  { naive_solver. }
  all:exfalso; set_solver.
Qed.

Lemma successor_mon_join g x y z t X :
  t ∈ sources g ->
  x ∉ sources g ->
  y ∉ sources g ->
  successor_in g t X ->
  successor_in (graph_join g x y z) t X.
Proof.
  intros ???? u Hu.
  rewrite graph_join_alt !elem_of_union !elem_of_singleton in Hu.
  destruct Hu as [ | [ | ]].
  { naive_solver. }
  all:exfalso; set_solver.
Qed.

(******************************************************************************)
(* is_fork, is_join *)

Local Ltac prove_edge_mon H :=
  eapply edge_mon; [apply H | done].

Local Ltac prove_succ_mon H :=
  apply H; try done; rewrite elem_of_sources; eauto.

Local Ltac prove_pred_mon H :=
  apply H; try done; rewrite elem_of_vertices; eauto.

Lemma is_fork_mon_fork (g:graph) x y z t1 t2 t3 :
  x ∉ sources g -> y ∉ vertices g -> z ∉ vertices g ->
  is_fork g t1 t2 t3 ->
  is_fork (graph_fork g x y z) t1 t2 t3.
Proof.
  intros ??? (?&?&?&?&?).
  split_and !.
  all: first [prove_edge_mon graph_fork_incl | prove_succ_mon successor_mon_fork | prove_pred_mon predecessor_mon_fork].
Qed.

Lemma is_join_mon_fork (g:graph) x y z t1 t2 t3 :
  x ∉ sources g -> y ∉ vertices g -> z ∉ vertices g ->
  is_join g t1 t2 t3 ->
  is_join (graph_fork g x y z) t1 t2 t3.
Proof.
  intros ??? (?&?&?&?&?).
  split_and !.
  all: first [prove_edge_mon graph_fork_incl | prove_succ_mon successor_mon_fork | prove_pred_mon predecessor_mon_fork].
Qed.

Lemma is_fork_mon_join (g:graph) x y z t1 t2 t3 :
  x ∉ sources g -> y ∉ sources g -> z ∉ vertices g ->
  is_fork g t1 t2 t3 ->
  is_fork (graph_join g x y z) t1 t2 t3.
Proof.
  intros ??? (?&?&?&?&?).
  split_and !.
  all: first [ prove_edge_mon graph_join_incl |prove_succ_mon successor_mon_join | prove_pred_mon predecessor_mon_join].
Qed.

Lemma is_join_mon_join (g:graph) x y z t1 t2 t3 :
  x ∉ sources g -> y ∉ sources g -> z ∉ vertices g ->
  is_join g t1 t2 t3 ->
  is_join (graph_join g x y z) t1 t2 t3.
Proof.
  intros ??? (?&?&?&?&?).
  split_and !.
  all: first [prove_edge_mon graph_join_incl | prove_succ_mon successor_mon_join | prove_pred_mon predecessor_mon_join].
Qed.

Lemma is_fork_fork G t0 t1 t2 :
  t0 ∉ sources G -> t1 ∉ vertices G -> t2 ∉ vertices G ->
  is_fork (graph_fork G t0 t1 t2) t0 t1 t2.
Proof.
  intros X1 X2 X3.
  rewrite graph_fork_alt. split_and !. 1,2:set_solver.
  { intros t'. rewrite elem_of_union. intros [ | ]; last set_solver.
    exfalso. assert (t0 ∈ sources G); last set_solver.
    apply elem_of_sources. eauto. }
  { intros t'. rewrite elem_of_union. intros [ | ]; last set_solver.
    exfalso. apply X2. apply elem_of_vertices. eauto. }
  { intros t'. rewrite elem_of_union. intros [ | ]; last set_solver.
    exfalso. apply X3. apply elem_of_vertices. eauto. }
Qed.

Lemma is_join_join G t1 t2 t3 :
  t1 ∉ sources G -> t2 ∉ sources G -> t3 ∉ vertices G ->
  is_join (graph_join G t1 t2 t3) t1 t2 t3.
Proof.
  intros X1 X2 X3.
  rewrite graph_join_alt. split_and !. 1,2:set_solver.
  { intros t'. rewrite elem_of_union. intros [ | ]; last set_solver.
    exfalso. apply X3. apply elem_of_vertices. eauto. }
  { intros t'. rewrite elem_of_union. intros [ | ]; last set_solver.
    exfalso. apply X1. apply elem_of_sources. eauto. }
  { intros t'. rewrite elem_of_union. intros [ | ]; last set_solver.
    exfalso. apply X2. apply elem_of_sources. eauto. }
Qed.

(******************************************************************************)
(* dominator stuff *)

Lemma Transferable_reachable g t1 t2 :
  Transferable g t1 t2 ->
  reachable g t1 t2.
Proof.
  induction 1 as [ | | ?????? (?&_) (?&_) ].
  { apply rtc_refl. }
  { by eapply rtc_transitive. }
  { eapply rtc_l. done. eapply rtc_r. done. done. }
Qed.

Lemma Transferable_inv_reachable g t1 t2 t :
  Transferable g t1 t2 ->
  reachable g t1 t ->
  reachable g t t2 \/ (t ≠ t2 /\ reachable g t2 t).
Proof.
  intros Hpad Hreach.
  revert t Hreach.
  induction Hpad as [ | | t1 t1l t1r t2l t2r t2 (?&?&Hmax&?&?) (?&?&Hpredl&Hsuccl&Hsuccr)];
    intros t' Hreach.
  { destruct_decide (decide (t=t')); subst.
    { left. apply rtc_refl. }
    { eauto. } }
  { edestruct IHHpad1 as [ | (?&?)]. done.
    { left. eapply rtc_transitive. done. by apply Transferable_reachable. }
    { eauto. } }
  { inversion Hreach; subst.
    { left.
      apply rtc_l with (y:=t1l). done.
      apply rtc_r with (y:=t2l). by apply Transferable_reachable. done. }
    { specialize (Hmax _ H5). rewrite elem_of_union !elem_of_singleton in Hmax.
      destruct Hmax; subst.
      { edestruct IHHpad1 as [ | (?&Hr)]. done.
        { left. eapply rtc_r. done. done. }
        { destruct_decide (decide (t'=t2)).
          { subst. left. apply rtc_refl. }
          inversion Hr. congruence. subst.
          (* We know precisely the succ of t2l with [successor_in] *)
          assert (y=t2); last naive_solver.
          { apply Hsuccl in H9. set_solver. } } }
      { edestruct IHHpad2 as [ | (?&Hr)]. done.
        { left. eapply rtc_r. done. done. }
        { destruct_decide (decide (t'=t2)).
          { subst. left. apply rtc_refl. }
          inversion Hr. congruence. subst.
          assert (y=t2); last naive_solver.
          { apply Hsuccr in H9. set_solver. } } } } }
Qed.

Lemma build_true_loop (g:graph) x y :
  x ≠ y ->
  reachable g x y ->
  reachable g y x ->
  loop g x.
Proof.
  intros ? Hr1 Hr2. inversion Hr1. congruence. subst.
  eexists. split; first done. eapply rtc_transitive. done. done.
Qed.

Lemma Transferable_in_between g t1 t2 y y' :
  has_no_loop g ->
  Transferable g t1 t2 ->
  reachable g t1 y ->
  reachable g y t2 ->
  edge g y' y ->
  y ≠ t1 ->
  reachable g t1 y'.
Proof.
  intros Hloop Hpad Hrin Hrout Hedge Hneq.
  induction Hpad as [ | | t1 t1l t1r t2l t2r t2 (?&?&Hmax&Hpredl&Hpredr) (?&?&Hpred&Hsuccl&Hsuccr)].
  { exfalso. apply (Hloop y). eauto using build_true_loop. }
  { edestruct Transferable_inv_reachable as [ | (?&?)].
    apply Hpad1. done.
    { eauto. }
    { apply rtc_transitive with (y:=t2).
      { by eapply Transferable_reachable. }
      { by apply IHHpad2. } } }
  { inversion Hrin; subst.
    { congruence. }
    destruct_decide (decide (y' = t2l \/ y' = t2r)) as Hy'.
    { destruct Hy'; subst.
      all:eapply rtc_l; only 2,4:by apply Transferable_reachable. all:done. }

    specialize (Hmax _ H3). rewrite elem_of_union !elem_of_singleton in Hmax.
    destruct Hmax; subst.
    { destruct_decide (decide (y=t1l)); subst.
      { assert (y'=t1).
        { apply Hpredl in Hedge. set_solver. }
        subst. apply rtc_refl. }
      edestruct Transferable_inv_reachable as [ | (?&Hr)].
      apply Hpad1. done.
      { eapply rtc_l. apply H. by eapply IHHpad1. }
      { (* there is a cycle on t2*)
        exfalso. inversion Hr; subst. congruence.
        assert (y0=t2); subst.
        { apply Hsuccl in H7. set_solver. }
        apply (Hloop y). eapply build_true_loop. 2,3:done.
        intros ->. apply Hpred in Hedge. set_solver. } }
    { destruct_decide (decide (y=t1r)); subst.
      { assert (y'=t1).
        { apply Hpredr in Hedge. set_solver. }
        subst. apply rtc_refl. }
      edestruct Transferable_inv_reachable as [ | (?&Hr)].
      apply Hpad2. done.
      { eapply rtc_l. apply H0. by eapply IHHpad2. }
      { (* there is a cycle on t2*)
        exfalso. inversion Hr; subst. congruence.
        assert (y0=t2); subst.
        { apply Hsuccr in H7. set_solver. }
        apply (Hloop y). eapply build_true_loop. 2,3:done.
        intros ->. apply Hpred in Hedge. set_solver. } } }
Qed.

Lemma Transferable_dominator g t1 t2 :
  has_no_loop g ->
  t2 ∉ sources g ->
  Transferable g t1 t2 ->
  dominator g t1.
Proof.
  intros Hloop Hsources Hpad.
  intros y' y Hneq Hreach Hedge.
  edestruct Transferable_inv_reachable as [ Hreach' | (?&Hr) ]; eauto.
  { eauto using Transferable_in_between. }
  { exfalso. inversion Hr; subst. congruence.
    apply Hsources. apply elem_of_sources. eauto. }
Qed.

