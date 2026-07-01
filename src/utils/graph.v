From Stdlib.ssr Require Import ssreflect.
From stdpp Require Import base ssreflect sets gmap fin_sets.

From parcas Require Import gset_fixpoint.

Section Graph.

Context `{Countable K}.

(* We encode a graph as the set of its edges. *)
Definition graph := (gset (K*K)).

Implicit Type G : graph.
Implicit Type x y : K.

Definition vertices G : gset K := set_fold (fun '(x,y) acc => {[x;y]} ∪ acc) ∅ G.

Definition edge G x y := (x,y) ∈ G.

Lemma edge_mon G G' x y :
  G ⊆ G' ->
  edge G x y ->
  edge G' x y.
Proof. set_solver. Qed.

Definition reachable G x y := rtc (edge G) x y.

Lemma edge_reachable G x y :
  edge G x y -> reachable G x y.
Proof. apply rtc_once. Qed.

Global Instance reachable_pre_order G : PreOrder (reachable G).
Proof. apply rtc_po. Qed.

Lemma reachable_mon G G' x y :
  G ⊆ G' ->
  reachable G x y ->
  reachable G' x y.
Proof.
  intros ?. rewrite /reachable. revert x.
  apply rtc_ind_l.
  { apply rtc_refl. }
  { intros ? z ? ? ?.
    apply rtc_l with z; eauto using edge_mon. }
Qed.

(* ------------------------------------------------------------------------ *)
(* [graph_upd] *)

Definition edges (x:K) (X:gset K) : gset (K*K) := set_map (fun y => (x,y)) X.

Definition graph_upd G x (X:gset K) := (edges x X) ∪ G.

Lemma elem_of_edges x y X :
  y ∈ X <-> (x, y) ∈ edges x X.
Proof. set_solver. Qed.

Lemma edge_graph_upd G X x y :
  y ∈ X ∨ edge G x y ->
  edge (graph_upd G x X) x y.
Proof.
  rewrite /edge /graph_upd.
  rewrite elem_of_union. intros [|]; eauto. left. by apply elem_of_edges.
Qed.

Lemma graph_upd_incl G t S :
  G ⊆ (graph_upd G t S).
Proof. set_solver. Qed.

(* ------------------------------------------------------------------------ *)
(* [vertices] *)

Lemma elem_of_vertices x (g:graph) :
  x ∈ vertices g <-> exists y, ((x,y) ∈ g \/ (y,x) ∈ g).
Proof.
  apply set_fold_ind_L with (P := fun f g => x ∈ f  <-> exists y, ((x,y) ∈ g \/ (y,x) ∈ g)).
  set_solver.
  intros (?,?). set_solver.
Qed.

Lemma vertices_singleton (x:(K*K)) :
  vertices {[x]} = {[x.1;x.2]}.
Proof.
  rewrite /vertices set_fold_singleton. destruct x as (?&?); set_solver.
Qed.

Lemma vertices_union (g1 g2:graph) :
  vertices (g1 ∪ g2) = vertices g1 ∪ vertices g2.
Proof.
  revert g2. induction g1 using set_ind_L; intros g2.
  { rewrite /vertices set_fold_empty !left_id_L //. }
  replace ({[x]} ∪ X ∪ g2) with (X ∪ ({[x]} ∪ g2)) by set_solver.
  rewrite (union_comm_L _  X).
  rewrite !IHg1. rewrite -union_assoc_L. f_equal.
  destruct_decide (decide (x ∈ g2)).
  { replace ({[x]} ∪ g2) with g2 by set_solver.
    rewrite vertices_singleton.
    assert ({[x.1; x.2]} ⊆ vertices g2); last by set_solver.
    intros l Hl. apply elem_of_vertices.
    rewrite elem_of_union !elem_of_singleton in Hl. destruct x as (?,?). set_solver. }
  rewrite {1}/vertices /set_fold. simpl.
  rewrite (foldr_permutation _ _ _ _ (x::elements g2)).
  { simpl. rewrite vertices_singleton. destruct x as (?,?). set_solver. }
  { intros. destruct a1 as (?,?),a2 as (?,?); set_solver. }
  { by apply elements_union_singleton. }
Qed.

Lemma reachable_no_self_in_vertices (g:graph) x y :
  x ≠ y ->
  reachable g x y ->
  x ∈ vertices g /\ y ∈ vertices g.
Proof.
  induction 2; first congruence.
  split.
  { apply elem_of_vertices. eauto. }
  destruct_decide (decide (y=z)).
  { subst. apply elem_of_vertices. eauto. }
  { naive_solver. }
Qed.

Lemma vertices_mono (g1 g2:graph) :
  g1 ⊆ g2 ->
  vertices g1 ⊆ vertices g2.
Proof. intros X. intros x. rewrite !elem_of_vertices. set_solver. Qed.

(* ------------------------------------------------------------------------ *)
(* [reachables] *)

Definition onereach (g:gset (K*K)) (x:K) : gset K :=
  set_fold (fun (y:K*K) a => if decide (x=y.1) then {[y.2]} ∪ a else a) ∅ g.

Lemma elem_of_onereach g x y :
  y ∈ onereach g x <-> (x,y) ∈ g.
Proof.
  apply (set_fold_ind_L (fun X g => y ∈ X <-> (x,y) ∈ g)).
  { set_solver. }
  { intros (?&?) ? ? ? IH.
    case_decide; set_solver. }
Qed.

Definition unions (X:gset (gset K)) : gset K :=
  set_fold (fun (x a:gset K) => x ∪ a) ∅ X.

Lemma elem_of_unions X x :
  x ∈ unions X <-> exists X0, X0 ∈ X /\ x ∈ X0.
Proof.
  apply (set_fold_ind_L (fun A X => x ∈ A <-> exists X0, X0 ∈ X /\ x ∈ X0)).
  { set_solver. }
  { intros ???? IH.
    destruct_decide (decide (x ∈ x0)); set_solver. }
Qed.

Definition onereachs (g:gset (K*K)) (x:gset K) : gset K :=
  unions (set_map (onereach g) x).

Lemma elem_of_onereachs g X y :
  y ∈ onereachs g X <-> exists x, x ∈ X /\ y ∈ onereach g x.
Proof.
  rewrite /onereachs elem_of_unions.
  split.
  { intros (x&H1&H2).
    apply elem_of_map_1 in H1.
    naive_solver. }
  { intros (?&?&?).
    exists (onereach g x). split; last done.
    apply elem_of_map_2. done. }
Qed.

Lemma onereachs_included g X :
  onereachs g X ⊆ vertices g.
Proof.
  intros x.
  rewrite elem_of_onereachs.
  intros (x0&?&Hx0).
  apply elem_of_onereach in Hx0.
  apply elem_of_vertices. eauto.
Qed.

Definition reachables g x : gset K :=
  gset_fixpoint
    (fun X => X ∪ onereachs g X)        (* iterated function *)
    {[x]}                (* starting set *)
    ({[x]} ∪ vertices g) (* bound *).

Lemma succ_reachable g x0 x y :
  edge g x y ->
  x ∈ reachables g x0 ->
  y ∈ reachables g x0.
Proof.
  intros xy Hx.
  unfold reachables.
  erewrite <- (gset_fixpoint_limit _ _ _).
  { rewrite elem_of_union. right.
    apply elem_of_onereachs. exists x. split; first done.
    apply elem_of_onereach. done. }
  { set_solver. }
  { set_solver. }
  { intros. pose proof onereachs_included. set_solver. }
Qed.

Lemma rtc_succ_reachable g x0 x y :
  reachable g x y ->
  x ∈ reachables g x0 ->
  y ∈ reachables g x0.
Proof.
  intros T Hl.
  eapply (rtc_ind_r (fun x => x ∈ reachables g x0)); eauto.
  intros; eapply succ_reachable; eauto.
Qed.

Lemma reachables_init g x :
  x ∈ reachables g x.
Proof.
  apply elem_of_subseteq_singleton.
  apply gset_fixpoint_init. set_solver.
Qed.

Lemma elem_of_reachables1 g x y :
  reachable g x y ->
  y ∈ reachables g x.
Proof.
  intros. eapply rtc_succ_reachable. done.
  apply reachables_init.
Qed.

Lemma elem_of_reachables2 g x y :
  y ∈ reachables g x ->
  reachable g x y.
Proof.
  eapply gset_fixpoint_ind.
  { set_solver. }
  { set_solver. }
  { intros. pose proof onereachs_included. set_solver. }
  { intros ?. rewrite elem_of_singleton. intros ->. apply rtc_refl. }
  { clear y. intros X IH y Hy.
    apply elem_of_union in Hy. destruct Hy as [Hy | Hy]. eauto.
    apply elem_of_onereachs in Hy. destruct Hy as (z&Hz1&Hz2).
    apply IH in Hz1. apply elem_of_onereach in Hz2.
    by eapply rtc_r. }
Qed.

Lemma elem_of_reachables g x y :
  y ∈ reachables g x <-> reachable g x y.
Proof. split; eauto using elem_of_reachables1,elem_of_reachables2. Qed.

Lemma reachables_subseteq_vertices (g:graph) t :
  reachables g t ⊆ vertices g ∪ {[t]}.
Proof.
  intros x. rewrite elem_of_reachables. intros Hx.
  destruct_decide (decide (x=t)); subst.
  { set_solver. }
  apply reachable_no_self_in_vertices in Hx. set_solver. done.
Qed.

(* ------------------------------------------------------------------------ *)
(* [sources] *)

Definition sources (g:graph) : gset K :=
  set_fold (fun (x:K*K) a => {[x.1]} ∪ a) ∅ g.

Lemma elem_of_sources x g :
  x ∈ sources g <-> exists y, (x,y) ∈ g.
Proof.
  apply (set_fold_ind_L (fun X g => x ∈ X <-> ∃ y, (x, y) ∈ g)).
  { set_solver. }
  { intros (y,?) ? ? ? IH. set_solver. }
Qed.

Lemma sources_union g1 g2 :
  sources (g1 ∪ g2) = sources g1 ∪ sources g2.
Proof.
  apply set_eq. intros x. rewrite elem_of_union !elem_of_sources. set_solver.
Qed.

Lemma sources_singleton (x1 x2:K) :
  sources {[(x1,x2)]} = {[x1]}.
Proof.
  rewrite /sources set_fold_singleton. set_solver.
Qed.

Lemma sources_empty : sources ∅ = ∅.
Proof. done. Qed.

Lemma sources_are_vertices g :
  sources g ⊆ vertices g.
Proof.
  intros x. rewrite elem_of_sources elem_of_vertices. naive_solver.
Qed.

Lemma sources_mon (g1 g2:graph) :
  g1 ⊆ g2 ->
  sources g1 ⊆ sources g2.
Proof.
  intros Hincl x. rewrite !elem_of_sources. set_solver.
Qed.

(* ------------------------------------------------------------------------ *)
(* [targets] *)

Definition targets (g:graph) : gset K :=
  set_fold (fun (x:(K*K)) a => {[x.2]} ∪ a) ∅ g.

Lemma elem_of_targets x g :
  x ∈ targets g <-> exists y, (y,x) ∈ g.
Proof.
  apply (set_fold_ind_L (fun X g => x ∈ X <-> ∃ y, (y,x) ∈ g)).
  { set_solver. }
  { intros (y,?) ? ? ? IH. set_solver. }
Qed.

Lemma targets_union g1 g2 :
  targets (g1 ∪ g2) = targets g1 ∪ targets g2.
Proof.
  apply set_eq. intros x. rewrite elem_of_union !elem_of_targets. set_solver.
Qed.

Lemma targets_singleton (x1 x2:K) :
  targets {[(x1,x2)]} = {[x2]}.
Proof.
  rewrite /targets set_fold_singleton. set_solver.
Qed.

Lemma targets_empty : targets ∅ = ∅.
Proof. done. Qed.

Lemma targets_are_vertices g :
  targets g ⊆ vertices g.
Proof.
  intros x. rewrite elem_of_targets elem_of_vertices. naive_solver.
Qed.

Lemma targets_mon (g1 g2:graph) :
  g1 ⊆ g2 ->
  targets g1 ⊆ targets g2.
Proof.
  intros Hincl x. rewrite !elem_of_targets. set_solver.
Qed.

Lemma reachables_in_targets (g:graph) t :
  reachables g t ⊆ {[t]} ∪ targets g.
Proof.
  intros t' Ht'.
  rewrite elem_of_union elem_of_targets.
  apply elem_of_reachables in Ht'.
  apply rtc_inv_r in Ht'.
  set_solver.
Qed.

End Graph.
