From Stdlib Require Import ssreflect.
From stdpp Require Import strings binders gmap gmultiset.

From parcas.utils Require Import graph.
From parcas.lang Require Export head_semantics.

(******************************************************************************)
(* Definition of a task_tree and operations on it. *)

Inductive task_tree : Set :=
| Leaf : timestamp -> task_tree
| Node : task_tree -> task_tree -> task_tree.

Fixpoint leaves (T:task_tree) : gset timestamp :=
  match T with
  | Leaf t => {[t]}
  | Node T1 T2 => leaves T1 ∪ leaves T2 end.

Lemma leaves_node T1 T2 :
  leaves (Node T1 T2) = leaves T1 ∪ leaves T2.
Proof. done. Qed.

Definition is_leaf T := match T with | Leaf _ => true | _ => false end.

(******************************************************************************)
(* Computation graphs *)

Definition graph_fork (G:graph) (t v w:timestamp) :=
  graph_upd G t {[v;w]}.
Definition graph_join (G:graph) (t v w:timestamp) :=
  graph_upd (graph_upd G t {[w]}) v {[w]}.

Lemma graph_fork_alt g t1 t2 t3 :
  graph_fork g t1 t2 t3 = g ∪ {[(t1,t2); (t1,t3)]}.
Proof.
  rewrite /graph_fork /graph_upd /edges set_map_union_L !set_map_singleton_L.
  set_solver.
Qed.

Lemma graph_join_alt g t1 t2 t3 :
  graph_join g t1 t2 t3 = g ∪ {[(t1,t3); (t2,t3)]}.
Proof.
  rewrite /graph_join /graph_upd /edges !set_map_singleton_L.
  set_solver.
Qed.

Lemma graph_fork_incl G t v w :
  G ⊆ (graph_fork G t v w).
Proof. apply graph_upd_incl. Qed.

Lemma graph_join_incl G t v w :
  G ⊆ (graph_join G t v w).
Proof.
  rewrite /graph_join.
  transitivity (graph_upd G t {[w]}); apply graph_upd_incl.
Qed.

(******************************************************************************)
(* [sched_step] either a head step, fork or join *)

Notation cmap := (gmap timestamp nat).

Inductive sched_step :
  store -> cmap -> graph -> task_tree -> expr ->
  store -> cmap -> graph -> task_tree -> expr -> Prop :=
| SchedHead : forall σ G t e c σ' e',
  head_step e σ e' σ' ->
  sched_step σ c G (Leaf t) e σ' c G (Leaf t) e'
| SchedTick : forall σ G t c,
  sched_step σ c G (Leaf t) Tick σ (<[t:=S (c!!!t)]> c) G (Leaf t) VUnit
| SchedFork : forall σ c c' G G' t0 t1 t2 e1 e2,
  t1 ≠ t2 ->
  t1 ∉ dom c ->
  t2 ∉ dom c ->
  G' = graph_fork G t0 t1 t2 ->
  c' = <[t1:=0]> (<[t2:=0]> c) ->
  sched_step
    σ c G (Leaf t0) (Par e1 e2)
    σ c' G' (Node (Leaf t1) (Leaf t2)) (Par e1 e2)
| SchedJoin : forall σ c c' G G' t1 t2 t3 (v1 v2:val) σ' (l:loc),
  t3 ∉ dom c ->
  G' = graph_join G t1 t2 t3 ->
  l ∉ dom σ ->
  σ' = <[l:=[v1;v2]]> σ ->
  c' = <[t3:=0]> c ->
  sched_step
    σ  c G (Node (Leaf t1) (Leaf t2)) (Par v1 v2)
    σ' c' G' (Leaf t3) l.
#[export] Hint Constructors sched_step : sched_step.

Lemma sched_step_no_val c σ G T e σ' G' T' e' c' :
  sched_step σ c G T e σ' c' G' T' e' -> ¬ is_val e.
Proof. destruct 1; eauto using head_step_no_val. Qed.

Lemma sched_step_no_ctx σ G T e σ' G' T' e' K c c' :
  ¬ is_val e → ¬ sched_step σ c G T (fill_item K e) σ' c' G' T' e'.
Proof.
  intros ? Hr. inversion Hr; subst.
  { eapply head_step_no_ctx; eauto. }
  all:destruct K; naive_solver.
Qed.

Lemma sched_step_inv_graph σ G T e σ' G' T' e' c c' :
  sched_step σ c G T e σ' c' G' T' e' ->
  G ⊆ G'.
Proof.
  destruct 1; subst; eauto; [apply graph_fork_incl | apply graph_join_incl].
Qed.

(******************************************************************************)
(* Distant semantics. *)

Inductive step :
  store -> cmap -> graph -> task_tree -> expr ->
  store -> cmap -> graph -> task_tree -> expr -> Prop :=
| StepHead : forall σ c G T e c' σ' G' T' e',
    sched_step σ c G T e σ' c' G' T' e' ->
    step σ c G T e σ' c' G' T' e'
| StepBind : forall σ c G T e σ' c' G' T' e' K,
    step σ c G T e σ' c' G' T' e' ->
    step σ c G T (fill_item K e) σ' c' G' T' (fill_item K e')
| StepParL : forall σ c G G' e1 e2 T1 T2 σ' c' T1' e1',
    step σ c G T1 e1 σ' c' G' T1' e1' ->
    step σ c G (Node T1 T2) (Par e1 e2) σ' c' G' (Node T1' T2) (Par e1' e2)
| StepParR : forall σ c G G' e1 e2 T1 T2 σ' c' T2' e2',
    step σ c G T2 e2 σ' c' G' T2' e2' ->
    step σ c G (Node T1 T2) (Par e1 e2) σ' c' G' (Node T1 T2') (Par e1 e2')
.

#[export] Hint Constructors step : step.

Lemma step_no_val σ G T e σ' G' T' e' c c' :
  step σ c G T e σ' c' G' T' e' ->
  ¬ is_val e.
Proof.
  inversion 1; subst; eauto using sched_step_no_val.
  destruct K; eauto.
Qed.

Lemma step_inv_graph σ G T e σ' G' T' e' c c' :
  step σ c G T e σ' c' G' T' e' ->
  G ⊆ G'.
Proof.
  induction 1; subst; eauto using sched_step_inv_graph.
Qed.

Lemma step_inv_cmap σ c g T e σ' c' g' T' e' :
  step σ c g T e σ' c' g' T' e' ->
  dom c ⊆ dom c'.
Proof.
  induction 1. 2-4:set_solver.
  inversion H; subst. 1:done.
  { rewrite dom_insert_L. set_solver. }
  all:rewrite !dom_insert_L; set_solver.
Qed.
