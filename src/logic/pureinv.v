From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Export fancy_updates.
From iris.program_logic Require Import weakestpre.
From iris.algebra Require Import gset gmap frac.

From parcas.utils Require Import graph.
From parcas.lang Require Import syntax semantics.

(* ------------------------------------------------------------------------ *)
(* [comptree] the compatibility of the task tree with a term. *)

Inductive comptree : task_tree -> expr -> Prop :=
| CTLeaf : forall (t:timestamp) (e:expr),
  comptree (Leaf t) e
| CTCtx : forall (T:task_tree) (K:ctx) (e:expr),
  comptree T e ->
  comptree T (fill_item K e)
| CTPar : forall (T1 T2:task_tree) (e1 e2:expr),
  comptree T1 e1 ->
  comptree T2 e2 ->
  leaves T1 ## leaves T2 -> (* needed for sources disjointness *)
  comptree (Node T1 T2) (Par e1 e2).

Lemma comptree_join T1 T2 (v1 v2:val) :
  comptree (Node T1 T2) (Par v1 v2) ->
  exists n1 n2, T1=Leaf n1 /\ T2=Leaf n2.
Proof.
  intros E. inversion E; subst; elim_ctx.
  inversion H3; subst.
  2:{ inversion H; elim_ctx. }
  inversion H4; subst.
  2:{ inversion H; elim_ctx. }
  naive_solver.
Qed.

Lemma comptree_inv_par T1 T2 e1 e2 :
  comptree (Node T1 T2) (Par e1 e2) ->
  comptree T1 e1 /\ comptree T2 e2 /\ leaves T1 ## leaves T2.
Proof. inversion 1; elim_ctx. naive_solver. Qed.

Lemma comptree_node_no_val T1 T2 e :
  comptree (Node T1 T2) e ->
  ¬ is_val e.
Proof. inversion 1; intros ?; elim_ctx. eauto. Qed.

Lemma comptree_inv_ctx T K e :
  ¬ is_val e ->
  comptree T (fill_item K e) ->
  comptree T e.
Proof.
  intros Ht Hcomp.
  inversion Hcomp; subst.
  { eauto using comptree. }
  { destruct T; first eauto using comptree.
    apply fill_item_inj in H. destruct H as (?,?); subst.
    all:eauto using comptree_node_no_val. }
  { inversion H; elim_ctx. }
Qed.

Lemma step_inv_new_leaves σ c g T e σ' c' g' T' e' :
  step σ c g T e σ' c' g' T' e' ->
  exists X, leaves T' ⊆ leaves T ∪ X /\ X ## dom c.
Proof.
  induction 1.
  { inversion H; subst.
    { exists ∅. set_solver. }
    { exists ∅. set_solver. }
    { exists {[t1;t2]}. set_solver. }
    { exists {[t3]}. set_solver. } }
  { eauto. }
  { destruct IHstep as (X&?&?). exists X. set_solver. }
  { destruct IHstep as (X&?&?). exists X. set_solver. }
Qed.

Lemma step_preserves_comptree σ c g T e σ' c' g' T' e' :
  leaves T ⊆ dom c ->
  comptree T e ->
  step σ c g T e σ' c' g' T' e' ->
  comptree T' e'.
Proof.
  intros Hleaves Hcomp.
  induction 1.
  { inversion H; subst; eauto using comptree.
    constructor; eauto using comptree. set_solver. }
  { eauto using step_no_val, comptree_inv_ctx, comptree. }
  { apply comptree_inv_par in Hcomp. destruct Hcomp as (?&?&?).
    apply step_inv_new_leaves in H. destruct H as (X&?&?).
    constructor; eauto. set_solver. set_solver. }
  { apply comptree_inv_par in Hcomp. destruct Hcomp as (?&?&?).
    apply step_inv_new_leaves in H. destruct H as (X&?&?).
    constructor; eauto. set_solver. set_solver. }
Qed.

(* ------------------------------------------------------------------------ *)
(* [loop] *)

Definition loop (g:graph) (x:timestamp) :=
  exists y, edge g x y /\ reachable g y x.

Definition has_no_loop (g:graph) :=
  forall x, ¬ (loop g x).

Lemma reachable_remove_sinks (g:graph) x1 y1 x2 y2 t1 t2 :
  y1 ∉ vertices g -> y2 ∉ vertices g ->
  t2 ≠ y2 -> t2 ≠ y1 -> y2 ≠ x1 ->
  reachable (g ∪ {[(x1,y1); (x2,y2)]}) t1 t2 ->
  reachable g t1 t2.
Proof.
  remember (g ∪ {[(x1,y1); (x2,y2)]})  as g'.
  induction 6; subst.
  { apply rtc_refl. }
  { unfold edge in H4. rewrite !elem_of_union !elem_of_singleton in H4.
    destruct H4 as [ Hedge | [Hedge | Hedge]].
    { eapply rtc_l. done. naive_solver. }
    { inversion Hedge. subst. apply reachable_no_self_in_vertices in IHrtc.
      naive_solver. done. done. done. }
    { inversion Hedge. subst. apply reachable_no_self_in_vertices in IHrtc.
      naive_solver. done. done. done. } }
Qed.

Lemma step_preserves_no_loop σ c g T e σ' c' g' T' e' :
  leaves T ⊆ dom c ->
  vertices g ⊆ dom c ->
  has_no_loop g ->
  step σ c g T e σ' c' g' T' e' ->
  has_no_loop g'.
Proof.
  intros Hleaves Hvert Hloop.
  induction 1. 2-4:set_solver.
  inversion H; subst; eauto.
  { rewrite graph_fork_alt.
    intros x (y&Hedge&Hreach). apply (Hloop x).
    exists y. rewrite /edge !elem_of_union !elem_of_singleton in Hedge.
    pose proof (@elem_of_vertices timestamp _ _).
    destruct Hedge as [ Hedge | [ Hedge | Hedge ]].
    { split; first done.
      apply reachable_remove_sinks in Hreach.
      all:set_solver. }
    { exfalso. inversion Hedge. subst.
      inversion Hreach; set_solver. } (* *proud of this one *)
    { exfalso. inversion Hedge. subst.
      inversion Hreach; set_solver. } }
  { rewrite graph_join_alt.
    intros x (y&Hedge&Hreach). apply (Hloop x).
    exists y. rewrite /edge !elem_of_union !elem_of_singleton in Hedge.
    pose proof (@elem_of_vertices timestamp _ _).
    destruct Hedge as [ Hedge | [ Hedge | Hedge ]].
    { split; first done.
      apply reachable_remove_sinks in Hreach.
      all:set_solver. }
    { exfalso. inversion Hedge. subst.
      inversion Hreach; set_solver. }
    { exfalso. inversion Hedge. subst.
      inversion Hreach; set_solver. } }
Qed.

Lemma new_sources_were_leaves σ c g T e σ' c' g' T' e' :
  step σ c g T e σ' c' g' T' e' ->
  exists X, sources g' = sources g ∪ X /\ X ⊆ leaves T.
Proof.
  induction 1.
  { inversion H; subst.
    { exists ∅. set_solver. }
    { exists ∅. set_solver. }
    { exists {[t0]}. rewrite graph_fork_alt !sources_union !sources_singleton.
      set_solver. }
    { exists {[t1;t2]}. rewrite graph_join_alt !sources_union !sources_singleton.
      set_solver. } }
  all:set_solver.
Qed.

(* ------------------------------------------------------------------------ *)
(* [pureinv] *)

Record pureinv (g:graph) (x:gset timestamp) (T:task_tree) (e:expr) :=
  { pu1 : comptree T e;
    pu2 : has_no_loop g;
    pu3 : vertices g ⊆ x;
    pu4 : leaves T ⊆ x;
    pu5 : leaves T ## sources g; (* needed for updating credits after join points *)
  }.

Lemma step_preserves_leaf_no_source σ c g T e σ' c' g' T' e' :
  comptree T e ->
  leaves T ⊆ dom c ->
  vertices g ⊆ dom c ->
  leaves T ## sources g ->
  step σ c g T e σ' c' g' T' e' ->
  leaves T' ## sources g'.
Proof.
  intros X1 X2 X3 X4.
  induction 1.
  { inversion H; subst. done. done.
    { rewrite graph_fork_alt !sources_union !sources_singleton.
      pose proof (sources_are_vertices G). simpl. set_solver. }
    { rewrite graph_join_alt !sources_union !sources_singleton.
      pose proof (sources_are_vertices G). simpl. set_solver. } }
  { apply comptree_inv_ctx in X1. 2:eauto using step_no_val. set_solver. }
  { apply comptree_inv_par in X1. destruct X1 as (?&?&?).
    apply new_sources_were_leaves in H. set_solver. }
  { apply comptree_inv_par in X1. destruct X1 as (?&?&?).
    apply new_sources_were_leaves in H. set_solver. }
Qed.

Lemma step_preserves_leaves_incl σ c g T e σ' c' g' T' e' :
  leaves T ⊆ dom c ->
  step σ c g T e σ' c' g' T' e' ->
  leaves T' ⊆ dom c'.
Proof.
  induction 2.
  { inversion H0; subst.
    { done. }
    all:rewrite !dom_insert_L; set_solver. }
  { eauto. }
  all:apply step_inv_cmap in H0; set_solver.
Qed.

Lemma step_preserves_vertices_in_dom σ c g T e σ' c' g' T' e' :
  leaves T ⊆ dom c  ->
  vertices g ⊆ dom c ->
  step σ c g T e σ' c' g' T' e' ->
  vertices g' ⊆ dom c'.
Proof.
  induction 3.
  { inversion H1; subst.
    { done. }
    { rewrite dom_insert_L. set_solver. }
    { rewrite graph_fork_alt !vertices_union !vertices_singleton !dom_insert_L.
      simpl. set_solver. }
    { rewrite graph_join_alt !vertices_union !vertices_singleton !dom_insert_L.
      simpl. set_solver. } }
  all:set_solver.
Qed.

Lemma pureinv_update_leaf G x (e e':expr) t :
  pureinv G x (Leaf t) e ->
  pureinv G x (Leaf t) e'.
Proof.
  inversion 1.
  constructor; eauto using comptree.
Qed.

Lemma step_preserves_pureinv σ c g T e σ' c' g' T' e' :
  pureinv g (dom c) T e ->
  step σ c g T e σ' c' g' T' e' ->
  pureinv g' (dom c') T' e'.
Proof.
  intros [X1 X2 X3 X4] Hstep.
  constructor; eauto using step_preserves_comptree, step_preserves_no_loop, step_preserves_leaves_incl, step_preserves_vertices_in_dom, step_preserves_leaf_no_source.
Qed.

Lemma pureinv_inv_ctx G x T K e :
  (is_val e -> is_leaf T) ->
  pureinv G x T (fill_item K e) ->
  pureinv G x T e.
Proof.
  intros ? [X1 X2 X3 X4]. constructor; try done.
  { destruct_decide (decide (is_val e)) as Hv.
    { destruct T; last naive_solver. eauto using comptree. }
    { eauto using comptree_inv_ctx. } }
Qed.
