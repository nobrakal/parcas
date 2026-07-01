From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Import fancy_updates gen_heap.
From iris.program_logic Require Import weakestpre.
From iris.algebra Require Import gset gmap agree frac dfrac.
From iris.bi.lib Require Export fixpoint_mono.

From parcas.utils Require Import graph more_iris more_maps_and_sets.
From parcas.lang Require Import syntax semantics.
From parcas.logic Require Import dominator pureinv.

(******************************************************************************)
(* This file defines [interp], and related [clock] and  [prec]. *)

Local Canonical Structure timestampO := leibnizO timestamp.

Class interpGS (Σ : gFunctors) :=
  InterpG {
      iinvgs : invGS_gen HasNoLc Σ; (* invariants *)
      istore : gen_heapGS loc (list val) Σ; (* the store *)
      ispan  : inG Σ (authUR (gmapUR timestamp nat));
      γspan  : gname;
      ifork : inG Σ (authUR (gsetUR (timestamp * timestamp * timestamp)));
      γfork : gname;
      γjoin : gname;
      iorig : inG Σ (agreeR (timestamp * nat)%type);
      γorig : gname;
      iwbound : inG Σ (agreeR nat); (* the initial amount of work credits available *)
      γwbound : gname;
      iwork  : inG Σ (authUR nat); (* work credits *)
      γwork  : gname;
    }.

#[export] Existing Instance iinvgs.
#[export] Existing Instance istore.
#[export] Existing Instance ispan.
#[export] Existing Instance ifork.
#[export] Existing Instance iorig.
#[export] Existing Instance iwbound.
#[export] Existing Instance iwork.

Ltac destruct_interp_span Hi :=
  iDestruct Hi as "[%c0 (%Hd1 & Ho & Hc0 & Hc & Hcs)]".
Ltac destruct_interp Hi :=
  iDestruct Hi as "(Hσ & Hw & Hs & Hf & Hj )".

Section sumall.

Context `{Countable K}.

Definition sumall (c:gmap K nat) :=
  map_fold (fun _ => Nat.add) 0 c.

Lemma sumall_insert_0 t c :
  t ∉ dom c ->
  sumall (<[t:=0]> c) = sumall c.
Proof.
  intros.
  rewrite /sumall map_fold_insert_L; only 1,2:naive_solver by lia.
  by eapply not_elem_of_dom.
Qed.

Lemma sumall_singleton t n :
  sumall {[t:=n]} = n.
Proof.
  rewrite /sumall map_fold_singleton right_id_L //.
Qed.

Lemma sumall_insert_id t c :
  sumall (<[t:=c !!! t]> c) = sumall c.
Proof.
  rewrite lookup_total_alt.
  destruct_decide (decide (t ∈ dom c)) as Ht.
  { f_equal. apply elem_of_dom in Ht. destruct Ht as (n&Ht).
    rewrite Ht -{2}(insert_id _ _ _ Ht) //. }
  { apply not_elem_of_dom in Ht. rewrite Ht. simpl.
    rewrite sumall_insert_0 //. by apply not_elem_of_dom. }
Qed.

Lemma sumall_insert_delete t n c :
   sumall (<[t:=n]> c) = n + sumall (delete t c).
Proof.
  rewrite -insert_delete_eq.
  rewrite /sumall map_fold_insert_L //. intros; lia.
  rewrite lookup_delete_eq //.
Qed.

Lemma sumall_insert t n c :
  sumall (<[t:=n + c !!! t]> c) = n + sumall c.
Proof.
  rewrite -(sumall_insert_id t c).
  rewrite !sumall_insert_delete. lia.
Qed.

End sumall.


Section Interp.

Context `{interpGS Σ}.

(******************************************************************************)
(* [interp] *)

Definition auth_span (c:cmap) : iProp Σ := own γspan (● c).

Definition scredits t n := own γspan (◯ {[t:=n]}).

Definition bounded_source (g:graph) (c0:cmap) x : iProp Σ :=
  ∃ n, scredits x n ∗ ⌜forall y, (x,y) ∈ g -> exists n', c0 !! y = Some n' /\ n' ≤ n⌝.

Definition cascade (g:graph) (c0:cmap) : iProp Σ :=
  [∗ set] x ∈ sources g, bounded_source g c0 x.

Definition interp_span_current (c:cmap) : iProp Σ :=
  (* For each task id, I know that the user gave at
     least n span credits to cover the cost of t  *)
  [∗ map] t ↦ n ∈ c, scredits t n.

Definition interp_forks (g:graph) : iProp Σ :=
  ∃ (X:gset (timestamp*timestamp*timestamp)),
    own γfork (● X) ∗ ⌜set_Forall (fun '(x,y,z) => is_fork g x y z) X⌝.

Lemma interp_forks_mon_fork g x y z:
  x ∉ sources g -> y ∉ vertices g -> z ∉ vertices g ->
  interp_forks g -∗ interp_forks (graph_fork g x y z).
Proof.
  iIntros (???) "[% (?&%Hf)]". iFrame.
  iPureIntro. eapply set_Forall_impl. done.
  intros ((?&?),?). eauto using is_fork_mon_fork.
Qed.

Lemma interp_forks_mon_join g x y z:
  x ∉ sources g -> y ∉ sources g -> z ∉ vertices g ->
  interp_forks g -∗ interp_forks (graph_join g x y z).
Proof.
  iIntros (???) "[% (?&%Hf)]". iFrame.
  iPureIntro. eapply set_Forall_impl. done.
  intros ((?&?),?). eauto using is_fork_mon_join.
Qed.

Definition interp_joins (g:graph) : iProp Σ :=
  ∃ (X:gset (timestamp*timestamp*timestamp)),
    own γjoin (● X) ∗ ⌜set_Forall (fun '(x,y,z) => is_join g x y z) X⌝.

Lemma interp_joins_mon_fork g x y z:
  x ∉ sources g -> y ∉ vertices g -> z ∉ vertices g ->
  interp_joins g -∗ interp_joins (graph_fork g x y z).
Proof.
  iIntros (???) "[% (?&%Hf)]". iFrame.
  iPureIntro. eapply set_Forall_impl. done.
  intros ((?&?),?). eauto using is_join_mon_fork.
Qed.

Lemma interp_joins_mon_join g x y z:
  x ∉ sources g -> y ∉ sources g -> z ∉ vertices g ->
  interp_joins g -∗ interp_joins (graph_join g x y z).
Proof.
  iIntros (???) "[% (?&%Hf)]". iFrame.
  iPureIntro. eapply set_Forall_impl. done.
  intros ((?&?),?). eauto using is_join_mon_join.
Qed.

Definition initial_wbound (nw:nat) :=
  own γwbound (to_agree nw).

Definition initial_sbound (t:timestamp) (n:nat) :=
  own γorig (to_agree (t,n)).

Definition init_span (g:graph) (c0:cmap) : iProp Σ :=
  (* The initial vertex is the only vertex without a predecessor *)
  ∃ t n, initial_sbound t n ∗ ⌜t ∉ targets g /\ c0 !! t = Some n⌝.

Definition auth_work (n:nat) : iProp Σ := own γwork (● n).
Definition wcredits n := own γwork (◯ n).

Definition interp_work (n:nat) : iProp Σ :=
  ∃ N, own γwbound (to_agree N) ∗ auth_work N ∗ wcredits n.

Definition interp_span (g:graph) (c:cmap) : iProp Σ :=
  ∃ c0,
    ⌜dom c = dom c0⌝ ∗
    init_span g c0 ∗ (* the initial bound does not change *)
    auth_span c0 ∗ (* the auth part of scredits. *)
    interp_span_current c ∗ (* c is indeed bounded by scredits *)
    cascade g c0. (* bounds are in a cascade *)

Definition interp (σ:store) (c:cmap) (g:graph) : iProp Σ :=
  gen_heap_interp σ ∗ (* the store *)
  interp_work (sumall c) ∗
  interp_span g c ∗
  interp_forks g ∗ interp_joins g.

(******************************************************************************)
(* points-to stuff *)

Local Notation "l ↦{ dq } v" := (pointsto l dq v)
  (at level 20, format "l  ↦{ dq }  v") : bi_scope.
Local Notation "l ↦{# dq } v" := (pointsto l (DfracOwn dq) v)
  (at level 20, format "l  ↦{# dq }  v") : bi_scope.
Local Notation "l ↦ v" := (pointsto l (DfracOwn 1) v)
  (at level 20, format "l  ↦  v") : bi_scope.

Lemma interp_alloc l v σ c g  :
  l ∉ dom σ ->
  interp σ c g ==∗ interp (<[l:=v]> σ) c g ∗ l ↦ v ∗ meta_token l ⊤.
Proof.
  iIntros (?) "Hi".
  destruct_interp "Hi".
  iMod (gen_heap_alloc _ l v with "[$]") as "(?&?&Ht)".
  { apply not_elem_of_dom. eauto. }
  by iFrame.
Qed.

Lemma interp_store σ c g bs (l:loc) (i:Z) (v:val) :
  interp σ c g -∗
  l ↦ bs ==∗
  interp (<[l:=(<[Z.to_nat i:=v]> bs)]> σ) c g ∗ l ↦ (<[Z.to_nat i:=v]> bs).
Proof.
  iIntros "Hi ?".
  destruct_interp "Hi". iFrame "#∗".
  iMod (gen_heap.gen_heap_update with "[$][$]") as "(?&?)".
  by iFrame.
Qed.

Lemma interp_exploit_mapsto σ c g l q v :
  interp σ c g -∗
  l ↦{q} v -∗
  ⌜σ !! l = Some v⌝.
Proof.
  iIntros "Hi ?".
  destruct_interp "Hi".
  iApply (gen_heap.gen_heap_valid with "[$][$]").
Qed.

(******************************************************************************)
(* credits stuff *)

Lemma scredits_split t n1 n2 :
  scredits t (n1 + n2) ⊣⊢ scredits t n1 ∗ scredits t n2.
Proof.
  rewrite -nat_op /scredits -singleton_op auth_frag_op own_op //.
Qed.

Lemma scredits_le n2 t n1 :
  n2 ≤ n1 ->
  scredits t n1 -∗ scredits t n2.
Proof.
  intros.
  replace n1 with (n2 + (n1 - n2)) by lia.
  iIntros "(?&?)". iFrame.
Qed.

Lemma wcredits_split n1 n2 :
  wcredits (n1 + n2) ⊣⊢ wcredits n1 ∗ wcredits n2.
Proof.
  rewrite -nat_op /wcredits auth_frag_op own_op //.
Qed.

Lemma wcredits_le n2 n1 :
  n2 ≤ n1 ->
  wcredits n1 -∗ wcredits n2.
Proof.
  intros.
  replace n1 with (n2 + (n1 - n2)) by lia.
  iIntros "(?&?)". iFrame.
Qed.

Local Lemma scredits_in_dom_sbounds t n m :
  auth_span m -∗
  scredits t n -∗
  ⌜t ∈ dom m⌝.
Proof.
  iIntros "Ha Hf".
  iDestruct (own_valid_2 with "Ha Hf") as "%Hv".
  iPureIntro. apply auth_both_valid_discrete in Hv.
  destruct Hv as (Hv&_).
  apply dom_included in Hv. rewrite dom_singleton_L in Hv.
  set_solver.
Qed.

Lemma scredits_in_dom t n σ c g :
  interp σ c g -∗
  scredits t n -∗
  ⌜t ∈ dom c⌝.
Proof.
  iIntros "Hi ?".
  destruct_interp "Hi".
  destruct_interp_span "Hs".
  iDestruct (scredits_in_dom_sbounds with "[$][$]") as "%".
  iPureIntro. set_solver.
Qed.

Local Lemma interp_span_current_spend c n t :
  t ∈ dom c ->
  interp_span_current c -∗
  scredits t n -∗
  interp_span_current (<[t:=n + c !!! t]> c).
Proof.
  iIntros (Hd) "Hs Hc". rewrite /interp_span_current.
  apply elem_of_dom in Hd. destruct Hd as (n0&Hd).
  rewrite lookup_total_alt Hd. simpl.
  rewrite -{1}(insert_id _ _ _ Hd).
  rewrite !big_sepM_insert_delete.
  iDestruct "Hs" as "(X&?)". iFrame.
  iCombine "Hc X" as "X". iFrame.
Qed.

Local Lemma interp_spend_wcredits n m :
  interp_work n -∗
  wcredits m -∗
  interp_work (n+m).
Proof.
  iIntros "(%&?&?&X1) X2".
  iCombine "X1 X2" as "X". iFrame.
Qed.

Lemma interp_spend_credits t n σ c g :
  interp σ c g -∗
  wcredits n -∗
  scredits t n -∗
  interp σ (<[t:=n + c !!! t]> c) g.
Proof.
  iIntros "Hi Hc1 Hc2".
  destruct_interp "Hi". destruct_interp_span "Hs".
  iDestruct (scredits_in_dom_sbounds with "Hc0 Hc2") as "%".
  iFrame.
  iDestruct (interp_span_current_spend with "[$][$]") as "?".
  set_solver. iFrame.
  iDestruct (interp_spend_wcredits with "Hw [$]") as "?".
  rewrite sumall_insert Nat.add_comm. iFrame.
  iPureIntro. rewrite !dom_insert_L. set_solver.
Qed.

(* [update every vertex] *)
Local Definition uev (X:gset timestamp) (f:nat -> nat) (m:gmap timestamp nat) : gmap timestamp nat :=
  set_fold (fun x a => <[x:=f (a !!!x)]> a) m X.

Local Lemma dom_uev m f X :
  dom (uev X f m) = dom m ∪ X.
Proof.
  apply (set_fold_ind_L (fun A X => dom A = dom m ∪ X)).
  { set_solver. }
  { intros ???. rewrite dom_insert_L. set_solver. }
Qed.

Local Lemma add_credits_uev c0 X n :
  auth_span c0 ==∗
  auth_span (uev X (fun x => x + n) c0) ∗ [∗ set] x ∈ X, scredits x n.
Proof.
  apply (set_fold_ind_L (fun A X => auth_span c0 ==∗ auth_span A ∗ ([∗ set] x ∈ X, scredits x n))).
  { rewrite big_sepS_empty. iIntros. by iFrame. }
  iIntros (???? IH) "H".
  iMod (IH with "H") as "(H&?)".
  rewrite big_sepS_union. 2:set_solver. iFrame.
  rewrite big_sepS_singleton.

  rewrite lookup_total_alt.
  destruct (r !! x) eqn:Hx; simpl.
  { iMod (own_update with "H") as "(?&?)".
    { apply auth_update_alloc.
      eapply insert_alloc_local_update. 1,2:done.
      apply (nat_local_update _ _ (n0+n) n).
      rewrite right_id_L //. }
    by iFrame. }
  { iMod (own_update with "H") as "(?&?)".
    { apply auth_update_alloc.
      eapply (alloc_singleton_local_update _ _ n). all:done. }
    by iFrame. }
Qed.

Local Lemma lookup_uev X f m x :
  uev X f m !! x = if decide (x ∈ X) then Some (f (m!!!x)) else m !! x.
Proof.
  unfold uev.
  pattern X. apply set_ind_L.
  { rewrite set_fold_empty. case_decide; first set_solver. done. }

  intros ??? IH. rewrite comm_L.
  rewrite set_fold_disj_union_strong. 3:set_solver.
  2:{ clear IH. intros. apply map_eq. intros i. rewrite !lookup_insert_case.
      case_decide.
      { subst. rewrite decide_False //.
        rewrite lookup_total_insert_ne //. }
      { case_decide; last done.
        rewrite lookup_total_insert_ne //. } }
  rewrite set_fold_singleton.
  rewrite lookup_insert_case.
  destruct_decide (decide (x0=x)).
  { subst. rewrite decide_True. 2:set_solver.
    rewrite lookup_total_alt IH. rewrite decide_False //. }
  { rewrite IH. case_decide.
    { rewrite decide_True //. set_solver. }
    { rewrite decide_False //. set_solver. } }
Qed.

Local Definition are_reachable (g:graph) (x:timestamp) (X:gset timestamp) :=
  forall x', x' ∈ X <-> reachable g x x'.

Local Lemma add_credits_to_cascade g X c0 t n :
  has_no_loop g ->
  are_reachable g t X -> (* This hyp says that X = reachables g t *)
  dominator g t ->
  cascade g c0 -∗
  ([∗ set] t ∈ (X ∩ sources g), scredits t n) -∗
  cascade g (uev (X ∖ {[t]}) (λ x0, x0 + n) c0).
Proof.
  iIntros (Hloop Hreach Hclosed) "X1 X2".

  unfold cascade.
  iInduction (sources g) as [ | t' sg ] "IH" using set_ind_L.
  { rewrite big_sepS_empty //. }
  rewrite !big_sepS_union. 2,3:set_solver.
  rewrite !big_sepS_singleton.
  iDestruct "X1" as "(X11&X12)".

  destruct_decide (decide (t' ∈ X)) as Hx.
  { replace (X ∩ ({[t']} ∪ sg)) with ({[t']} ∪ X ∩ sg) by set_solver.
    rewrite big_sepS_union. 2:set_solver.
    iDestruct "X2" as "(X21&X22)".
    rewrite big_sepS_singleton.
    iSpecialize ("IH" with "[$][$]"). iFrame "IH".

    iDestruct "X11" as "[%n0 (X0&%Hbound)]".
    iCombine "X0 X21" as "?". iFrame.
    iPureIntro. intros y Hedge.
    destruct (Hbound _ Hedge) as (n'&?&?).
    exists (n'+n). split; last lia.
    rewrite lookup_uev. rewrite decide_True.
    { rewrite lookup_total_alt H1 //. }
    apply Hreach in Hx.
    apply elem_of_difference.
    split.
    { apply Hreach. by eapply rtc_r. }
    { rewrite elem_of_singleton. intros ->.
      unfold has_no_loop, loop in Hloop.
      naive_solver. } }

  { replace (X ∩ ({[t']} ∪ sg)) with (X ∩ sg) by set_solver.
    iSpecialize ("IH" with "[$][$]"). iFrame "IH".

    iDestruct "X11" as "[%n0 (X0&%Hbound)]".
    iExists n0. iFrame.
    iPureIntro. intros y Hedge.
    destruct (Hbound _ Hedge) as (n'&?&?).
    exists n'. split; last lia.
    rewrite lookup_uev decide_False. done.
    rewrite elem_of_difference elem_of_singleton.
    intros (Hy&Ht1). apply Hx.
    apply Hreach in Hy.
    apply Hreach. by eapply Hclosed. }
Qed.

Lemma init_span_transport g c0 X f :
  X ⊆ targets g ->
  init_span g c0 -∗
  init_span g (uev X f c0).
Proof.
  iIntros (?) "[% [% (?&(%&%))]]".
  iFrame. iPureIntro. split; first done.
  rewrite lookup_uev decide_False //. set_solver.
Qed.

Lemma scredits_transport_aux g t1 t2 c0 n :
  has_no_loop g ->
  t2 ∉ sources g ->
  vertices g ⊆ dom c0 ->

  reachable g t1 t2 ->
  dominator g t1 ->

  init_span g c0 -∗
  auth_span c0 -∗
  cascade g c0 -∗
  scredits t1 n ==∗
  ∃ c0', ⌜dom c0' = dom c0⌝ ∗ init_span g c0' ∗ auth_span c0' ∗ cascade g c0' ∗ scredits t2 n.
Proof.
  iIntros (Hloop Hsymp ? Hr Hdom) "X0 X1 X2 X3".

  destruct_decide (decide (t1=t2)).
  { subst. by iFrame. }

  iMod (add_credits_uev _ (reachables g t1 ∖ {[t1]}) n with "X1") as "(X1&X)".

  iAssert ([∗ set] x ∈ (reachables g t1), scredits x n)%I with "[X3 X]" as "X".
  { assert (t1 ∈ reachables g t1).
    { apply elem_of_reachables. apply rtc_refl. }
    assert (reachables g t1 = {[t1]} ∪ reachables g t1 ∖ {[t1]}) as Heq.
    { rewrite comm_L difference_union_L. set_solver. }
    rewrite {2}Heq.
    iApply (big_sepS_union_2 with "[X3] [$]").
    rewrite big_sepS_singleton //. }

  iAssert (scredits t2 n ∗ [∗ set] x ∈ (reachables g t1 ∩ sources g), scredits x n)%I with "[X]" as "(X&X3)".
  { assert (reachables g t1 = (reachables g t1 ∖ sources g) ∪ (reachables g t1 ∩ sources g)) as Heq.
    { rewrite difference_union_intersection_L //. }
    rewrite {1} Heq.
    rewrite big_sepS_union. 2:set_solver.
    iDestruct "X" as "(?&?)". iFrame.
    iApply (big_sepS_elem_of with "[$]").
    apply elem_of_difference. split.
    { apply elem_of_reachables. done. }
    { done. } }

  iDestruct (init_span_transport with "X0") as "X0"; last iFrame.
  { pose proof (reachables_in_targets g t1). set_solver. }

  iSplitR.
  { iPureIntro.
    pose proof (reachables_subseteq_vertices g t1).
    apply reachable_no_self_in_vertices in Hr; last done.
    rewrite dom_uev. set_solver. }
  iApply (add_credits_to_cascade with "[$][$]").
  { done. }
  { intros ?. eauto using elem_of_reachables. }
  { done. }
Qed.

Lemma scredits_transport t1 t2 n σ c g:
  has_no_loop g ->
  vertices g ⊆ dom c ->
  t2 ∉ sources g ->
  reachable g t1 t2 ->
  dominator g t1 ->
  interp σ c g -∗
  scredits t1 n ==∗
  interp σ c g ∗ scredits t2 n.
Proof.
  iIntros (?????) "Hi Hcred".
  destruct_interp "Hi". destruct_interp_span "Hs".
  iMod (scredits_transport_aux with "[$][$][$][$]") as "(%&%&?&?&?&?)"; try done.
  { set_solver. }
  iFrame. iPureIntro. set_solver.
Qed.

(******************************************************************************)
(* isfork *)

Definition isfork (t1 t2 t3:timestamp) := own γfork (◯ {[(t1,t2,t3)]}).

Lemma interp_forks_use g t1 t2 t3 :
  interp_forks g -∗
  isfork t1 t2 t3 -∗
  ⌜is_fork g t1 t2 t3⌝.
Proof.
  iIntros "[% (Ha&%Hpad)] Hf".
  iDestruct (auth_gset_elem_of with "Ha Hf") as "%Helem".
  iPureIntro. by apply Hpad in Helem.
Qed.

Lemma isfork_use t1 t2 t3 σ c g :
  interp σ c g -∗
  isfork t1 t2 t3 -∗
  ⌜is_fork g t1 t2 t3⌝.
Proof.
  iIntros "Hi ?". destruct_interp "Hi".
  iApply (interp_forks_use with "[$][$]").
Qed.

Lemma interp_forks_alloc x y z g :
  is_fork g x y z ->
  interp_forks g ==∗
  interp_forks g ∗ isfork x y z.
Proof.
  iIntros (?) "[% (Ha&%Hpad)]".
  iMod (auth_gset_insert (x,y,z) with "Ha") as "(?&?)".
  iFrame. iPureIntro.
  apply set_Forall_union. 2:done.
  apply set_Forall_singleton. done.
Qed.

Lemma isfork_alloc x y z σ c g :
  is_fork g x y z ->
  interp σ c g ==∗
  interp σ c g ∗ isfork x y z.
Proof.
  iIntros (?) "Hi". destruct_interp "Hi".
  iMod (interp_forks_alloc x y z with "[$]") as "(?&?)".
  done. by iFrame.
Qed.

(******************************************************************************)
(* isjoin *)

Definition isjoin (t1 t2 t3:timestamp) := own γjoin (◯ {[(t1,t2,t3)]}).

Lemma interp_joins_use g t1 t2 t3 :
  interp_joins g -∗
  isjoin t1 t2 t3 -∗
  ⌜is_join g t1 t2 t3⌝.
Proof.
  iIntros "[% (Ha&%Hpad)] Hf".
  iDestruct (auth_gset_elem_of with "Ha Hf") as "%Helem".
  iPureIntro. by apply Hpad in Helem.
Qed.

Local Lemma interp_joins_alloc x y z g :
  is_join g x y z ->
  interp_joins g ==∗
  interp_joins g ∗ isjoin x y z.
Proof.
  iIntros (?) "[% (Ha&%Hpad)]".
  iMod (auth_gset_insert (x,y,z) with "Ha") as "(?&?)".
  iFrame. iPureIntro.
  apply set_Forall_union. 2:done.
  apply set_Forall_singleton. done.
Qed.

Lemma isjoin_alloc x y z σ c g :
  is_join g x y z ->
  interp σ c g ==∗
  interp σ c g ∗ isjoin x y z.
Proof.
  iIntros (?) "Hi". destruct_interp "Hi".
  iMod (interp_joins_alloc x y z with "[$]") as "(?&?)".
  done. by iFrame.
Qed.

(******************************************************************************)

Lemma uev_singleton m f x :
  uev {[x]} f m = <[x:= f (m!!!x)]>m.
Proof.
  rewrite /uev set_fold_singleton //.
Qed.

Lemma initial_join g n t1 t2 t3 c0 :
  t3 ∉ dom c0 ->
  init_span g c0 -∗
  init_span (graph_join g t1 t2 t3) (<[t3:=n]> c0).
Proof.
  iIntros (?) "[% [% (?&(%X1&%X2))]]".
  assert (t ≠ t3).
  { apply elem_of_dom_2 in X2. set_solver. }
  iFrame. iPureIntro. split.
  { rewrite graph_join_alt !targets_union !targets_singleton.
    set_solver. }
  { rewrite lookup_insert_ne //. }
Qed.

Local Lemma gen_zero_credits t c0 :
  t ∈ dom c0 ->
  auth_span c0 ==∗
  auth_span c0 ∗ scredits t 0.
Proof.
  iIntros (Ht) "Ha". apply elem_of_dom in Ht. destruct Ht as (x&Ht).
  iMod (own_update with "Ha") as "(?&?)".
  { apply auth_update_alloc with (a':=c0) (b':={[t:=0]}).
    apply gmap_local_update. intros t'.
    destruct_decide (decide (t'=t)).
    { subst. rewrite lookup_singleton_eq. rewrite !Ht lookup_empty.
      apply option_local_update_None. apply nat_local_update.
      rewrite !right_id_L //. }
    { rewrite lookup_singleton_ne //. } }
  by iFrame.
Qed.

Lemma interp_join t1 t2 t3 σ c g :
  vertices g ⊆ dom c ->
  t1 ≠ t2 ->
  t1 ∈ dom c -> t2 ∈ dom c ->
  {[t1;t2]} ## sources g ->
  t3 ∉ dom c ->
  interp σ c g ==∗
  interp σ (<[t3:=0]> c) (graph_join g t1 t2 t3).
Proof.
  iIntros (??????) "Hi". destruct_interp "Hi".
  rewrite /interp sumall_insert_0 //. iFrame.

  iSplitL "Hs".
  { destruct_interp_span "Hs".
    iExists (<[t3:=0]> c0).
    iSplitR.
    { iPureIntro. rewrite !dom_insert_L. set_solver. }
    iSplitL "Ho".
    { iApply (initial_join with "Ho"). set_solver. }

    iMod (gen_zero_credits t1 with "Hc0") as "(Hc0&X1)". set_solver.
    iMod (gen_zero_credits t2 with "Hc0") as "(Hc0&X2)". set_solver.

    iMod (add_credits_uev _ {[t3]} 0 with "Hc0") as "(Hc0&Hcred)".
    rewrite uev_singleton lookup_total_alt not_elem_of_dom_1.
    2:{ set_solver. }
    rewrite big_sepS_singleton.

    iFrame. iModIntro.

    iSplitL "Hcred Hc".
    { iApply big_sepM_insert.
      { apply not_elem_of_dom. set_solver. }
      iFrame. }
    { rewrite /cascade.
      rewrite graph_join_alt !sources_union !sources_singleton.
     iApply big_sepS_union. set_solver.
     rewrite big_sepS_union. 2:set_solver.
     rewrite !big_sepS_singleton. iFrame.
     iSplitL.
     { iApply (big_sepS_impl with "[$]"). iModIntro.
       iIntros (??) "[%n (?&%Hbound)]". iFrame.
       iPureIntro.
       intros ??. destruct (Hbound y) as (n'&Hn'&?). set_solver.
       exists n'. rewrite lookup_insert_ne //.
       apply elem_of_dom_2 in Hn'. set_solver. }
      iSplit; iPureIntro; intros.
      { assert ((t1,y) ∉ g).
        { pose proof (elem_of_sources t1 g). set_solver. }
        assert (t3=y) by set_solver. subst.
        exists 0. rewrite lookup_insert_eq //. }
      { assert ((t2,y) ∉ g).
        { pose proof (elem_of_sources t2 g). set_solver. }
        assert (t3=y) by set_solver. subst.
        exists 0. rewrite lookup_insert_eq //. } } }
  iSplitL "Hf".
  { iApply (interp_forks_mon_join with "[$]"); set_solver. }
  { iApply (interp_joins_mon_join with "[$]"); set_solver. }
Qed.

Lemma auth_span_alloc t n m :
  t ∉ dom m ->
  auth_span m ==∗
  auth_span (<[t:=n]>m) ∗ scredits t n.
Proof.
  iIntros (?). rewrite /auth_span /scredits.
  rewrite -own_op. iApply own_update.
  apply auth_update_alloc.
  apply alloc_singleton_local_update; last done.
  by apply not_elem_of_dom.
Qed.

Lemma initial_fork g t0 t1 t2 c0 n1 n2 :
  t1 ∉ dom c0 -> t2 ∉ dom c0 ->
  init_span g c0 -∗
  init_span (graph_fork g t0 t1 t2) (<[t1:=n1]> (<[t2:=n2]> c0)).
Proof.
  iIntros (??) "[% [% (?&(%X1&%X2))]]". iFrame.
  assert (t ≠ t1 /\ t ≠ t2) as (?&?).
  { apply elem_of_dom_2 in X2. set_solver. }
  iPureIntro. split.
  { rewrite graph_fork_alt !targets_union !targets_singleton.
    set_solver. }
  { rewrite !lookup_insert_ne //. }
Qed.

Lemma interp_fork t0 t1 t2 n σ c g :
  vertices g ⊆ dom c ->
  t0 ∉ sources g ->

  t1 ≠ t2 ->
  t1 ∉ dom c ->
  t2 ∉ dom c ->

  interp σ c g -∗
  scredits t0 n ==∗
  interp σ (<[t1:=0]> (<[t2:=0]> c)) (graph_fork g t0 t1 t2) ∗ scredits t1 n ∗ scredits t2 n.
Proof.
  iIntros (Hvert Ht0 ? Ht1 Ht2) "Hi Hcred".
  destruct_interp "Hi".

  rewrite /interp !sumall_insert_0.
  2,3:rewrite ?dom_insert_L; set_solver.
  iFrame.

  iDestruct (interp_forks_mon_fork g t0 t1 t2 with "[$]") as "?".
  1-3:set_solver.
  iDestruct (interp_joins_mon_fork g t0 t1 t2 with "[$]") as "?".
  1-3:set_solver.
  iFrame.

  destruct_interp_span "Hs".

  iMod (auth_span_alloc t2 n with "Hc0") as "(Hc0&Ht2)". set_solver.
  iMod (auth_span_alloc t1 n with "Hc0") as "(Hc0&Ht1)". set_solver.
  assert (n = n + 0) as Hn0 by lia.
  rewrite {2 5}Hn0.
  iDestruct "Ht1" as "(Ht11&Ht1)".
  iDestruct "Ht2" as "(Ht22&Ht2)".
  iFrame "Ht11 Ht22".

  iExists (<[t1:=n]> (<[t2:=n]> c0)).
  iFrame. iModIntro.

  iSplitR.
  { iPureIntro. rewrite !dom_insert_L. set_solver. }

  iSplitL "Ho".
  { iApply (initial_fork with "Ho"). 1,2:set_solver. }

  iSplitL "Hc Ht1 Ht2".
  { iApply big_sepM_insert.
    { rewrite lookup_insert_ne //. apply not_elem_of_dom. set_solver. }
    iFrame.
    iApply big_sepM_insert.
    { apply not_elem_of_dom. set_solver. }
    iFrame.  }
  { rewrite /cascade graph_fork_alt !sources_union !sources_singleton.
    replace {[t0; t0]} with ({[t0]} : gset timestamp) by set_solver.
    iApply big_sepS_union. set_solver.
    iSplitL "Hcs".
    { iApply (big_sepS_impl with "[$]"). iModIntro.
      iIntros (x Hx) "(%n0 &?&%Hbound)". iFrame.
      iPureIntro. intros y. rewrite elem_of_union.
      intros [ Hedge | ]; last set_solver.
      destruct (Hbound y Hedge) as (nb&?&?).
      exists nb. split; last done.
      rewrite lookup_insert_ne.
      2:{ intros ->. apply Ht1. apply Hvert. apply elem_of_vertices. eauto. }
      rewrite lookup_insert_ne //.
      { intros ->. apply Ht2. apply Hvert. apply elem_of_vertices. eauto. } }
    { iApply big_sepS_singleton. iFrame.
      iPureIntro.
      intros y. rewrite elem_of_union. intros [ | Hedge ].
      { exfalso. apply Ht0. apply elem_of_sources. eauto. }
      exists n. split; last done.
      rewrite elem_of_union !elem_of_singleton in Hedge.
      destruct Hedge as [ Hedge | Hedge ]; inversion Hedge; subst.
      { rewrite lookup_insert_eq //. }
      { rewrite lookup_insert_ne // lookup_insert_eq //. } } }
Qed.

End Interp.

Global Notation "l ↦{ dq } v" := (pointsto l dq v)
  (at level 20, format "l  ↦{ dq }  v") : bi_scope.
Global Notation "l ↦{# dq } v" := (pointsto l (DfracOwn dq) v)
  (at level 20, format "l  ↦{# dq }  v") : bi_scope.
Global Notation "l ↦ v" := (pointsto l (DfracOwn 1) v)
  (at level 20, format "l  ↦  v") : bi_scope.

Module Initialization.

  Definition interpΣ : gFunctors :=
    #[ invΣ;
       gen_heapΣ loc (list val);
       GFunctor (authUR (gmapUR timestamp nat));
       GFunctor (authUR (gsetUR (timestamp * timestamp * timestamp)));
       GFunctor (agreeR (timestamp * nat)%type);
       GFunctor (agreeR nat);
       GFunctor (authUR nat)
      ].

  (* The difference between the *PreG and *G is the presence of the names
     of ghost cells. (ie. gname) *)
  Class interpPreG (Σ : gFunctors) :=
  { piinvgs : invGpreS Σ;
    pistore : gen_heapGpreS loc (list val) Σ;
    pispan  : inG Σ (authUR (gmapUR timestamp nat));
    pitransferable  : inG Σ (authUR (gsetUR (timestamp * timestamp * timestamp)));
    piorig  : inG Σ (agreeR (timestamp * nat)%type);
    pwbound  : inG Σ (agreeR nat);
    pwork  : inG Σ (authUR nat%type);
  }.

  #[global] Existing Instance piinvgs.
  #[global] Existing Instance pistore.
  #[global] Existing Instance pispan.
  #[global] Existing Instance pitransferable.
  #[global] Existing Instance piorig.
  #[global] Existing Instance pwbound.
  #[global] Existing Instance pwork.

  Global Instance subG_interpPreG Σ :
    subG interpΣ Σ → interpPreG Σ.
  Proof. solve_inG. Qed.

  Global Instance interpPreG_interpΣ : interpPreG interpΣ.
  Proof. eauto with typeclass_instances. Qed.

  Lemma interp_init `{!interpPreG Σ, hinv:!invGS_gen HasNoLc Σ} t ns nw :
    ⊢ |==> ∃ hi : interpGS Σ, ⌜@iinvgs Σ hi = hinv⌝ ∗
    interp ∅ {[t:=0]} ∅ ∗ initial_sbound t ns ∗ initial_wbound nw ∗ scredits t ns ∗ wcredits nw.
  Proof.
    iStartProof. rewrite /interp.
    iMod (gen_heap_init ∅) as "[% (?&?&Hn)]".
    iMod (own_alloc (● (∅:gmap timestamp nat))) as "[%γ1 X1]".
    { by apply auth_auth_valid. }
    iMod (own_update with "X1") as "(X1 & Hcred)".
    { apply auth_update_alloc.
      apply (alloc_singleton_local_update _ t (ns+0)). all:done. }
    iDestruct "Hcred" as "(Hcred&H0)".

    iMod (own_alloc (● (∅:gset (timestamp * timestamp * timestamp)))) as "[%γ2 X2]".
    { by apply auth_auth_valid. }

    iMod (own_alloc (● (∅:gset (timestamp * timestamp * timestamp)))) as "[%γ3 X3]".
    { by apply auth_auth_valid. }

    iMod (own_alloc (to_agree (t,ns))) as "[%γ4 #?]".
    { done. }

    iMod (own_alloc (to_agree nw)) as "[%γ5 #?]".
    { done. }

    iMod (own_alloc (● (nw:nat) ⋅ ◯ (nw+0))) as "[%γ6 (?&(?&?))]".
    { apply auth_both_valid_2. done. rewrite right_id_L. reflexivity. }

    iModIntro.
    iExists (@InterpG Σ hinv _ _ γ1 _ γ2 γ3 _ γ4 _ γ5 _ γ6).
    iSplitR; first done. iFrame "#∗".
    rewrite sumall_singleton. iFrame.
    iSplitL.
    2:{ iSplitL.
        { iPureIntro. apply set_Forall_empty. }
        { iPureIntro. apply set_Forall_empty. } }
    iSplitR.
    { rewrite insert_empty !dom_singleton_L //. }
    iSplitR.
    { iPureIntro. rewrite targets_empty lookup_insert_eq. set_solver. }
    iSplitL "H0".
    { iApply big_sepM_singleton. iFrame. }
    { rewrite /cascade. rewrite sources_empty big_sepS_empty //. }
  Qed.

End Initialization.
