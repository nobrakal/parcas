From Stdlib Require Import Sorting.Sorting Orders.

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants gen_heap.
From iris.algebra Require Import gmultiset gmap.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp wp_logatom.

From parcas.examples Require Import tactics parfor slice merge_seq merge.

(******************************************************************************)

Definition create : val :=
  λ: BAnon, Alloc 1 VUnit.

Definition push : val :=
  μ: "self" "s" "v",
    let: "h'" := Alloc 2 "v" in
    let: "h" := "s".[0] in
    "h'".[1] <- "h";;
    if: CAS "s" 0 "h" "h'" then VUnit else Tick;; "self" "s" "v".

Definition pop : val :=
  μ: "self" "s",
    let: "h" := "s".[0] in
    if: "h" '== VUnit then VUnit else
      let: "h'" := "h".[1] in
      if: CAS "s" 0 "h" "h'" then "h".[0] else Tick ;; "self" "s".

Class stackG Σ :=
  StackG {
      stack_maxG : inG Σ (agreeR nat); (* the constant m0 = total number of operations *)
      stack_numopG : inG Σ (authUR max_nat); (* monotone lower bound on ops already done *)
      stack_participantsG : inG Σ (authUR nat); (* number of participants *)
      stack_activeG : inG Σ (authUR (gmapUR val (gmultisetUR nat))); (* active tokens *)
    }.

Local Existing Instances stack_maxG stack_numopG stack_participantsG stack_activeG.


(* Four ghost names: [gdone] = ops-already-done counter, [gmax] = total ops m0,
   [gpass] = participant authority, [gact] = active-tokens map. *)
Record gstack := mk_gs { gdone:gname; gmax:gname; gpass : gname; gact : gname }.
Global Instance gstack_eq_dec : EqDecision gstack.
Proof. solve_decision. Qed.
Global Instance gstack_countable : Countable gstack.
Proof.
  apply inj_countable with
    (f:= fun x => (x.(gdone), x.(gmax), x.(gpass), x.(gact)))
    (g:= fun '(x1,x2,x3,x4) => Some (mk_gs x1 x2 x3 x4)).
  intros []; eauto.
Qed.

Section go.

Context `{interpGS Σ, stackG Σ}.

Fixpoint stack_repr_inner (l:loc) (x:val) (xs:list val) : iProp Σ :=
  match xs with
  | nil => l ↦{DfracDiscarded} [x; VUnit]
  | y::ys => ∃ l', l ↦{DfracDiscarded} [x;VLoc l'] ∗ stack_repr_inner l' y ys end.

Local Instance stack_repr_inner_persistent l x xs :
  Persistent (stack_repr_inner l x xs).
Proof.
  revert l x. induction xs as [|x' xs IH]=>//=; apply _.
Qed.

Definition stack_repr (l:loc) (v:val) (xs:list val) : iProp Σ :=
  match xs with
  | nil => ⌜v=VUnit⌝ ∗ l ↦ [VUnit]
  | x::xs => ∃ (l':loc), ⌜v=l'⌝ ∗ l ↦ [VLoc l'] ∗ stack_repr_inner l' x xs end.

(* Persistent lower bound: at least [n] operations have already been done. *)
Definition done_lb γ n :=
  own (gdone γ) (◯ (MaxNat n)).

Definition is_done_lb s n : iProp Σ :=
  ∃ γ, meta s nroot γ ∗ done_lb γ n.

(* The active-tokens invariant, indexed by the current head value [va].
   Each entry [v ↦ x] gathers the active tokens parked on assumed head [v]
   at the observed-op-counts in [x] (a multiset of nats). As long as
   [v = va] the per-token implication is dormant; once [v ≠ va] (the
   head has moved on), each token can collect one work credit and the
   witness [done_lb γ (S i)], which must have been deposited by whoever
   committed the head change. *)
Definition pending γ va : iProp Σ :=
  ∃ (g:gmap val (gmultiset nat)),
    own (gact γ) (● g) ∗
    [∗ map] v ↦ x ∈ g,
      (own (gpass γ) (◯ (size x)) ∗
       [∗ mset] i ∈ x, done_lb γ i ∗ (⌜v≠va⌝ -∗ done_lb γ (S i) ∗ wcredits 1)).

Definition max_ops γ m0 :=
  own (gmax γ) (to_agree m0).

Definition is_max_ops s m0 : iProp Σ :=
  ∃ γ, meta s nroot γ ∗ max_ops γ m0.

(* The op-counter authority. Pins the total [m0] (= [C] in the body)
   and exposes the max-nat authority on the number of ops already done
   (= [C - d]). Here [d] is the number of operations still *remaining*. *)
Local Definition remaining γ d  : iProp Σ :=
  ∃ (C:nat),
    ⌜d <= C⌝ ∗
    max_ops γ C ∗
    own (gdone γ) (● (MaxNat (C - d))).

Definition stack (s:loc) (n:nat) (d:nat) (xs:list val) : iProp Σ :=
  ∃ (γ:gstack) (v:val),
    meta s nroot γ ∗
    remaining γ d ∗
    stack_repr s v xs ∗
    own (gpass γ) (● n) ∗
    pending γ v
.

Definition stack_inv_pat :=
  "(Hw&(%γ&%v&#Hmeta&Hcred&Hst&Hn&Hli))".
Definition stack_inv_pat' :=
  "(Hw&(%γ'&%v'&#Hmeta'&Hcred&Hst&Hn&Hli))".

(* Passive token: the capability to start an operation. *)
Definition passive γ := own (gpass γ) (◯ 1).

Definition is_passive s : iProp Σ :=
  ∃ γ, meta s nroot γ ∗ passive γ.

Local Lemma auth_frag_split γ n :
  own γ (◯ n) -∗
  [∗ nat] _ ∈ [0;n], own γ (◯ 1).
Proof.
  iIntros "X".
  iInduction n as [] "IH".
  { rewrite big_sepN_0 //. }
  iApply big_sepN_snoc. lia.
  replace (S n) with (n+1) by lia.
  iDestruct "X" as"(?&?)". iFrame. by iApply "IH".
Qed.

(* A participant carries enough span credits to pay one [Tick] for every
   operation that may have already happened but it has not yet observed:
   exactly [C - d], where [d] is its observed-op count. *)
Definition participant s t : iProp Σ :=
  ∃ C d, is_max_ops s C ∗ is_done_lb s d ∗ is_passive s ∗ scredits t (C - d).

(* [n] is the number of tasks, [m] is the total number of actions. *)
Lemma create_spec t (n m:nat) :
  ⊢ wp ⊤ t (create VUnit)%T (fun t' v => ∃ s, ⌜t'=t /\ v=VLoc s⌝ ∗ stack s n m nil ∗ [∗ nat] i ∈ [0;n], (∀ t, scredits t m -∗ participant s t)).
Proof.
  iIntros.
  gocall 0.
  iApply wp_fupd.

  iApply wp_mono. iApply wp_alloc. lia.
  iIntros (??) "(->&(%s&->&?&?))". simpl.

  iMod (own_alloc (to_agree m)) as "(%γ2&#?)".
  { constructor. }

  iMod (own_alloc (● (MaxNat 0) ⋅ ◯ (MaxNat 0))) as "(%γ3&?&#X')".
  { apply auth_both_valid_2. constructor. reflexivity. }

  iMod (own_alloc (● n ⋅ ◯ n)) as "(%γ4&?&X'')".
  { apply auth_both_valid_2. constructor. reflexivity. }

  iMod (own_alloc (● ∅)) as "(%γ5&?)".
  { apply auth_auth_valid. done. }

  iMod (meta_set _ _ (mk_gs γ3 γ2 γ4 γ5) nroot with "[$]") as "#?".
  { set_solver. }
  iModIntro.
  iExists _. iSplitR; first done. iFrame "#∗".
  iSplitR "X''".
  { iExists VUnit. simpl.
    rewrite big_sepM_empty Nat.sub_diag. by iFrame. }
  iDestruct (auth_frag_split with "X''") as "?".
  iApply (big_sepN_impl with "[$]").
  iModIntro. iIntros.
  iFrame "#∗". rewrite right_id_L //.
Qed.

Lemma participant_open s t γ :
  meta s nroot γ -∗
  participant s t -∗
  ∃ C d, max_ops γ C ∗ done_lb γ d ∗ passive γ ∗ scredits t (C - d).
Proof.
  iIntros "#Hm (%C&%d&(%&Hm1&?)&(%&Hm2&?)&(%&Hm3&?)&?)".
  iDestruct (meta_agree with "Hm1 Hm") as "->".
  iDestruct (meta_agree with "Hm2 Hm") as "->".
  iDestruct (meta_agree with "Hm3 Hm") as "->".
  iFrame.
Qed.

(* An active token tagged with value [v] and observed-op count [n]. *)
Definition active γ (v:val) (n:nat) : iProp Σ :=
  own (gact γ) (◯ {[v:={[+n+]}]}).

(* Entering a critical section: trade a passive token for an active one
   tagged with the head value the caller has just observed. *)
Lemma passive_to_active γ v n :
  done_lb γ n -∗
  passive γ -∗
  pending γ v ==∗
  pending γ v ∗ active γ v n.
Proof.
  iIntros "#O P [%g (Ha&X)]".
  iMod (own_update with "Ha") as "(?&?)".
  { apply auth_update_alloc with (a':=<[v:=g !!! v ⊎ {[+n+]}]>g) (b':={[v:={[+n+]}]}).
    rewrite lookup_total_alt.
    destruct (g !! v) eqn:Hv.
    { simpl.
      eapply (insert_alloc_local_update (A:=gmultisetUR nat)). done. done.
      apply gmultiset_local_update. multiset_solver. }
    { simpl. rewrite left_id_L. by apply alloc_singleton_local_update. } }
  iFrame. iModIntro.
  rewrite lookup_total_alt.
  destruct (g !! v) eqn:Hv.
  { rewrite -{1}(insert_id _ _ _ Hv).
    rewrite !big_sepM_insert_delete. simpl.
    iDestruct "X" as "((X1&X2)&?)". iFrame.
    iCombine "X1 P" as "X1".
    rewrite gmultiset_size_disj_union gmultiset_size_singleton. iFrame.
    rewrite big_sepMS_singleton. iFrame "#". by iIntros. }
  { iApply big_sepM_insert. done. iFrame.
    rewrite gmultiset_size_disj_union gmultiset_size_singleton gmultiset_size_empty.
    iFrame. simpl. rewrite left_id_L big_sepMS_singleton.
    iFrame "#". by iIntros. }
Qed.

Local Lemma Some_included_gmn (a b:gmultiset nat) :
  Some a ≼ Some b -> a ≼ b.
Proof.
  intros Ha. rewrite Some_included in Ha.
  destruct Ha as [Ha|Ha].
  { apply leibniz_equiv in Ha. rewrite Ha //.
    exists ∅. rewrite right_id_L //. }
  { done. }
Qed.

Local Lemma gmap_unreg γ (g:gmap val (gmultiset nat)) n v :
  own (gact γ) (● g) -∗
  active γ v n ==∗
  ∃ x, ⌜g !! v = Some (x ⊎ {[+n+]})⌝ ∗ own (gact γ) (● <[v:=x]>g).
Proof.
  iIntros "Ha Hf".
  iDestruct (own_valid_2 with "Ha Hf") as "%Hv".
  apply auth_both_valid_discrete in Hv. destruct Hv as (Hv&_).
  apply singleton_included_l in Hv. destruct Hv as (x&Hv&Hx).
  apply Some_included_gmn in Hx.
  destruct Hx as (x'&Hx'). apply leibniz_equiv in Hx',Hv.
  iExists x'.
  iMod (own_update_2 with "Ha Hf") as "(Ha&_)".
  { apply auth_update with (a':=<[v := x']>g) (b':={[v:=∅]}).
    eapply singleton_local_update. done.
    apply gmultiset_local_update. multiset_solver. }
  iFrame. rewrite Hv Hx' gmultiset_op comm_L //.
Qed.

Lemma use_done_lb γ d i :
  own (gdone γ) (● MaxNat d) -∗ done_lb γ i -∗  ⌜i ≤ d⌝.
Proof.
  iIntros "X1 X2".
  iDestruct (own_valid_2 with "X1 X2") as "%Hi'".
  apply auth_both_valid_discrete in Hi'. destruct Hi' as (Hi'&_).
  apply max_nat_included in Hi'. iPureIntro. done.
Qed.

Lemma use_own_auth_nat γ n m:
  own γ (● n) -∗ own γ (◯ m) -∗ ⌜m ≤ n⌝.
Proof.
  iIntros "X1 X2".
  iDestruct (own_valid_2 with "X1 X2") as "%Hv".
  apply auth_both_valid_discrete in Hv. destruct Hv as (Hv&_).
  apply nat_included in Hv. done.
Qed.

Local Lemma wcredits_split_mset `{Countable K} (x:gmultiset K) :
  wcredits (size x) -∗
  [∗ mset] _ ∈ x, wcredits 1.
Proof.
  iIntros "X".
  iInduction x as [] "IH" using gmultiset_ind.
  { done. }
  { rewrite gmultiset_size_disj_union gmultiset_size_singleton.
    iDestruct "X" as "(?&?)".
    rewrite big_sepMS_disj_union big_sepMS_singleton. iFrame.
    by iApply "IH". }
Qed.

(* Commit branch: the operation succeeded, the head moves from [v] to [v'].
   The committer brings [P-1] work credits (where [P] is the total number of
   participants) and deposits one of them, together with the freshly-bumped
   [done_lb γ (S d)] witness, into each of the at-most-[P-1] other active
   tokens still parked on the old head [v].  In exchange, the committer
   bumps the done-counter to [S d] and trades its own active token back for
   a passive one. *)
Lemma active_to_passive_commit v' P γ v n d :
  own (gpass γ) (●P) -∗
  own (gdone γ) (● (MaxNat d)) -∗
  pending γ v -∗
  wcredits (P-1) -∗
  active γ v n ==∗
  own (gpass γ) (●P) ∗ own (gdone γ) (● (MaxNat (S d))) ∗ pending γ v' ∗ passive γ.
Proof.
  iIntros "HP Hmax (%&Ha&X) Hw Hf ".

  iMod (gmap_unreg with "Ha Hf") as "(%x&%Hx&Ha)".

  rewrite -{1}(insert_id _ _ _ Hx).
  rewrite !big_sepM_insert_delete.
  iDestruct "X" as "((X&X')&Hback)".

  iDestruct (use_own_auth_nat with "[$][$]") as "%".

  rewrite gmultiset_size_disj_union gmultiset_size_singleton.
  iDestruct "X" as "(X&?)". iFrame.

  rewrite big_sepM_insert_delete. iFrame.
  rewrite big_sepMS_disj_union.
  iDestruct "X'" as "(X'&_)".

  iAssert (⌜set_Forall (fun i => i ≤ d) x⌝ )%I as "%Hx'".
  { iIntros (i Hi).
    iDestruct (big_sepMS_elem_of with "X'") as "(?&_)". done.
    iApply (use_done_lb with "[$][$]"). }

  iMod (own_update with "Hmax") as "(Hmax&Hwit)".
  { apply auth_update_alloc with (a':=MaxNat (S d)).
    apply max_nat_local_update. simpl. lia. }

  iDestruct "Hwit" as "#Hwit". iFrame. iModIntro.
  iSplitR "Hback".
  { rewrite gmultiset_size_disj_union gmultiset_size_singleton in H1.
    iDestruct (wcredits_le (size x) with "Hw") as "Hw". lia.
    iDestruct (wcredits_split_mset with "Hw") as "Hw".
    iCombine "X' Hw" as "X". rewrite -big_sepMS_sep.
    iApply (big_sepMS_impl with "X"). iModIntro. iIntros (? U) "((?&_)&?)".
    iFrame. apply Hx' in U. iIntros.
    replace (MaxNat (S d)) with (MaxNat (S d) ⋅ MaxNat (S x0)).
    iDestruct "Hwit" as "(?&?)". done.
    rewrite max_nat_op. f_equal. lia. }
  { iApply (big_sepM_impl with "[$]").
    iModIntro. iIntros (?? Hx'') "(X1&X2)".
    iFrame. iApply (big_sepMS_impl with "[$]").
    iModIntro. iIntros (??) "(?&X)".
    iSpecialize ("X" with "[%]").
    { intros ->. rewrite lookup_delete_eq // in Hx''. }
    by iFrame. }
Qed.

(* Retry branch: the CAS failed because the head is now [v'] ≠ [v].  The
   dormant implication of our active token fires: we collect one work
   credit (to pay the [Tick]) and the witness [done_lb γ (S n)] (proof
   that at least one new op has committed since we parked), and trade
   the active token back for a passive one. *)
Lemma active_to_passive_retry v' γ v n :
  v ≠ v' ->
  pending γ v' -∗
  active γ v n ==∗
  pending γ v' ∗ wcredits 1 ∗ passive γ ∗ done_lb γ (S n).
Proof.
  iIntros (?) "(%&Ha&X) Hf ".

  iMod (gmap_unreg with "Ha Hf") as "(%x&%Hv&Ha)".
  iModIntro.

  rewrite -{1}(insert_id _ _ _ Hv).
  rewrite !big_sepM_insert_delete.
  iDestruct "X" as "((X&X')&Hback)".

  rewrite big_sepMS_disj_union big_sepMS_singleton.
  iDestruct "X'" as "(?&_&HK)".
  iDestruct ("HK" with "[%//]") as "(?&?)".

  rewrite gmultiset_size_disj_union gmultiset_size_singleton.
  iDestruct "X" as "(X&?)". iFrame.
  iApply big_sepM_insert_delete. iFrame.
Qed.

Local Lemma stack_load_head t s v xs :
  stack_repr s v xs -∗
  wp ∅ t (#s.[^0]) (fun t' v' => ⌜t'=t /\ v'=v⌝ ∗ stack_repr s v xs).
Proof.
  iIntros "Hs".
  destruct xs; simpl.
  { iDestruct "Hs" as "(->&Hl)".
    iApply (wp_mono with "[Hl]").
    iApply (wp_load with "Hl"). 1,2:done.
    iIntros (??) "((->&->)&?)". by iFrame. }
  { iDestruct "Hs" as "(%l'&->&Hl&?)".
    iApply (wp_mono with "[Hl]").
    iApply (wp_load with "Hl"). 1,2:done.
    iIntros (??) "((->&->)&?)". by iFrame. }
Qed.

Lemma stack_repr_push_suc t (s l:loc) v xs x :
  stack_repr s v xs -∗
  l ↦ [x; v] -∗
  wp ∅ t (CAS s 0 v l)%T (fun t' v' => ⌜t'=t /\ v'=true⌝ ∗ stack_repr s l (x::xs))%I.
Proof.
  iIntros "Hs Hl".
  iMod (pointsto_persist with "Hl") as "#Hl".
  destruct xs; simpl.
  { iDestruct "Hs" as "(->&Hs)".
    iApply (wp_mono with "[Hs]").
    iApply (wp_cas with "Hs"). 3:done. 1,2:done.
    iIntros (??) "((->&->)&?)". simpl. by iFrame "#∗". }
  { iDestruct "Hs" as "(%l'&->&Hs&?)".
    iApply (wp_mono with "[Hs]").
    iApply (wp_cas with "Hs"). 3:done. 1,2:done.
    iIntros (??) "((->&->)&?)".
    rewrite !bool_decide_eq_true_2 //. simpl.
    rewrite decide_True //. simpl. by iFrame "#∗". }
Qed.

Lemma stack_repr_push_fail t (s:loc) (v v' v'':val) xs :
  v' ≠ v ->
  stack_repr s v xs -∗
  wp ∅ t (CAS s 0 v' v'')%T (fun t' v' => ⌜t'=t /\ v'=false⌝ ∗ stack_repr s v xs)%I.
Proof.
  iIntros (?) "Hs".
  destruct xs; simpl.
  { iDestruct "Hs" as "(->&Hs)".
    iApply (wp_mono with "[Hs]").
    iApply (wp_cas with "Hs"). 3:done. 1,2:done.
    iIntros (??) "((->&->)&?)". simpl.
    rewrite decide_False // bool_decide_eq_false_2 //. by iFrame. }
  { iDestruct "Hs" as "(%l'&->&Hs&?)".
    iApply (wp_mono with "[Hs]").
    iApply (wp_cas with "Hs"). 3:done. 1,2:done.
    iIntros (??) "((->&->)&?)".
    rewrite decide_False // bool_decide_eq_false_2 //. by iFrame. }
Qed.

Lemma max_ops_agree γ c1 c2 :
  max_ops γ c1 -∗ max_ops γ c2 -∗ ⌜c1=c2⌝.
Proof.
  iIntros "X1 X2".
  iDestruct (own_valid_2 with "X1 X2") as "%Hv".
  apply to_agree_op_valid_L in Hv. done.
Qed.

Local Open Scope atriple_scope.
Lemma push_spec t (s:loc) (n:nat) (x:val) :
  ATRIPLE (push s x)%T
  TIMESTAMP t
  WITH ⊤,∅
  <<< participant s t | ∀∀ m xs, wcredits (n-1) ∗ stack s n (m+1) xs >>>
  <<< stack s n m (x::xs) | fun t' v =>  ⌜t'=t /\ v=VUnit⌝ ∗ participant s t >>>.
Proof.
  iIntros "Hs".
  iIntros (Φ) "AU".

  iLöb as "IH".

  gocall 1. fold push.

  iApply wp_let.
  iApply (wp_mono with "[]").
  iApply wp_alloc. lia.
  iIntros (??) "(->&%l&->&Hl&_)". simpl.

  iApply wp_let.
  iMod "AU" as (m xs) "(I&[AU _])". constructor.
  iDestruct "I" as stack_inv_pat.

  iDestruct (participant_open with "Hmeta Hs") as "(%C&%d&#Hmax&#Ho&Hp&Hsc)".

  iMod (passive_to_active with "Ho Hp Hli") as "(Hli&Hwit)".

  iApply (wp_mono with "[Hst]").
  iApply (stack_load_head with "Hst").
  iIntros (??) "((->&->)&Hst)".

  iMod ("AU" with "[Hw Hcred Hst Hn Hli]") as "AU".
  { iFrame "Hw Hcred". iFrame "# ∗". }
  iModIntro. simpl.
  clear m xs.

  iApply wp_let.
  iApply (wp_mono with "[Hl]").
  iApply (wp_store with "Hl"). done.
  iIntros (??) "((->&->)&Hl)". simpl.

  iApply (wp_bind (CtxIf _ _)).

  iMod "AU" as (m xs) "(I&AU)". constructor.
  iDestruct "I" as stack_inv_pat'.
  iDestruct (meta_agree with "Hmeta' Hmeta") as "->". iClear "Hmeta'".

  iDestruct "Hcred" as "(%C'&%d'&X2&X3)".
  iDestruct (max_ops_agree with "X2 Hmax") as "->".

  (* Will the CAS succeed? *)
  destruct_decide (decide (v'=v)).
  { subst v'. iClear "IH".

    iApply (wp_mono with "[Hl Hst]").
    { iApply (stack_repr_push_suc with "Hst Hl"). }
    iIntros (??) "((->&->)&Hst)".

    (* We're gonna commit *)
    iDestruct "AU" as "[_ AU]".

    iMod (active_to_passive_commit l with "Hn X3 Hli Hw Hwit") as "(Hn&X3&Hli&Hp)".
    replace (S (C - (m + 1))) with (C - m) by lia.

    iMod ("AU" with "[X2 X3 Hst Hn Hli]") as "AU".
    { iFrame "#∗". iPureIntro. lia. }

    iModIntro. simpl. iApply wp_if. iApply wp_val. iApply "AU".
    iSplitR; first done. iFrame "#∗". }
  { iApply (wp_mono with "[Hst]").
    { iApply (stack_repr_push_fail with "Hst"). done. }
    iIntros (??) "((->&->)&Hst)".

    (* We're gonna reboot *)
    iDestruct "AU" as "[AU _]".

    iMod (active_to_passive_retry with "Hli Hwit") as "(Hli&Hw'&Hp&#Ho')". done.

    iDestruct (use_done_lb with "[$] Ho'") as "%".

    replace (C - d) with ((C - S d) + 1) by lia.
    iDestruct "Hsc" as "(Hsc&H1)".

    iMod ("AU" with "[Hw X2 X3 Hst Hn Hli]") as "AU".
    { iFrame "#∗". iPureIntro. lia. }
    iModIntro.

    iApply wp_if.
    iApply wp_let.
    iApply (wp_mono with "[H1 Hw']").
    iApply (wp_tick with "Hw' H1").
    iIntros (??) "(->&->)". simpl.

    iApply ("IH" with "[Hsc Hp] AU").
    { iFrame "#∗". } }
Qed.

Lemma stack_repr_nil s v :
  stack_repr s v [] -∗ ⌜v=VUnit⌝.
Proof.
  iIntros "(->&_)". done.
Qed.

Lemma stack_repr_inner_inj l x1 x2 xs1 xs2 :
  stack_repr_inner l x1 xs1 -∗
  stack_repr_inner l x2 xs2 -∗
  ⌜x1=x2 /\ xs1=xs2⌝.
Proof.
  revert l x1 x2 xs2.
  induction xs1 as [|y1 ys1 IH]; intros l x1 x2 [|y2 ys2]; simpl; iIntros "H1 H2".
  - iDestruct (pointsto_agree with "H1 H2") as "%Heq".
    iPureIntro. split; [congruence|done].
  - iDestruct "H2" as "(%l'&H2&?)".
    iDestruct (pointsto_agree with "H1 H2") as "%". congruence.
  - iDestruct "H1" as "(%l'&H1&?)".
    iDestruct (pointsto_agree with "H1 H2") as "%". congruence.
  - iDestruct "H1" as "(%l1&Hl1&Hrest1)".
    iDestruct "H2" as "(%l2&Hl2&Hrest2)".
    iDestruct (pointsto_agree with "Hl1 Hl2") as "%Heq".
    assert (x1 = x2) as -> by congruence.
    assert (l1 = l2) as -> by congruence.
    iDestruct (IH with "Hrest1 Hrest2") as "(->&->)".
    done.
Qed.

Lemma pop_spec t (s:loc) (n:nat) :
  ATRIPLE (pop s)%T
  TIMESTAMP t
  WITH ⊤,∅
  <<< participant s t | ∀∀ m x xs, wcredits (n-1) ∗ stack s n (m+1) (x::xs) >>>
  <<< stack s n m xs | fun t' v => ⌜v = x⌝ ∗ participant s t >>>.
Proof.
  iIntros "Hs".
  iIntros (Φ) "AU".

  iLöb as "IH".

  gocall 0. fold pop.

  iApply wp_let.
  iMod "AU" as (m x xs) "(I&AU)". constructor.
  iDestruct "I" as stack_inv_pat.

  iApply (wp_mono with "[Hst]").
  iApply (stack_load_head with "Hst").
  iIntros (??) "((->&->)&Hst)".

  (* We're gonna reboot *)
  iDestruct "AU" as "[AU _]".

  iDestruct (participant_open with "Hmeta Hs") as "(%C&%d&#Hmax&#Ho&Hp&Hsc)".
  iMod (passive_to_active with "Ho Hp Hli") as "(Hli&Hwit)".

  iDestruct "Hst" as "(%l'&->&Hst&#Hrepr)".

  iMod ("AU" with "[Hw Hcred Hst Hn Hli]") as "AU".
  { iFrame "Hw Hcred". by iFrame "# ∗". }
  iModIntro. simpl. clear m.

  iApply (wp_bind (CtxIf _ _)).
  wp_call_prim. simpl. iApply wp_if.

  iApply wp_let.
  iApply (wp_mono _ _ _ (fun t' v => ⌜t'=t⌝ ∗ match xs with nil => ⌜v=VUnit⌝ | x::xs => ∃ l', ⌜v=VLoc l'⌝ ∗ stack_repr_inner l' x xs end)%I).
  { destruct xs.
    { iApply (wp_mono with "[Hrepr]").
      iApply (wp_load with "Hrepr"). 1,2:done.
      iIntros (??) "((->&->)&_)". done. }
    { iDestruct "Hrepr" as "(%l''&H&Hrepr)".
      iApply (wp_mono with "[H]").
      iApply (wp_load with "H"). 1,2:done.
      iIntros (??) "((->&->)&?)". by iFrame "#". } }

  iIntros (??) "(->&Hv)". simpl.

  iApply (wp_bind (CtxIf _ _)).
  iMod "AU" as (m y ys) "(I&AU)". constructor.

  iDestruct "I" as stack_inv_pat'.
  iDestruct (meta_agree with "Hmeta' Hmeta") as "->". iClear "Hmeta'".
  iDestruct "Hst" as "(%l''&->&Hst&#Hrepr')".

  iDestruct "Hcred" as "(%C'&%d'&X1&X2)".
  iDestruct (max_ops_agree with "X1 Hmax") as "->".

  (* Will the CAS succeed? *)
  destruct_decide (decide (l''=l')).
  { subst. iClear "IH".
    (* We're gonna commit! *)

    iDestruct "AU" as "[_ AU]".

    iApply (wp_mono with "[Hst]").
    { iApply (wp_cas with "Hst"). 3:done. all:done. }
    iIntros (??) "((->&->)&Hst)". simpl.
    case_decide as X; last done. clear X.
    rewrite bool_decide_eq_true_2 //. simpl.

    iMod (active_to_passive_commit with "Hn X2 Hli Hw Hwit") as "(Hn&X2&Hli&Hp)".

    iDestruct (stack_repr_inner_inj with "Hrepr' Hrepr") as "(->&->)".

    replace (S (C - (m + 1))) with (C - m) by lia.

    iMod ("AU" with "[X1 X2 Hst Hn Hli Hv]") as "AU".
    { iExists _,v. iFrame "#∗".
      iSplitR; first (iPureIntro; lia).
      destruct xs.
      { iDestruct "Hv" as "->". by iFrame. }
      { iDestruct "Hv" as "(%l'''&->&Hv)". by iFrame "#∗". } }

    iModIntro. simpl. iApply wp_if.

    iApply (wp_mono _ _ _ (fun t' v => ⌜t'=t /\ v =x⌝)%I).
    { destruct xs.
      { iApply (wp_mono with "[Hrepr]").
        iApply (wp_load with "Hrepr"). 1,2:done.
        iIntros (??) "((->&->)&_)". done. }
      { iDestruct "Hrepr" as "(%l''&H&Hrepr)".
        iApply (wp_mono with "[H]").
        iApply (wp_load with "H"). 1,2:done.
        iIntros (??) "((->&->)&?)". by iFrame "#". } }
    iIntros (??) "(->&->)". simpl.
    iApply "AU". iSplitR; first done. iFrame "#∗". }
  { (* We're gonna reboot *)
    iDestruct "AU" as "[AU _]".

    iApply (wp_mono with "[Hst]").
    { iApply (wp_cas with "Hst"). 3:done. all:done. }
    iIntros (??) "((->&->)&Hst)". simpl.
    rewrite bool_decide_eq_false_2; last naive_solver. simpl.
    case_decide as X.
    { exfalso. naive_solver. }
    clear X.

    iMod (active_to_passive_retry with "Hli Hwit") as "(Hli&Hw'&Hp&#Ho')".
    naive_solver.

    iDestruct (use_done_lb with "[$] Ho'") as "%".

    replace (C - d) with ((C - S d) + 1) by lia.
    iDestruct "Hsc" as "(Hsc&H1)".

    iMod ("AU" with "[Hw X1 X2 Hst Hn Hli]") as "AU".
    { by iFrame "#∗". }
    iModIntro.

    iApply wp_if.
    iApply wp_let.
    iApply (wp_mono with "[H1 Hw']").
    iApply (wp_tick with "Hw' H1").
    iIntros (??) "(->&->)". simpl.

    iApply ("IH" with "[Hsc Hp] AU").
    { iFrame "#∗". } }
Qed.

Lemma transfer_participant E s t e Q :
  participant s t -∗
  wp E t e (fun t' v => participant s t' -∗ Q t' v) -∗
  wp E t e Q.
Proof.
  iIntros "(%&%&?&?&?&?) Hwp".
  iApply (wp_transfer with "[$]").
  iApply (wp_mono with "Hwp"). iIntros (??) "Q ?".
  iApply "Q". iFrame.
Qed.

End go.
