From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Export fancy_updates.
From iris.program_logic Require Import weakestpre.
From iris.algebra Require Import gset gmap frac.

From parcas.lang Require Import syntax semantics reducible.
From parcas Require Import wpg interp wp.

(******************************************************************************)
(* We define the span and show how to bound it. *)

Section span.

Inductive path `{Countable A} : (gset (A*A)) -> gmap A nat -> A -> nat -> A -> Prop :=
| POne : forall g c x, path g c x (c !!! x) x
| PCons : forall g c n' x y z,
  edge g x y ->
  path g c y n' z ->
  path g c x (c !!! x + n') z.

(* span is difficult to compute within Rocq.
   Instead, we bound it using an extensional predicate. *)
Definition span_bounded (g:graph) (c:cmap) (t:timestamp) (n:nat) :=
  forall n' t',
  path g c t n' t' ->
  n' <= n.

End span.

Section span_corr.
Context `{!interpGS Σ}.

Lemma gmap_auth_confront_elem {γ} (m:gmap timestamp nat) (k:timestamp) (v:nat) :
  own γ (● m) -∗
  own γ (◯ {[k:=v]}) -∗
  ⌜Some v ≼ m !! k⌝.
Proof.
  iIntros "X1 X2".
  iDestruct (own_valid_2 with "X1 X2") as "%Hv".
  apply auth_both_valid_discrete in Hv. destruct Hv as (Hv&_).
  rewrite lookup_included in Hv. specialize (Hv k).
  rewrite lookup_singleton_eq in Hv. done.
Qed.

Local Lemma use_interp_span g c c0 :
  dom c = dom c0 ->
  auth_span c0 -∗
  interp_span_current c -∗
  cascade g c0 -∗
  ⌜∀ t n, c0 !! t = Some n -> span_bounded g c t n⌝.
Proof.
  iIntros (D1) "X1 X2 X4".
  iIntros (t n H0t n' t' Hpath).
  iInduction Hpath as [|] "IH" forall (n H0t); simpl.
  all:assert (is_Some (c !! x)) as (n0,Hmt); first (apply elem_of_dom; rewrite D1; by apply elem_of_dom).
  { iDestruct (big_sepM_lookup_acc with "X2") as "(X3&X2)". done.
    iDestruct (gmap_auth_confront_elem with "X1 X3") as "%Hv".
    rewrite H0t Some_included_total nat_included in Hv. iPureIntro.
    rewrite lookup_total_alt Hmt //. }
  { iDestruct (big_sepM_lookup_acc with "X2") as "(X3&X2)". done.
    iDestruct (big_sepS_elem_of_acc _ _ x with "X4") as "(Hwand&X4)".
    { apply elem_of_sources. eauto. }
    iDestruct "Hwand" as "[%n'' (X5&%Hin)]".
    destruct (Hin _ H) as (n'''&?&?).
    iCombine "X3 X5" as "X".
    iDestruct (gmap_auth_confront_elem with "X1 X") as "%Hv".
    rewrite H0t Some_included_total nat_included in Hv.
    iDestruct "X" as "(X3&X5)".
    iSpecialize ("X4" with "[X5]"). iFrame. eauto.
    iSpecialize ("X2" with "[X3]"). iFrame. eauto.
    iDestruct ("IH" with "[%//][%] X1 X2 X4") as "%". done.
    iPureIntro. rewrite lookup_total_alt Hmt. simpl. lia. }
Qed.

Local Lemma initial_bound_use g m0 t n :
  init_span g m0 -∗
  initial_sbound t n -∗
  ⌜m0 !! t = Some n⌝.
Proof.
  iIntros "[%t' [%n' (X'&(_&%Hpure))]] X".
  iDestruct (own_valid_2 with "X' X") as "%Hv".
  iPureIntro. apply to_agree_op_valid_L in Hv. naive_solver.
Qed.

Lemma initial_bound_deduce σ c g t n :
  interp σ c g -∗
  initial_sbound t n -∗
  ⌜span_bounded g c t n⌝.
Proof.
  iIntros "Hi Ho'". destruct_interp "Hi". destruct_interp_span "Hs".
  iDestruct (initial_bound_use with "Ho [$]") as "%".
  iDestruct (use_interp_span with "[$][$][$]") as "%". done.
  eauto.
Qed.

End span_corr.

(******************************************************************************)
(* Adequacy *)

Section pre_adequacy.

Context `{!interpGS Σ}.

Definition work_bounded (c:gmap timestamp nat) n :=
  sumall c ≤ n.

Lemma initial_wbound_deduce σ c g n :
  interp σ c g -∗
  initial_wbound n -∗
  ⌜work_bounded c n⌝.
Proof.
  iIntros "Hi Ho'". destruct_interp "Hi".
  iDestruct "Hw" as "(%&?&Ha&?)".
  iDestruct (own_valid_2 with "Ho' [$]") as "%Hv".
  apply to_agree_op_valid_L in Hv. subst.

  iDestruct (own_valid_2 with "Ha [$]") as "%Hv".
  apply auth_both_valid_discrete in Hv. destruct Hv as (Hv&_).
  iPureIntro. apply nat_included in Hv. done.
Qed.

Definition adequate_pre t0 nw ns σ c g T e Q : iProp Σ :=
  ⌜work_bounded c nw /\ span_bounded g c t0 ns⌝ ∗
  match to_val e with
  | Some v => ∃ t, ⌜T=Leaf t⌝ ∗ Q t v
  | None => ⌜reducible σ c g T e⌝ end.

Lemma wpg_progress t0 nw ns σ c g E T e Q :
  ⌜pureinv g (dom c) T e⌝ ∗ interp σ c g ∗ initial_wbound nw ∗ initial_sbound t0 ns ∗ wpg E T e Q ={E, ∅}=∗
  adequate_pre t0 nw ns σ c g T e Q.
Proof.
  iIntros "(Hc&Hi&Ho&Hw&Hwp)".
  rewrite wpg_unfold /wpg_pre /adequate_pre.

  iDestruct (initial_bound_deduce with "Hi [$]") as "%". iClear "Hw".
  iDestruct (initial_wbound_deduce with "Hi [$]") as "%". iClear "Ho".

  destruct (to_val e) eqn:Ht.
  { destruct e; inversion Ht. subst v0.
    iMod ("Hwp" with "[-]") as ">[% (->&?&?)]". iFrame.
    intros_mod. eauto. }
  iMod ("Hwp" with "[$]") as "[%Hred Hwp]". eauto.
Qed.

Definition step '(x1,x2,x3,x4,x5) '(y1,y2,y3,y4,y5) := step x1 x2 x3 x4 x5 y1 y2 y3 y4 y5.

Lemma wpg_preservation n E e σ e' σ' Q g g' c c' T T' :
  nsteps step n (σ,c,g,T,e) (σ',c',g',T',e') ->
  ⌜pureinv g (dom c) T e⌝ ∗ interp σ c g ∗ wpg E T e Q ={E,∅}=∗ |={∅}▷=>^n |={∅,E}=>
  ⌜pureinv g' (dom c') T' e'⌝ ∗ interp σ' c' g' ∗ wpg E T' e' Q.
Proof.
  revert σ c g T e Q.
  induction n; intros σ c g T e Q;
    inversion 1; subst;
    iIntros "(%Hcorr&Hi&Hwp)".
  { iApply fupd_mask_intro. set_solver. iIntros "Hclose". iFrame.
    iMod "Hclose". eauto. }
  { destruct y as ((((?,?),?),?),?).
    rewrite wpg_unfold /wpg_pre. simpl.
    assert (to_val e = None) as ->.
    { apply is_val_false. eapply step_no_val. eauto. }
    iMod ("Hwp" with "[Hi]") as "[_ Hwp]". by iFrame.
    iModIntro. iMod ("Hwp" with "[%//]") as "Hwp". do 2 iModIntro.
    iMod "Hwp" as "((?&?)&?)".
    iMod (IHn with "[$]") as "?".
    all:eauto. }
Qed.

Lemma wpg_adequacy_pre n t0 nw ns E e σ e' σ' Q g g' c c' T T' :
  nsteps step n (σ,c,g,T,e) (σ',c',g',T',e') ->
  ⌜pureinv g (dom c) T e⌝ ∗ interp σ c g ∗ initial_wbound nw ∗ initial_sbound t0 ns ∗ wpg E T e Q
  ={E,∅}=∗ |={∅}▷=>^n |={∅}=>
  adequate_pre t0 nw ns σ' c' g' T' e' Q.
Proof.
  iIntros (Hsteps) "(Hc&Hi&Hw&Hs&Hwp)".
  iMod (wpg_preservation with "[Hc Hi Hwp]") as "?".
  { apply Hsteps. }
  { iFrame. }
  iModIntro.
  iApply (step_fupdN_wand with "[$]").
  iIntros ">(%&?&?)". subst.
  iMod (wpg_progress with "[-]") as "?".
  { iFrame. iPureIntro. eauto. }
  by iFrame.
Qed.

End pre_adequacy.

Import Initialization.

(* ------------------------------------------------------------------------ *)
(* Final theorems *)

Definition adequate σ α G T e Q :=
  match to_val e with
  | Some v => exists t, T = Leaf t /\ Q t v
  | None => reducible σ α G T e end.

Lemma wpg_adequacy_open `{!interpPreG Σ} t0 nw ns e σ' c' g' T' e' Q :
  rtc step (∅,{[t0:=0]},∅,Leaf t0,e) (σ',c',g',T',e') ->
  (∀ `{!interpGS Σ},
     wcredits nw ∗ scredits t0 ns ⊢ wpg ⊤ (Leaf t0) e (fun t' v => ⌜Q t' v⌝)) ->
  work_bounded c' nw /\ span_bounded g' c' t0 ns /\ adequate σ' c' g' T' e' Q.
Proof.
  intros Hsteps Hwp.
  apply rtc_nsteps in Hsteps.
  destruct Hsteps as (m,Hsteps).

  eapply pure_soundness.
  apply (@step_fupdN_soundness_no_lc _ _ _ _ (S m) 0). iIntros.

  iMod (interp_init t0 ns nw) as "[%HinterpGS [%He (Hi&#?&#?&?&?)]]".

  iDestruct (Hwp HinterpGS with "[$]") as "Hwp".

  iDestruct (@wpg_adequacy_pre _ _ m with "[Hi Hwp]") as "Hadequate".
  { eauto. }
  { iFrame "Hi". iFrame "#∗".
    iPureIntro. constructor.
    { eauto using comptree. }
    { unfold has_no_loop, loop. set_solver. }
    { rewrite /vertices set_fold_empty. set_solver. }
    { set_solver. }
    { rewrite sources_empty. set_solver. } }

  rewrite -He.

  iApply (fupd_mono _ _ with "Hadequate").
  iIntros.

  rewrite step_fupdN_S_fupd. simpl. do 2 iModIntro.
  iModIntro. iStopProof. apply step_fupdN_mono. iIntros ">Hwp !>".
  rewrite /adequate_pre /adequate.
  destruct (to_val e').
  { iDestruct "Hwp" as "((%&%)&%&%&%)". subst. eauto 10. }
  { iDestruct "Hwp" as "((%&%)&%)". eauto. }
  Unshelve. apply _.
Qed.

(* The main theorem *)
Theorem wpg_adequacy t0 ns nw e σ' c' g' T' e' Q :
  rtc step (∅,{[t0:=0]},∅,Leaf t0,e) (σ',c',g',T',e') ->
  (∀ `{!interpGS Σ},
     wcredits nw ∗ scredits t0 ns ⊢ wpg ⊤ (Leaf t0) e (fun t' v => ⌜Q t' v⌝)) ->
  work_bounded c' nw /\ span_bounded g' c' t0 ns /\ adequate σ' c' g' T' e' Q.
Proof.
  intros Hrtc Hwp. eapply wpg_adequacy_open; eauto 10.
Qed.

Theorem wp_adequacy t0 ns nw e σ' c' g' T' e' Q :
  rtc step (∅,{[t0:=0]},∅,Leaf t0,e) (σ',c',g',T',e') ->
  (∀ `{!interpGS Σ},
     wcredits nw ∗ scredits t0 ns ⊢ wp ⊤ t0 e (fun t' v => ⌜Q t' v⌝)) ->
  work_bounded c' nw /\ span_bounded g' c' t0 ns /\ adequate σ' c' g' T' e' Q.
Proof.
  intros Hrtc Hwp. eapply wpg_adequacy_open; eauto 10.
Qed.
