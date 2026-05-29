From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Export fancy_updates.
From iris.program_logic Require Import weakestpre.
From iris.algebra Require Import gset gmap frac.

From parcas.utils Require Import graph more_iris.
From parcas.lang Require Import syntax reducible invert_step atomic.
From parcas.lang Require Export semantics.
From parcas.logic Require Export pureinv interp.

Set Implicit Arguments.

(* Some ltac *)
Ltac wpg_intros := iIntros (σ c G) "Hi".
Ltac intros_mod := iApply fupd_mask_intro; [ set_solver | iIntros "Hclose"].
Ltac intros_post := iIntros (????? Hstep).
Ltac mod_all H Z := iMod (H with "[%//]") as H; do 2 iModIntro; iMod H as Z.
Ltac close_mod := do 2 iModIntro; iMod "Hclose" as "_"; iModIntro.

Section wpg.
Context `{!interpGS Σ}.

(* ------------------------------------------------------------------------ *)
(* The actual wpg *)

(* [winterp] is the conjunction of the pure correctness [pureinv] and
   the state interpretation [interp]. We separate the two for clarity. *)
Definition winterp g σ c T e : iProp Σ := ⌜pureinv g (dom c) T e⌝ ∗ interp σ c g.

(* As usual, the WP is defined as a guarded fixpoint. [wpg_pre] is
   the "factored-out" version. *)

Definition wpg_pre
  (wpg : coPset -d> task_tree -d> expr -d> (timestamp -d> val -d> iPropO Σ) -d> iPropO Σ) :
  coPset -d> task_tree -d> expr -d> (timestamp -d> val -d> iPropO Σ) -d> iPropO Σ := λ E T e Q,
  (∀ σ c G, winterp G σ c T e ={E,∅}=∗
  match to_val e with
  | Some v => |={∅,E}=> ∃t, ⌜T=Leaf t⌝ ∗ winterp G σ c T e ∗ Q t v
  | None => ⌜reducible σ c G T e⌝ ∗
       (∀ σ' c' G' T' e', ⌜step σ c G T e σ' c' G' T' e'⌝  ={∅}=∗ ▷ |={∅,E}=>
          winterp G' σ' c' T' e' ∗ wpg E T' e' Q)
  end)%I.

Local Instance wpg_pre_contractive : Contractive wpg_pre.
Proof.
  rewrite /wpg_pre /= => n wpg wp' Hwp ? ? e Q.
  repeat (f_contractive || f_equiv); apply Hwp.
Qed.

(* wpg as the fixpoint of wpg_pre *)
Definition wpg : coPset -> task_tree -> expr -> (timestamp -> val -> iProp Σ) -> iProp Σ :=
  fixpoint wpg_pre.

Lemma wpg_unfold E t e Q :
  wpg E t e Q ⊣⊢ wpg_pre wpg E t e Q.
Proof. apply (fixpoint_unfold wpg_pre). Qed.

(* ------------------------------------------------------------------------ *)
(* Structural rules *)

Lemma fupd_wpg E T e Q :
  (|={E}=> wpg E T e Q) -∗
  wpg E T e Q.
Proof.
  iIntros "Hwp".
  rewrite !wpg_unfold /wpg_pre. wpg_intros.
  destruct (to_val e).
  { iMod "Hwp" as "Hwp". by iApply "Hwp". }
  iIntros. iMod "Hwp".
  iApply ("Hwp" with "[$]").
Qed.

Lemma bupd_wpg E T e Q :
  (|==> wpg E T e Q) -∗
  wpg E T e Q.
Proof.
  iIntros "Hwp". iApply fupd_wpg. by iFrame.
Qed.

Lemma wpg_fupd E T e Q :
  wpg E T e (fun t v => |={E}=> Q t v) -∗
  wpg E T e Q.
Proof.
  iIntros "Hwp".
  iLöb as "IH" forall (T e).
  rewrite !wpg_unfold /wpg_pre. wpg_intros.
  destruct (to_val e).
  { iMod ("Hwp" with "[$]") as "Hwp".
    iMod "Hwp" as "[% (?&?&>?)]". intros_mod. iMod "Hclose".
    iExists _. by iFrame. }
  iIntros. iMod ("Hwp" with "[$]") as "(Hr&Hwp)". iModIntro.
  iFrame "Hr". intros_post.
  mod_all "Hwp" "(?&?)". iFrame.
  by iApply "IH".
Qed.

Lemma wpg_strong_mono E T e P Q :
  wpg E T e P -∗
  (∀ t v, P t v ={E}=∗ Q t v) -∗
  wpg E T e Q.
Proof.
  iIntros "Hwp HPQ".
  iLöb as "IH" forall (T e).
  rewrite !wpg_unfold /wpg_pre.
  wpg_intros.
  destruct (to_val e).
  { iMod ("Hwp" with "[$]") as ">[% (->&?&?)]".
    iMod ("HPQ" with "[$]"). intros_mod. iMod "Hclose". iModIntro. iFrame. eauto. }
  { iIntros. iMod ("Hwp" with "[$]") as "(Hr&Hwp)". iFrame "Hr".
    iModIntro. iIntros.
    mod_all "Hwp" "(?&?)". iFrame. iModIntro.
    iApply ("IH" with "[$][$]"). }
Qed.

Lemma wpg_mono E T e P Q :
  wpg E T e P -∗
  (∀ t v, P t v -∗ Q t v) -∗
  wpg E T e Q.
Proof.
  iIntros "Hwp HPQ".
  iApply (wpg_strong_mono with "Hwp").
  iIntros. iApply "HPQ". by iFrame.
Qed.

Lemma wpg_frame_step P E T e Q :
  ¬ is_val e ->
  ▷ P -∗
  wpg E T e Q -∗
  wpg E T e (fun t v => Q t v ∗ P).
Proof.
  iIntros (He) "HP Hwp".
  rewrite !wpg_unfold. wpg_intros.
  iSpecialize ("Hwp" with "[Hi]"); first by iFrame.
  replace (to_val e) with (@None val) by (symmetry; by apply is_val_false).
  iIntros. iMod "Hwp" as "(?&Hwp)". iModIntro. iFrame.
  iIntros. mod_all "Hwp" "(?&?)". iFrame.
  iModIntro. iApply (wpg_mono with "[$]"). iIntros. by iFrame.
Qed.

Lemma wpg_end E T e Q :
  wpg E T e (fun t v => wpg E (Leaf t) v Q) -∗
  wpg E T e Q.
Proof.
  iIntros "Hwp".
  iLöb as "IH" forall (T e).
  rewrite !wpg_unfold /wpg_pre.
  wpg_intros.
  destruct (to_val e) eqn:Eq.
  { iMod ("Hwp" with "[$]") as ">[% (->&?&Hwp)]".
    rewrite wpg_unfold. assert (e=Val v) by (destruct e; naive_solver). subst.
    iMod ("Hwp" with "[$]") as ">[% (%Eq'&?)]". injection Eq'. intros <-.
    iExists t. intros_mod. iMod "Hclose". by iFrame. }
  { iIntros. iMod ("Hwp" with "[$]") as "(Hr&Hwp)". iFrame "Hr".
    iModIntro. iIntros.
    mod_all "Hwp" "(?&?)". iFrame. iModIntro.
    iApply ("IH" with "[$]"). }
Qed.

(* ------------------------------------------------------------------------ *)
(* rules of the wpg *)

Lemma wpg_val E t v Q :
  Q t v -∗ wpg E (Leaf t) (Val v) Q.
Proof.
  iIntros.
  rewrite wpg_unfold.
  wpg_intros. intros_mod. iExists _.  iFrame. by iMod "Hclose".
Qed.

Lemma wpg_if E t (b:bool) e1 e2 Q :
  wpg E (Leaf t) (if b then e1 else e2) Q -∗
  wpg E (Leaf t) (If b e1 e2) Q.
Proof.
  iIntros "Hwp".
  iApply wpg_unfold. wpg_intros; intros_mod.
  iSplitR. { eauto using reducible_if. }
  intros_post. close_mod.
  edestruct invert_step_if as (?&?&?&?&?). done. subst.
  iDestruct "Hi" as "(%&?)". iFrame.
  eauto using pureinv_update_leaf.
Qed.

Lemma wpg_let_val E t x (v:val) e Q :
  wpg E (Leaf t) (subst' x v e) Q -∗
  wpg E (Leaf t) (Let x v e) Q.
Proof.
  iIntros "Hwp".
  iApply wpg_unfold. wpg_intros. intros_mod.
  iSplitR. { eauto using reducible_let_val. }
  intros_post. close_mod.
  edestruct invert_step_let_val as (?&?&?&?&?). done. subst.
  iDestruct "Hi" as "(%&?)". iFrame.
  eauto using pureinv_update_leaf.
Qed.

Lemma to_val_fill_item K e : to_val (fill_item K e) = None.
Proof. destruct K; naive_solver. Qed.

Lemma to_val_Some_inv e v : to_val e = Some v -> e = Val v.
Proof. destruct e; naive_solver. Qed.

Lemma val_inv_final_tree σ G T e σ' G' T' e1 c c' :
  step σ c G T e σ' c' G' T' e1 ->
  is_val e1 ->
  is_leaf T'.
Proof. induction 1; intros; try done; elim_ctx; inversion H; subst; done. Qed.

(* This is a somewhat odd precondition, but I need it for the induction to succeed.
   See [wpg_bind] for a simpler lemma. *)
Lemma wpg_bind_pre E T K e Q:
  (is_val e -> is_leaf T) ->
  wpg E T e (fun t v => wpg E (Leaf t) (fill_item K v) Q) -∗
  wpg E T (fill_item K e) Q.
Proof.
  iIntros (Ht) "Hwp".
  iLöb as "IH" forall (T e Ht).
  rewrite !wpg_unfold.
  wpg_intros.

  iDestruct "Hi" as "(%Hcomp&Hi)".

  assert (pureinv G (dom c) T e) by eauto using pureinv_inv_ctx.

  iMod ("Hwp" with "[Hi]") as "Hwp".
  { by iFrame. }

  destruct (to_val e) eqn:Hvt.
  { apply to_val_Some_inv in Hvt. rewrite Hvt.
    iMod "Hwp" as "[%u (%&(?&?)&Hwp)]".
    subst. rewrite wpg_unfold /wpg_pre.
    iApply ("Hwp" with "[-]"). by iFrame. }

  rewrite to_val_fill_item. iModIntro.
  apply is_val_false in Hvt.
  iDestruct "Hwp" as "(%Hred&Hwp)".
  iSplitR. { eauto using RedCtx. }
  intros_post.

  edestruct invert_step_fill_item as (e1,(?&?)). 1,2:done. subst.
  mod_all "Hwp" "((%&?)&Hwp)". iFrame.
  iSplitR.
  { eauto using step_preserves_pureinv. }

  iModIntro. iApply "IH".
  { iPureIntro. eauto using val_inv_final_tree. }
  iFrame.
Qed.

Lemma wpg_bind K E t e Q :
  wpg E (Leaf t) e (fun t' v => wpg E (Leaf t') (fill_item K v) Q) -∗
  wpg E (Leaf t) (fill_item K e) Q.
Proof. apply wpg_bind_pre. eauto. Qed.

(* We can open invariants around atomic operations. *)
Lemma wpg_atomic E1 E2 t e Q :
  Atomic e ->
  (|={E1,E2}=> wpg E2 (Leaf t) e (fun t' v => |={E2,E1}=> Q t' v )) ⊢ wpg E1 (Leaf t) e Q.
Proof.
  iIntros (Hatomic) "Hwp". rewrite !wpg_unfold /wpg_pre.
  wpg_intros.
  rewrite Atomic_no_val //.
  iMod ("Hwp"  with "[$]") as ">(Hr&Hwp)". iModIntro.
  iFrame "Hr". intros_post.
  mod_all "Hwp" "(?&Hwp)".
  apply Atomic_correct in Hstep; eauto. destruct Hstep as (->&(?,->)).
  rewrite wpg_unfold /wpg_pre. simpl.
  iMod ("Hwp" with "[$]") as ">[% (%&?&>?)]".
  iFrame "%∗". subst. iModIntro.
  iApply wpg_val. inversion H. by iFrame.
Qed.

End wpg.

(* ------------------------------------------------------------------------ *)
(* Proofmode instances *)

Global Instance is_except_0_wp `{!interpGS Σ} E t e Q :
  IsExcept0 (wpg E t e Q).
Proof.
  rewrite /IsExcept0. iIntros. iApply fupd_wpg.
  rewrite -except_0_fupd -fupd_intro //.
Qed.

Global Instance elim_modal_bupd_wp `{!interpGS Σ} E t e p P Q :
  ElimModal True p false (|==> P) P (wpg E t e Q) (wpg E t e Q).
Proof.
  rewrite /ElimModal bi.intuitionistically_if_elim
    (bupd_fupd E) fupd_frame_r bi.wand_elim_r.
  iIntros. by iApply fupd_wpg.
Qed.

Global Instance elim_modal_fupd_wp `{!interpGS Σ} E t e p P Q :
  ElimModal True p false
    (|={E}=> P) P
    (wpg E t e Q) (wpg E t e Q)%I.
Proof.
  rewrite /ElimModal bi.intuitionistically_if_elim fupd_frame_r bi.wand_elim_r.
  iIntros. by iApply fupd_wpg.
Qed.

Global Instance elim_modal_fupd_wp_atomic `{!interpGS Σ} E1 E2 t e p P Q :
  ElimModal (Atomic e) p false
    (|={E1,E2}=> P) P
    (wpg E1 (Leaf t) e Q) (wpg E2 (Leaf t) e (fun t v => |={E2,E1}=> Q t v))%I | 100.
Proof.
  intros ?.
  rewrite bi.intuitionistically_if_elim
    fupd_frame_r bi.wand_elim_r.
  iIntros. iApply (wpg_atomic with "[$]"). eauto.
Qed.

Global Instance add_modal_fupd_wp `{!interpGS Σ} E t e P Q :
  AddModal (|={E}=> P) P (wpg E t e Q).
Proof. rewrite /AddModal fupd_frame_r bi.wand_elim_r. iIntros. by iApply fupd_wpg. Qed.

Global Instance elim_acc_wp_atomic `{!interpGS Σ} {X} E1 E2 t α clock γ e Q :
  ElimAcc (X:=X) (Atomic e)
    (fupd E1 E2) (fupd E2 E1)
    α clock γ (wpg E1 (Leaf t) e Q)
    (λ x, wpg E2 (Leaf t) e (fun t v => |={E2}=> clock x ∗ (γ x -∗? Q t v)))%I | 100.
Proof.
  iIntros (?) "Hinner >Hacc". iDestruct "Hacc" as (x) "[Hα Hclose]".
  iSpecialize ("Hinner" with "[$]").
  iApply (wpg_mono with "[$]").
  iIntros (t' v) ">[Hclock HΦ]". iApply "HΦ". by iApply "Hclose".
Qed.

Global Instance elim_acc_wp_nonatomic `{!interpGS Σ} {X} E t α clock γ e Q :
  ElimAcc (X:=X) True (fupd E E) (fupd E E)
    α clock γ (wpg E (Leaf t) e Q)
    (λ x, wpg E (Leaf t) e (fun t v => |={E}=> clock x ∗ (γ x -∗? Q t v)))%I .
Proof.
  iIntros (_) "Hinner >Hacc". iDestruct "Hacc" as (x) "[Hα Hclose]".
  iApply wpg_fupd.
  iSpecialize ("Hinner" with "[$]").
  iApply (wpg_mono with "[$]").
  iIntros (? v) ">[Hclock HΦ]". iApply "HΦ". by iApply "Hclose".
Qed.
