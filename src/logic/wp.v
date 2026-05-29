From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Export fancy_updates.
From iris.program_logic Require Import weakestpre.
From iris.algebra Require Import gset gmap frac.

From parcas.utils Require Import graph more_iris.
From parcas.lang Require Import syntax semantics.
From parcas.lang Require Export head_semantics atomic.
From parcas.logic Require Import wpg wpg_rules wpg_more wpg_par.
From parcas.logic Require Export interp.
Set Implicit Arguments.

Section wp.
Context `{!interpGS Σ}.

Definition wp E t e Q := wpg E (Leaf t) e Q.

Lemma fupd_wp E t e Q :
  (|={E}=> wp E t e Q) -∗
  wp E t e Q.
Proof. apply fupd_wpg. Qed.

Lemma bupd_wp E T e Q :
  (|==> wp E T e Q) -∗
  wp E T e Q.
Proof. apply bupd_wpg. Qed.

Lemma wp_fupd E t e Q :
  wp E t e (fun t v => |={E}=> Q t v) -∗
  wp E t e Q.
Proof. apply wpg_fupd. Qed.

Lemma wp_strong_mono E t e P Q :
  wp E t e P -∗
  (∀ t v, P t v ={E}=∗ Q t v) -∗
  wp E t e Q.
Proof. apply wpg_strong_mono. Qed.

Lemma wp_mono E t e P Q :
  wp E t e P -∗
  (∀ t v, P t v -∗ Q t v) -∗
  wp E t e Q.
Proof. apply wpg_mono. Qed.

Lemma wp_frame_step P E t e Q :
  ¬ is_val e ->
  ▷ P -∗
  wp E t e Q -∗
  wp E t e (fun t v => Q t v ∗ P).
Proof. apply wpg_frame_step. Qed.

Lemma wp_end E t e Q :
  wp E t e (fun t v => wp E t v Q) -∗
  wp E t e Q.
Proof. apply wpg_end. Qed.

(* ------------------------------------------------------------------------ *)
(* rules of the wpg *)

Lemma wp_val E t v Q :
  Q t v -∗ wp E t (Val v) Q.
Proof. apply wpg_val. Qed.

Lemma wp_if E t (b:bool) e1 e2 Q :
  wp E t (if b then e1 else e2) Q -∗
  wp E t (If b e1 e2) Q.
Proof. apply wpg_if. Qed.

Lemma wp_let_val E t x (v:val) e Q :
  wp E t (subst' x v e) Q -∗
  wp E t (Let x v e) Q.
Proof. apply wpg_let_val. Qed.

Lemma wp_bind K E t e Q:
  wp E t e (fun t v => wp E t (fill_item K v) Q) -∗
  wp E t (fill_item K e) Q.
Proof. apply wpg_bind. Qed.

Lemma wp_bind_inv K E t e Q:
  wp E t (fill_item K e) Q -∗
  wp E t e (fun t v => wp E t (fill_item K v) Q).
Proof. apply wpg_bind_inv. Qed.

Lemma wp_let E t x e1 e2 Q :
  wp E t e1 (fun t v => wp E t  (subst' x v e2) Q) -∗
  wp E t (Let x e1 e2) Q.
Proof.
  iIntros "Hwp".
  iApply (wp_bind (CtxLet _ _)).
  iApply (wp_mono with "Hwp").
  iIntros. by iApply wp_let_val.
Qed.

Lemma wp_atomic E1 E2 t e Q :
  Atomic e ->
  (|={E1,E2}=> wp E2 t e (fun t' v => |={E2,E1}=> Q t' v )) ⊢ wp E1 t e Q.
Proof. apply wpg_atomic. Qed.

Lemma wp_alloc E t (i:Z) (v:val) :
  (0 < i)%Z ->
  ⊢ wp E t (Alloc i v)
      (fun t' w => ⌜t'=t⌝ ∗ ∃ l, ⌜w=VLoc l⌝ ∗ l ↦ (replicate (Z.to_nat i) v) ∗ meta_token l ⊤).
Proof.
  iIntros. iApply tempus_atomic. constructor.
  iApply wpg_mono. iApply wpg_alloc. done.
  iIntros (??) "? ?". by iFrame.
Qed.

Local Ltac derive H :=
  iIntros;
  iApply tempus_atomic; first constructor;
  iApply (wp_mono with "[-]"); first by iApply H.


Lemma wp_load E t bs q (i:Z) (v:val) (l:loc) :
  (0 <= i < Z.of_nat (length bs))%Z ->
  bs !! (Z.to_nat i) = Some v ->
  l ↦{q} bs -∗
  wp E t (Load l i) (fun t' w => ⌜t' = t /\ w=v⌝ ∗ l ↦{q} bs).
Proof.
  derive wpg_load. iIntros (??) "(->&?) ?". by iFrame.
Qed.

Lemma wp_store E t (bs:list val) (l:loc) (i:Z) (v:val) :
  (0 <= i < length bs)%Z ->
  l ↦ bs -∗
  wp E t (Store l i v) (fun t' w => ⌜t'=t /\ w=VUnit⌝ ∗ l ↦ (<[Z.to_nat i:=v]> bs)).
Proof.
  derive wpg_store. iIntros (??) "(->&?) ?". by iFrame.
Qed.

Lemma wp_call E t self args body (v:val) Q :
  ▷ (wp E t (substs' [(self, VCode self args body); (args, v)] body) Q) -∗
  wp E t (Call (VCode self args body) (Val v)) Q.
Proof. apply wpg_call. Qed.

Lemma wp_call_prim E t (p:prim) v1 v2 v :
  eval_call_prim p v1 v2 = Some v ->
  ⊢ wp E t (CallPrim p v1 v2) (fun t' v' => ⌜t'=t /\ v'=v⌝)%I.
Proof.
  derive wpg_call_prim. iIntros (??) "-> ->". done.
Qed.

Lemma wp_cas E t (l:loc) (i:Z) (v1 v1' v2:val) bs q :
  (v1 = v1' -> q=DfracOwn 1%Qp) ->
  (0 ≤ i < length bs)%Z ->
  bs !! Z.to_nat i = Some v1' ->
  l ↦{q} bs -∗
  wp E t (CAS l i v1 v2)
    (fun t' v => ⌜t' = t /\ v=VBool (bool_decide (v1=v1'))⌝ ∗
       l ↦{q} (if decide (v1=v1') then <[Z.to_nat i:=v2]> bs else bs)).
Proof.
  derive wpg_cas. iIntros (??) "(->&?) ->". by iFrame.
Qed.

Lemma wp_length E t bs (l:loc) q :
  l ↦{q} bs -∗
  wp E t (Length l) (fun t' w => ⌜t' = t /\ w=length bs⌝ ∗ l ↦{q} bs).
Proof.
  derive wpg_length. iIntros (??) "(->&?) ->". by iFrame.
Qed.

Lemma wp_tick E t :
  wcredits 1 -∗
  scredits t 1 -∗
  wp E t Tick (fun t' v => ⌜t'=t /\ v=VUnit⌝).
Proof.
  iIntros.
  iApply tempus_atomic; first constructor.
  iApply (wp_mono with "[-]").
  iApply (wpg_tick with "[$][$]").
  iIntros (??) "-> ->". by iFrame.
Qed.

Lemma wp_code E t self arg body :
  ⊢ wp E t (Code self arg body) (fun t' v => ⌜t'=t /\ v=VCode self arg body⌝).
Proof.
  derive wpg_code. iIntros (??) "-> ->". by iFrame.
Qed.

Lemma wp_par E t n e1 e2 Q1 Q2 :
  scredits t n -∗
  (∀ t1 t2,
     scredits t1 n ∗ scredits t2 n -∗
     wp E t1 e1 Q1 ∗ wp E t2 e2 Q2) -∗
  wp E t (Par e1 e2)
  (fun t' v => ∃ (l:loc) (t1 t2:timestamp) (v1 v2:val),
       ⌜v=VLoc l⌝ ∗ l ↦ [v1;v2] ∗ Q1 t1 v1 ∗ Q2 t2 v2).
Proof. apply wpg_par. Qed.

Lemma wp_transferable E t e Q :
  wp E t e (fun t' v => transferable t t' -∗ Q t' v) -∗
  wp E t e Q.
Proof. apply wpg_transferable. Qed.

Lemma wp_primitive_transfer t0 E t n e Q :
  scredits t0 n -∗
  transferable t0 t -∗
  (scredits t n -∗ wp E t e Q) -∗
  wp E t e Q.
Proof. apply wpg_primitive_transfer. Qed.

Lemma wp_transfer E t n e Q :
  scredits t n -∗
  wp E t e (fun t' v => scredits t' n -∗ Q t' v) -∗
  wp E t e Q.
Proof.
  iIntros "X1 X2".
  iApply wp_end.
  iApply wp_transferable.
  iApply (wp_mono with "[$]").
  iIntros (??) "Hend ?".
  iApply (wp_primitive_transfer with "[$][$]").
  iIntros. iApply wp_val. by iApply "Hend".
Qed.

End wp.

(* ------------------------------------------------------------------------ *)
(* Proofmode instances *)

Global Instance is_except_0_wp `{!interpGS Σ} E t e Q :
  IsExcept0 (wp E t e Q).
Proof. apply _. Qed.

Global Instance elim_modal_bupd_wp `{!interpGS Σ} E t e p P Q :
  ElimModal True p false (|==> P) P (wp E t e Q) (wp E t e Q).
Proof. apply _. Qed.

Global Instance elim_modal_fupd_wp `{!interpGS Σ} E t e p P Q :
  ElimModal True p false
    (|={E}=> P) P
    (wp E t e Q) (wp E t e Q)%I.
Proof. apply _. Qed.

Global Instance elim_modal_fupd_wp_atomic `{!interpGS Σ} E1 E2 t e p P Q :
  ElimModal (Atomic e) p false
    (|={E1,E2}=> P) P
    (wp E1 t e Q) (wp E2 t e (fun t v => |={E2,E1}=> Q t v))%I | 100.
Proof. apply _. Qed.

Global Instance add_modal_fupd_wp `{!interpGS Σ} E t e P Q :
  AddModal (|={E}=> P) P (wp E t e Q).
Proof. apply _. Qed.

Global Instance elim_acc_wp_atomic `{!interpGS Σ} {X} E1 E2 t α clock γ e Q :
  ElimAcc (X:=X) (Atomic e)
    (fupd E1 E2) (fupd E2 E1)
    α clock γ (wp E1 t e Q)
    (λ x, wp E2 t e (fun t v => |={E2}=> clock x ∗ (γ x -∗? Q t v)))%I | 100.
Proof. apply _. Qed.

Global Instance elim_acc_wp_nonatomic `{!interpGS Σ} {X} E t α clock γ e Q :
  ElimAcc (X:=X) True (fupd E E) (fupd E E)
    α clock γ (wp E t e Q)
    (λ x, wp E t e (fun t v => |={E}=> clock x ∗ (γ x -∗? Q t v)))%I .
Proof. apply _. Qed.

Global Opaque wp.
