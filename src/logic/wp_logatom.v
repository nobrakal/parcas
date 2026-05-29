From iris.proofmode Require Import base proofmode classes.
From iris.algebra Require Import gmap auth.
From iris.base_logic.lib Require Import invariants.
From stdpp Require Import gmap gmultiset.

From iris.bi Require Import telescopes.
From iris.bi.lib Require Export atomic.

From parcas.logic Require Import wp.

Definition atomic_wp `{interpGS Σ} {TA TB: tele}
  (t:timestamp) (e:expr)
  (E1 E2 : coPset) (* orig, implem mask *)
  (α: TA → iProp Σ) (* atomic pre-condition *)
  (post : timestamp -> val -> TA -> TB -> iProp Σ) (* private post. *)
  (β: TA → TB -> iProp Σ) (* atomic post-condition *)
  : iProp Σ :=
  ∀ (Φ : timestamp -> val → iProp Σ),
    atomic_update E1 E2 α β (λ.. x y, ∀ t v, post t v x y -∗ Φ t v) -∗
    wp ⊤ t e Φ.

Declare Scope atriple_scope.

Notation "'ATRIPLE' e 'TIMESTAMP' t 'WITH' E1 , E2 '<<<' P '|' ∀∀ x1 .. xn , α '>>>' '<<<' ∃∃ y1 .. yn , β '|' Q '>>>'" :=
  (P -∗ atomic_wp
          (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
          (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
          t e E1 E2
          (tele_app $ λ x1, .. (λ xn, α%I) ..)
          (fun x v => tele_app $ λ x1, .. (λ xn, tele_app (λ y1, .. (λ yn, (Q x v)%I) .. )) .. )
          (tele_app $ λ x1, .. (λ xn, tele_app (λ y1, .. (λ yn, β%I) .. )) .. )
  )
    (at level 20, α, β at level 200, x1 binder, xn binder, y1 binder, yn binder)
    : atriple_scope.

Notation "'ATRIPLE' e 'TIMESTAMP' t 'WITH' E1 , E2 '<<<' P '|' ∀∀ x1 .. xn , α '>>>' '<<<' β '|' Q '>>>'" :=
  (P -∗ atomic_wp (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
          (TB:=TeleO)
          t e E1 E2
          (tele_app $ λ x1, .. (λ xn, α%I) ..)
          (fun x v => tele_app $ λ x1, .. (λ xn, tele_app (Q x v)%I) .. )
          (tele_app $ λ x1, .. (λ xn, tele_app β%I) ..)
  )
    (at level 20, α, β at level 200, x1 binder, xn binder)
    : atriple_scope.

Notation "'ATRIPLE' e 'TIMESTAMP' t 'WITH' E1 , E2 '<<<' P '|' α '>>>' '<<<' β '|' Q '>>>'" :=
  (P -∗ atomic_wp (TA:=TeleO) (TB:=TeleO)
          t e E1 E2
          (tele_app α%I)
          (fun x v => tele_app $ tele_app (Q x v)%I)
          (tele_app $ tele_app β%I))
    (at level 20, α, β at level 200)
    : atriple_scope.

Local Open Scope atriple_scope.
Lemma test1 `{interpGS Σ} E1 E2 (t:timestamp) (e:expr) :
  ATRIPLE e
  TIMESTAMP t
  WITH E1 , E2
  <<< emp | ∀∀ (x:unit), emp >>>
  <<< ∃∃ (x:unit), emp | fun _ _ => emp >>>.
Abort.

Lemma test2 `{interpGS Σ} (t:timestamp) (e:expr) :
  ATRIPLE e
  TIMESTAMP t
  WITH ⊤, ∅
  <<< emp | ∀∀ (x:unit), emp >>>
  <<< emp | fun _ _ => emp >>>.
Abort.

Lemma test3 `{interpGS Σ} (t:timestamp) (e:expr) :
  ATRIPLE e
  TIMESTAMP t
  WITH ⊤, ∅
  <<< emp | emp >>>
  <<< emp | fun _ _ => emp >>>.
Abort.
