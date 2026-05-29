From iris.proofmode Require Import proofmode.

From parcas.lang Require Import notations.
From parcas.utils Require Import big_opN.
From parcas.logic Require Import wp.

Ltac wp_call_prim :=
  iApply wp_mono;
  [ iApply wp_call_prim; reflexivity |
    iIntros (??) "(->&->)" ].


Lemma wp_code' `{interpGS Σ} E t self arg body Q :
  Q t (VCode self arg body) -∗
  wp E t (Code self arg body) Q.
Proof.
  iIntros "HQ".
  iApply wp_mono. iApply wp_code.
  iIntros (??) "(->&->)". done.
Qed.

Tactic Notation "gocall" int(k) :=
  do k iApply (wp_bind (CtxCall2 _));
  do k (iApply wp_call; iModIntro; iApply wp_code'; simpl);
  iApply wp_call; iModIntro; simpl.
