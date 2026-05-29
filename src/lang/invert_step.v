From stdpp Require Import base sets fin_sets.
From parcas Require Import syntax semantics.

(******************************************************************************)
(* Inversion lemmas for the det_step relation. *)

Ltac not_ctx K H := apply step_no_val in H; elim_ctx_sure.

Lemma invert_step_if σ G t (b:bool) e1 e2 σ' G' T' e' c c' :
  step σ c G (Leaf t) (If b e1 e2) σ' c' G' T' e' ->
  σ'=σ /\ c=c' /\ G'=G /\ T'=(Leaf t) /\ e'=(if b then e1 else e2).
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_let_val σ G t x (v:val) e σ' G' T' e' c c' :
  step σ c G (Leaf t) (Let x v e) σ' c' G' T' e' ->
  σ'=σ /\ c'=c /\ G'=G /\ T'=(Leaf t) /\ e'=(subst' x v e).
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_fork σ G t e1 e2 σ' G' T' e' c c' :
  step σ c G (Leaf t) (Par e1 e2) σ' c' G' T' e' ->
  exists v w, v ∉ dom c /\ w ∉ dom c /\ v ≠ w /\ σ'=σ /\ c'=<[v:=0]> (<[w:=0]> c) /\ e'=Par e1 e2 /\ G'=graph_fork G t v w /\ T' = Node (Leaf v) (Leaf w).
Proof.
  intros E. inversion E; subst; elim_ctx.
  inversion H; subst.
  { exfalso. inversion H4. }
  exists t1,t2.
  naive_solver.
Qed.

Lemma invert_step_join σ G T1 T2 (v1 v2:val) σ' G' T' e' c c' :
  step σ c G (Node T1 T2) (Par v1 v2) σ' c' G' T' e' ->
  exists t1 t2 w (l:loc),
    l ∉ dom σ /\ w ∉ dom c /\ T1 = Leaf t1 /\ T2 = Leaf t2 /\  G' = (graph_join G t1 t2 w) /\
    T' = Leaf w /\ e' = l /\ σ' = <[l:=[v1;v2]]> σ /\ c' = <[w:=0]> c.
Proof.
  inversion 1; subst; last first; elim_ctx.
  { exfalso. eapply step_no_val; eauto. }
  { exfalso. eapply step_no_val; eauto. }
  { inversion H0. naive_solver. }
Qed.

Lemma invert_step_par σ G T1 e1 T2 e2 σ' G' T' e' c c' :
  ¬ (is_val e1 ∧ is_val e2) ->
  step σ c G (Node T1 T2) (Par e1 e2) σ' c' G' T' e' ->
  (exists T1' e1', T'=(Node T1' T2) /\ e'=Par e1' e2 /\ step σ c G T1 e1 σ' c' G' T1' e1') \/
  (exists T2' e2', T'=(Node T1 T2') /\ e'=Par e1 e2' /\ step σ c G T2 e2 σ' c' G' T2' e2').
Proof.
  inversion 2; subst; elim_ctx; try naive_solver.
  inversion H1; subst. exfalso. naive_solver.
Qed.

Lemma invert_step_fill_item σ G T K e σ' G' T' e' c c' :
  ¬ is_val e ->
  step σ c G T (fill_item K e) σ' c' G' T' e' ->
  exists e1, e' = fill_item K e1 /\ step σ c G T e σ' c' G' T' e1.
Proof.
  inversion 2; subst; elim_ctx.
  { exfalso. eapply sched_step_no_ctx; eauto. }
  { apply fill_item_inj in H1; eauto using step_no_val. naive_solver. }
Qed.

Definition init_block (i:Z) (v:val) := replicate (Z.to_nat i) v.

Lemma invert_step_alloc σ G t (i:Z) (v:val) σ' G' T' e' c c' :
  step σ c G (Leaf t) (Alloc i v) σ' c' G' T' e' ->
  exists l, l ∉ dom σ /\ σ'= <[l:=init_block i v]> σ /\ G'=G /\ T' = Leaf t /\ e' = VLoc l /\ c'=c.
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_closure σ G t a b e σ' G' T' e' c c' :
  step σ c G (Leaf t) (Code a b e) σ' c' G' T' e' ->
  σ'= σ /\ c'=c /\ G'=G /\ T' = Leaf t /\ e' = VCode a b e.
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_load σ G t (l:loc) (i:Z) σ' G' T' e' c c' :
  step σ c G (Leaf t) (Load l i) σ' c' G' T' e' ->
  exists bs (v:val), σ !! l = Some bs /\ bs !! (Z.to_nat i) = Some v /\ σ'=σ /\  G' = G /\ T'=Leaf t /\ e'=v /\ c'=c.
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_call σ G t ts σ' G' T' e' self args body v c c':
  ts = Val v ->
  step σ c G (Leaf t) (Call (VCode self args body) ts) σ' c' G' T' e' ->
  σ'=σ /\ c' = c /\ G'=G /\ T'=(Leaf t) /\ e'=(subst' self (VCode self args body) (subst' args v body)).
Proof.
  intros Hts. inversion 1; subst.
  2:{ exfalso. destruct K; try naive_solver; simpl in *.
      all:inversion H0; subst; eapply step_no_val; eauto. }
  inversion H0; subst. inversion H5. subst. naive_solver.
Qed.

Lemma invert_step_call_prim σ G t σ' G' T' e' p (v1 v2:val) c c':
  step σ c G (Leaf t) (CallPrim p v1 v2) σ' c' G' T' e' ->
  σ'=σ /\ c'=c /\ G'=G /\ T'=(Leaf t) /\ exists v, e'=Val v /\ eval_call_prim p v1 v2 = Some v.
Proof.
  inversion 1; subst.
  2:{ exfalso. destruct K; try naive_solver; simpl in *.
      all:inversion H0; subst; eapply step_no_val; eauto. }
  inversion H0; subst. inversion H5. subst. naive_solver.
Qed.

Lemma invert_step_store σ G t (l:loc) (i:Z) σ' G' T' e' (v:val) c c' :
  step σ c G (Leaf t) (Store l i v) σ' c' G' T' e' ->
  exists bs, σ !! l = Some bs /\ σ'=<[l := <[Z.to_nat i := v]> bs]> σ /\  G' = G /\ T'=Leaf t /\ e'=VUnit /\ c'=c.
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_length σ G t (l:loc)  σ' G' T' e' c c' :
  step σ c G (Leaf t) (Length l) σ' c' G' T' e' ->
  exists bs, σ !! l = Some bs /\ σ'=σ /\  G' = G /\ T'=Leaf t /\ e'=(Z.of_nat (length bs)) /\ c'=c.
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_cas  σ G t (l:loc) (i:Z) σ' G' T' e' (v1 v2:val) c c' :
  step σ c G (Leaf t) (CAS l i v1 v2) σ' c' G' T' e' ->
  G' = G /\ T'=Leaf t /\ exists bs v1',
      (0 <= i < Z.of_nat (length bs))%Z /\ σ !! l = Some bs /\ bs !! (Z.to_nat i) = Some v1' /\ e' = Val (VBool (bool_decide (v1=v1'))) /\ σ' = (if bool_decide (v1=v1') then (insert l (insert (Z.to_nat i) v2 bs) σ) else σ) /\ c'=c.
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5; naive_solver.
Qed.

Lemma invert_step_tick σ G t σ' G' T' e' c c' :
  step σ c G (Leaf t) Tick σ' c' G' T' e' ->
  σ'=σ /\ c'=<[t:=S (c !!! t)]>c /\ G'=G /\ T'=Leaf t /\ e'=VUnit.
Proof.
  inversion 1; subst; try now not_ctx K H5.
  inversion H0; subst. inversion H5. naive_solver.
Qed.
