From Stdlib Require Import ssreflect.
From stdpp Require Import strings binders gmap gmultiset.

From parcas.utils Require Export graph.
From parcas.lang Require Export syntax syntax_instances.

(******************************************************************************)
(* The timestamp type is just a wrapper around nat. Any infinite countable type
   would work. *)

Inductive timestamp := to_timestamp : nat -> timestamp.
Definition of_timestamp : timestamp -> nat := fun '(to_timestamp x) => x.

(* We inherit various instances form nat. *)
#[export] Instance eqdec_timestamp : EqDecision timestamp.
Proof. solve_decision. Qed.
#[export] Instance countable_timestamp : Countable timestamp.
Proof. apply inj_countable' with of_timestamp to_timestamp. now intros []. Qed.
#[export] Instance infinite_timestamp : Infinite timestamp.
Proof. apply inj_infinite with to_timestamp (fun x => Some (of_timestamp x)). easy. Qed.
#[export] Instance inhabited_timestamp : Inhabited timestamp := populate (to_timestamp inhabitant).

(******************************************************************************)
(* Notations *)

Notation store := (gmap loc (list val)).
Notation graph := (gset (timestamp*timestamp)).

Implicit Type t : timestamp.
Implicit Type σ : store.
Implicit Type G : graph.

(******************************************************************************)
(* semantics of primitives *)

Definition exec_int_op op :=
  match op with
  | IntAdd => Z.add
  | IntMul => Z.mul
  | IntSub => Z.sub
  | IntDiv => Z.div
  | IntMod => Z.modulo
  | IntMin => Z.min
  | IntMax => Z.max end.

Definition exec_int_cmp op :=
  match op with
  | IntLt => Z.ltb
  | IntLe => Z.leb
  | IntGt => Z.gtb
  | IntGe => Z.geb end.

Definition exec_bool_bin_op op :=
  match op with
  | BoolAnd => andb
  | BoolOr => orb end.

Definition eval_call_prim p v1 v2 :=
  match p,v1,v2 with
  | PrimBoolOp op, VBool b1, VBool b2 => Some (VBool (exec_bool_bin_op op b1 b2))
  | PrimIntOp op, VInt m, VInt n => Some (VInt (exec_int_op op m n))
  | PrimIntCmp op, VInt m, VInt n => Some (VBool (exec_int_cmp op m n))
  | PrimEq, v1, v2 => Some (VBool (bool_decide (v1=v2)))
  | _,_,_ => None end.

(******************************************************************************)
(* head semantics *)

Inductive head_step : expr -> store ->  expr -> store -> Prop :=
| HeadIf : forall σ (b:bool) e1 e2,
  head_step
    (If b e1 e2) σ
    (if b then e1 else e2) σ
| HeadLet : forall σ (v:val) x e,
  head_step
    (Let x v e) σ
    (subst' x v e) σ
| HeadCall : forall σ ts v self args code,
  ts = Val v ->
  head_step
    (Call (VCode self args code) ts) σ
    (substs' [(self, VCode self args code); (args, v)] code) σ
| HeadCallPrim : forall σ v1 v2 v p,
  eval_call_prim p v1 v2 = Some v ->
  head_step
    (CallPrim p v1 v2) σ
    v σ
| HeadFunc : forall σ σ' self args code,
  head_step
    (Code self args code) σ
    (VCode self args code) σ
| HeadAlloc : forall σ σ' (n:Z) (v:val) (l:loc),
  (0 < n)%Z ->
  l ∉ dom σ ->
  σ' = <[l:=replicate (Z.to_nat n) v]> σ ->
  head_step
    (Alloc n v) σ
    (Val l) σ'
| HeadLoad : forall σ (l:loc) (bs:list val) (i:Z) (v:val),
  σ !! l = Some bs ->
  (0 <= i < Z.of_nat (length bs))%Z ->
  bs !! (Z.to_nat i) = Some v ->
  head_step
    (Load l i) σ
    v σ
| HeadStore : forall σ σ' (l:loc) bs i (v:val),
  σ !! l = Some bs ->
  (0 <= i < Z.of_nat (length bs))%Z ->
  σ' = <[l := <[Z.to_nat i := v]> bs]> σ ->
  head_step
    (Store l i v) σ
    VUnit σ'
| HeadLength : forall σ (l:loc) bs,
  σ !! l = Some bs ->
  head_step
    (Length l) σ
    (VInt (Z.of_nat (length bs))) σ
| HeadCAS : forall σ σ' (l:loc) (i:Z) (v v0 v':val) bs,
  (0 <= i < Z.of_nat (length bs))%Z ->
  σ !! l = Some bs ->
  bs !! (Z.to_nat i) = Some v0 ->
  σ' = (if bool_decide (v=v0)
        then (insert l (<[Z.to_nat i := v']> bs) σ) else σ) ->
  head_step
    (CAS l i v v') σ
    (Val (bool_decide (v=v0))) σ'
.

#[export] Hint Constructors head_step : head_step.

Lemma head_step_no_ctx σ K e σ' e' :
  ¬ is_val e ->
  ¬ head_step (fill_item K e) σ e' σ'.
Proof.
  intros ? Hstep. inversion Hstep; subst.
  all:destruct K; try naive_solver.
Qed.

Lemma head_step_no_val σ e σ' e' :
  head_step e σ e' σ' ->
  ¬ is_val e.
Proof. inversion 1; eauto. Qed.
