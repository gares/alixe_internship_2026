From elpi Require Import elpi.
From mathcomp Require Import boot.
From Calc Require Import calc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma eq_bigr_no_pred [R : Type] [idx : R] [op : R -> R -> R] [I : Type]
    [r : seq I] [F1 F2 : I -> R] :
    (forall i, F1 i = F2 i) ->
  \big[op/idx]_(i <- r) F1 i = \big[op/idx]_(i <- r) F2 i.
Proof. by move=> eqF; apply: eq_bigr => i _. Qed.

Lemma eq_big_all [R : Type] [idx : R] [op : R -> R -> R] [I : eqType]
    [r : seq I] [P1 P2 : pred I] [F1 F2 : I -> R] :
    {in r, P1 =1 P2} -> {in r, forall i, P1 i -> F1 i = F2 i} ->
  \big[op/idx]_(i <- r | P1 i) F1 i = \big[op/idx]_(i <- r | P2 i) F2 i.
Proof.
move=> eqP12 eqF; rw big_seq_cond [RHS]big_seq_cond.
apply: eq_big => i; first by apply: andb_id2l => /eqP12.
by case/andP=> /eqF.
Qed.

Lemma eq_in_map_seq [S : eqType] [T : Type] [f g : S -> T] [s1 s2 : seq S] :
  s1 = s2 -> (forall x, x \in s1 -> f x = g x) -> map f s1 = map g s2.
Proof. by move=> <- eqfg; apply/eq_in_map. Qed.

Lemma eq_foldl [T R : Type] [f g : R -> T -> R] [z1 z2 : R] [s1 s2 : seq T] :
  z1 = z2 -> s1 = s2 -> (forall z x, f z x = g z x) ->
  foldl f z1 s1 = foldl g z2 s2.
Proof. by move=> <- <- eqfg; elim: s1 z1 => //= x s IHs z; rw eqfg. Qed.

Lemma eq_in_foldl [T : eqType] [R : Type] [f g : R -> T -> R] [z1 z2 : R]
    [s1 s2 : seq T] :
    z1 = z2 -> s1 = s2 -> (forall z x, x \in s1 -> f z x = g z x) ->
  foldl f z1 s1 = foldl g z2 s2.
Proof.
move=> <- <-; elim: s1 z1 => //= x s IHs z eqfg.
rw eqfg ?mem_head //; apply: IHs => {}z y s_y.
by apply: eqfg; rw inE s_y orbT.
Qed.

From Calc Extra Dependency "calc_bigop.elpi" as calc_bigop.
Elpi Accumulate relations.db File calc_bigop.

(* The order on nat. x < y is x.+1 <= y: the lemmas about < go first *)
Elpi add_transitivity leq_ltn_trans.
Elpi add_transitivity ltn_leq_trans.
Elpi add_transitivity leq_trans.

Elpi add_inclusion eq_leq.
Elpi add_inclusion ltnW.
