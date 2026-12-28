From Corelib Require Import ssreflect ListDef.
From elpi Require Import elpi.

(* Copies of what is needed from Stdlib, to not depend on it. The sections     *)
(* make In and fold_left convertible to the ones of Stdlib, so that the lemmas *)
(* below also apply to those.                                                  *)
Section In.
Variable A : Type.

Local Fixpoint In (x : A) (l : list A) : Prop :=
  match l with nil => False | cons y l => y = x \/ In x l end.

End In.
Arguments In [A].

Section FoldLeft.
Variables (A B : Type) (f : A -> B -> A).

Local Fixpoint fold_left (l : list B) (i : A) : A :=
  match l with nil => i | cons x l => fold_left l (f i x) end.

End FoldLeft.
Arguments fold_left [A B].

Local Lemma le_trans n m p : n <= m -> m <= p -> n <= p.
Proof. by move=> le_nm; elim: p / => // p _; apply: le_S. Qed.

Local Lemma lt_le_trans n m p : n < m -> m <= p -> n < p.
Proof. exact: le_trans. Qed.

Local Lemma le_lt_trans n m p : n <= m -> m < p -> n < p.
Proof. by move=> /le_n_S; apply: le_trans. Qed.

Local Lemma eq_le n m : n = m -> n <= m.
Proof. by move=> ->. Qed.

Local Lemma lt_le n m : n < m -> n <= m.
Proof. by move=> lt_nm; apply/le_S_n/le_S. Qed.

Lemma f_equal_equal [A B : Type] [f1 f2 : A -> B] [x1 x2 : A] :
  f1 = f2 -> x1 = x2 -> f1 x1 = f2 x2.
Proof. by move=> -> ->. Qed.

Lemma f_equal_extensionality [A B : Type] [f1 f2 : A -> B] [x1 x2 : A] :
  (forall x, f1 x = f2 x) -> x1 = x2 -> f1 x1 = f2 x2.
Proof. by move=> eqf ->. Qed.

Lemma fold_equal [A B : Type] [f g : A -> B -> A] [l1 l2 : list B] [i1 i2 : A] :
    l1 = l2 -> i1 = i2 -> (forall x y, In y l1 -> f x y = g x y) ->
  fold_left f l1 i1 = fold_left g l2 i2.
Proof.
move=> <- <-; elim: l1 i1 => //= y l1 IHl i1 eqfg.
rw -eqfg; first by left.
by apply: IHl => x z l1z; apply: eqfg; right.
Qed.

Lemma map_equal [A B : Type] [f g : A -> B] [l1 l2 : list A] :
  l1 = l2 -> (forall x, In x l1 -> f x = g x) -> map f l1 = map g l2.
Proof.
move=> <-; elim: l1 => //= x l1 IHl eqfg.
congr cons; first by apply: eqfg; left.
by apply: IHl => y l1y; apply: eqfg; right.
Qed.

(* The code is in the .elpi files *)
From Calc Extra Dependency "add_transitivity.elpi" as add_transitivity.
From Calc Extra Dependency "add_inclusion.elpi" as add_inclusion.
From Calc Extra Dependency "step.elpi" as step.
From Calc Extra Dependency "context.elpi" as context.
From Calc Extra Dependency "context_tactic.elpi" as context_tactic.

Elpi Db relations.db lp:{{
  accumulate "Calc/relations.db".
  accumulate "Calc/context_lib".
}}.
Elpi Accumulate relations.db File context.
Elpi Accumulate relations.db lp:{{
  map-symbol {{:gref map}}.
  fold-left-symbol {{:gref fold_left}}.
}}.

Elpi Command add_transitivity.
Elpi Accumulate Db relations.db.
Elpi Accumulate File add_transitivity.

Elpi Command add_inclusion.
Elpi Accumulate Db relations.db.
Elpi Accumulate File add_inclusion.

Elpi add_transitivity eq_trans.
Elpi add_transitivity le_trans.
Elpi add_transitivity le_lt_trans.
Elpi add_transitivity lt_le_trans.

Elpi add_inclusion eq_le.
Elpi add_inclusion lt_le.

Elpi Tactic step.
Elpi Accumulate Db relations.db.
Elpi Accumulate File step.

Elpi Tactic context.
Elpi Accumulate Db relations.db.
Elpi Accumulate File context_tactic.

Tactic Notation "step" ":" uconstr(te) := elpi step ltac_term:(te).
Tactic Notation "step" ":" uconstr(te) "by" tactic(ta) :=
  elpi step ltac_term:(te); [solve[ta]|idtac..].
Tactic Notation "calc" ":" uconstr(te) "as" ident(s) :=
  assert(s:te).
Tactic Notation "calc" ":" uconstr(te) :=
  let H := fresh "H" in
  assert(H:te).

Tactic Notation (at level 0) "context" ":" uconstr(t1) "=" uconstr(t2) :=
  elpi context ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" uconstr(t1) "=" uconstr(t2) "by" tactic(ta):=
  elpi context ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].

Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l) "]" uconstr(t1) "=" uconstr(t2):=
  elpi context ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l) "]" uconstr(t1) "=" uconstr(t2) "by" tactic(ta):=
  elpi context ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" uconstr(t1) "=" uconstr(t2) :=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" uconstr(t1) "=" uconstr(t2) "by" tactic(ta) :=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].

Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l1) "]" "[" "in" uconstr(l2) "]" uconstr(t1) "=" uconstr(t2):=
  elpi context ltac_open_term:(l1) ltac_open_term:(l2) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l1) "]" "[" "in" uconstr(l2) "]" uconstr(t1) "=" uconstr(t2) "by" tactic(ta):=
  elpi context ltac_open_term:(l1) ltac_open_term:(l2) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" "[" "in" uconstr(l) "]" uconstr(t1) "=" uconstr(t2):=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" "[" "in" uconstr(l) "]" uconstr(t1) "=" uconstr(t2) "by" tactic(ta):=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x1) "in" uconstr(tx1) "]" "[" "in" ident(x2) "in" uconstr(tx2) "]" uconstr(t1) "=" uconstr(t2):=
  elpi context ltac_string:(x1) ltac_open_term:(tx1) ltac_string:(x2) ltac_open_term:(tx2) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x1) "in" uconstr(tx1) "]" "[" "in" ident(x2) "in" uconstr(tx2) "]" uconstr(t1) "=" uconstr(t2) "by" tactic(ta):=
  elpi context ltac_string:(x1) ltac_open_term:(tx1) ltac_string:(x2) ltac_open_term:(tx2) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].

(* TODO Rocq 9.4: replace the "context:" notations above by the ones below.

   Since Rocq 9.4 (https://github.com/rocq-prover/rocq/pull/22329) uconstr can
   be followed by a precedence level. With them one can write
     context: a + b = c + d.
   while today parentheses are needed: context: (a + b) = (c + d).

   "=" is at level 70 and the next level in the grammar of Rocq is 60, hence
   uconstr60. MathComp adds a level 69, but this file does not depend on it, and
   uconstr69 raises an anomaly when no notation at level 69 is loaded.

Tactic Notation (at level 0) "context" ":" uconstr60(t1) "=" uconstr60(t2) :=
  elpi context ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" uconstr60(t1) "=" uconstr60(t2) "by" tactic(ta):=
  elpi context ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].

Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l) "]" uconstr60(t1) "=" uconstr60(t2):=
  elpi context ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l) "]" uconstr60(t1) "=" uconstr60(t2) "by" tactic(ta):=
  elpi context ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" uconstr60(t1) "=" uconstr60(t2) :=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" uconstr60(t1) "=" uconstr60(t2) "by" tactic(ta) :=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].

Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l1) "]" "[" "in" uconstr(l2) "]" uconstr60(t1) "=" uconstr60(t2):=
  elpi context ltac_open_term:(l1) ltac_open_term:(l2) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" uconstr(l1) "]" "[" "in" uconstr(l2) "]" uconstr60(t1) "=" uconstr60(t2) "by" tactic(ta):=
  elpi context ltac_open_term:(l1) ltac_open_term:(l2) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" "[" "in" uconstr(l) "]" uconstr60(t1) "=" uconstr60(t2):=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x) "in" uconstr(tx) "]" "[" "in" uconstr(l) "]" uconstr60(t1) "=" uconstr60(t2) "by" tactic(ta):=
  elpi context ltac_string:(x) ltac_open_term:(tx) ltac_open_term:(l) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x1) "in" uconstr(tx1) "]" "[" "in" ident(x2) "in" uconstr(tx2) "]" uconstr60(t1) "=" uconstr60(t2):=
  elpi context ltac_string:(x1) ltac_open_term:(tx1) ltac_string:(x2) ltac_open_term:(tx2) ltac_open_term:(t1) ltac_open_term:(t2); [cbv beta..|idtac].
Tactic Notation (at level 0) "context" ":" "[" "in" ident(x1) "in" uconstr(tx1) "]" "[" "in" ident(x2) "in" uconstr(tx2) "]" uconstr60(t1) "=" uconstr60(t2) "by" tactic(ta):=
  elpi context ltac_string:(x1) ltac_open_term:(tx1) ltac_string:(x2) ltac_open_term:(tx2) ltac_open_term:(t1) ltac_open_term:(t2); [solve[ta]..|idtac].
*)
