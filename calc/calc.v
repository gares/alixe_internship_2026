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

(* Marks the position of X in the pattern [in X in C], see context.elpi *)
Definition context_position [A : Type] (x : A) := x.

(* The hypotheses given by the lemma for an operator are marked, so that they  *)
(* can be named: x \in l by range_hyp and P x by pred_hyp.                    *)
Definition range_hyp (P : Prop) := P.
Definition pred_hyp (P : Prop) := P.
Definition no_hyp := True.

(* The innermost marked hypotheses are introduced by the tactic intro_hyps, to *)
(* be run on range -> pred -> goal. If one of the two is missing it is no_hyp, *)
(* which is then cleared. The other hypotheses keep the names they have.       *)
(* The terms given by the user are abstracted on bound variables: hence beta.  *)
Ltac revert_range :=
  match goal with
  | H : range_hyp ?P |- _ => change P in H; revert H
  | _ => generalize (I : no_hyp) as none
  end.
Ltac revert_pred :=
  match goal with
  | H : pred_hyp ?P |- _ => change P in H; revert H
  | _ => generalize (I : no_hyp) as none
  end.
Ltac clear_marks :=
  repeat match goal with
  | H : no_hyp |- _ => clear H
  | H : range_hyp ?P |- _ => change P in H
  | H : pred_hyp ?P |- _ => change P in H
  end.
Ltac name_hyps intro_hyps :=
  cbv beta;
  lazymatch goal with
  | _ : range_hyp _ |- _ => revert_pred; revert_range; intro_hyps; intros
  | _ : pred_hyp _ |- _ => revert_pred; revert_range; intro_hyps; intros
  | _ => idtac
  end;
  clear_marks.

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

(* The side goals come first: "by tac" is the by of ssreflect on each of them.  *)
(* Since [] is not a tactic, "by []" needs its own notation.                   *)
(* The side goals come first: "by tac" is the by of ssreflect on each of them.  *)
(* Since [] is not a tactic, "by []" needs its own notation.                   *)
(* The side goals come first: "by tac" is the by of ssreflect on each of them.  *)
(* Since [] is not a tactic, "by []" needs its own notation.                   *)
Tactic Notation "step" ":" uconstr(te) := elpi step ltac_term:(te).
Tactic Notation "step" ":" uconstr(te) "by" tactic(ta) :=
  elpi step ltac_term:(te); [by ta|idtac..].
Tactic Notation "step" ":" uconstr(te) "by" "[" "]" :=
  elpi step ltac_term:(te); [by []|idtac..].

(* TODO Rocq 9.4: replace uconstr(a) and uconstr(b) by uconstr60(a) and         *)
(* uconstr60(b) in the notations below. Since Rocq 9.4                         *)
(* (https://github.com/rocq-prover/rocq/pull/22329) uconstr can be followed by *)
(* a precedence level. With it one can write                                   *)
(*   context: a + b = c + d.                                                   *)
(* while today parentheses are needed: context: (a + b) = (c + d).             *)
(* "=" is at level 70 and the next level in the grammar of Rocq is 60, hence   *)
(* uconstr60. MathComp adds a level 69, but this file does not depend on it,   *)
(* and uconstr69 raises an anomaly when no notation at level 69 is loaded.     *)

Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  uconstr(a) "=" uconstr(b) :=
  elpi context ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps)..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi context ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by ta..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi context ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by []..|idtac].

Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" uconstr(p) "]"
  uconstr(a) "=" uconstr(b) :=
  elpi context ltac_open_term:(p)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps)..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" uconstr(p) "]"
  uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi context ltac_open_term:(p)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by ta..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" uconstr(p) "]"
  uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi context ltac_open_term:(p)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by []..|idtac].

Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x) "in" uconstr(p) "]"
  uconstr(a) "=" uconstr(b) :=
  elpi context ltac_string:(x) ltac_open_term:(p)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps)..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x) "in" uconstr(p) "]"
  uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi context ltac_string:(x) ltac_open_term:(p)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by ta..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x) "in" uconstr(p) "]"
  uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi context ltac_string:(x) ltac_open_term:(p)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by []..|idtac].

Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) :=
  elpi context ltac_open_term:(p1) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps)..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi context ltac_open_term:(p1) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by ta..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi context ltac_open_term:(p1) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by []..|idtac].

Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) :=
  elpi context ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps)..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi context ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by ta..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi context ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by []..|idtac].

Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) :=
  elpi context ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps)..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi context ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by ta..|idtac].
Tactic Notation (at level 0) "context" simple_intropattern_list(ps) ":"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]"
  uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi context ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ltac_open_term:(a) ltac_open_term:(b);
  [name_hyps ltac:(intros ps); by []..|idtac].
