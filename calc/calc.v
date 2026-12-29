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

(* Marks the position of X in the pattern [in X in C], see calc.elpi *)
Definition rewrite_position [A : Type] (x : A) := x.

(* The proof of a transitivity step that ends a chain, see main_goal and the   *)
(* rules for last-transitivity-step in calc.elpi                               *)
Definition chain_over := True.
Definition chainEnd [P : Prop] (proofP : P) (_ : chain_over) : P := proofP.

(* Marks the hypotheses to which the user gives no name, see side_goal *)
Definition unnamed (P : Prop) := P.

(* The code is in the .elpi files *)
From Calc Extra Dependency "calc.elpi" as calc_code.
From Calc Extra Dependency "calc_corelib.elpi" as calc_corelib.
Elpi Db relations.db lp:{{ accumulate "Calc/relations.db". }}.
Elpi Accumulate relations.db File calc_code.
Elpi Accumulate relations.db File calc_corelib.

Elpi Command add_transitivity.
Elpi Accumulate Db relations.db.
Elpi Accumulate lp:{{ main Args :- add-transitivity Args. }}.

Elpi Command add_inclusion.
Elpi Accumulate Db relations.db.
Elpi Accumulate lp:{{ main Args :- add-inclusion Args. }}.

Elpi add_transitivity eq_trans.
Elpi add_transitivity le_trans.
Elpi add_transitivity le_lt_trans.
Elpi add_transitivity lt_le_trans.

Elpi add_inclusion eq_le.
Elpi add_inclusion lt_le.

Elpi Tactic calc.
Elpi Accumulate Db relations.db.
Elpi Accumulate lp:{{ solve G GL :- calc-goal G GL. }}.

(* NOTATIONS                                                                   *)
(* calc PATTERNS NAMES: TERM, where TERM is a transitivity step, as (_ = t),   *)
(* or a rewrite step, as _ (a) = (b). The latter is also parsed with           *)
(* parentheses around it. The side goals come first: "by tac" is the by of     *)
(* ssreflect on each of them. Since [] is not a tactic, "by []" needs its own  *)
(* notation. The names are parsed as terms, since ident does not accept _. The *)
(* notations without names cannot be merged with the ones with names, or       *)
(* "calc: _" does not parse.                                                   *)

(* TODO Rocq 9.4: replace uconstr(t) by uconstr200(t) in the first two groups, *)
(* use it also after the patterns, and remove the notations for                *)
(* "_" uconstr(a) "=" uconstr(b). Since Rocq 9.4                               *)
(* (https://github.com/rocq-prover/rocq/pull/22329) uconstr can be followed by *)
(* a precedence level. With it one can write                                   *)
(*   calc: _ = t.          calc: _ (a + b) = c + d.                            *)
(* while today parentheses are needed:                                         *)
(*   calc: (_ = t).        calc: _ (a + b) = (c + d).                          *)

(* The main goal is always the last one: at the end of a chain it is chain_over *)
Ltac main_goal :=
  lazymatch goal with |- chain_over => exact I | _ => idtac end.

(* The hypotheses without a name are left in the goal. The last one is reverted  *)
(* first, hence they stay in the same order.                                   *)
Ltac side_goal :=
  cbv beta; repeat match goal with H : unnamed _ |- _ => revert H end;
  cbv delta [unnamed] beta.

Tactic Notation "calc" ":" uconstr(t) :=
  elpi calc ":" ":" ltac_open_term:(t); [side_goal..|main_goal].
Tactic Notation "calc" ":" uconstr(t) "by" tactic(ta) :=
  elpi calc ":" ":" ltac_open_term:(t); [side_goal; by ta..|main_goal].
Tactic Notation "calc" ":" uconstr(t) "by" "[" "]" :=
  elpi calc ":" ":" ltac_open_term:(t); [side_goal; by []..|main_goal].

Tactic Notation "calc" ne_uconstr_list(xs) ":" uconstr(t) :=
  elpi calc ":" ltac_open_term_list:(xs) ":" ltac_open_term:(t); [side_goal..|idtac].
Tactic Notation "calc" ne_uconstr_list(xs) ":" uconstr(t) "by" tactic(ta) :=
  elpi calc ":" ltac_open_term_list:(xs) ":" ltac_open_term:(t); [side_goal; by ta..|idtac].
Tactic Notation "calc" ne_uconstr_list(xs) ":" uconstr(t) "by" "[" "]" :=
  elpi calc ":" ltac_open_term_list:(xs) ":" ltac_open_term:(t); [side_goal; by []..|idtac].

Tactic Notation "calc" ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc" ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc" ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].
Tactic Notation "calc" ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc" ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc" ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].

Tactic Notation "calc"
  "[" "in" uconstr(p) "]" ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_open_term:(p)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_open_term:(p)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_open_term:(p)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_open_term:(p)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_open_term:(p)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_open_term:(p)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].

Tactic Notation "calc"
  "[" "in" ident(x) "in" uconstr(p) "]" ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_string:(x) ltac_open_term:(p)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x) "in" uconstr(p) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_string:(x) ltac_open_term:(p)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x) "in" uconstr(p) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_string:(x) ltac_open_term:(p)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x) "in" uconstr(p) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_string:(x) ltac_open_term:(p)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x) "in" uconstr(p) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_string:(x) ltac_open_term:(p)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x) "in" uconstr(p) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_string:(x) ltac_open_term:(p)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].

Tactic Notation "calc"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].

Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].

Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]" ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ":" ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" tactic(ta) :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by ta..|idtac].
Tactic Notation "calc"
  "[" "in" ident(x1) "in" uconstr(p1) "]" "[" "in" ident(x2) "in" uconstr(p2) "]"
  ne_uconstr_list(xs) ":"
  "_" uconstr(a) "=" uconstr(b) "by" "[" "]" :=
  elpi calc
    ltac_string:(x1) ltac_open_term:(p1) ltac_string:(x2) ltac_open_term:(p2)
    ":" ltac_open_term_list:(xs) ":"
    ltac_open_term:(a) ltac_open_term:(b); [side_goal; by []..|idtac].
