From elpi Require Import elpi.
From mathcomp Require Import boot.
From Calc Require Import calc calc_bigop.

(* [fails "msg" (tac)] checks that tac fails with the message msg *)
Elpi Tactic fails.
Elpi Accumulate lp:{{
  func normalize string -> string.
  normalize S S2 :-
    rex.replace "[ \n]+" " " S S1,
    rex.replace "^ " "" S1 S2.

  solve (goal C R T E [str Msg, tac Tac]) _ :-
    coq.ltac.call-ltac1 Tac (goal C R T E []) _ D,
    if (D = error Err) true (coq.ltac.fail _ "the tactic did not fail"),
    normalize Err Found,
    M is "Tactic failure: " ^ Msg ^ ".",
    normalize M Expected,
    if (Found = Expected) true
       (coq.ltac.fail _ "the error message is:" Found "instead of" Expected).
}}.
Tactic Notation "fails" string(msg) tactic(t) :=
  elpi fails ltac_string:(msg) ltac_tactic:(t).

(* No lemma to go under a binder: Stdlib's fold_left needs a rule, see         *)
(* README.md. This is the same definition.                                     *)
Section FoldLeft.
Variables (A B : Type) (f : A -> B -> A).

Fixpoint fold_left (l : seq B) (i : A) : A :=
  if l is x :: l then fold_left l (f i x) else i.

End FoldLeft.
Arguments fold_left [A B].

Goal forall a b l, fold_left (fun acc i => acc + i * (a + b)) l 0 = 1.
Proof.
move=> a b l.
fails "calc: no lemma to go under the binder of fold_left in
  fold_left (fun acc i : nat => acc + i * (a + b)) l 0"
  (calc: _ (a + b) = (b + a)).
Abort.

(* Any other function *)
Goal forall (f : (nat -> nat) -> nat) a b, f (fun x => x * (a + b)) = 1.
Proof.
move=> f a b.
fails "calc: no lemma to go under the binder of f in
  f (muln^~ (a + b))" (calc: _ (a + b) = (b + a)).
Abort.

(* Other terms that cannot be traversed, if they contain the one to replace *)
Goal forall a b (c : bool), (if c then a + b else 0) + 1 = 1.
Proof.
move=> a b c.
fails "calc: cannot replace inside if c then a + b else 0"
  (calc: _ (a + b) = (b + a)).
fails "calc: cannot find (b + a) in (if c then a + b else 0) + 1"
  (calc: _ (b + a) = (a + b)).
Abort.

Goal forall a b, (let x := a + b in x + 3) = 1.
Proof.
move=> a b.
fails "calc: cannot replace inside let x := a + b in x + 3"
  (calc: _ (a + b) = (b + a)).
Abort.

(* The lemma exists, but there is nothing to replace *)
Goal forall a b n, \sum_(i < n) (i + a) = b.
Proof.
move=> a b n.
fails "calc: cannot find (a + b) in \sum_(i < n) (i + a)"
  (calc: _ (a + b) = (b + a)).
fails "calc: cannot find (i + b) in \sum_(i < n) (i + a)"
  (calc i: _ (i + b) = (b + i)).
Abort.

(* The pattern has no X *)
Goal forall a b, a + b = 1.
Proof.
move=> a b.
fails "calc: cannot find (a) inside X in (a + b) in a + b"
  (calc [in X in (a + b)]: _ a = b).
Abort.

(* The names before the colon *)
Goal forall a n (h : a = 0), \sum_(i < n | odd i) (i + a) = 1.
Proof.
move=> a n h.
fails "calc: the variable i has to be listed before the colon"
  (calc: _ (i + a) = (a + i)).
fails "calc: the variable i has to be listed before the colon"
  (calc k: _ (i + a) = (a + i)).
fails "calc: k is not a variable of the terms" (calc k i: _ (i + a) = (a + i)).
fails "calc: _ is not a variable of the terms" (calc _: _ a = a).
fails "calc: too many names after i
  (one for its range and one for its filter)"
  (calc i H1 H2 H3: _ (i + a) = (a + i)).
fails "calc: the name h is already used" (calc i h: _ (i + a) = (a + i)).
fails "calc: the name n is already used" (calc i _ n: _ (i + a) = (a + i)).
fails "calc: the name k is already used" (calc i k k: _ (i + a) = (a + i)).
fails "calc: not a name: a + n" (calc (a + n): _ (i + a) = (a + i)).
Abort.

(* The term after the colon *)
Goal forall a b, a <= b.
Proof.
move=> a b.
fails "calc: unknown variables: i" (calc: (_ = i)).
fails "calc: patterns and names can only be used with a term _ (a) = (b)"
  (calc i: (_ = i)).
fails "calc: patterns and names can only be used with a term _ (a) = (b)"
  (calc i: (_ = b)).
fails "calc: the term to replace should be given as _ (a) = (b)"
  (calc: (_ (a) <= b)).
fails "calc: the term to replace should be given as _ (a) = (b)"
  (calc: (_ (a) < b)).
Abort.

(* Wrong goals *)
Goal forall a b (R : nat -> nat -> Prop), R a b.
Proof.
move=> a b R.
fails "calc: cannot replace in the left hand side of R a b
  (see Elpi add_transitivity and Elpi add_inclusion)" (calc: _ a = b).
fails "calc: no lemma to prove R a b from a = b
  (see Elpi add_transitivity and Elpi add_inclusion)" (calc: (a = b)).
Abort.

(* The orders of Corelib and of MathComp do not mix *)
Goal forall a b c, (a <= b)%coq_nat -> c = a.
Proof.
move=> a b c le_ab.
fails "calc: no lemma to prove c = a from c <= b
  (see Elpi add_transitivity and Elpi add_inclusion)" (calc: (c <= b)).
Abort.

Goal False.
Proof.
fails "calc: the goal is not a relation: False" (calc: _ 0 = 1).
Abort.

(* The commands *)
Fail Elpi add_transitivity addnC.
Fail Elpi add_inclusion addnC.
