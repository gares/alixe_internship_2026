From elpi Require Import elpi.
From mathcomp Require Import boot.
From Calc Require Import calc calc_bigop.

Elpi Command say.
Elpi Accumulate lp:{{
  main [trm F] :-
    coq.say F,
    coq.elaborate-skeleton F {{eqType}} F' ok,
    coq.say F'.
}}.

(* Registering a relation, by the names of the lemmas *)
Module Ge.
Lemma trans a b c : ge a b -> ge b c -> ge a c.
Proof. by move=> /leP leba /leP lecb; apply/leP/(leq_trans lecb). Qed.

Lemma eq_ge a b : a = b -> ge a b.
Proof. by move=> ->; apply/leP. Qed.
End Ge.

Elpi add_transitivity Ge.trans.
Elpi add_inclusion Ge.eq_ge.
Fail Elpi add_transitivity (Ge.trans).
Fail Elpi add_transitivity no_such_lemma.

Goal forall a b, ge (a + b + 1) b.
Proof.
move=> a b.
calc: (ge _ (a + b)) by apply/leP; apply: leq_addr.
calc: _ (a + b) = (b + a) by apply: addnC.
by apply/leP; apply: leq_addr.
Qed.

(* The order of MathComp on nat *)
Goal forall a b c, a < b -> b * 2 <= c -> 2 * a <= c.
Proof.
move=> a b c lt_ab le_bc.
calc: (_ = a * 2) by rw mulnC.
calc: (_ <= b * 2) by rw leq_mul2r ltnW.
exact: le_bc.
Qed.

Goal forall a b c, a < b -> b + a <= c -> a + a < c.
Proof.
move=> a b c lt_ab le_bc.
calc: (_ < b + a) by rw ltn_add2r.
by [].
Qed.

Goal forall a b c, a <= b -> a + b < c -> a + a < c.
Proof.
move=> a b c le_ab lt_bc.
calc: (_ <= a + b) by rw leq_add2l.
calc: _ (a + b) = (b + a) by rw addnC.
by rw addnC.
Qed.

(* The last transitivity step leaves no other goal, if it implies the goal *)
Goal forall a b c, a = b -> b < c -> a <= c.
Proof.
move=> a b c eq_ab lt_bc.
calc: (_ = b) by exact: eq_ab.
calc: (_ < c) by exact: lt_bc.
Qed.

Goal forall a b, a = b -> (a <= b)%coq_nat.
Proof.
move=> a b eq_ab.
calc: (_ = b).
exact: eq_ab.
Qed.

Goal forall n, \sum_(i < n) (i + i) = \sum_(i < n) (i * 2).
Proof.
move=> n.
calc: (_ = \sum_(i < n) (i * 2)) by apply: eq_bigr => i _; rw muln2 addnn.
Qed.

(* a <= b does not imply a < b: the other goal is left, even if it is false *)
Goal forall a b, a < b.
Proof.
move=> a b.
calc: (_ <= b); last first.
  match goal with |- is_true (b < b) => idtac end.
Abort.

(* The left hand side is a.+1, not a *)
Goal forall a b c, a.+1 < b -> b <= c -> a.+1 < c.
Proof.
move=> a b c lt_ab le_bc.
calc: (_ < b) by exact: lt_ab.
exact: le_bc.
Qed.

Goal forall a n, a <= 1 -> \sum_(i < n) (i * 0 + a) <= n.
Proof.
move=> a n a_le1.
calc i: _ (i * 0) = 0 by rw muln0.
calc: (_ = n * a) by rw sum_nat_const card_ord.
calc: (_ <= n * 1) by rw leq_mul2l a_le1 orbT.
by rw muln1.
Qed.

(* by is the one of ssreflect *)
Goal forall a b, a + b + (a + 1) = b + a + a.+1.
Proof.
move=> a b.
calc: _ (a + b) = (b + a) by rw addnC.
calc: _ (a + 1) = (1 + a) by rw addnC.
calc [in (_ + _)]: _ (1 + a) = (a.+1) by [].
calc: (_ = b + a + (1 + a)) by [].
calc: (_ = b + a + (a + 1)) by rw [1 + a]addnC.
Fail calc: (_ = b) by [].
Fail calc: (_ = b) by rw addnC.
Fail calc: _ a = b by [].
by rw addn1.
Qed.

Goal forall a b, (fun c => c * a * b) 3 = (fun c => a * c * b) 3.
Proof.
move=> a b.
calc c: _ (c * a) = (a * c).
  by rw mulnC.
by [].
Qed.

Goal forall a b, (a + b) + 2 * (a + b) = (a + b) + 2 * (b + a).
Proof.
move=> a b.
calc [in (2 * _)]: _ (a + b) = (b + a).
  by rw addnC.
by [].
Qed.

Goal forall a b, (a + b) + (a + b) = (a + b) + (b + a).
Proof.
move=> a b.
calc [in X in (_ + X)]: _ (a + b) = (b + a).
  by rw addnC.
by [].
Qed.

(* X can be larger than the term to replace *)
Goal forall a b, (a + b) + 2 * (a + b) = (a + b) + 2 * (b + a).
Proof.
move=> a b.
calc [in X in (_ + X)]: _ (a + b) = (b + a) by rw addnC.
by [].
Qed.

(* Patterns after [in X in C] are looked for inside X *)
Goal forall a b, a + b + (a + b + 2 * (a + b)) = a + b + (a + b + 2 * (b + a)).
Proof.
move=> a b.
calc [in X in (_ + X)] [in (2 * _)]: _ (a + b) = (b + a) by rw addnC.
by [].
Qed.

Goal forall a b, a + b + (a + b + 2 * (a + b)) = a + b + (b + a + 2 * (a + b)).
Proof.
move=> a b.
calc [in X in (_ + X)] [in Y in (Y + _)]: _ (a + b) = (b + a) by rw addnC.
by [].
Qed.

Goal forall a n, \sum_(i < n) (i + a + 2 * (i + a) * (i + a)) =
                 \sum_(i < n) (i + a + 2 * (a + i) * (i + a)).
Proof.
move=> a n.
calc [in X in (_ + X)] [in Y in (_ * Y * _)] i: _ (nat_of_ord i + a) = (a + i).
  by rw addnC.
by [].
Qed.

(* and the terms to replace can be many *)
Goal forall a n,
  \sum_(i < n) ((i + a) + (i + a) * (2 + (i + a))) =
  \sum_(i < n) ((i + a) + (a + i) * (2 + (a + i))).
Proof.
move=> a n.
calc [in X in (_ + X)] i: _ (nat_of_ord i + a) = (a + i) by rw addnC.
by [].
Qed.

(* Patterns with _ below the first sub-term of the summand *)
Goal forall a n, \sum_(0 <= i < n | 2 * i < n) (a + 2 * i) =
                 \sum_(0 <= i < n | 2 * (i + 0) < n) (a + 2 * (i + 0)).
Proof.
move=> a n.
calc [in (2 * _)] i: _ i = (i + 0) by rw addn0.
by [].
Qed.

Goal forall a l, [seq a + 2 * i | i <- l] = [seq a + 2 * (i + 0) | i <- l].
Proof.
move=> a l.
calc [in (2 * _)] i: _ i = (i + 0) by rw addn0.
by [].
Qed.

Goal forall a l,
  foldl (fun acc i => a + acc * i) 0 l = foldl (fun acc i => a + i * acc) 0 l.
Proof.
move=> a l.
calc [in X in (_ + X)] acc i: _ (acc * _) = (i * acc) by rw mulnC.
by [].
Qed.

Goal forall l,
  [seq [seq i + j + 0 | j <- [:: 0]] | i <- l] = [seq [:: i] | i <- l].
Proof.
move=> l.
calc i j: _ (i + j + 0) = (i + j).
  by rw addn0.
rw /=.
calc i: _ (i + 0) = i.
  by rw addn0.
by [].
Qed.

(* The same definition as in Stdlib, on which the tests do not depend. To use  *)
(* the one of Stdlib write List.fold_left in this rule. calc.fold_left is our  *)
(* copy, for which calc_corelib.elpi has a rule                                *)
Section FoldLeft.
Variables (A B : Type) (f : A -> B -> A).

Fixpoint fold_left (l : seq B) (i : A) : A :=
  if l is x :: l then fold_left l (f i x) else i.

End FoldLeft.
Arguments fold_left [A B].

Elpi Accumulate relations.db lp:{{
  replace-bigop
    (app [{{ @fold_left }}|Args1]) LHS RHS E
    (app [{{ @fold_left }}|Args2]) P D
  :-
    replace
      (app [{{ @calc.fold_left }}|Args1]) LHS RHS E
      (app [{{ @calc.fold_left }}|Args2]) P D.
}}.

Goal forall l,
  fold_left (fun acc i => (acc * i) + (acc * i)) l 0 =
  fold_left (fun acc i => (acc * i) + (i * acc)) l 0.
Proof.
move=> l.
calc [in X in ((acc * i) + X)] acc i: _ (acc * i) = (i * acc).
  by rw mulnC.
by [].
Qed.

(* The side goals mention x \in l when the elements live in an eqType *)
Goal forall l, all (leq 1) l -> [seq i - 1 + 1 | i <- l] = l.
Proof.
move=> l /allP l_gt0.
calc i: _ (i - 1 + 1) = i.
  by move/l_gt0/subnK.
exact: map_id.
Qed.

Goal forall l, all (leq 1) l ->
  foldl (fun acc i => acc + (i - 1 + 1)) 0 l = foldl addn 0 l.
Proof.
move=> l /allP l_gt0.
calc i: _ (i - 1 + 1) = i.
  by move/l_gt0/subnK.
by [].
Qed.

(* The names of the hypotheses follow the variable: the range, then the filter *)
Goal forall n, \sum_(0 <= i < n | odd i) i.-1.+1 = \sum_(0 <= i < n | odd i) i.
Proof.
move=> n.
calc i range_i: _ (i.-1.+1) = i.
  Check range_i : is_true (i \in index_iota 0 n).
  lazymatch goal with |- is_true (odd i) -> _ => idtac end.
  by move=> odd_i; rw prednK // odd_gt0.
by [].
Qed.

Goal forall n, \sum_(0 <= i < n | odd i) i.-1.+1 = \sum_(0 <= i < n | odd i) i.
Proof.
move=> n.
calc i range_i odd_i: _ (i.-1.+1) = i.
  Check range_i : is_true (i \in index_iota 0 n).
  by rw prednK // odd_gt0.
by [].
Qed.

Goal forall n, \sum_(0 <= i < n | odd i) i.-1.+1 = \sum_(0 <= i < n | odd i) i.
Proof.
move=> n.
calc i _ odd_i: _ (i.-1.+1) = i by rw prednK // odd_gt0.
by [].
Qed.

(* Two variables, each one with its hypotheses *)
Goal forall n (r : seq nat),
  \sum_(0 <= i < n | odd i) \sum_(j <- r | j < i) (i + j) =
  \sum_(0 <= i < n | odd i) \sum_(j <- r | j < i) (j + i).
Proof.
move=> n r.
calc i range_i odd_i j r_j lt_ji: _ (i + j) = (j + i).
  Check range_i : is_true (i \in index_iota 0 n).
  Check odd_i : is_true (odd i).
  Check r_j : is_true (j \in r).
  Check lt_ji : is_true (j < i).
  by rw addnC.
by [].
Qed.

(* The hypotheses without a name are left in the goal, in order *)
Goal forall n, \sum_(0 <= i < n | odd i) \sum_(0 <= j < i | odd j) (i + j) = n.
Proof.
move=> n.
calc i j: _ (i + j) = (j + i).
  lazymatch goal with
  | |- is_true (i \in index_iota 0 n) -> is_true (odd i) ->
       is_true (j \in index_iota 0 i) -> is_true (odd j) -> i + j = j + i => idtac
  end.
  by rw addnC.
calc i _ odd_i j range_j: _ (j + i) = (i + j).
  lazymatch goal with
  | |- is_true (i \in index_iota 0 n) -> is_true (odd j) -> j + i = i + j => idtac
  end.
  Check (odd_i, range_j) : odd i * (j \in index_iota 0 i).
  by rw addnC.
Abort.

(* Only some of them have a name; the order of the variables is free *)
Goal forall n (r : seq nat),
  \sum_(0 <= i < n | odd i) \sum_(j <- r | j < i) (i + j) =
  \sum_(0 <= i < n | odd i) \sum_(j <- r | j < i) (j + i).
Proof.
move=> n r.
calc j _ lt_ji i: _ (i + j) = (j + i).
  Check lt_ji : is_true (j < i).
  by rw addnC.
by [].
Qed.

(* The term in parentheses, with one and with many terms to replace *)
Goal forall a n, \sum_(i < n) (i + a) * (i + a) = \sum_(i < n) (a + i) * (a + i).
Proof.
move=> a n.
calc i: (_ (nat_of_ord i + a) = a + i) by rw addnC.
by [].
Qed.

Goal forall a b, a + b + (a + b) = b + a + (b + a).
Proof.
move=> a b.
calc: (_ (a + b) = b + a) by rw addnC.
by [].
Qed.

(* The expression context X [t] of Ltac is still available *)
Goal forall a, a + 0 = a.
Proof.
move=> a.
match goal with
| |- context X [a + 0] => let G := context X [a] in have : G by []
end.
by rw addn0.
Qed.

(* The names can then be used with the views of ssreflect *)
Goal forall n, \sum_(0 <= i < n | (0 < i) && odd i) i.-1.+1 =
               \sum_(0 <= i < n | (0 < i) && odd i) i.
Proof.
move=> n.
calc i _ Hi: _ (i.-1.+1) = i.
  by case/andP: Hi => i_gt0 _ _; apply: prednK.
by [].
Qed.

Goal forall l k, \sum_(i <- l | i == k) (k + i) = \sum_(i <- l | i == k) (k + k).
Proof.
move=> l k.
calc i _ eq_ik: _ (k + i) = (k + k) by rw (eqP eq_ik).
by [].
Qed.

Goal forall l (f : nat -> nat) k, (forall i, i \in l -> f i = k /\ 0 < i) ->
  [seq f i | i <- l] = [seq k | i <- l].
Proof.
move=> l f k fE.
calc i l_i: _ (f i) = k.
  by have [-> _] := fE _ l_i.
by [].
Qed.

(* Only the filter gives an hypothesis *)
Goal forall (T : Type) (f : T -> nat) l,
  \sum_(x <- l | 0 < f x) (f x).-1.+1 = \sum_(x <- l | 0 < f x) f x.
Proof.
move=> T f l.
calc x: _ ((f x).-1.+1) = (f x) by apply: prednK; exact: H.
by [].
Qed.

Goal forall (T : Type) (f : T -> nat) l,
  \sum_(x <- l | 0 < f x) (f x).-1.+1 = \sum_(x <- l | 0 < f x) f x.
Proof.
move=> T f l.
calc x _ f_gt0: _ ((f x).-1.+1) = (f x) by apply: prednK.
by [].
Qed.

(* The names are for the variable they follow, matched by name *)
Goal forall n a,
  \sum_(0 <= i < n) \sum_(0 <= j < i) (a + j - j) + (a + n - n) =
  \sum_(0 <= i < n) \sum_(0 <= j < i) a + a.
Proof.
move=> n a.
calc j range_j: _ (a + j - j) = a.
  Check range_j : is_true (j \in index_iota 0 i).
  by rw addnK.
calc: _ (a + n - n) = a by rw addnK.
by [].
Qed.

(* No such hypothesis otherwise *)
Goal forall (T : Type) (f : T -> nat) l,
  [seq f x + 0 | x <- l] = [seq f x | x <- l].
Proof.
move=> T f l.
calc x: _ (f x + 0) = (f x).
  by rw addn0.
by [].
Qed.

Goal forall (T : Type) (f : T -> nat) l,
  foldl (fun acc x => acc + (f x + 0)) 0 l = foldl (fun acc x => acc + f x) 0 l.
Proof.
move=> T f l.
calc x: _ (f x + 0) = (f x).
  by rw addn0.
by [].
Qed.

(* In the function, in the initial value and in the list *)
Goal forall a b l,
  foldl (fun acc i => acc * (a + b) + i) (a + b) (a + b :: l) =
  foldl (fun acc i => acc * (b + a) + i) (b + a) (b + a :: l).
Proof.
move=> a b l.
calc: _ (a + b) = (b + a) by rw addnC.
by [].
Qed.

Goal forall l,
  foldl (fun acc i => acc * i + acc * i) 0 l =
  foldl (fun acc i => acc * i + i * acc) 0 l.
Proof.
move=> l.
calc [in X in (_ + X)] acc i: _ (acc * i) = (i * acc).
  by rw mulnC.
by [].
Qed.

(* The sub-terms that cannot be traversed are left unchanged *)
Goal forall a b (c : bool) (f : (nat -> nat) -> nat),
  (if c then a + b else 0) + (a + b) + f (fun x => x + (a + b)) =
  (if c then a + b else 0) + (b + a) + f (fun x => x + (a + b)).
Proof.
move=> a b c f.
calc: _ (a + b) = (b + a) by rw addnC.
by [].
Qed.

Goal forall a b n,
  \sum_(i < n) (if i < 3 then a + b else 0) * (a + b) =
  \sum_(i < n) (if i < 3 then a + b else 0) * (b + a).
Proof.
move=> a b n.
calc: _ (a + b) = (b + a) by rw addnC.
by [].
Qed.

(* Under an application whose first arguments, two or more, do not change *)
Goal forall a b (f : nat -> nat), map f [:: a + b] = map f [:: b + a].
Proof.
move=> a b f.
calc: _ (a + b) = (b + a) by apply: addnC.
by [].
Qed.

Goal forall a b l, foldl addn (a + b) l = foldl addn (b + a) l.
Proof.
move=> a b l.
calc: _ (a + b) = (b + a) by apply: addnC.
by [].
Qed.

Goal forall a b c d (f : nat -> nat -> nat -> nat -> nat),
  f c d (a + b) c = f c d (b + a) c.
Proof.
move=> a b c d f.
calc: _ (a + b) = (b + a) by apply: addnC.
by [].
Qed.

Goal
  \sum_(0 <= k < 5) (\prod_(0 <= j < 7) ((k + j) + (k + j))) =
  \sum_(0 <= k < 5) (\prod_(0 <= j < 7) ((k + j) + (j + k))).
Proof.
calc [in X in ((k + j) + X)] k j: _ (k + j) = (j + k).
  by rw addnC.
by [].
Qed.

(* The index is an ordinal, and only a part of the summand is replaced *)
Goal forall a n, \sum_(i < n) (i + a) * 2 = \sum_(i < n) (a + i) * 2.
Proof.
move=> a n.
calc i: _ (nat_of_ord i + a) = (a + i) by rw addnC.
by [].
Qed.

Goal \sum_(0 <= i < 6 | (i + 2) == 6) i = 3 ^ 2.
Proof.
calc i: _ i = (i + 0).
1,2: by rw addn0.
Abort.

Lemma gauss_ex_p2 n : \sum_(i < n.+1) (n - i) + \sum_(i < n.+1) i = n.+1 * n.
Proof.
rw -big_split /=.
calc i: _ (n - i + i) = n.
  by rw subnK // -ltnS.
by rw sum_nat_const card_ord.
Qed.

(* The example of README.md *)
Lemma gauss n : 2 * \sum_(0 <= i < n.+1) i = n.+1 * n.
Proof.
calc: (_ = \sum_(0 <= i < n.+1) i + \sum_(0 <= i < n.+1) i).
  by rw mul2n addnn.
calc: (_ = \sum_(0 <= i < n.+1) (n - i) + \sum_(0 <= i < n.+1) i).
  by rw big_nat_rev.
calc: (_ = \sum_(0 <= i < n.+1) (n - i + i)).
  by rw big_split.
calc i: _ (n - i + i) = n.
  by rw mem_index_iota ltnS => /subnK.
by rw sum_nat_const_nat subn0.
Qed.

Lemma test3 a b c d : (a + b) * (c + d) = (a * c + a * d + b * c + b * d).
Proof.
calc: ((a + b) * _ = (a + b) * c + (a + b) * d).
  by rw mulnDr.
calc: _ ((a + b) * c) = (a * c + b * c).
  by rw mulnDl.
calc: _ ((a + b) * d) = (a * d + b * d).
  by rw mulnDl.
calc: (_ = a * c + b * c + a * d + b * d).
  by rw addnA.
calc: _ (a * c + b * c + a * d) = (a * c + (b * c + a * d)).
  by rw addnA.
calc: _ (b * c + a * d) = (a * d + b * c).
  by rw addnC.
calc: _ (a * c + (a * d + b * c)) = (a * c + a * d + b * c).
  by rw addnA.
by [].
Qed.

Lemma rem_id a b : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b).
Proof.
calc: (_ = (a + b) * (a + b)).
  by rw mulnn.
calc: (_ = (a + b) * a + (a + b) * b).
  by rw mulnDr.
calc: _ ((a + b) * a) = (a * a + b * a).
  by rw mulnDl.
calc: _ ((a + b) * b) = (a * b + b * b).
  by rw mulnDl.
calc: (_ = a * a + b * a + a * b + b * b).
  by rw addnA.
calc: _ (a * a) = (a ^ 2).
  by rw mulnn.
calc: _ (b * a) = (a * b).
  by rw mulnC.
calc: _ (a ^ 2 + a * b + a * b) = (a ^ 2 + (a * b + a * b)).
  by rw addnA.
calc: _ (a * b + a * b) = (2 * (a * b)).
  by rw addnn mul2n.
calc: _ (b * b) = (b ^ 2).
  by rw mulnn.
calc: (_ = a ^ 2 + (2 * (a * b) + b ^ 2)).
  by rw addnA.
calc: _ (2 * (a * b) + b ^ 2) = (b ^ 2 + 2 * (a * b)).
  by rw addnC.
calc: (_ = a ^ 2 + b ^ 2 + 2 * (a * b)).
  by rw addnA.
Qed.

Lemma test4 a b c :
  ((2 * (a * b + b * c + c * a)) <= ((a + b + c) ^ 2))%coq_nat.
Proof.
calc: (_ = 2 * (a * b) + 2 * (b * c) + 2 * (c * a)).
  calc: (_ = 2 * (a * b + b * c) + 2 * (c * a)).
    exact: mulnDr.
  by rw mulnDr.
calc: (_ <= a ^ 2 + b ^ 2 + c ^ 2
           + 2 * (a * b) + 2 * (b * c) + 2 * (c * a))%coq_nat.
  calc: (_ <= 2 * (a * b) + 2 * (b * c) + 2 * (c * a)
             + (a ^ 2 + b ^ 2 + c ^ 2))%coq_nat.
    exact/leP/leq_addr.
  calc: (_ = a ^ 2 + b ^ 2 + c ^ 2
            + (2 * (a * b) + 2 * (b * c) + 2 * (c * a))).
    exact: addnC.
  calc: _ (2 * (a * b) + 2 * (b * c) + 2 * (c * a))
        = (2 * (a * b) + (2 * (b * c) + 2 * (c * a))).
    by rw addnA.
  calc: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b)
            + (2 * (b * c) + 2 * (c * a))).
    by rw addnA.
  calc: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b) + 2 * (b * c) + 2 * (c * a)).
    by rw addnA.
calc: (_ = (a + b + c) ^ 2).
  apply: esym.
  calc: ((a + b + c) ^ 2 = (a + b) ^ 2 + c ^ 2 + 2 * ((a + b) * c)).
    exact: rem_id.
  calc: _ ((a + b) ^ 2) = (a ^ 2 + b ^ 2 + 2 * (a * b)).
    exact: rem_id.
  calc: _ ((a + b) * c) = (a * c + b * c).
    by rw mulnDl.
  calc: _ (2 * (a * c + b * c)) = (2 * (a * c) + 2 * (b * c)).
    by rw mulnDr.
  calc: (_ = a ^ 2 + b ^ 2 + 2 * (a * b) + c ^ 2 + 2 * (a * c) + 2 * (b * c)).
    by rw addnA.
  calc: _ (a ^ 2 + b ^ 2 + 2 * (a * b) + c ^ 2)
        = (a ^ 2 + b ^ 2 + (2 * (a * b) + c ^ 2)).
    by rw addnA.
  calc: _ (2 * (a * b) + c ^ 2) = (c ^ 2 + 2 * (a * b)).
    by rw addnC.
  calc: _ (a ^ 2 + b ^ 2 + (c ^ 2 + 2 * (a * b)))
        = (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b)).
    by rw addnA.
  calc: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b)
            + (2 * (a * c) + 2 * (b * c))).
    by rw addnA.
  calc: _ (2 * (a * c) + 2 * (b * c)) = (2 * (b * c) + 2 * (a * c)).
    by rw addnC.
  calc: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b) + 2 * (b * c) + 2 * (a * c)).
    by rw addnA.
  calc: _ (a * c) = (c * a).
    by rw mulnC.
  by [].
Qed.
