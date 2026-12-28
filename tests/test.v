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
step: (ge _ (a + b)) by apply/leP; apply: leq_addr.
context: (a + b) = (b + a) by apply: addnC.
by apply/leP; apply: leq_addr.
Qed.

(* The order of MathComp on nat *)
Goal forall a b c, a < b -> b * 2 <= c -> 2 * a <= c.
Proof.
move=> a b c lt_ab le_bc.
step: (_ = a * 2) by rw mulnC.
step: (_ <= b * 2) by rw leq_mul2r ltnW.
exact: le_bc.
Qed.

Goal forall a b c, a < b -> b + a <= c -> a + a < c.
Proof.
move=> a b c lt_ab le_bc.
step: (_ < b + a) by rw ltn_add2r.
by [].
Qed.

Goal forall a b c, a <= b -> a + b < c -> a + a < c.
Proof.
move=> a b c le_ab lt_bc.
step: (_ <= a + b) by rw leq_add2l.
context: (a + b) = (b + a) by rw addnC.
by rw addnC.
Qed.

(* The last step leaves no other goal, if it is the goal or it implies it *)
Goal forall a b c, a = b -> b < c -> a <= c.
Proof.
move=> a b c eq_ab lt_bc.
step: (_ = b) by exact: eq_ab.
step: (_ < c) by exact: lt_bc.
Qed.

Goal forall a b, a = b -> (a <= b)%coq_nat.
Proof.
move=> a b eq_ab.
step: (_ = b).
exact: eq_ab.
Qed.

Goal forall n, \sum_(i < n) (i + i) = \sum_(i < n) (i * 2).
Proof.
move=> n.
step: (_ = \sum_(i < n) (i * 2)) by apply: eq_bigr => i _; rw muln2 addnn.
Qed.

(* a <= b does not imply a < b: the other goal is left, even if it is false *)
Goal forall a b, a < b.
Proof.
move=> a b.
step: (_ <= b); last first.
  match goal with |- is_true (b < b) => idtac end.
Abort.

(* The left hand side is a.+1, not a *)
Goal forall a b c, a.+1 < b -> b <= c -> a.+1 < c.
Proof.
move=> a b c lt_ab le_bc.
step: (_ < b) by exact: lt_ab.
exact: le_bc.
Qed.

Goal forall a n, a <= 1 -> \sum_(i < n) (i * 0 + a) <= n.
Proof.
move=> a n a_le1.
context: (i * 0) = 0 by rw muln0.
step: (_ = n * a) by rw sum_nat_const card_ord.
step: (_ <= n * 1) by rw leq_mul2l a_le1 orbT.
by rw muln1.
Qed.

(* by is the one of ssreflect *)
Goal forall a b, a + b + (a + 1) = b + a + a.+1.
Proof.
move=> a b.
context: (a + b) = (b + a) by rw addnC.
context: (a + 1) = (1 + a) by rw addnC.
context: [in (_ + _)] (1 + a) = (a.+1) by [].
step: (_ = b + a + (1 + a)) by [].
step: (_ = b + a + (a + 1)) by rw [1 + a]addnC.
Fail step: (_ = b) by [].
Fail step: (_ = b) by rw addnC.
Fail context: a = b by [].
by rw addn1.
Qed.

Goal forall a b, (fun c => c * a * b) 3 = (fun c => a * c * b) 3.
Proof.
move=> a b.
context: (c * a) = (a * c).
  by rw mulnC.
by [].
Qed.

Goal forall a b, (a + b) + 2 * (a + b) = (a + b) + 2 * (b + a).
Proof.
move=> a b.
context: [in (2 * _)] (a + b) = (b + a).
  by rw addnC.
by [].
Qed.

Goal forall a b, (a + b) + (a + b) = (a + b) + (b + a).
Proof.
move=> a b.
context: [in X in (_ + X)] (a + b) = (b + a).
  by rw addnC.
by [].
Qed.

(* X can be larger than the term to replace *)
Goal forall a b, (a + b) + 2 * (a + b) = (a + b) + 2 * (b + a).
Proof.
move=> a b.
context: [in X in (_ + X)] (a + b) = (b + a) by rw addnC.
by [].
Qed.

(* Patterns after [in X in C] are looked for inside X *)
Goal forall a b, a + b + (a + b + 2 * (a + b)) = a + b + (a + b + 2 * (b + a)).
Proof.
move=> a b.
context: [in X in (_ + X)] [in (2 * _)] (a + b) = (b + a) by rw addnC.
by [].
Qed.

Goal forall a b, a + b + (a + b + 2 * (a + b)) = a + b + (b + a + 2 * (a + b)).
Proof.
move=> a b.
context: [in X in (_ + X)] [in Y in (Y + _)] (a + b) = (b + a) by rw addnC.
by [].
Qed.

Goal forall a n, \sum_(i < n) (i + a + 2 * (i + a) * (i + a)) =
                 \sum_(i < n) (i + a + 2 * (a + i) * (i + a)).
Proof.
move=> a n.
context: [in X in (_ + X)] [in Y in (_ * Y * _)] (nat_of_ord i + a) = (a + i).
  by rw addnC.
by [].
Qed.

(* and the terms to replace can be many *)
Goal forall a n,
  \sum_(i < n) ((i + a) + (i + a) * (2 + (i + a))) =
  \sum_(i < n) ((i + a) + (a + i) * (2 + (a + i))).
Proof.
move=> a n.
context: [in X in (_ + X)] (nat_of_ord i + a) = (a + i) by rw addnC.
by [].
Qed.

(* Patterns with _ below the first sub-term of the summand *)
Goal forall a n, \sum_(0 <= i < n | 2 * i < n) (a + 2 * i) =
                 \sum_(0 <= i < n | 2 * (i + 0) < n) (a + 2 * (i + 0)).
Proof.
move=> a n.
context: [in (2 * _)] i = (i + 0) by rw addn0.
by [].
Qed.

Goal forall a l, [seq a + 2 * i | i <- l] = [seq a + 2 * (i + 0) | i <- l].
Proof.
move=> a l.
context: [in (2 * _)] i = (i + 0) by rw addn0.
by [].
Qed.

Goal forall a l,
  foldl (fun acc i => a + acc * i) 0 l = foldl (fun acc i => a + i * acc) 0 l.
Proof.
move=> a l.
context: [in X in (_ + X)] (acc * _) = (i * acc) by rw mulnC.
by [].
Qed.

Goal forall l,
  [seq [seq i + j + 0 | j <- [:: 0]] | i <- l] = [seq [:: i] | i <- l].
Proof.
move=> l.
context: (i + j + 0) = (i + j).
  by rw addn0.
rw /=.
context: (i + 0) = i.
  by rw addn0.
by [].
Qed.

(* The same definition as in Stdlib, on which the tests do not depend *)
Section FoldLeft.
Variables (A B : Type) (f : A -> B -> A).

Fixpoint fold_left (l : seq B) (i : A) : A :=
  if l is x :: l then fold_left l (f i x) else i.

End FoldLeft.
Arguments fold_left [A B].

Elpi Accumulate relations.db lp:{{
  fold-left-symbol {{:gref fold_left}}.
}}.

Goal forall l,
  fold_left (fun acc i => (acc * i) + (acc * i)) l 0 =
  fold_left (fun acc i => (acc * i) + (i * acc)) l 0.
Proof.
move=> l.
context: [in X in ((acc * i) + X)] (acc * i) = (i * acc).
  by rw mulnC.
by [].
Qed.

(* The side goals mention x \in l when the elements live in an eqType *)
Goal forall l, all (leq 1) l -> [seq i - 1 + 1 | i <- l] = l.
Proof.
move=> l /allP l_gt0.
context: (i - 1 + 1) = i.
  by apply: subnK; apply: l_gt0.
exact: map_id.
Qed.

Goal forall l, all (leq 1) l ->
  foldl (fun acc i => acc + (i - 1 + 1)) 0 l = foldl addn 0 l.
Proof.
move=> l /allP l_gt0.
context: (i - 1 + 1) = i.
  by apply: subnK; apply: l_gt0.
by [].
Qed.

(* The names of the hypotheses: first the range, then the filter *)
Goal forall n, \sum_(0 <= i < n | odd i) i.-1.+1 = \sum_(0 <= i < n | odd i) i.
Proof.
move=> n.
context range_i: (i.-1.+1) = i.
  Check range_i : is_true (i \in index_iota 0 n).
  Check H0 : is_true (odd i).
  by rw prednK // odd_gt0.
by [].
Qed.

Goal forall n, \sum_(0 <= i < n | odd i) i.-1.+1 = \sum_(0 <= i < n | odd i) i.
Proof.
move=> n.
context range_i odd_i: (i.-1.+1) = i.
  Check range_i : is_true (i \in index_iota 0 n).
  by rw prednK // odd_gt0.
by [].
Qed.

Goal forall n, \sum_(0 <= i < n | odd i) i.-1.+1 = \sum_(0 <= i < n | odd i) i.
Proof.
move=> n.
context _ odd_i: (i.-1.+1) = i by rw prednK // odd_gt0.
by [].
Qed.

(* Intro patterns in place of the names *)
Goal forall n, \sum_(0 <= i < n | (0 < i) && odd i) i.-1.+1 =
               \sum_(0 <= i < n | (0 < i) && odd i) i.
Proof.
move=> n.
context _ [i_gt0 _]%(elimT andP): (i.-1.+1) = i by apply: prednK.
by [].
Qed.

Goal forall l k, \sum_(i <- l | i == k) (k + i) = \sum_(i <- l | i == k) (k + k).
Proof.
move=> l k.
context ? ->%(elimT eqP): (k + i) = (k + k) by [].
by [].
Qed.

Goal forall l (f : nat -> nat) k, (forall i, i \in l -> f i = k /\ 0 < i) ->
  [seq f i | i <- l] = [seq k | i <- l].
Proof.
move=> l f k fE.
context [-> i_gt0]%fE: (f i) = k.
  Check i_gt0 : is_true (0 < i).
  by [].
by [].
Qed.

(* Only the filter gives an hypothesis *)
Goal forall (T : Type) (f : T -> nat) l,
  \sum_(x <- l | 0 < f x) (f x).-1.+1 = \sum_(x <- l | 0 < f x) f x.
Proof.
move=> T f l.
context: ((f x).-1.+1) = (f x) by apply: prednK; exact: H.
by [].
Qed.

Goal forall (T : Type) (f : T -> nat) l,
  \sum_(x <- l | 0 < f x) (f x).-1.+1 = \sum_(x <- l | 0 < f x) f x.
Proof.
move=> T f l.
context _ f_gt0: ((f x).-1.+1) = (f x) by apply: prednK.
by [].
Qed.

(* The names are for the innermost operator; no name is needed at top level *)
Goal forall n a,
  \sum_(0 <= i < n) \sum_(0 <= j < i) (a + j - j) + (a + n - n) =
  \sum_(0 <= i < n) \sum_(0 <= j < i) a + a.
Proof.
move=> n a.
context range_j: (a + j - j) = a.
  Check range_j : is_true (j \in index_iota 0 i).
  by rw addnK.
context range_j: (a + n - n) = a by rw addnK.
by [].
Qed.

(* No such hypothesis otherwise *)
Goal forall (T : Type) (f : T -> nat) l,
  [seq f x + 0 | x <- l] = [seq f x | x <- l].
Proof.
move=> T f l.
context: (f x + 0) = (f x).
  by rw addn0.
by [].
Qed.

Goal forall (T : Type) (f : T -> nat) l,
  foldl (fun acc x => acc + (f x + 0)) 0 l = foldl (fun acc x => acc + f x) 0 l.
Proof.
move=> T f l.
context: (f x + 0) = (f x).
  by rw addn0.
by [].
Qed.

(* In the function, in the initial value and in the list *)
Goal forall a b l,
  foldl (fun acc i => acc * (a + b) + i) (a + b) (a + b :: l) =
  foldl (fun acc i => acc * (b + a) + i) (b + a) (b + a :: l).
Proof.
move=> a b l.
context: (a + b) = (b + a) by apply: addnC.
by [].
Qed.

Goal forall l,
  foldl (fun acc i => acc * i + acc * i) 0 l =
  foldl (fun acc i => acc * i + i * acc) 0 l.
Proof.
move=> l.
context: [in X in (_ + X)] (acc * i) = (i * acc).
  by rw mulnC.
by [].
Qed.

(* The sub-terms that cannot be traversed are left unchanged *)
Goal forall a b (c : bool) (f : (nat -> nat) -> nat),
  (if c then a + b else 0) + (a + b) + f (fun x => x + (a + b)) =
  (if c then a + b else 0) + (b + a) + f (fun x => x + (a + b)).
Proof.
move=> a b c f.
context: (a + b) = (b + a) by rw addnC.
by [].
Qed.

Goal forall a b n,
  \sum_(i < n) (if i < 3 then a + b else 0) * (a + b) =
  \sum_(i < n) (if i < 3 then a + b else 0) * (b + a).
Proof.
move=> a b n.
context: (a + b) = (b + a) by rw addnC.
by [].
Qed.

(* Under an application whose first arguments, two or more, do not change *)
Goal forall a b (f : nat -> nat), map f [:: a + b] = map f [:: b + a].
Proof.
move=> a b f.
context: (a + b) = (b + a) by apply: addnC.
by [].
Qed.

Goal forall a b l, foldl addn (a + b) l = foldl addn (b + a) l.
Proof.
move=> a b l.
context: (a + b) = (b + a) by apply: addnC.
by [].
Qed.

Goal forall a b c d (f : nat -> nat -> nat -> nat -> nat),
  f c d (a + b) c = f c d (b + a) c.
Proof.
move=> a b c d f.
context: (a + b) = (b + a) by apply: addnC.
by [].
Qed.

Goal
  \sum_(0 <= k < 5) (\prod_(0 <= j < 7) ((k + j) + (k + j))) =
  \sum_(0 <= k < 5) (\prod_(0 <= j < 7) ((k + j) + (j + k))).
Proof.
context: [in X in ((k + j) + X)] (k + j) = (j + k).
  by rw addnC.
by [].
Qed.

(* The index is an ordinal, and only a part of the summand is replaced *)
Goal forall a n, \sum_(i < n) (i + a) * 2 = \sum_(i < n) (a + i) * 2.
Proof.
move=> a n.
context: (nat_of_ord i + a) = (a + i) by apply: addnC.
by [].
Qed.

Goal \sum_(0 <= i < 6 | (i + 2) == 6) i = 3 ^ 2.
Proof.
context: i = (i + 0).
1,2: by rw addn0.
Abort.

Lemma gauss_ex_p2 n : \sum_(i < n.+1) (n - i) + \sum_(i < n.+1) i = n.+1 * n.
Proof.
rw -big_split /=.
context: (n - i + i) = n.
  by rw subnK // -ltnS.
by rw sum_nat_const card_ord.
Qed.

(* An intermediate fact, used in one step of the chain *)
Lemma gauss n : 2 * \sum_(0 <= i < n.+1) i = n.+1 * n.
Proof.
have sum_rev: \sum_(0 <= i < n.+1) i = \sum_(0 <= i < n.+1) (n - i).
  by rw big_nat_rev.
step: (_ = \sum_(0 <= i < n.+1) i + \sum_(0 <= i < n.+1) i).
  by rw mul2n addnn.
step: (_ = \sum_(0 <= i < n.+1) (n - i) + \sum_(0 <= i < n.+1) i).
  by rw -sum_rev.
step: (_ = \sum_(0 <= i < n.+1) (n - i + i)).
  by rw big_split.
context le_in: (n - i + i) = n.
  by apply: subnK; move: le_in; rw mem_index_iota.
by rw sum_nat_const_nat subn0.
Qed.

Lemma test3 a b c d : (a + b) * (c + d) = (a * c + a * d + b * c + b * d).
Proof.
step: ((a + b) * _ = (a + b) * c + (a + b) * d).
  by rw mulnDr.
context: ((a + b) * c) = (a * c + b * c).
  by rw mulnDl.
context: ((a + b) * d) = (a * d + b * d).
  by rw mulnDl.
step: (_ = a * c + b * c + a * d + b * d).
  by rw addnA.
context: (a * c + b * c + a * d) = (a * c + (b * c + a * d)).
  by rw addnA.
context: (b * c + a * d) = (a * d + b * c).
  by rw addnC.
context: (a * c + (a * d + b * c)) = (a * c + a * d + b * c).
  by rw addnA.
by [].
Qed.

Lemma rem_id a b : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b).
Proof.
step: (_ = (a + b) * (a + b)).
  by rw mulnn.
step: (_ = (a + b) * a + (a + b) * b).
  by rw mulnDr.
context: ((a + b) * a) = (a * a + b * a).
  by rw mulnDl.
context: ((a + b) * b) = (a * b + b * b).
  by rw mulnDl.
step: (_ = a * a + b * a + a * b + b * b).
  by rw addnA.
context: (a * a) = (a ^ 2).
  by rw mulnn.
context: (b * a) = (a * b).
  by rw mulnC.
context: (a ^ 2 + a * b + a * b) = (a ^ 2 + (a * b + a * b)).
  by rw addnA.
context: (a * b + a * b) = (2 * (a * b)).
  by rw addnn mul2n.
context: (b * b) = (b ^ 2).
  by rw mulnn.
step: (_ = a ^ 2 + (2 * (a * b) + b ^ 2)).
  by rw addnA.
context: (2 * (a * b) + b ^ 2) = (b ^ 2 + 2 * (a * b)).
  by rw addnC.
step: (_ = a ^ 2 + b ^ 2 + 2 * (a * b)).
  by rw addnA.
Qed.

Lemma test4 a b c :
  ((2 * (a * b + b * c + c * a)) <= ((a + b + c) ^ 2))%coq_nat.
Proof.
step: (_ = 2 * (a * b) + 2 * (b * c) + 2 * (c * a)).
  step: (_ = 2 * (a * b + b * c) + 2 * (c * a)).
    exact: mulnDr.
  by rw mulnDr.
step: (_ <= a ^ 2 + b ^ 2 + c ^ 2
           + 2 * (a * b) + 2 * (b * c) + 2 * (c * a))%coq_nat.
  step: (_ <= 2 * (a * b) + 2 * (b * c) + 2 * (c * a)
             + (a ^ 2 + b ^ 2 + c ^ 2))%coq_nat.
    exact/leP/leq_addr.
  step: (_ = a ^ 2 + b ^ 2 + c ^ 2
            + (2 * (a * b) + 2 * (b * c) + 2 * (c * a))).
    exact: addnC.
  context: (2 * (a * b) + 2 * (b * c) + 2 * (c * a))
        = (2 * (a * b) + (2 * (b * c) + 2 * (c * a))).
    by rw addnA.
  step: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b)
            + (2 * (b * c) + 2 * (c * a))).
    by rw addnA.
  step: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b) + 2 * (b * c) + 2 * (c * a)).
    by rw addnA.
step: (_ = (a + b + c) ^ 2).
  apply: esym.
  step: ((a + b + c) ^ 2 = (a + b) ^ 2 + c ^ 2 + 2 * ((a + b) * c)).
    exact: rem_id.
  context: ((a + b) ^ 2) = (a ^ 2 + b ^ 2 + 2 * (a * b)).
    exact: rem_id.
  context: ((a + b) * c) = (a * c + b * c).
    by rw mulnDl.
  context: (2 * (a * c + b * c)) = (2 * (a * c) + 2 * (b * c)).
    by rw mulnDr.
  step: (_ = a ^ 2 + b ^ 2 + 2 * (a * b) + c ^ 2 + 2 * (a * c) + 2 * (b * c)).
    by rw addnA.
  context: (a ^ 2 + b ^ 2 + 2 * (a * b) + c ^ 2)
        = (a ^ 2 + b ^ 2 + (2 * (a * b) + c ^ 2)).
    by rw addnA.
  context: (2 * (a * b) + c ^ 2) = (c ^ 2 + 2 * (a * b)).
    by rw addnC.
  context: (a ^ 2 + b ^ 2 + (c ^ 2 + 2 * (a * b)))
        = (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b)).
    by rw addnA.
  step: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b)
            + (2 * (a * c) + 2 * (b * c))).
    by rw addnA.
  context: (2 * (a * c) + 2 * (b * c)) = (2 * (b * c) + 2 * (a * c)).
    by rw addnC.
  step: (_ = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b) + 2 * (b * c) + 2 * (a * c)).
    by rw addnA.
  context: (a * c) = (c * a).
    by rw mulnC.
  by [].
Qed.
