# Calculational proofs in Rocq

[![CI][ci-shield]][ci-link]

[ci-shield]: https://github.com/gares/alixe_internship_2026/actions/workflows/ci.yml/badge.svg?branch=main
[ci-link]: https://github.com/gares/alixe_internship_2026/actions/workflows/ci.yml

A tactic to write proofs as chains of (in)equalities, implemented in
[Rocq-Elpi](https://github.com/LPCIC/coq-elpi).

The tactic `calc` does two things:

- `calc: (_ = t)` is a transitivity step of a chain;
- `calc i: _ (a) = (b)` is a rewrite step: it replaces a sub-term, also under a
  binder for `i` such as `\sum`.

For example:

```coq
From elpi Require Import elpi.
From mathcomp Require Import boot.
From Calc Require Import calc calc_bigop.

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
```

## Meta

- Author(s):
  - Alixe Dethorey (initial)
  - Enrico Tassi
- License: [MIT License](LICENSE)
- Compatible Rocq/Coq versions: 9.3 or later (tested with 9.3.0)
- Additional dependencies:
  - [Rocq-Elpi](https://github.com/LPCIC/coq-elpi) 3.7.0 or later
  - [MathComp](https://math-comp.github.io) 2.6.0 or later (`boot`), only for
    `calc_mathcomp`
- Rocq/Coq namespace: `Calc`
- Related publication(s): none

The original code is by Alixe Dethorey.

## Files

- `calc/`: the tactics, without MathComp (opam package `rocq-calc`)
  - [`calc.v`](calc/calc.v): the lemmas and the notations of the tactics
  - [`calc.elpi`](calc/calc.elpi): the code of the tactic, and of the commands that
    register relations
  - [`calc_corelib.elpi`](calc/calc_corelib.elpi): the rules to go under
    Corelib's `map` and Stdlib's `fold_left`
  - [`relations.db.elpi`](calc/relations.db.elpi): the signature of the database
    `relations.db`
- `calc_mathcomp/`: support for MathComp's `\big` operators, `map`, `foldl` and
  order on `nat` (opam package `rocq-calc-mathcomp`)
  - [`calc_bigop.v`](calc_mathcomp/calc_bigop.v): the lemmas
  - [`calc_bigop.elpi`](calc_mathcomp/calc_bigop.elpi): the rules to go under the
    operators and for the order
- `tests/`: examples ([`test.v`](tests/test.v)) and error messages
  ([`errors.v`](tests/errors.v))

Each directory has its own `_RocqProject`. Without MathComp, use
`From Calc Require Import calc.`

## Building

You need Rocq, Rocq-Elpi and MathComp, in the versions given [above](#meta). Stdlib is
not needed. Then run:

```
make
```

This uses the `rocq` in your `PATH`. To use another opam switch, run
`make SWITCH=name`, or write `SWITCH = name` in `Makefile.local`. Use `make calc`
to build only the part that does not need MathComp.

To install the opam packages from a clone of this repository:

```
opam pin add -n rocq-calc.dev .
opam pin add -n rocq-calc-mathcomp.dev .
opam install rocq-calc rocq-calc-mathcomp
```

## Editing the Elpi files

The `.elpi` files use the syntax of Elpi 4 and can be edited with `elpi-lsp`,
which reads the `elpi.toml` next to them. It needs two more opam packages:

```
opam install elpi-lsp rocq-elpi-lsp-shim
```

[`calc_mathcomp/calc_bigop.elpi`](calc_mathcomp/calc_bigop.elpi) uses a file of
`rocq-calc`. To let `elpi-lsp` find it in `calc/`, without installing
`rocq-calc`, run this at the root of the repository and start your editor from
the same shell:

```
export OCAMLPATH=$PWD:$OCAMLPATH
```

`elpi-lsp -debug file.elpi` prints what an editor would show for one file. Once
the packages are installed, `elpi -check-package rocq-calc` (or
`rocq-calc-mathcomp`) checks all of their `.elpi` files.

## Syntax

All the examples below start from this goal:

```coq
\sum_(0 <= i < n) (2 * (i + 1) + (i + 1)) = m
```

Side goals come first and the main goal comes last. Every form can be followed by
`by tac` or `by []`: then the side goals are solved by the `by` of ssreflect, and only
the main goal is left.

### Transitivity steps: `calc: (_ R t)`

`_` stands for the current left-hand side, `lhs`, which can also be written in full.
`calc: (_ R t)` asks to prove `lhs R t`, then continues with `t` as the left-hand side.

```coq
calc: (_ = \sum_(0 <= i < n) 3 * (i + 1)).
(* 1: \sum_(0 <= i < n) (2 * (i + 1) + (i + 1)) = \sum_(0 <= i < n) 3 * (i + 1)
   2: \sum_(0 <= i < n) 3 * (i + 1) = m *)
```

If `t` is already the right-hand side of the goal, and `lhs R t` implies the goal,
the chain is over: no goal is left after `lhs R t`.

`R` can be `=` if the goal is an equality, and `=`, `<=` or `<` if the goal is
`<=` or `<`. On `nat` these are the relations of MathComp if `calc_bigop` is
loaded, and also the ones of Corelib, written `(_ <= t)%coq_nat` when MathComp is
loaded. To register other relations, use `Elpi add_transitivity lemma` and
`Elpi add_inclusion lemma`, where `lemma` is a name, possibly qualified. If the
two sides of the relation are not its last arguments, add a rule to `sides`
before the default one, as in [`calc_bigop.elpi`](calc_mathcomp/calc_bigop.elpi).

### Rewrite steps: `calc PATTERNS NAMES: _ (a) = (b)`

Here `_` stands for what is around `a`: all the occurrences of `a` in the left-hand
side of the goal are replaced by `b`. `a` can contain `_`. There is one side goal
`a = b` per replaced occurrence.

```coq
calc i: _ (i + 1) = (1 + i).
(* 1: i \in index_iota 0 n -> i + 1 = 1 + i
   2: i \in index_iota 0 n -> i + 1 = 1 + i
   3: \sum_(0 <= i < n) (2 * (1 + i) + (1 + i)) = m *)
```

**Names.** The bound variables occurring in `a`, `b` and in the patterns, like `i` here,
have to be listed before the colon. They are matched by name with the binders of the
goal. Each variable can be followed by the names of the hypotheses about it: first the
one for its range (`i \in l`), then the one for the filter (`P i`). Both are optional: an
hypothesis without a name, or with name `_`, is left in the goal.

| Form | Names |
| --- | --- |
| `calc: _ (a) = (b)` | no bound variable |
| `calc i: _ (a) = (b)` | `i` is a bound variable |
| `calc i Hr: _ (a) = (b)` | `Hr` is about the range of `i` |
| `calc i Hr Hf: _ (a) = (b)` | `Hf` is about the filter of `i` |
| `calc i _ Hf: _ (a) = (b)` | only the second one has a name |
| `calc i Hr Hf j Hrj Hfj: _ (a) = (b)` | the same for `i` and `j` |

For example, starting from `\sum_(0 <= i < n | odd i) i.-1.+1 = m`:

```coq
calc i range_i odd_i: _ (i.-1.+1) = i.
(* 1: range_i : i \in index_iota 0 n, odd_i : odd i |- i.-1.+1 = i
   2: \sum_(0 <= i < n | odd i) i = m *)

calc i _ odd_i: _ (i.-1.+1) = i.
(* 1: odd_i : odd i |- i \in index_iota 0 n -> i.-1.+1 = i
   2: \sum_(0 <= i < n | odd i) i = m *)
```

**Patterns.** They come before the names, and select where to replace. In this table
`eq` stands for `_ (i + 1) = (1 + i)`.

| Form | Where it replaces | Example | New summand |
| --- | --- | --- | --- |
| no pattern | everywhere | `calc i: eq` | `2 * (1 + i) + (1 + i)` |
| `[in p]` | inside the sub-terms matching `p` | `calc [in (2 * _)] i: eq` | `2 * (1 + i) + (i + 1)` |
| `[in p] [in q]` | inside `q`, itself inside `p` | `calc [in (_ + _)] [in (2 * _)] i: eq` | `2 * (1 + i) + (i + 1)` |
| `[in X in C]` | inside the sub-term at the position of `X` in `C` | `calc [in X in (_ + X)] i: eq` | `2 * (i + 1) + (1 + i)` |
| `[in X in C] [in q]` | inside `q`, itself inside `X` | `calc [in X in (X + _)] [in (2 * _)] i: eq` | `2 * (1 + i) + (i + 1)` |
| `[in X in C] [in Y in D]` | inside `Y`, where `D` is inside `X` | `calc [in X in (X + _)] [in Y in (2 * Y)] i: eq` | `2 * (1 + i) + (i + 1)` |

### Under which binders

Besides `\big` operators, `calc` works under Corelib's `map` (the one of
Stdlib) and, with `calc_bigop`, under MathComp's `map` and `foldl`. If the
elements of the list live in an `eqType`, the side goals have `i \in l` in the
context, as for `\big`. It also works under Stdlib's `fold_left`, but since this
project does not depend on Stdlib you first have to add a rule for it, that uses
the one for `calc.fold_left`, our copy of the same function:

```coq
From Stdlib Require Import List.
From elpi Require Import elpi.
From Calc Require Import calc.
Elpi Accumulate relations.db lp:{{
  replace-bigop
    (app [{{ @List.fold_left }}|Args1]) LHS RHS E
    (app [{{ @List.fold_left }}|Args2]) P D
  :-
    replace
      (app [{{ @calc.fold_left }}|Args1]) LHS RHS E
      (app [{{ @calc.fold_left }}|Args2]) P D.
}}.
```

Known limitations:

- Terms and patterns need parentheses, unless they are atomic
  (see [Rocq 9.4](#rocq-94-fewer-parentheses)).
- `calc` does not replace inside `if`, `match` and `let`, nor in a function
  given to an operator without a lemma: these sub-terms are left unchanged. It
  fails if there is nothing else to replace.

## Rocq 9.4: fewer parentheses

With Rocq 9.3 the term given to `calc` needs parentheses, unless its parts are atomic:

```coq
calc: (_ = c + d).
calc: _ (a + b) = (c + d).
```

Rocq 9.4 lets tactic notations give a precedence level to their arguments, as in
`uconstr200` ([rocq#22329](https://github.com/rocq-prover/rocq/pull/22329)), which
should make this possible:

```coq
calc: _ = c + d.
calc: _ (a + b) = c + d.
```

What to change is explained in the notations at the end of [`calc.v`](calc/calc.v). It
has not been tried yet, and does not work with Rocq 9.3. Existing scripts should keep
working.
