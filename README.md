# Calculational proofs in Rocq

Tactics to write proofs as chains of (in)equalities, implemented in
[Rocq-Elpi](https://github.com/LPCIC/coq-elpi).

- `step:` makes one step of a chain, by transitivity.
- `context:` replaces a sub-term, also under binders such as `\sum`.

They work well with the `have` of ssreflect, which states an intermediate fact. For
example:

```coq
From elpi Require Import elpi.
From mathcomp Require Import boot.
From Calc Require Import calc calc_bigop.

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
```

## Files

- `calc/`: the tactics, without MathComp (opam package `rocq-calc`)
  - [`calc.v`](calc/calc.v): the lemmas and the notations of the tactics
  - [`relations.db.elpi`](calc/relations.db.elpi): the signature of the database
    `relations.db`
  - [`add_transitivity.elpi`](calc/add_transitivity.elpi),
    [`add_inclusion.elpi`](calc/add_inclusion.elpi): the commands that register
    relations
  - [`step.elpi`](calc/step.elpi): the tactic `step:`
  - [`context.elpi`](calc/context.elpi),
    [`context_tactic.elpi`](calc/context_tactic.elpi): the rules and the tactic
    `context:`
  - [`context_lib.elpi`](calc/context_lib.elpi): what is needed to write such
    rules and to use the database
  - [`errors.elpi`](calc/errors.elpi): used by the error messages
- `calc_mathcomp/`: support for MathComp's `\big` operators, `map`, `foldl` and
  order on `nat` (opam package `rocq-calc-mathcomp`)
  - [`calc_bigop.v`](calc_mathcomp/calc_bigop.v): the lemmas
  - [`calc_bigop.elpi`](calc_mathcomp/calc_bigop.elpi): the rules for `context:`
    and for the order
- `tests/`: examples ([`test.v`](tests/test.v)) and error messages
  ([`errors.v`](tests/errors.v))

Each directory has its own `_RocqProject`. Without MathComp, use
`From Calc Require Import calc.`

## Building

You need Rocq 9.3 with Rocq-Elpi and MathComp (tested with Rocq 9.3.0, Rocq-Elpi
3.7.0 and MathComp 2.6.0). Stdlib is not needed. Then run:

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

Side goals come first and the main goal comes last. With `by tac`, which can also be
`by []`, the side goals are solved by the `by` of ssreflect, and only the main goal
is left.

### `step:`

| Form | Effect |
| --- | --- |
| `step: (_ R t)` | asks to prove `lhs R t`, then continues with `t` as the left-hand side |
| `step: (_ R t) by tac` | same, proving `lhs R t` with `tac` |

`_` stands for the current left-hand side, which can also be written in full.

```coq
step: (_ = \sum_(0 <= i < n) 3 * (i + 1)).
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
two sides of the relation are not its last arguments, add a rule to
`relation-sides`, as in [`calc_bigop.elpi`](calc_mathcomp/calc_bigop.elpi).

### `context:`

`context: (a) = (b)` replaces `a` by `b` in the left-hand side of the goal. The
terms can mention bound variables, like `i` here, and `a` can contain `_`. There
is one side goal `a = b` per replaced occurrence, with the bound variables and
what is known about them (here `i \in index_iota 0 n`) in the context.

In this table `eq` stands for `(i + 1) = (1 + i)`. Every form can be followed by
`by tac`.

| Form | Where it replaces | Example | New summand |
| --- | --- | --- | --- |
| `context: eq` | everywhere | `context: eq` | `2 * (1 + i) + (1 + i)` |
| `context: [in p] eq` | inside the sub-terms matching `p` | `context: [in (2 * (i + 1))] eq` | `2 * (1 + i) + (i + 1)` |
| `context: [in p] [in q] eq` | inside `q`, itself inside `p` | `context: [in (_ + _)] [in (2 * _)] eq` | `2 * (1 + i) + (i + 1)` |
| `context: [in X in C] eq` | inside the sub-term at the position of `X` in `C` | `context: [in X in (_ + X)] eq` | `2 * (i + 1) + (1 + i)` |
| `context: [in X in C] [in q] eq` | inside `q`, itself inside `X` | `context: [in X in (X + _)] [in (2 * _)] eq` | `2 * (1 + i) + (i + 1)` |
| `context: [in X in C] [in Y in D] eq` | inside `Y`, where `D` is inside `X` | `context: [in X in (X + _)] [in Y in (2 * Y)] eq` | `2 * (1 + i) + (i + 1)` |

For example:

```coq
context: [in X in (_ + X)] (i + 1) = (1 + i).
(* 1: i + 1 = 1 + i
   2: \sum_(0 <= i < n) (2 * (i + 1) + (1 + i)) = m *)

context: (i + 1) = (1 + i) by rw addnC.
(* 1: \sum_(0 <= i < n) (2 * (1 + i) + (1 + i)) = m *)
```

The hypotheses about the bound variable can be named before the colon: first the
one for the range (`i \in l`), then the one for the filter (`P i`). Both names are
optional, and `_` discards the hypothesis. This starts from
`\sum_(0 <= i < n | odd i) i.-1.+1 = m`:

```coq
context range_i odd_i: (i.-1.+1) = i.
(* 1: range_i : i \in index_iota 0 n, odd_i : odd i |- i.-1.+1 = i
   2: \sum_(0 <= i < n | odd i) i = m *)

context _ odd_i: (i.-1.+1) = i by rw prednK // odd_gt0.
```

In place of a name one can use an intro pattern of Rocq, such as `[H1 H2]`, `->` or
`?`, possibly followed by a lemma to apply first, as in `H%lemma`. The patterns of
ssreflect are not supported: for the view `/andP` write `%(elimT andP)`. For
example, if the filter is `(0 < i) && odd i`:

```coq
context _ [i_gt0 _]%(elimT andP): (i.-1.+1) = i by apply: prednK.
```

Under nested operators the names are for the innermost range and filter. The
hypotheses without a name are called `H`, `H0`, ...

Besides `\big` operators, `context:` works under Corelib's `map` (the one of
Stdlib) and, with `calc_bigop`, under MathComp's `map` and `foldl`. If the
elements of the list live in an `eqType`, the side goals have `i \in l` in the
context, as for `\big`. It also works under Stdlib's `fold_left`, but since this
project does not depend on Stdlib you first have to declare it:

```coq
From Stdlib Require Import List.
From elpi Require Import elpi.
From Calc Require Import calc.
Elpi Accumulate relations.db lp:{{
  fold-left-symbol {{:gref List.fold_left}}.
}}.
```

Known limitations:

- Terms and patterns need parentheses, unless they are atomic
  (see [Rocq 9.4](#rocq-94-fewer-parentheses)).
- `context:` does not replace inside `if`, `match` and `let`, nor in a function
  given to an operator without a lemma: these sub-terms are left unchanged. It
  fails if there is nothing else to replace.
- Importing `Calc` disables the Ltac expression `context X [t]`, which becomes a
  syntax error, because of the names in `context X: ..`. The pattern
  `context X [p]` of `match goal` still works. Tactics that need the expression
  have to be defined before the import.

## Rocq 9.4: fewer parentheses

With Rocq 9.3 both sides of the equation given to `context:` need parentheses,
unless they are atomic:

```coq
context: (a + b) = (c + d).
```

Rocq 9.4 lets tactic notations give a precedence level to their arguments, as in
`uconstr60` ([rocq#22329](https://github.com/rocq-prover/rocq/pull/22329)), which
makes this possible:

```coq
context: a + b = c + d.
```

To enable it, replace `uconstr(a)` and `uconstr(b)` by `uconstr60(a)` and
`uconstr60(b)` in the notations at the end of [`calc.v`](calc/calc.v). This does not
work with Rocq 9.3. Existing scripts keep working.

This is level 60, the first one below `=` (level 70) in Rocq's grammar. Terms at
level 70 or more, such as `x <= y`, still need parentheses.
