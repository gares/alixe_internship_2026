# Calculational proofs in Rocq

Tactics to write proofs as chains of (in)equalities, implemented in
[Rocq-Elpi](https://github.com/LPCIC/coq-elpi).

- `step (_ = t)` makes one step of a chain, by transitivity. It also works for
  `<=` and `<` on `nat`; other relations can be registered with
  `Elpi add_transitivity` and `Elpi add_inclusion`.
- `context (a) = (b)` replaces `a` by `b` in the left-hand side of the goal,
  also under binders (`map`, `fold_left`, and `\big` with MathComp).
  `context [in X in (_ + X)] (a) = (b)` only does so in the given sub-term.

Both accept `by tac` to prove the side goals. For example:

```coq
Goal forall a b, (a+b) + (a+b) = (a+b) + (b+a).
Proof.
  intros a b.
  context [in X in (_ + X)] (a+b) = (b+a).
    apply Nat.add_comm.
  done.
Qed.
```

## Files

- `calc_no_math_comp.v`: the tactics, without MathComp
- `calc.v`: support for MathComp's `\big` operators
- `test.v`: examples

## Building

You need Rocq 9.3 with Stdlib, Rocq-Elpi and MathComp (tested with Rocq 9.3.0,
Stdlib 9.2.0, Rocq-Elpi 3.7.0 and MathComp 2.6.0). Then run:

```
make
```

This uses the `rocq` in your `PATH`. To use another opam switch, run
`make SWITCH=name`, or write `SWITCH = name` in `Makefile.local`.

## Rocq 9.4: fewer parentheses

With Rocq 9.3 both sides of the equation given to `context` need parentheses,
unless they are atomic:

```coq
context (a + b) = (c + d).
```

Rocq 9.4 lets tactic notations give a precedence level to their arguments, as in
`uconstr60` ([rocq#22329](https://github.com/rocq-prover/rocq/pull/22329)), which
makes this possible:

```coq
context a + b = c + d.
```

The new notations are in a comment at the end of `calc_no_math_comp.v`. They do
not work with Rocq 9.3. When moving to 9.4, use them to replace the current
`context` notations; existing scripts keep working.

They use level 60, the first one below `=` (level 70) in Rocq's grammar. Terms at
level 70 or more, such as `x <= y`, still need parentheses.
