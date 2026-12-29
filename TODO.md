# To do

`step:` and `context:`, in the items below, are now both called `calc` (item 24).

## First, in this order

1. [x] Error messages: fix the typo "fullfill", and say what went wrong rather than
      "Unable to fullfill the rewrite".
2. [x] `Elpi add_transitivity leq_trans` fails without a specific error message: say
      why a lemma is not accepted, also in `add_inclusion`.
3. [x] `context:`: add tests that check the error message when the lemma to go
      under a binder is not available, for example under Stdlib's `fold_left` when
      it is not declared with `fold-left-symbol`. Today the message is the generic
      "Unable to fullfill the rewrite": it should name the operator without a
      lemma.
4. [x] Do not import `all_ssreflect`, deprecated since MathComp 2.5.0.
5. [x] `rocq makefile` warns that omitting `--rocq-package` is deprecated: look at
      the new installation scheme.
6. [x] Remove `calc:` and use the `have` of ssreflect instead, in the README and in
      the tests: `calc:` is only `assert`, while `have` needs no parentheses and
      accepts `by tac` and all the intro patterns.
7. [x] `by tac` is not the `by` of ssreflect: `by []` is a syntax error, and
      `by rw addnC` fails with "No applicable tactic" because `tac` has to close the
      goal by itself (`by apply: addnC` works).
8. [x] `context:`: in `[in X in C]`, let `X` be a term containing the one to
      replace, not only exactly that term.
9. [x] `context:`: patterns `[in p]` containing `_` can fail under a `\sum` with
      the anomaly `Not_found`, for example `[in (2 * _)]`.
10. [x] `step:` and `context:`: support MathComp's `<=` and `<` on `nat`. Today only
      the relations of Corelib are registered, and one has to write
      `(_ <= t)%coq_nat`.
11. [x] `context:`: add the syntax `context Hrange Hpred: (a) = (b)` to name the
      hypotheses of the side goals, when the lemma gives one for the range
      (`i \in l`) and one for the filter (`P i`). Both names are optional:
      `context: ..`, `context Hrange: ..` and `context Hrange Hpred: ..` are all
      valid, and `context _ Hpred: ..` names only the second one. This is not
      supported today: the names are generated (`H`, `H0`, ...), and proofs such as
      `gauss` depend on them.

## Tactics

12. [x] `context:`: `[in X in C] [in q]` and `[in X in C] [in Y in D]` are parsed but
      always fail with `cannot find ..`. Make them work, or remove them.
13. [x] `context:`: one sub-term it cannot traverse makes it fail, even if the term to
      replace is elsewhere. For example `context: (a + b) = (b + a)` fails on
      `(if c then 1 else 0) + (a + b)` and on `f (fun x => x) + (a + b)`. Leave such
      sub-terms unchanged.
14. [x] `context:`: the names before the `:` (item 11) can be intro patterns, as in
      `context Hrange [Hp ->]: (a) = (b)`. They are declared as
      `simple_intropattern_list(ps)` and run by `intros ps`, since `move=>` does not
      accept a list. These are the patterns of Rocq: `/eqP`, `{}H` and `//` are
      syntax errors, unless the ssreflect plugin is changed (item 22). Removed by item
      24: only names are accepted, since variables are matched by name.
15. [x] `step:`: when the last goal follows directly from the step, do not leave it
      to the user (see the comment in `calc/step.elpi`).

## Rocq 9.4

16. [ ] Use `uconstr200` in the `calc` notations, as explained in the comment at the end
      of `calc/calc.v`: fewer parentheses are needed. It has not been tried on 9.4.
17. [ ] Add Rocq 9.4 to the CI.

## Cleanup

18. [ ] `tests/test.v`: remove the unused command `say`.
19. [ ] The `uninstall` target of `Makefile.coq` leaves behind the `.elpi` files,
      `elpi.toml` and `META`: remove them in `Makefile.coq.local` (opam is not
      affected).

## Upstream

20. [ ] Rocq-Elpi 3.7.0 and 3.8.0: `refine.typecheck` returns each goal twice. This
      project uses `refine` instead. Reported as
      [coq-elpi#1174](https://github.com/LPCIC/coq-elpi/issues/1174).
21. [ ] Rocq 9.4: `uconstr69` in a tactic notation is accepted, but then raises
      `Anomaly "Uncaught exception Failure("unknown level 69")"` if no notation at
      level 69 is loaded.
22. [x] Rocq, ssreflect plugin: let `move=> p` accept a variable `p` bound to ssreflect
      patterns, to have them before the colon. Dropped: since item 24 only names are
      accepted there.

## Release

23. [ ] Push, and check that the CI passes on GitHub: so far its script was only run
      by hand in the Docker image.

## Syntax

24. [x] A single tactic `calc` in place of `step:` and `context:`. `calc: (_ = t)` is a
      transitivity step and `calc [in p] i Hr Hf: _ (a) = (b)` a rewrite step, where
      the bound variables, matched by name, are followed by the names of their hypotheses.
      The ones without a name are left in the goal.
