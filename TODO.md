# To do

## First, in this order

1. [ ] Error messages: fix the typo "fullfill", and say what went wrong rather than
      "Unable to fullfill the rewrite".
2. [ ] `Elpi add_transitivity leq_trans` fails without a specific error message: say
      why a lemma is not accepted, also in `add_inclusion`.
3. [ ] `context:`: add tests that check the error message when the lemma to go
      under a binder is not available, for example under Stdlib's `fold_left` when
      it is not declared with `fold-left-symbol`. Today the message is the generic
      "Unable to fullfill the rewrite": it should name the operator without a
      lemma.
4. [ ] Do not import `all_ssreflect`, deprecated since MathComp 2.5.0.
5. [ ] `rocq makefile` warns that omitting `--rocq-package` is deprecated: look at
      the new installation scheme.
6. [ ] `calc:`: change the syntax `calc: (P) as H` to `calc H: (P)`.
7. [ ] `calc:`: without a name, `calc: (P)` should leave `P` on the goal, as in
      `P -> goal`, rather than introduce it as `H`.
8. [ ] `by tac` is not the `by` of ssreflect: `by []` is a syntax error, and
      `by rw addnC` fails with "No applicable tactic" because `tac` has to close the
      goal by itself (`by apply: addnC` works).
9. [ ] `context:`: in `[in X in C]`, let `X` be a term containing the one to
      replace, not only exactly that term.
10. [ ] `context:`: patterns `[in p]` containing `_` can fail under a `\sum` with
      the anomaly `Not_found`, for example `[in (2 * _)]`.
11. [ ] `step:` and `context:`: support MathComp's `<=` and `<` on `nat`. Today only
      the relations of Corelib are registered, and one has to write
      `(_ <= t)%coq_nat`.
12. [ ] `context:`: add the syntax `context Hrange Hpred: (a) = (b)` to name the
      hypotheses of the side goals, when the lemma gives one for the range
      (`i \in l`) and one for the filter (`P i`). Both names are optional:
      `context: ..`, `context Hrange: ..` and `context Hrange Hpred: ..` are all
      valid, and `context _ Hpred: ..` names only the second one. This is not
      supported today: the names are generated (`H`, `H0`, ...), and proofs such as
      `gauss` depend on them.

## Tactics

13. [ ] `context:`: `[in X in C] [in q]` and `[in X in C] [in Y in D]` are parsed but
      always fail with `Pattern not found`. Make them work, or remove them.
14. [ ] `context:`: one sub-term it cannot traverse makes it fail, even if the term to
      replace is elsewhere. For example `context: (a + b) = (b + a)` fails on
      `(if c then 1 else 0) + (a + b)` and on `f (fun x => x) + (a + b)`. Leave such
      sub-terms unchanged.
15. [ ] `calc` and `context`: what comes before the `:` can be an intro pattern, not
      only a name, as in `calc [x Hx]: (P)`, `calc ->: (P)` or
      `context Hrange [Hp ->]: (a) = (b)`. Declare it as `simple_intropattern(p)`
      and run `move=> p`: tried with Rocq 9.3, it works. These are the patterns of
      Rocq: `/eqP`, `{}H` and `//` are syntax errors, unless the
      ssreflect plugin is changed (item 24). Once `calc: (P)` leaves `P` on the goal,
      `calc: (P) => [|/eqP Hn]` accepts all the patterns of ssreflect.
16. [ ] `calc:`: add the `by tac` form, as for `step:` and `context:`.
17. [ ] `step:`: when the last goal follows directly from the step, do not leave it
      to the user (see the comment in `calc/step.elpi`).

## Rocq 9.4

18. [ ] Replace the `context:` notations by the ones in the comment at the end of
      `calc/calc.v`, which need fewer parentheses. They have not been tried on 9.4
      since the colon was added.
19. [ ] Add Rocq 9.4 to the CI.

## Cleanup

20. [ ] `tests/test.v`: remove the unused command `say`.
21. [ ] The `uninstall` target of `Makefile.coq` leaves behind the `.elpi` files,
      `elpi.toml` and `META`: remove them in `Makefile.coq.local` (opam is not
      affected).

## Upstream

22. [ ] Rocq-Elpi 3.7.0 on Rocq 9.3: `refine.typecheck` returns each goal twice (this
      project uses `refine` instead).
23. [ ] Rocq 9.4: `uconstr69` in a tactic notation is accepted, but then raises
      `Anomaly "Uncaught exception Failure("unknown level 69")"` if no notation at
      level 69 is loaded.
24. [ ] Rocq, ssreflect plugin (`plugins/ssr/ssrparser.mlg`): let `move=> p` accept a
      variable `p` bound to ssreflect patterns, so that `calc` and `context` can
      take them before the `:`. This should work, for example with `foo /eqP ->`:

      ```coq
      Tactic Notation "foo" ssripats(p) := move=> p.
      ```

      Today `ssripats(p)` parses the patterns, but `move=> p` fails with "Ltac
      variable p is bound to .. of type list which cannot be coerced to an
      introduction pattern". The reason is that `interp_ipat`, on `IPatId id` with
      `id` an Ltac variable, only calls `interp_introid`, which expects a standard
      intro pattern. The change:
      - when the variable is bound to a value of type `ssripat` (a list of
        `ssripatrep`), return this list, which is already interpreted; otherwise
        do as today;
      - one pattern can then become many: splice the result (`List.concat_map`
        rather than `List.map`) in `interp_ipats` and in the branches of
        `IPatCase`, `IPatDispatch` and `IPatInj`;
      - `interp_ipat` is also exported (module `Internal`) with a single pattern
        as result: keep its type, or update its users;
      - add tests for a variable at top level, inside `[..|..]`, and bound to no
        pattern at all.

## Release

25. [ ] Push, and check that the CI passes on GitHub: so far its script was only run
      by hand in the Docker image.
