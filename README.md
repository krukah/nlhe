# nlhe

Implementations on top of [krukah/mccfr](https://github.com/krukah/mccfr), the Lean 4 + Mathlib proof that Monte
Carlo CFR converges to Nash. The theory lives there; what runs lives here.

| Library | What it holds |
|---|---|
| [`Compute`](src/Compute.lean) | Exact vanilla CFR over $\mathbb{Q}$, no Mathlib, run on Kuhn, Leduc and rock-paper-scissors |
| [`Cast`](src/Cast.lean) | `Compute.casts_cfrVanilla`: what `Compute.cfrVanilla` computes, cast to $\mathbb{R}$, is `Extensive.cfrVanilla`, on any game |
| [`Solver`](src/Solver/README.md) | Monte Carlo CFR in floating point over any game, and live solves over a blueprint, no Mathlib |
| [`Nlhe`](src/Nlhe/README.md) | No-Limit Hold'em game logic over Mathlib's models, and `Solver` on it |
| [`Axioms`](src/Axioms.lean) | The axioms of the `Cast` headlines, pinned |

## Build

```bash
lake exe cache get   # Mathlib's compiled files
lake build --wfail   # libraries, linters, axiom check
lake exe kuhn        # exact CFR on Kuhn poker vs. the proved bound
lake exe leduc       # Leduc hold'em
lake exe rps         # weighted rock-paper-scissors (`symmetric` for the plain game)
lake exe solver      # MCCFR, live solves and local best response, checked on Kuhn and Leduc
lake exe holdem      # the same on one NLHE board
lake exe keyspace    # NLHE infoset keyspace
lake exe nlhe-bench  # NLHE evaluator benchmark
```

A change is ready when `lake build --wfail` passes, `lake exe kuhn`, `solver` and `holdem` exit 0, and `lake exe audit`
finds nothing (its arguments are in [CI](.github/workflows/lean_action_ci.yml)). The style linters come from
[krukah/lint](https://github.com/krukah/lint/tree/main/lean) and are all on, except where `linter.waived` in
[lakefile.toml](lakefile.toml) says why not. `mccfr`'s
[CONTRIBUTING.md](https://github.com/krukah/mccfr/blob/master/CONTRIBUTING.md) is the house style. A lemma about CFR in
general belongs in `mccfr`. `lake update mccfr` takes its latest `master`, and `lake update style` the latest linters.

Its rule for files, one definition and its theorems, reads like this for code that runs (`Solver`, `Nlhe/Solve`):

- One `structure`, `inductive` or `class` to a file, which is named for it and holds its instances and the functions
  in its namespace. An alias sits with the type it is made of.
- A function that needs more than its type does has a file of its own, in the folder of what it builds.
- What no other file uses is `private`, and what nothing uses is deleted; `lake exe audit` checks both. A type that only
  its own file should make has a `private` constructor.
- A folder is one idea. Past 150 lines a file is split, and past about ten files a folder.
