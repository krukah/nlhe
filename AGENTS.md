# AGENTS.md

Implementations over [krukah/mccfr](https://github.com/krukah/mccfr): `Compute` runs exact CFR over `ℚ`, `Cast`
proves it is the library's CFR, `Nlhe` is No-Limit Hold'em. The theory stays in `mccfr`; a lemma about CFR in
general belongs there, not here.

**Done** means `lake build --wfail` passes and `lake exe kuhn` exits 0. The `Style/` linters come from `mccfr`; its
[AGENTS.md](https://github.com/krukah/mccfr/blob/master/AGENTS.md) is the house style, and holds here.

To move to a newer `mccfr`, set `rev` in `lakefile.toml` and run `lake update mccfr`.
