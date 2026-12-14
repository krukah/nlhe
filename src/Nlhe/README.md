# Nlhe

The No-Limit Hold'em game logic of robopoker's `deuce`, `kicker` and `nlhe/state`, ported to Lean 4.
Each runtime type keeps the engine's machine layout, private to its file, and is known outside it
through a model in Mathlib's terms (`Hand ≃ Finset Card`).

```mermaid
flowchart LR
  Cards["Cards<br/>Rank · Suit · Card · Hand<br/>Hole · Board · Street · Deck"] --> Eval["Evaluation<br/>Ranking · Kickers · Strength"]
  Cards --> Table["Table<br/>Seat · Turn · Game<br/>act · apply · Legal"]
  Betting["Betting<br/>Action · Edge · Size<br/>Grid · Regime"] --> Table
  Eval --> Settle["Settle<br/>Showdown"]
  Settle --> Table
  Table --> Info["Info<br/>Path · Myopic · Public"]
  Table --> Cfr["Cfr<br/>Rules (Game n)<br/>Rules (Node r n)"]
  Info --> Cfr
  Tree["Tree<br/>Rules · Tree · Bush"] --> Cfr
```

## Build

```bash
lake build Nlhe       # the library, its proofs, and the ported unit tests as #guard
lake exe keyspace     # public keys per street, per regime
lake exe nlhe-bench   # native timings of the hot card operations
```

`Nlhe` imports Mathlib but not `Mccfr`, sits outside the default targets, and is not under the
`Style/` linters; it builds with no warnings under Mathlib's linter set. The first `lake exe` of
either executable compiles the imported Mathlib modules to native code, which takes several
minutes once.

## Layouts and models

| Type | Runtime word | Model | Fast twins (`@[csimp]`) |
|---|---|---|---|
| `Rank` | enumeration, one byte `0..13` | `Rank ≃ Fin 13`, `Fintype`, `LinearOrder` | |
| `Suit` | enumeration, one byte `0..4` | `Suit ≃ Fin 4`, `Fintype`, `LinearOrder` | |
| `Card` | private `UInt8`, `4 * rank + suit` | `Card ≃ Fin 52`, `Card ≃ Rank × Suit` | |
| `Hand` | private `UInt64`, bit `Card.index` | `Hand ≃ Finset Card` | `size` = `Finset.card` (byte-table popcount); `min`, `max` = `Finset.min`, `Finset.max` (byte scan, `log2`) |
| `Hole` | private `Hand` of size two | `Hole ≃ {h : Hand // h.size = 2}` | |
| `Permutation` | private `Fin 24`, an index into the 24 suit relabellings | `Permutation ≃* Equiv.Perm Suit`, a `Group` acting on `Hand` by suit shifts | |
| `Observation` | pocket `Hand` and board `Hand` | `MulAction Permutation Observation` | |
| `Isomorphism` | private canonical `Observation` | `Isomorphism ≃ MulAction.orbitRel.Quotient Permutation Observation` | |
| `Strength` | private `UInt32`, `ranking key * 8192 + kicker mask` | `Strength ≃ Ranking × Kickers`, `LinearOrder` by the word | |

Every `Hand` operation has a lemma through `toFinset`: `empty`, `full`, `ofCard`, `union`,
`inter`, `complement`, `remove` (`erase`), `overlaps` (`¬Disjoint`), `subset` (`⊆`), `of`
(`filter` by suit), `ofSuit`, `ofRank`, `count`, `minRank` and `maxRank` (`min`/`max` of the
image under `Card.rank`). `ranks` is the engine's SWAR fold, characterized bit by bit
(`testBit_ranks`). A hand iterates its cards low to high as a `Std.Iterator`, so `for c in hand`
works; `cards` lists them (`mem_cards`, `length_cards`).

The `Fintype` instances on `Hand` and `Hole` are `noncomputable`: they exist for proofs, and a
compiled program would otherwise enumerate 2^52 hands at startup.

## Trusted

No `@[extern]` of our own, no `@[implemented_by]`, no `sorry`, no axioms beyond Lean's three.
The runtime relies on Lean core's own externs, among them `UInt64.log2` (`lean_uint64_log2`, a
shift loop in `lean.h`) behind `Hand.max`.

## Benchmarks

`lake exe nlhe-bench`, 100,000 seven-card hands, Apple silicon, ns per hand. "List" is the
previous `Hand`, which listed its cards to answer every question; the checksums agree.

| Operation | List | Word |
|---|---:|---:|
| `size` | 736 | 7.3 |
| `ranks` | 1,116 | 3.7 |
| `cards` | 727 | 106 |
| `contains` | 5.9 | 3.1 |
| `Strength.of` | 48,429 | 1,233 |

The evaluator's twins, each measured before and after it landed. Lean's `Nat` bit operations
are out-of-line calls, so the twins move the rank masks onto `UInt16` and the nibble counts onto
`UInt64`; every one is proved equal to the definition it replaces.

| Operation | Before | After | Twin |
|---|---:|---:|---|
| `Hand.count` | 8.1 | 3.5 | nibble popcount from one packed word |
| `Evaluator.oak` | 91 | 30 | scan without boxing the skipped rank |
| `Evaluator.highest` | 271 | 36 | `UInt16` walk |
| `Evaluator.run` | 200 | 5.8 | `UInt16` straight mask |
| `Evaluator.eligible` | 55 | 5.2 | `UInt16` pool |
| `Strength.of` | 1,178 | 295 | all of the above |

## Checked against the engine

`lake exe keyspace` walks the abstract tree from the heads-up root the way `Keyspace::walk`
does and counts the street-lookback public keys. Times the buckets (169 / 256 / 256 / 101) it
reproduces the `street` row of the table in `crates/nlhe/README.md` under every regime:

| Regime | Keys: preflop / flop / turn / river | Info sets |
|---|---|---:|
| `pluribus` | 334 / 204 / 204 / 204 | 181,498 |
| `slumbot` | 124 / 180 / 194 / 194 | 136,294 |
| `taper` | 334 / 204 / 32 / 12 | 118,074 |
| `narrow` | 334 / 64 / 64 / 18 | 91,032 |

`Test/` carries the engine's unit tests that do not need a random deal: all nine `Showdown` cases,
and from `game.rs` the root, min-raise, legality, fold, all-in, snap, check-down, three-player
and short-all-in cases.

## What moved where

| robopoker | Lean | Change in type |
|---|---|---|
| `deuce::Card(u8)` | `Card` | Same byte; `Card.from(u8)` takes a `Fin 52`, so it cannot panic |
| `deuce::Hand(u64)` | `Hand` | Same word; a value never has bits above 52 set, so there is no mask to forget |
| `deuce::Hole(Hand)` | `Hole` | Same word, carrying its size: a hole of one card, or three, is not a value |
| `Hand::min_rank`, `max_rank` | `Hand.minRank`, `maxRank` | `Option Rank`, as in the engine |
| `deuce::Board` | `Board` | `Vector Card street.nBoard`: the street is in the type, not inferred from a count |
| `Street::next` (panics) | `Street.next?` | `Option` |
| `Ranking::MAX` sentinel | gone | `Showdown.best : Option Nat`, none before the first tier |
| `Strength: Ord` (derived) | `Strength` | One `UInt32`, ranking key above the kicker mask; the order is the word's |
| `Isomorphism::from` | `Isomorphism.of` | Canonical by the engine's suit sort; proved to pick one representative per orbit |
| `Showdown.payouts` (mutated) | `Showdown.ledger` + `Showdown.rewards` | The showdown can write rewards and nothing else |
| `pokerkit::Chips = i16` | `Chips := Nat` | Only `PnL.won` is an `Int` |
| `kicker::Edge::{Open(Chips), Raise(Odds)}` | `Edge.opening (Fin 4)`, `Edge.raise (Fin 10)` | Slots of `OPENS` and `RAISES`, so an off-menu edge is not a value and `Edge ↔ u8` cannot panic |
| `kicker::Turn::Choice(usize)` | `Turn.choice (Fin n)` | The seat exists |
| `GameN<P>` | `Game n` | `dealer : Fin n`, so the table is never empty |
| `Game::is_allowed` | `Game.Legal` | A decidable proposition; `Game.apply` takes its proof |
| `Game::actionize` (panics on `Draw`) | `Game.actionize` | `Option Action` |
| `Regime::current()` (process global) | `Regime` argument | Passed down |
| `rand::rng()` inside `reveal`, `apply` | `StdGen` argument, or `Game.runout` | Sampling is in the signature; walks that never read cards deal off the top of the deck |
| `mccfr::Rules` | `Rules σ` | `Move : σ → Type`: moves are indexed by the state they are legal in |

## What is proved

No `sorry`; the axioms are Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

| Theorem | Says |
|---|---|
| `Game.terminating` | NLHE terminates: from any state, for any number of seats, every line of legal play is finite |
| `Game.act_before` | Every legal action lowers a six-part rank: streets left, chips behind, seats betting, seats a chipless action can still move, ticks until the street has gone around, ticks until the action reaches a seat that owes |
| `Game.act_total` | Chip conservation: no legal action changes pot plus stacks |
| `Game.Legal.afford` | A legal action never commits more than the actor has behind |
| `Showdown.run_sum` | Zero-sum showdown: rewards total exactly the chips risked, when the largest contribution belongs to a live hand |
| `Showdown.settle_zero_sum`, `Game.settlements_zero_sum` | Net winnings over the table total zero |
| `Showdown.pay_sum` | A split pays one share per winner and each odd chip exactly once |
| `Card.ofIndex_index`, `Card.index_ofIndex` | Cards and `Fin 52` are in bijection |
| `Edge.ofCode?_code`, `Edge.code_injective` | The 5-bit edge code is lossless |
| `Path.unpack_pack`, `Path.pack_injective` | The packed info-set path is lossless: no two paths share a key |
| `Street.nBoard_next`, `Board.advance?_some` | Dealing a street lands on that street's board size |
| `Seat.bet_conserves` | A covered bet moves chips, creating none |
| `Tree.unique` | A state has one full game tree or none |
| `Tree.acc`, `Tree.ofAcc` | A full game tree exists exactly when every line of play ends |
| `Bush.ofTree_eq_grow` | Cutting the full tree at a depth is growing a bush to that depth |
| `Observation.canonical_smul`, `canonical_canonical` | The canonical form ignores suit relabelling and is idempotent |
| `Observation.canonical_eq_iff`, `Isomorphism.equivOrbits` | Two observations share a canonical form exactly when a suit relabelling maps one to the other |
| `Observation.isCanonical_iff` | An observation is canonical exactly when it is its own canonical form; preflop there are 169 (`#guard`) |
| `Strength.equivProd`, `Strength.le_iff` | The word is exactly a ranking and its kickers, and strengths are ordered by the word |
| `Evaluator.oak_eq_oakBits`, `run_eq_runBits`, `highest_eq_highestBits`, `eligible_eq_eligibleBits`, `Hand.count_eq_countBits` | Each bit-level twin equals its definition |
| `Observation.won_eq_wonList`, `projected_eq_projectedList` | Equity as a sum over `powersetCard 2` of the unseen cards, and over river runouts, equals its list fold |
| `Observation.equity_nonneg`, `equity_le_one` | Equity lies in `[0, 1]` |
| `Game.legal_snap` | At a choice with no blind owed, snapping any betting action gives a legal one |
| `Node.terminating` | The bet-grid game terminates: `Terminating (Node r n)` |
| `Game.Sound.act`, `Game.sound_rootWith` | Legal play keeps the seats sound, from the heads-up root under any deal |
| `Game.settlements_zero_sum_of_reachable` | Every hand reached from the root by legal play is zero-sum, unconditionally |

`Showdown.Covered` is necessary, not a convenience: if a folded seat put in more than every
seat still in, the engine leaves the excess unpaid (`Test/Showdown.lean` has the case). It holds
in every hand reachable by legal play (`Table/Covered.lean`): a fold only ever faces a larger
bet, so the seat holding the top stake spent more than the folder and is still in.

`Node.menu` offers a deal only when the deck can supply it. Without that guard a chance node
whose deck ran short left the game unchanged, so `Terminating (Node r n)` was false as coded;
the engine would panic there instead.

## Game trees

`Tree s` has one constructor, a node with a subtree per legal move, and no leaf. A value of
`Tree s` is therefore the whole game below `s`, and it is unique. `Tree.fold` is backward
induction over it.

`Game.tree g : Tree g` is the full NLHE tree below any state: every legal action with its exact
chips, every deal, down to every showdown. It exists because `Game.terminating` does.

`Bush s` adds a `stop` leaf: `Bush.grow depth s` is every line of play `depth` moves deep, the
shape a depth-limited solve walks.

Two games implement `Rules`:

- `Game n`, the pure game: a move is an `Action` with a proof it is legal.
- `Node r n`, the bet-grid game under regime `r`: a move is an `Edge` on the menu.

## Not here yet

- `Edge` as a private `UInt8` and `Path` as a private `UInt64` word, with today's inductive and
  list as their models.
- Zero-sum stated for `Node r n` (its `follow` plays snapped, hence legal, actions).
- Binding `Rules (Node r n)` to `Mccfr`'s game type.
- `Kickers` as a `UInt16`; `Board` as the engine's sequence with a Lehmer index; a proof that
  `HandIterator` lists the `powersetCard`.
- `Game::translate` under the randomized `pokerkit::Translation` policies. `edgify` (snap) is ported.
- `Field` and `Live` (zero-sized heads-up), the `Initiative` / `Gist` / `Verbatim` lookbacks, `Witness`, `Arrangement`.
- The abstraction buckets (`Abstraction`): the secret half of the info set. `Observation`,
  `Isomorphism` and equity are here.
- `Odds.chips` is the exact floor; the engine's `f32` product agrees on every size in `RAISES`.
  Raise snapping breaks ties toward the earlier grid slot, as `min_by_key` does.
