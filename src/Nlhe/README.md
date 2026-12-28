# Nlhe

robopoker's No-Limit Hold'em (`deuce`, `kicker`, `nlhe/state`) in Lean 4. Each runtime type keeps the engine's
machine layout, private to its file, and is known outside it through a model in Mathlib's terms
(`Hand ≃ Finset Card`).

```mermaid
flowchart LR
  Cards["Cards<br/>Rank · Suit · Card · Hand<br/>Hole · Board · Street · Deck"] --> Eval["Evaluation<br/>Ranking · Kickers · Strength"]
  Cards --> Table["Table<br/>Seat · Turn · Game<br/>act · apply · Legal"]
  Betting["Betting<br/>Action · Edge · Size<br/>Grid · Regime"] --> Table
  Eval --> Settle["Settle<br/>Showdown"]
  Settle --> Table
  Table --> Info["Info<br/>Path · Live · Field · Hindsight<br/>Public · Abstraction · Info"]
  Translate["Translate<br/>Lattice · Translation"] --> Table
  Table --> History["History<br/>Arrangement · Recall<br/>Witness · Perfect"]
  Table --> Cfr["Cfr<br/>Rules (Game n)<br/>Rules (Node r n)<br/>Node.extensive"]
  Info --> Cfr
  Tree["Tree<br/>Rules · Tree · Bush"] --> Cfr
  Mccfr["Mccfr<br/>Game · Zerosum"] --> Cfr
  Cfr --> Solve["Solve<br/>holdem · Story<br/>Spot · respond"]
  History --> Solve
  Solver["Solver"] --> Solve
```

```bash
lake build Nlhe       # the library, its proofs, and the engine's unit tests as #guard
lake exe holdem       # live solves, rollouts and responses on one board, checked
lake exe keyspace     # public keys per street, per regime
lake exe nlhe-bench   # native timings of the hot card operations
```

No `sorry`, no `@[extern]` or `@[implemented_by]` of our own, no axioms beyond Lean's three.

## Layouts and models

| Type | Runtime word | Model |
|---|---|---|
| `Rank`, `Suit` | one byte | `Rank ≃ Fin 13`, `Suit ≃ Fin 4` |
| `Card` | `UInt8`, `4 * rank + suit` | `Card ≃ Fin 52`, `Card ≃ Rank × Suit` |
| `Hand` | `UInt64`, bit per card | `Hand ≃ Finset Card` |
| `Hole` | `Hand` of size two | `Hole ≃ {h : Hand // h.size = 2}` |
| `Permutation` | `Fin 24` | `Permutation ≃* Equiv.Perm Suit`, acting on hands |
| `HandIterator` | two `UInt64`s, Gosper's hack | every `n`-card hand clear of the mask, once: `powersetCard n` |
| `Observation` | `Hole` and board `Hand` | hole and board of a street's size, apart |
| `Isomorphism` | canonical `Observation` | `MulAction.orbitRel.Quotient Permutation Observation` |
| `Strength` | `UInt32`, ranking key above kicker mask | `Strength ≃ Ranking × Kickers`, ordered by the word |
| `Lehmer` | `UInt8` below `120` | the order of up to five distinct cards |
| `HandSeq`, `Board` | `Hand` and `Lehmer` | `{l : List Card // l.Nodup ∧ …}` |
| `Edge` | `UInt8` code `1..19` | `Edge ≃ Edge.Shape`, 19 shapes |
| `Path w` | `Vector UInt64 w`, twelve 5-bit edges a word | `{l : List Edge // l.length ≤ 12 * w}` |
| `Abstraction` | `UInt16`, street and bucket | `Σ s : Street, Fin s.nAbstractions` |
| `Arrangement` | `Observation` and board `Lehmer` | `{x : Hole × Board // apart}` |

Every `Hand` operation has a lemma through `toFinset`. Fast twins (`@[csimp]`) replace `size`, `min`, `max`,
`count` and the evaluator's scans, each proved equal to its definition. A type keeps an order exactly when it holds
a `Lehmer`.

## Solving

[`Solve`](Solve) is hold'em as [`Solver`](../Solver/README.md) sees it. `holdem r rivals` is the game on a bet grid,
`gridded` how a blueprint keys it, `flagship` the blueprint's own solve. A hand really played is read once, as a
`Story`: `Spot.enter` solves its last decision from the start of the street, and `respond` answers a blueprint
there. Both take the real bets, on the grid or off it.

```lean
let story := Story.ofWitness .pluribus .snap witness
let live := Spot.enter blueprint (.byHand _) story hero
live.solve 1024 hole     -- each edge's policy, value and regret
respond blueprint .snap story hero
```

## robopoker and Lean

| robopoker | Lean | Difference |
|---|---|---|
| `deuce::Card(u8)` | `Card` | `Card.from(u8)` takes a `Fin 52`, so it cannot panic |
| `deuce::Hand(u64)` | `Hand` | no bits above 52, so no mask to forget |
| `deuce::Hole(Hand)` | `Hole` | carries its size |
| `deuce::Board` | `Board` | the street is in the type |
| `Street::next` (panics) | `Street.next?` | `Option` |
| `Ranking::MAX` sentinel | `Showdown.best : Option Nat` | no sentinel |
| `Isomorphism::from` | `Isomorphism.of` | proved one representative per orbit |
| `Showdown.payouts` (mutated) | `Showdown.ledger`, `rewards` | writes rewards only |
| `pokerkit::Chips = i16` | `Chips := Nat` | only `PnL.won` is an `Int` |
| `Edge::{Open(Chips), Raise(Odds)}` | `Edge.opening (Fin 4)`, `raise (Fin 10)` | an off-menu edge is not a value |
| `Turn::Choice(usize)`, `GameN<P>` | `Turn.choice (Fin n)`, `Game n` | seats exist; the table is never empty |
| `Game::is_allowed` | `Game.Legal` | decidable; `Game.apply` takes its proof |
| `Game::actionize` (panics) | `Game.actionize` | `Option Action` |
| `Regime::current()`, `rand::rng()` | arguments | no globals; sampling is in the signature |
| `Game::{size, approximate, retold, reply}` | [`Table/Read.lean`](Table/Read.lean) | the translation and its draw are arguments |
| `mccfr::Rules` | `Rules σ` | moves indexed by the state they are legal in |

Discrepancies:

- A deal repeating a board card: the engine loses a card; `Board.advance?` refuses it, and legal play never deals one
  (`Game.overlaps_board`).
- A fold that put in more than every live seat: the engine leaves the excess unpaid. `Showdown.Covered` rules it out,
  and holds in every reachable hand (`Table/Covered.lean`).
- `Node.menu` offers a deal only when the deck can supply it; the engine panics on a short deck.
- `Recall::history` panics on an off-grid raise under `exact`; `Recall.history` counts its canonical edge.
- `Lattice::from_iter` panics on an empty or repeated anchor; `Lattice.ofList?` returns `none`.
- `Arrangement` forgets the order of the hole cards; `Arrangement.ofList?` refuses what `observation()` panics on.
- `Translation.resolve` takes the uniform draw `harmonic` would make. `Odds.chips` is the exact floor; the engine's
  `f32` product agrees on every size in `RAISES`.

## Benchmarks

Apple silicon, ns per hand, the same LCG hands; the engine as a `--release` crate on `deuce`.

| | Engine | Lean |
|---|---:|---:|
| `Strength::from(hand)` / `Strength.of?` | 30–37 | 51 |
| `observation.equity()` / `won`, per hand of 2,000 | 19–21 µs | 36 µs |

Both give mean equity 0.278. The gap is mostly `flushSuit`'s four suit counts: `popcnt` there, byte lookups here.

`lake exe keyspace` walks the heads-up tree as `Keyspace::walk` does; times the buckets (169 / 256 / 256 / 101) it
matches the `street` row of robopoker's `crates/nlhe/README.md`:

| Regime | Keys: preflop / flop / turn / river | Info sets |
|---|---|---:|
| `pluribus` | 334 / 204 / 204 / 204 | 181,498 |
| `slumbot` | 124 / 180 / 194 / 194 | 136,294 |
| `taper` | 334 / 204 / 32 / 12 | 118,074 |
| `narrow` | 334 / 64 / 64 / 18 | 91,032 |

## Proved

| Theorem | Says |
|---|---|
| `Game.terminating`, `Node.terminating` | every line of legal play is finite, in the full game and the bet-grid game |
| `Game.act_total`, `Seat.bet_conserves` | no legal action creates or destroys chips |
| `Game.Legal.afford` | no legal action commits more than the actor has behind |
| `Showdown.run_sum`, `pay_sum` | rewards total the chips risked; each odd chip is paid once |
| `Game.settlements_zero_sum_of_reachable` | every reachable hand is zero-sum |
| `Node.zerosum_extensive` | the bet-grid game, as `Mccfr`'s `Game`, is `Game.Zerosum` |
| `Game.legal_snap` | snapping a betting action gives a legal one |
| `Game.apart_of_reachable` | no reachable hand has a hole card on the board |
| `Observation.canonical_eq_iff`, `Isomorphism.equivOrbits` | canonical forms are exactly suit-relabelling orbits; 169 preflop |
| `Strength.equivProd`, `Strength.le_iff` | the word is a ranking and its kickers, ordered by the word |
| `HandIterator.image_toList_of`, `nodup_toList_of` | Gosper's iterator yields each `n`-card hand once |
| `Observation.won_eq_wonFold`, `equity_nonneg`, `equity_le_one` | the iterator's equity is the sum over holes, in `[0, 1]` |
| `Path.unpack_pack`, `Edge.equivShape`, `Hindsight.unpack_words` | edge codes, paths and lookback keys are lossless |
| `Lehmer.orders` | the orders of a hand are its arrangements |
| `Witness.dealOthers` | ten seats never exhaust the deck |
| `Lattice.abs_snap_le`, `Translation.resolve_snap` | snap is nearest; only `exact` leaves the grid |
| `Tree.unique`, `Tree.acc`, `Bush.ofTree_eq_grow` | the full tree below a state is unique, exists when play ends, and cuts to a bush |
