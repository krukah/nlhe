# Nlhe

The No-Limit Hold'em game logic of robopoker's `deuce`, `kicker` and `nlhe/state`, ported to Lean 4. No dependencies beyond Lean core.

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
```

`Nlhe` imports neither Mathlib nor `Mccfr`, sits outside the default targets, and is not under
the `Style/` linters.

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
| `deuce::Card(u8)` | `Card` | A rank and a suit; `Card.index : Fin 52` is proved a bijection |
| `deuce::Hand(u64)` | `Hand` over `BitVec 52` | The width is the deck, so there is no mask to forget |
| `deuce::Hole` | `Hole` | Two cards with `lo.index < hi.index`: one card, or the same card twice, is not a value |
| `deuce::Board` | `Board` | `Vector Card street.nBoard`: the street is in the type, not inferred from a count |
| `Street::next` (panics) | `Street.next?` | `Option` |
| `Ranking::MAX` sentinel | gone | `Showdown.best : Option Nat`, none before the first tier |
| `Strength: Ord` (derived) | `Strength.key : Nat` | One order-preserving number; kickers are a `BitVec 13` |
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

`Showdown.Covered` is necessary, not a convenience: if a folded seat put in more than every
seat still in, the engine leaves the excess unpaid (`Test/Showdown.lean` has the case). It holds
in every hand the engine can reach, since a fold only ever faces a larger bet; that invariant is
not proved here.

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

- `Terminating (Node r n)`, the bet-grid game. It follows from `Game.terminating` once `Game.snap`
  is proved to return a legal action.
- That reachable hands are `Covered`, which would make zero-sum unconditional from the root.
- `Game::translate` under the randomized `pokerkit::Translation` policies. `edgify` (snap) is ported.
- `Field` and `Live` (zero-sized heads-up), the `Initiative` / `Gist` / `Verbatim` lookbacks, `Witness`, `Arrangement`.
- Suit isomorphism and the abstraction buckets (`Observation`, `Isomorphism`, `Abstraction`): the
  secret half of the info set.
- `Odds.chips` is the exact floor; the engine's `f32` product agrees on every size in `RAISES`.
  Raise snapping breaks ties toward the earlier grid slot, as `min_by_key` does.
