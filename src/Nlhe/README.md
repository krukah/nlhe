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
  Table --> Info["Info<br/>Path · Live · Field · Hindsight<br/>Public · Abstraction · Info"]
  Translate["Translate<br/>Lattice · Translation"] --> Table
  Table --> History["History<br/>Arrangement · Recall<br/>Witness · Perfect"]
  Table --> Cfr["Cfr<br/>Rules (Game n)<br/>Rules (Node r n)<br/>Node.extensive"]
  Info --> Cfr
  Tree["Tree<br/>Rules · Tree · Bush"] --> Cfr
  Mccfr["Mccfr<br/>Game · Zerosum"] --> Cfr
```

## Build

```bash
lake build Nlhe       # the library, its proofs, and the ported unit tests as #guard
lake exe keyspace     # public keys per street, per regime
lake exe nlhe-bench   # native timings of the hot card operations
```

`Nlhe` imports Mathlib, and `Mccfr` only in `Cfr/Gridded/Extensive.lean`, the bridge to its game
type. It sits outside the default targets with the `Style/` linters switched off in its
`leanOptions`, and builds with no warnings under Mathlib's linter set. The first `lake exe` of
either executable compiles the imported Mathlib modules to native code, which takes several
minutes once.

## Layouts and models

| Type | Runtime word | Model | Fast twins (`@[csimp]`) |
|---|---|---|---|
| `Rank` | enumeration, one byte `0..13` | `Rank ≃ Fin 13`, `Fintype`, `LinearOrder` | |
| `Suit` | enumeration, one byte `0..4` | `Suit ≃ Fin 4`, `Fintype`, `LinearOrder` | |
| `Card` | private `UInt8`, `4 * rank + suit` | `Card ≃ Fin 52`, `Card ≃ Rank × Suit` | |
| `Hand` | private `UInt64`, bit `Card.index` | `Hand ≃ Finset Card` | `size` = `Finset.card` (byte-table popcount); `min`, `max` = `Finset.min`, `Finset.max` (byte scan, `log2`) |
| `Hole` | private `Hand` of size two | `Hole ≃ {h : Hand // h.size = 2}`, `MulAction Permutation Hole` | |
| `Permutation` | private `Fin 24`, an index into the 24 suit relabellings | `Permutation ≃* Equiv.Perm Suit`, a `Group` acting on `Hand` by suit shifts | |
| `HandIterator` | private next word and mask, two `UInt64`s; Gosper's hack steps the word | `mem_toList_of`, `nodup_toList_of`: exactly the `n`-card hands clear of the mask, each once; `image_toList_of`: as sets, `powersetCard n` of the unmasked cards | |
| `Observation` | pocket `Hole` and board `Hand` | `Observation ≃ {x : Hole × Hand // a street's size, apart}`, `MulAction Permutation Observation` | |
| `Isomorphism` | private canonical `Observation` | `Isomorphism ≃ MulAction.orbitRel.Quotient Permutation Observation` | |
| `Strength` | private `UInt32`, `ranking key * 8192 + kicker mask` | `Strength ≃ Ranking × Kickers`, `LinearOrder` by the word | |
| `Kickers` | private `UInt16` below `2^13`, bit per rank | `Kickers ≃ Fin 8192` | |
| `Lehmer` | private `UInt8` below `120`, the Lehmer code of a deal order | `arrange_of`: a sequence of up to five distinct cards is its hand arranged by its code | |
| `HandSeq` | private `Hand` word and `Lehmer` byte below the size factorial | `HandSeq ≃ Σ h : {h // h.size ≤ 5}, Lehmer.Order h.size`, `HandSeq ≃ {l : List Card // l.Nodup ∧ l.length ≤ 5}` | |
| `Board` | private `HandSeq` of a street's size, as the engine's `Board(HandSeq)` | `Board ≃ Σ h : {h // a street's size}, Lehmer.Order h.size`, `Board ≃ {l : List Card // l.Nodup ∧ a street shows l.length}` | `street` from the word's popcount |
| `Edge` | private `UInt8` code `1..19` | `Edge ≃ Edge.Shape`, an inductive of 19 shapes | predicates on the byte |
| `Path w` | private `Vector UInt64 w`, twelve 5-bit edges a word | `Path w ≃ {l : List Edge // l.length ≤ 12 * w}` | |
| `Live` | private `UInt16`, bit per seat | `Live.toFinset`, injective | |
| `Field n` | `Option (Live × Fin n)`, empty heads-up | `Field n ≃ Live × Fin n` above heads-up | |
| `Abstraction` | private `UInt16`, street in the high byte, bucket in the low | `Abstraction ≃ Σ s : Street, Fin s.nAbstractions`; `index : Fin street.nAbstractions` | |
| `Arrangement` | private `Observation` and `Lehmer` order of its board, as the engine's `ObservationSeq` | `Arrangement ≃ Σ o : Observation, Lehmer.Order o.board.size`, `Arrangement ≃ {x : Hole × Board // apart}` | |

Every `Hand` operation has a lemma through `toFinset`: `empty`, `full`, `ofCard`, `union`,
`inter`, `complement`, `remove` (`erase`), `overlaps` (`¬Disjoint`), `subset` (`⊆`), `of`
(`filter` by suit), `ofSuit`, `ofRank`, `count`, `minRank` and `maxRank` (`min`/`max` of the
image under `Card.rank`). `ranks` is the engine's SWAR fold, characterized bit by bit
(`testBit_ranks`). A hand iterates its cards low to high as a `Std.Iterator`, so `for c in hand`
works; `cards` lists them (`mem_cards`, `length_cards`).

### Types that say what they hold

Where the engine passes a weaker type and asserts the rest, the port uses the type that holds
it: a pocket is a `Hole`, settlements are a `Vector Settlement n` (`payoff` indexes totally), a
hero and a raiser are `Fin n` (with `Option` where the engine writes a sentinel), a bucket index is
a `Fin`, `Strength.of` takes a proof the hand holds a card (`Strength.ofHole` for a hole and a
board), `Board.upto` and `Permutation.comp` are total. The engine's `Arrangement` is seven optional
cards whose hole order is presentation only; here it is an `Observation` and the board's order,
so its `observation` and `street` never fail and `justify` is total (`street_justify`). Hole cards
show low to high. `Game.arrangement` is total given `Game.Apart`, which every reachable hand has.
A `Witness` sits at a table of at most `maxSeats`, ten, so its deal of the other holes never runs
out (`dealOthers`, `Arrangement.le_size_deck`).

### Order is a `Lehmer`

A type keeps an order exactly when it holds a `Lehmer`. `Hand`, `Hole` and `Observation` hold
none and are sets; `HandSeq`, `Board` and `Arrangement` hold one beside the set they order, and
each is equivalent to a sigma type of that set and a `Lehmer.Order` of its size, the codes below
`size!`. `Lehmer.orders` closes the loop: for a hand of at most five cards, its orders are exactly
its arrangements, `Lehmer.Order h.size ≃ {l : List Card // l.Perm h.cards}` (`code_pick`,
`perm_pick`). Forgetting the order is the first projection: `toHand`, `observation`.

The `Fintype` instances on `Hand` and `Hole` are `noncomputable`: they exist for proofs, and a
compiled program would otherwise enumerate 2^52 hands at startup.

## Trusted

No `@[extern]` of our own, no `@[implemented_by]`, no `sorry`, no axioms beyond Lean's three.
An `@[extern c inline "__builtin_popcountll(#1)"]` compiles to one instruction, but the
interpreter has no native symbol for it, so every `#guard` that reaches it fails; it would take
`precompileModules`, and with it Mathlib's, to run them. The popcounts stay table lookups.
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
| `Evaluator.kickers` | | 40 | `Kickers` as a `UInt16` (`Strength.of` 262 after) |
| `Rank.ofMask?` | 20 | 16 | `UInt16.log2` of the masked word |
| `Evaluator.oak` | 28 | 19 | top bit of `Hand.atLeast`, the ranks held `n` times, from one bitwise pass |
| `Evaluator.ranking?` | 201 | 84 | both of the above (`Strength.of` 228 → 116, `won` 232 → 120 µs) |
| `Strength.of` | 116 | 73 | the key on words, no `Ranking` or option built (`won` 120 → 79 µs) |
| `Observation.won` | 79 µs | 45 µs | one `Iter.fold` over `HandIterator`, no list or `Hole` per opponent |
| `Observation.projected` | 16.4 ms | 1.5 ms | a `Task.spawn` per runout, 18 cores; `Task.get ∘ Task.spawn` is the identity |
| `Evaluator.highest` | 36 | 5 | a 32,768-entry table built at startup by `Array.ofFn` from the walk (`Strength.of` 71 → 51, `won` 45 → 36 µs) |

Against the engine itself: a scratch crate on `deuce` by path, `--release`, the same LCG hands, the
lowest two cards as the pocket. Same machine, ns per hand:

| | Engine | Here |
|---|---:|---:|
| `Strength::from(hand)` / `Strength.of?` | 30–37 | 51 |
| `observation.equity()` / `won`, per hand of 2,000 | 19–21 µs | 36 µs |

The two agree on the mean equity (0.278). Most of what is left is the four per-suit counts
behind `flushSuit`, about 20 ns: the engine has `popcnt`, here seven byte lookups a count.

`moreLeancArgs = ["-mcpu=native"]` on `Nlhe` changed nothing measurable (Lean already compiles
its C at `-O3`), so the lakefile keeps its defaults.

`lake exe keyspace`, wall time for all four regimes, best of three:

| Change | Before | After |
|---|---:|---:|
| `Edge` as its byte | 1.58 s | 1.58 s |
| `Path` as packed words | 1.58 s | 1.66 s |
| UInt64 twins for `pack` / `unpack` | 1.66 s | 1.66 s (dropped: no gain) |
| `Field` and lookbacks, `Nat` key | 1.66 s | 1.85 s |
| `List UInt64` keys | 1.85 s | 1.60 s |
| `Board` as `Hand` + `Lehmer`, street by `List.find?` | 1.60 s | 2.12 s |
| `Street.ofBoard?` as a `match` | 2.12 s | 1.94 s |
| Tighter types (`Hole` pocket, `Fin` seats, total `Strength.of`) | 1.94 s | 2.03 s |

The last two rows are the cost of the engine's layout: the old board stored its street, the
engine's reads it off a popcount at every query.

Equity over holes, `lake exe nlhe-bench`, 2,000 river observations: `won` walked the length-two
sublists of the unseen cards and read each back as a `Hole` at 243 µs an observation; walking
`Observation.villainList` through `HandIterator` takes 235–240 µs, same checksum.
`projected` on 200 turn and flop observations: 89–91 ms an observation over sublists of the unseen
cards (whose count also built the runout `Finset`), 87 ms through `HandIterator` with the count as
`choose`, same checksum. Nearly all of it is `won` once per runout.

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
| `HandIterator.image_toList_of`, `mem_toList_of`, `nodup_toList_of` | The engine's Gosper iterator yields every `n`-card hand clear of its mask exactly once, in increasing word order: its image is `powersetCard n` of the unmasked cards |
| `Observation.card_villains`, `toFinset_villainList` | The holes an opponent could hold number `C(52 - seen, 2)`, and the iterator walks exactly them |
| `Observation.won_eq_wonFold`, `projected_eq_projectedList` | Equity as a sum over `Finset Hole` of the opponent's holes equals the iterator's fold; over river runouts, a sum over `powersetCard` equals the iterator's fold (`HandIterator.sum_toList_of`), with the empty runout of a full board apart |
| `Observation.equity_nonneg`, `equity_le_one` | Equity lies in `[0, 1]` |
| `Game.legal_snap` | At a choice with no blind owed, snapping any betting action gives a legal one |
| `Node.terminating` | The bet-grid game terminates: `Terminating (Node r n)` |
| `Game.Sound.act`, `Game.sound_rootWith` | Legal play keeps the seats sound, from the heads-up root under any deal |
| `Game.settlements_zero_sum_of_reachable` | Every hand reached from the root by legal play is zero-sum, unconditionally |
| `Node.zero_sum`, `Node.follow_legal` | Every node of the bet-grid game reached from the root plays legal actions, so is zero-sum |
| `Node.zerosum_extensive` | The bet-grid game folded into `Mccfr`'s `Game` over `Decision` infosets is `Game.Zerosum` |
| `Lehmer.pick_code`, `Lehmer.arrange_of`, `Hand.cards_sorted` | A deal order survives its Lehmer code, for any number of distinct cards |
| `Lehmer.code_pick`, `Lehmer.perm_pick`, `Lehmer.orders` | Every code below `k!` is an order of `k` cards, and the orders of a hand are its arrangements |
| `Game.cards_act`, `Game.Apart.reachable`, `Game.apart_of_reachable`, `Node.apart` | No action changes a hole; no reachable hand has a hole card on the board |
| `Deck.size_lowestHole`, `Arrangement.le_size_deck`, `Witness.dealOthers` | Ten seats never exhaust the deck a witness deals from |
| `Board.advance?_some`, `Game.overlaps_board` | A legal deal is fresh and lands on the next street |
| `Edge.equivShape`, `Path.equivList`, `Path.unpack_wordOf` | The byte and the packed words lose nothing |
| `Hindsight.unpack_words` (each lookback) | Every lookback's key words decode back to it |
| `Abstraction.equivSigma`, `ofUInt16?_toUInt16`, `quantize_floatize` | Buckets are a street and an index; the `u16` and the equity grid round-trip |
| `Lattice.abs_snap_le`, `abs_exact_le`, `pharmonic_mem_Icc` | Snap is nearest; exact is within 5%; the pseudo-harmonic chance is a probability |
| `Translation.resolve_snap` | Only `exact` ever leaves the grid |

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

## Discrepancies with the engine

- A deal that repeats a card already on the board: the engine unions it into the hand and loses a
  card; `Board.advance?` refuses it. Legal play never deals one (`Game.overlaps_board`).
- `Recall::history` panics on an off-grid raise under `exact`; `Recall.history` counts it as its
  canonical edge, as `typed_history` already does for the depth that follows.
- `Lattice::from_iter` panics on an empty or repeated anchor; `Lattice.ofList?` returns `none`, and
  `Size.translate` reads that as the engine's empty cell, the pot. `Game.translate` never reaches it.
- `Arrangement` forgets the order of the two hole cards (the engine shuffles it for display);
  `Arrangement.ofList?` refuses what the engine's `observation()` would panic on.
- Randomness is an argument: `Translation.resolve` takes the uniform draw `harmonic` would make.

## Not here yet

- An imperfect-information binding: `Node.extensive` uses whole nodes as infosets. Keying them by
  `Info` (public key and `Abstraction`) and proving `Game.Recalls` and `Bounded` would let
  `Extensive.isNash_average` apply.
- `Witness`'s presentation layer: `tree_nodes`, `cursor`, `Display`, and the random constructors
  (`wander`, `Arrangement::permute`, `shuffle`, `permute_within`).
- A SWAR popcount twin for `Board.street`, to win back the keyspace time above.
- `Odds.chips` is the exact floor; the engine's `f32` product agrees on every size in `RAISES`.
  Raise snapping breaks ties toward the earlier grid slot, as `min_by_key` does.
