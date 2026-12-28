# Solver

robopoker's `mccfr` in Lean 4, to run: Monte Carlo CFR in `Float`, and the live solves over what it trains. What it
is worth in theory is [krukah/mccfr](https://github.com/krukah/mccfr)'s business; nothing here is proved, and `lake
exe solver` checks it against equilibria that are known.

A live solve is not another algorithm. Each feature is a `Game` made from a `Game`, with the `Source` that a solve
reads of it, so they stack, and `Trainer` solves the lot.

```mermaid
flowchart LR
  Game["Game<br/>Encoding"] --> Trainer["Trainer<br/>Tree · Lesson · Ledger"]
  Trainer --> Profile["Profile<br/>the blueprint"]
  Profile --> Source["Source<br/>blueprint · price"]
  Source -- "Source.nest" --> Nest["the bets really made"]
  Nest -- "Source.exact" --> Exact["exact hands"]
  Exact -- "Depth.game" --> Depth["picks at the horizon"]
  Depth --> Subgame["Subgame<br/>hands dealt by reach"]
  Subgame --> Trainer
  Nest --> Response["Response"]
```

| Folder | What it holds |
|---|---|
| [`Game`](Game) | `Node`, `Game`, `Menu`, `Encoding`: who moves, and what each seat sees. `Seed`, `Row` and `Policy` are its numbers |
| [`Profile`](Profile) | what is known of every decision, and `Source`, what a solve reads of a blueprint |
| [`Tree`](Tree) | a game grown under a `Sampling`, what it teaches (`lessons`), and exploitability on a whole one |
| [`Train`](Train) | `Trainer`, every solve there is: `Rule`, `Sampling`, `Guide` and `Tuning` are its arguments, a `Ledger` its result |
| [`Range`](Range) | what each seat may hold, by how likely each hand was to play the line it did |
| [`Depth`](Depth) | the game cut at a horizon, where each seat picks one of `D` ways to play on |
| [`Nest`](Nest) | the game with an action off its menus let in, and the stand-in the blueprint is told of |
| [`Exact`](Exact) | hands told apart by their cards, worked out once for the board |
| [`Subgame`](Subgame) | a solve from a public state, every hand dealt afresh from its range, and local best response |
| [`Kuhn`](Kuhn), [`Leduc`](Leduc) | the two games it is checked on, by [`Check`](Check) |

## robopoker and Lean

| robopoker | Lean | Difference |
|---|---|---|
| `CfrGame`, `CfrTurn` | `Game.node : State → Node` | a payoff exists only where the game is over, a menu only where a seat moves |
| `CfrInfo::menu`, maybe empty | `Menu` | never empty |
| `Profile` keyed by edge | `Profile code := (info) → Cell (code.count info)` | an edge off the menu has no entry to ask for |
| `Strategy`, normalized at run time | `Policy k` | private constructor, so its mass is always regret matched |
| `Twin`, whose two halves part when they disagree | `Twin.told : Option {s // Agrees s real}` | a telling that moves someone else is not a value |
| `Horizon`'s payoff for one seat | `Pays`, one for each | the cut game is an ordinary `Game` |
| `assert!(deals <= N::REACH)` | `Subgame.within` | a proof that the source tells hands apart as far as it looks |
| `assert!(D <= N::PICKS)` | `Source G D` | a source says how many ways it can price |
| `assert_eq!(ranges.len(), players())` | `Vector (Range Hand) seats` | one range for each seat |
| the prefix of past edges | `State` | a state carries what it needs of its past |
| hands dealt seat by seat around the hero's | `Holding.deal` | drawn together and all again on a clash, so each pair comes as often as its ranges have it |
| `rand::Rng` | `Seed` | a value, named by what it is for: a solve is its seed's |

A `Profile` is a function, so asking one costs whatever it closes over. Hold on to a solve's `Ledger`, not to the
solve.
