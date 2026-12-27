import Mathlib.Data.Nat.Factorial.Basic
import Nlhe.Cards.Deck.Pick
import Solver.Game.Seed

/-!
Cards off a deck by number, so that a draw can be named, and drawn by a `Seed`.
-/
namespace Nlhe.Deck

/-- How many ways there are to take `k` cards in order. -/
def
  ways
    (d : Deck)
    (k : Nat)
  :
    Nat
  :=
    d.size.descFactorial k

/-- `k` cards in the order that `code` names, and the deck without them. Below `ways` every code names another
order, so when it is drawn evenly every set of cards is as likely as any other. -/
def
  choose
    (d : Deck)
  :
    Nat → Nat → List Card × Deck
  | 0, _ => ([], d)
  | k + 1, code =>
    match d.pick (code % d.size) with
    | some (card, left) =>
      let (cards, rest) := left.choose k (code / d.size)
      (card :: cards, rest)
    | none => ([], d)

/-- `k` cards drawn by `seed`, and the deck without them. -/
def
  sample
    (d    : Deck)
    (k    : Nat)
    (seed : Solver.Seed)
  :
    List Card × Deck
  :=
    d.choose k (seed.below (d.ways k - 1))

end Nlhe.Deck
