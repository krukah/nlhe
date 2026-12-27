import Nlhe.Cards.Deck.Choose
import Nlhe.Cfr.Gridded
import Nlhe.Info.Hindsight.Myopic
import Nlhe.Settle.PnL
import Nlhe.Table.Payout
import Solver.Game.Game

/-!
No-Limit Hold'em as the solver sees it. A state is a `Node`: the hand, and the edges that reached it.
-/
namespace Nlhe

namespace Node

variable
  {r : Regime}
  {n : Nat}

/-- The state after a deal of the next street's cards. -/
private def
  reveal
    (x     : Node r n)
    (cards : List Card)
  :
    Node r n
  :=
    ⟨x.game.act (.draw (.ofList cards)), .draw :: x.past⟩

/-- How many cards come next. -/
def
  due
    (x : Node r n)
  :
    Nat
  :=
    (x.game.street.next?.map Street.nRevealed).getD 0

/-- How often this street has been raised, as the grid counts it. -/
def
  depth
    (x : Node r n)
  :
    Nat
  :=
    (Hindsight.subgame (Hindsight.recall n x.game.banked x.past : Myopic)).aggression

/-- What the hand pays each seat, in chips. -/
private def
  pays
    (x : Node r n)
  :
    Solver.Row n
  :=
    x.game.settlements.map fun settlement ↦ .ofInt settlement.won

end Node

/-- Hold'em on the bet grid of `r`, between `rivals + 1` seats. -/
@[reducible]
def
  holdem
    (r      : Regime)
    (rivals : Nat)
  :
    Solver.Game
  :=
    {
      rivals
      State := Node r (rivals + 1)
      Edge
      node := fun x ↦
        match x.game.turn with
        | .terminal => .over fun _ ↦ x.pays
        | .choice who => .seat who
        | .chance =>
          let deck := x.game.deck
          .chance (deck.ways x.due - 1) fun i ↦ x.reveal (deck.choose x.due i).1
      apply := Node.follow
      same := fun x a b ↦ (x.game.actionize a).map x.game.snap = (x.game.actionize b).map x.game.snap
    }

end Nlhe
