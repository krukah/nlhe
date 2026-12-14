import Nlhe.Table.Act
import Nlhe.Settle.ZeroSum
import Nlhe.Evaluation.Evaluator

namespace Nlhe
namespace Game

variable {n : Nat}

/-- Each seat's stake in the showdown, before any chip is paid. -/
def ledger (g : Game n) : List Settlement :=
  g.seats.toList.map fun s => Settlement.ante s.spent s.state (Strength.of (s.cards.toHand.union g.board.toHand))

/-- Final chip distribution. Meaningful at a terminal state. -/
def settlements (g : Game n) : List Settlement := Showdown.settle g.ledger

/-- Net chips a seat wins. -/
def payoff (g : Game n) (i : Fin n) : Int := (g.settlements[i.val]?.map Settlement.won).getD 0

/-- More than one seat remains. -/
def isShowdown (g : Game n) : Bool := g.live.length > 1

/-- A hand is zero-sum: when the largest contribution belongs to a seat still in, what the table
wins and loses totals nothing. -/
theorem settlements_zero_sum (g : Game n) (covered : Showdown.Covered g.ledger) :
    (g.settlements.map Settlement.won).sum = 0 := by
  refine Showdown.settle_zero_sum covered fun p mem => ?_
  obtain ⟨seat, _, rfl⟩ := List.mem_map.mp mem
  rfl

end Game
end Nlhe
