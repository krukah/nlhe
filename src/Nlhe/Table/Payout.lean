import Nlhe.Table.Act
import Nlhe.Settle.ZeroSum
import Nlhe.Settle.ZeroSum.Settle
import Nlhe.Settle.ZeroSum.Run
import Nlhe.Evaluation.Evaluator
import Nlhe.Evaluation.Evaluator.Eval

namespace Nlhe
namespace Game

variable
  {n : Nat}

/-- Each seat's stake in the showdown, before any chip is paid. -/
def
  ledger
    (g : Game n)
  :
    Vector Settlement n
  :=
    g.seats.map fun s => Settlement.ante s.spent s.state (Strength.ofHole s.cards g.board.toHand)

/-- Final chip distribution, one per seat. Meaningful at a terminal state. -/
def
  settlements
    (g : Game n)
  :
    Vector Settlement n
  :=
    ⟨(Showdown.settle g.ledger.toList).toArray, by simp [Showdown.length_settle]⟩

/-- Net chips a seat wins. -/
def
  payoff
    (g : Game n)
    (i : Fin n)
  :
    Int
  :=
    g.settlements[i].won

/-- More than one seat remains. -/
def
  isShowdown
    (g : Game n)
  :
    Bool
  :=
    g.live.length > 1

/-- A hand is zero-sum: when the largest contribution belongs to a seat still in, what the table
wins and loses totals nothing. -/
theorem
  settlements_zero_sum
    (g       : Game n)
    (covered : Showdown.Covered g.ledger.toList)
  :
    ∑ i, g.payoff i = 0
  :=
    by
    have zero := Showdown.settle_zero_sum covered fun p mem => by
      simp only [ledger, Vector.toList_map, List.mem_map] at mem
      obtain ⟨seat, _, rfl⟩ := mem
      rfl
    rw [← zero, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp [payoff, settlements, Showdown.length_settle]

end Game
end Nlhe
