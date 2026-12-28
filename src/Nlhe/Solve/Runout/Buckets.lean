import Nlhe.Cards.HandIterator
import Nlhe.Evaluation.Evaluator.Eval
import Nlhe.Evaluation.Strength.Order
import Nlhe.Solve.Holdem.Gridded
import Nlhe.Solve.Runout.Board
import Std.Data.HashMap

namespace Nlhe.Runout

/-- The hands of a board, by how many others they beat there. -/
private def
  ranked
    (board : Hand)
  :
    List (Isomorphism × Abstraction)
  :=
    let hands := (HandIterator.of 2 board).toList.toArray.map fun hand ↦
      (((Strength.of? (hand.union board)).map Strength.key).getD 0, hand)
    let sorted := hands.qsort fun a b ↦ a.1 < b.1 || (a.1 = b.1 && a.2.toBits < b.2.toBits)
    sorted.toList.zipIdx.filterMap fun ((_, hand), rank) ↦ do
      let seen ← Observation.ofHands? hand board
      let bucket := rank * 32 / sorted.size
      if h : bucket < seen.street.nAbstractions then some (.of seen, .mk seen.street ⟨bucket, h⟩) else none

/-- Thirty-two buckets on each street of the board and on every river. -/
def
  table
    (_ : Unit)
  :
    Std.HashMap Isomorphism Abstraction
  :=
    let rivers := (Hand.ofList turn).complement.cards.map (· :: turn)
    let work := ([[], turn.take 3, turn] ++ rivers).map fun board ↦ Task.spawn fun _ ↦ ranked (.ofList board)
    .ofList (work.flatMap Task.get)

/-- No board but this is known. The hands of any other are one bucket on each street, the last. -/
private def
  buckets
    (table : Std.HashMap Isomorphism Abstraction)
  :
    Buckets
  :=
    fun seen ↦
      (table.get? (.of seen)).getD <| .mk seen.street ⟨seen.street.nAbstractions - 1, by cases seen.street <;> decide⟩

/-- Hold'em on the engine's grid, between two. -/
@[reducible]
def
  code
    (table : Std.HashMap Isomorphism Abstraction)
  :
    Solver.Encoding (holdem .pluribus 1)
  :=
    gridded .pluribus 1 Myopic (buckets table)

end Nlhe.Runout
