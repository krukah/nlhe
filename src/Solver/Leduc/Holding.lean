import Solver.Leduc.Game
import Solver.Range.Holding

namespace Solver.Leduc

open Pack

@[reducible]
def
  holding
  :
    Holding game
  :=
    {
      Hand := Card
      hands := fun state ↦ (Array.finRange 6).filter (state.board? ≠ some ·)
      held := fun state seat ↦ state.hole[seat]
      put := State.put
      clash := fun a b ↦ a = b
    }

end Solver.Leduc
