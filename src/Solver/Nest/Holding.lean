import Solver.Nest.Game
import Solver.Range.Holding

namespace Solver

/-- The same hands, changed in the state and in its telling alike. -/
@[reducible]
def
  Holding.nest
    {G       : Game}
    (hold    : Holding G)
    (detours : Detours G)
  :
    Holding (G.nest detours)
  :=
    {
      Hand := hold.Hand
      hands := fun state ↦ hold.hands state.twin.real
      held := fun state seat ↦ hold.held state.twin.real seat
      put := fun state seat hand ↦ { state with twin := state.twin.map (hold.put · seat hand) }
      clash := hold.clash
    }

end Solver
