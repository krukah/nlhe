import Solver.Nest.Code
import Solver.Profile.Source

namespace Solver

/-- A source for the game with the actions that were really taken. -/
@[reducible]
def
  Source.nest
    {G       : Game}
    {D       : Nat}
    (source  : Source G D)
    (detours : Detours G)
  :
    Source (G.nest detours) D
  :=
    {
      code := source.code.nest detours
      blueprint := source.blueprint.through (Nest.lens source.code detours)
      price := fun twin picks seed ↦ source.price twin.real.twin picks seed
      holds := source.holds
    }

end Solver
