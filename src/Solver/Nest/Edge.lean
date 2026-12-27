import Solver.Nest.Detours

namespace Solver.Nest

/-- An edge of the game, or one it has no name for. -/
inductive
  Edge
    (Inner : Type)
    (Off   : Type)
  where
  | game (edge : Inner)
  | off (action : Off)
  deriving DecidableEq

variable
  {G       : Game}
  (detours : Detours G)

/-- The edge as the blueprint knows it. -/
def
  Edge.canonical
    {detours : Detours G}
  :
    Edge G.Edge detours.Off → G.Edge
  | .game edge => edge
  | .off action => detours.standin action

end Solver.Nest
