import Solver.Subgame.Reaped

namespace Solver

/-- What a solve makes of the decision it was for. -/
structure
  Harvest
    (Edge : Type)
  where
    visits : Nat
    reaped : Array (Reaped Edge)

end Solver
