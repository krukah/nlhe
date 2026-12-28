import Solver.Train.Regrets
import Solver.Train.Weights

namespace Solver

/-- How lessons are taken in. -/
structure
  Rule
  where
    regrets  : Regrets := .linear
    weights  : Weights := .linear
    /-- Weigh each policy by the walker's reach under it, as CFR's average is defined. The engine weighs every
    visit alike. -/
    realized : Bool := false

end Solver
