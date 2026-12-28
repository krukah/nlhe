import Style

namespace Solver

/-- What a solve makes of one edge. -/
structure
  Reaped
    (Edge : Type)
  where
    edge   : Edge
    policy : Float
    value  : Float
    regret : Float

end Solver
