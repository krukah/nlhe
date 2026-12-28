import Solver.Game.Policy

namespace Solver

/-- What has been learnt at an information set with `k` edges. The payoff and the visits are the decision's,
not any one edge's. -/
structure
  Cell
    (k : Nat)
  where
    weight : Row k
    regret : Row k
    payoff : Float
    visits : Nat

namespace Cell

variable
  {k : Nat}

/-- The policy that regret matching plays next. -/
def
  current
    (cell : Cell k)
    (some : 0 < k)
  :
    Policy k
  :=
    .matching some cell.regret

/-- The policy that converges. -/
def
  average
    (cell : Cell k)
    (some : 0 < k)
  :
    Policy k
  :=
    .matching some cell.weight

/-- What each edge is worth: the decision's worth, and the edge's mean regret over it. -/
def
  values
    (cell : Cell k)
  :
    Row k
  :=
    cell.regret.map fun regret ↦ cell.payoff + regret / (max cell.visits 1).toFloat

end Cell
end Solver
