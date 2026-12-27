import Solver.Game.Policy

namespace Solver

/-- What a scheme can go by at a decision. -/
structure
  Choice
    (k : Nat)
  where
    epoch     : Nat
    seed      : Seed
    regret    : Row k
    current   : Policy k
    /-- The policy rivals are drawn by. -/
    guide     : Policy k
    curiosity : Float
    /-- Whether an edge ends the hand. -/
    ends      : Fin k → Bool

end Solver
