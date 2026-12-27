import Solver.Game.Game

namespace Solver

/-- The decision a solve is for: who makes it, the state the solve starts from, and the edges played since. No
card is dealt between them. -/
structure
  Entry
    (G : Game)
  where
    hero : G.Seat
    root : G.State
    line : List G.Edge := []

end Solver
