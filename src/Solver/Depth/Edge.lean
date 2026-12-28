import Style

namespace Solver.Depth

/-- An edge of the game, or a way to play on past its horizon. -/
inductive
  Edge
    (Inner : Type)
    (D     : Nat)
  where
  | game (edge : Inner)
  | pick (way : Fin D)
  deriving DecidableEq

end Solver.Depth
