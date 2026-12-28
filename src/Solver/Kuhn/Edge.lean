import Style

namespace Solver.Kuhn

inductive
  Edge
  where
  | check
  | bet
  | call
  | fold
  deriving DecidableEq

end Solver.Kuhn
