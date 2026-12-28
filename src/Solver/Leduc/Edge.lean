import Style

namespace Solver.Leduc

inductive
  Edge
  where
  | fold
  | check
  | call
  | raise
  deriving DecidableEq

end Solver.Leduc
