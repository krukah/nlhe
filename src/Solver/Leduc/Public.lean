import Solver.Leduc.Spot
import Solver.Pack

namespace Solver.Leduc

open Pack

/-- What everyone sees. -/
structure
  Public
  where
    board  : Option Rank
    first  : Spot
    second : Option Spot
  deriving DecidableEq, Hashable

end Solver.Leduc
