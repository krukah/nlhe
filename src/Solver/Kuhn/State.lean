import Solver.Kuhn.Spot
import Solver.Pack

namespace Solver.Kuhn

open Pack

inductive
  State
  where
  | deal
  | play (hole : Hole) (spot : Spot)
  | fold (who : Fin 2)
  | show (hole : Hole) (stake : Float)

end Solver.Kuhn
