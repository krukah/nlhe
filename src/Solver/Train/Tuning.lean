import Solver.Game.Policy

namespace Solver

/-- How far rivals are drawn away from their guide, so that no part of the game goes unseen. -/
structure
  Tuning
  where
    temperature : Float := 1
    smoothing   : Float := 2
    curiosity   : Float := 0.05

/-- The policy that rivals are drawn by. -/
def
  Tuning.blend
    {k      : Nat}
    (tuning : Tuning)
    (some   : 0 < k)
    (mass   : Row k)
  :
    Policy k
  :=
    let whole := mass.total + tuning.smoothing
    .matching some (mass.map fun mass ↦ max tuning.curiosity ((mass / tuning.temperature + tuning.smoothing) / whole))

end Solver
