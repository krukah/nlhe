import Style

namespace Solver.Sampling

/-- When an edge is too poor to look at. -/
structure
  Pruning
  where
    /-- The regret it must have fallen under. -/
    threshold : Float := -3e5
    /-- How often it is looked at all the same. -/
    explore   : Float := 0.05
    /-- The epochs before any is passed over. -/
    warmup    : Nat := 16384

end Solver.Sampling
