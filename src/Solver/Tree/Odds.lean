import Solver.Game.Policy

namespace Solver

/-- The probability at which each edge was kept, or `none` where it was not. -/
abbrev
  Odds
    (k : Nat)
  :=
    Vector (Option Float) k

namespace Odds

variable
  {k : Nat}

/-- Every edge, for certain. -/
def
  all
  :
    Odds k
  :=
    .replicate k (some 1)

/-- One edge drawn by `policy`. -/
def
  one
    (policy : Policy k)
    (seed   : Seed)
  :
    Odds k
  :=
    let drawn := policy.draw seed
    .ofFn fun i ↦ if i = drawn then some policy.mass[i] else none

/-- Every edge `keep` holds of, or all of them if it holds of none. -/
def
  those
    (keep : Fin k → Bool)
  :
    Odds k
  :=
    if Fin.foldl k (fun any i ↦ any || keep i) false then
      .ofFn fun i ↦ if keep i then some 1 else none
    else
      all

end Odds
end Solver
