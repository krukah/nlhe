import Style

namespace Solver.Nest

/-- What everyone sees: the action on offer, how many have been taken, and the game as it is and as it is
told. -/
structure
  Public
    (Inner : Type)
    (Off   : Type)
  where
    offer  : Option Off
    strays : Nat
    real   : Inner
    /-- Only where it differs. -/
    told   : Option Inner
  deriving DecidableEq, Hashable

end Solver.Nest
