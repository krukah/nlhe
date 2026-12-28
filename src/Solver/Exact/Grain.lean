import Solver.Range.Holding

namespace Solver

/-- How finely a solve tells hands apart, beyond what its source does. -/
structure
  Grain
    {G    : Game}
    (hold : Holding G)
  where
    Key : Type
    [keyEq : DecidableEq Key]
    [keyHash : Hashable Key]
    key : G.State → hold.Hand → Key

namespace Grain

attribute [instance] keyEq keyHash

/-- Only as the source does. -/
@[reducible]
def
  byBucket
    {G    : Game}
    (hold : Holding G)
  :
    Grain hold
  :=
    {
      Key := Unit
      key := fun _ _ ↦ ()
    }

/-- Every hand by itself. -/
@[reducible]
def
  byHand
    {G    : Game}
    (hold : Holding G)
  :
    Grain hold
  :=
    {
      Key := hold.Hand
      key := fun _ hand ↦ hand
    }

end Grain
end Solver
