import Solver.Profile

/-!
How what is learnt in one epoch adds to what was learnt before it.
-/
namespace Solver

/-- How regret adds up: what it was, what is new, and the epoch. -/
structure
  Regrets
  where
    add   : Float → Float → Float → Float
    floor : Float

namespace Regrets

/-- The engine's `regret_min`. -/
def
  least
  :
    Float
  :=
    -4e6

def
  summed
  :
    Regrets
  :=
    {
      add net new _ := net + new
      floor := -1.0 / 0.0
    }

def
  linear
  :
    Regrets
  :=
    {
      add net new t := net * (t / (t + 1)) + new
      floor := least
    }

/-- Discounted CFR's, with `α = 3/2` and `β = 1/2`. -/
def
  discounted
  :
    Regrets
  :=
    {
      add net new t :=
        let x := if 0 < net then t.pow 1.5 else if net < 0 then t.pow 0.5 else t
        net * (x / (x + 1)) + new
      floor := least
    }

/-- Regret matching⁺. -/
def
  floored
  :
    Regrets
  :=
    {
      add net new _ := net + new
      floor := 0
    }

/-- Only what an edge has lost fades. -/
def
  asymmetric
  :
    Regrets
  :=
    {
      add net new t := if 0 < net then net + new else net * (t / (t + 1)) + new
      floor := least
    }

end Regrets

/-- How the average policy adds up: what it was, what is new, and the epoch. -/
structure
  Weights
  where
    add : Float → Float → Float → Float

namespace Weights

def
  constant
  :
    Weights
  :=
    ⟨fun net new _ ↦ net + new⟩

def
  linear
  :
    Weights
  :=
    ⟨fun net new t ↦ net + new * t⟩

def
  quadratic
  :
    Weights
  :=
    ⟨fun net new t ↦ net + new * t * t⟩

def
  exponential
  :
    Weights
  :=
    ⟨fun net new _ ↦ net * 0.9999 + new⟩

end Weights
end Solver
