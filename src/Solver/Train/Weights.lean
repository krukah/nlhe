import Style

namespace Solver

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
