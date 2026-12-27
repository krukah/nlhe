import Nlhe.Betting.Edge.Kind

namespace Nlhe

/-- How a seat plays on past the horizon: as the blueprint does, or leaning towards folds, calls or raises. -/
inductive
  Bias
  where
  | blueprint
  | fold
  | call
  | raise
  deriving DecidableEq

namespace Bias

/-- As many as a solve offers. -/
abbrev
  count
  :
    Nat
  :=
    4

def
  ofFin
  :
    Fin count → Bias
  | 0 => .blueprint
  | 1 => .fold
  | 2 => .call
  | 3 => .raise

private def
  favors
    (e : Edge)
  :
    Bias → Bool
  | .blueprint => false
  | .fold => e.isFolded
  | .call => !e.isFolded && !e.isAggro
  | .raise => e.isAggro

/-- How much more likely than the blueprint has it an edge becomes. -/
def
  tilt
    (bias : Bias)
    (e    : Edge)
  :
    Float
  :=
    if bias.favors e then 5 else 1

end Bias
end Nlhe
