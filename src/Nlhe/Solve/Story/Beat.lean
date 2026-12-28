import Nlhe.Cfr.Gridded
import Nlhe.Solve.Detour

namespace Nlhe

variable
  {rivals : Nat}

/-- One action of a hand: the state before it, that state as a blueprint should be asked about it, and how the
action reads. -/
structure
  Beat
    (r      : Regime)
    (rivals : Nat)
  where
    real   : Node r (rivals + 1)
    told   : Node r (rivals + 1)
    detour : Detour

end Nlhe
