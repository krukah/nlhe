import Nlhe.Solve.Detour
import Nlhe.Solve.Holdem.Holes
import Nlhe.Solve.Rollout
import Solver.Nest.Source

namespace Nlhe

variable
  {r      : Regime}
  {rivals : Nat}

/-- What a live solve reads: a blueprint with the bets of this hand in it. -/
@[reducible]
def
  nested
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
  :
    Solver.Source ((holdem r rivals).nest (offGrid r rivals)) Bias.count
  :=
    (trained blueprint).nest (offGrid r rivals)

/-- The hole cards, in a hand with bets off the grid. -/
abbrev
  nestedHoles
    (r      : Regime)
    (rivals : Nat)
  :
    Solver.Holding ((holdem r rivals).nest (offGrid r rivals))
  :=
    (holes r rivals).nest (offGrid r rivals)

end Nlhe
