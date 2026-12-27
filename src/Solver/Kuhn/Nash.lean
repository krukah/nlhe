import Solver.Exploit
import Solver.Kuhn.Game

/-!
The equilibrium of Kuhn poker that a uniform start comes to, with the slack each number is given.
-/
namespace Solver.Kuhn

def
  targets
  :
    List (Rank × Spot × Edge × Float × Float)
  :=
    [
      (0, .bet, .fold, 1, 0.05),
      (0, .checkBet, .fold, 1, 0.05),
      (2, .bet, .call, 1, 0.05),
      (2, .checkBet, .call, 1, 0.05),
      (2, .check, .bet, 1, 0.05),
      (1, .start, .check, 1, 0.15),
      (0, .start, .bet, 9 / 31, 0.05),
      (2, .start, .bet, 27 / 31, 0.05),
      (1, .bet, .call, 17 / 31, 0.08),
      (1, .checkBet, .call, 23 / 31, 0.05),
      (0, .check, .bet, 9 / 31, 0.05),
      (1, .check, .bet, 8 / 31, 0.18)
    ]

/-- The targets that a profile misses. -/
def
  misses
    (profile : Profile code)
  :
    List (Rank × Spot × Edge × Float × Float)
  :=
    targets.filter fun (rank, spot, edge, target, slack) ↦ slack ≤ (odds profile spot rank edge - target).abs

end Solver.Kuhn
