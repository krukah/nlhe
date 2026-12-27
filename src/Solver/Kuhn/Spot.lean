import Solver.Game.Menu
import Solver.Kuhn.Edge

namespace Solver.Kuhn

/-- How the betting stands. -/
inductive
  Spot
  where
  | start
  | check
  | bet
  | checkBet
  deriving DecidableEq, Hashable

def
  Spot.menu
  :
    Spot → Menu Edge
  | .start => ⟨#[.check, .bet], by decide⟩
  | .check => ⟨#[.check, .bet], by decide⟩
  | .bet => ⟨#[.fold, .call], by decide⟩
  | .checkBet => ⟨#[.fold, .call], by decide⟩

end Solver.Kuhn
