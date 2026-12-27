import Solver.Game.Encoding
import Solver.Tree.Odds

namespace Solver

/-- How to grow a tree: whether to keep every deal, and at a decision what the seat plays and which edges to
keep. -/
structure
  Plan
    {G    : Game}
    (code : Encoding G)
  where
    deals : Bool
    move  : G.Seat → (info : code.Info) → (Fin (code.count info) → Bool) →
      Policy (code.count info) × Odds (code.count info)

/-- The whole game, everyone playing `play`. -/
def
  Plan.whole
    {G    : Game}
    {code : Encoding G}
    (play : (info : code.Info) → Policy (code.count info))
  :
    Plan code
  :=
    {
      deals := true
      move := fun _ info _ ↦ (play info, .all)
    }

end Solver
