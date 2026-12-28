import Nlhe.Solve.Holdem.Holes
import Nlhe.Solve.Story
import Solver.Profile.Profile

namespace Nlhe.Story

variable
  {r      : Regime}
  {rivals : Nat}

/-- How a blueprint plays a hand where the story has come to: what each edge of its menu does at the real state,
and how often. -/
def
  strategy
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
    (story     : Story r rivals)
    (seat      : Fin (rivals + 1))
    (hole      : Hole)
  :
    List (Action × Float)
  :=
    let info := code.infoOf ((holes r rivals).put story.told seat hole) seat
    let policy := blueprint.average info
    let g := story.real.game
    (List.finRange _).foldl (init := []) fun played i ↦
      let action := ((g.actionize (g.reply story.told.game (code.edge info i))).map g.snap).getD .fold
      let mass := (played.lookup action).getD 0 + policy.mass[i]
      (action, mass) :: played.filter (·.1 ≠ action)

end Nlhe.Story
