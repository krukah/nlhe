import Solver.Kuhn.Game
import Solver.Profile.Profile

namespace Solver.Kuhn

open Pack

/-- Everyone sees the betting, and each seat its own rank. -/
abbrev
  code
  :
    Encoding game
  :=
    {
      Public := Spot
      Secret := Rank
      menu := Spot.menu
      publicOf := fun
        | .play _ spot => spot
        | _ => .start
      secretOf := fun
        | .play hole _, seat => rank hole[seat]
        | .show hole _, seat => rank hole[seat]
        | _, _ => 0
    }

/-- How often an average policy takes an edge at an information set. -/
def
  odds
    (profile : Profile code)
    (spot    : Spot)
    (rank    : Rank)
    (edge    : Edge)
  :
    Float
  :=
    profile.odds (spot, rank) (· = edge)

end Solver.Kuhn
