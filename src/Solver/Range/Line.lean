import Solver.Game.Game

namespace Solver

/-- A hand as its hero saw it: the decisions made so far, oldest first, and where they led. Cards that the
hero cannot see may be any. -/
structure
  Line
    (G : Game)
  where
    hero  : G.Seat
    steps : Array (G.State × G.Edge) := #[]
    head  : G.State

namespace Line

variable
  {G : Game}

/-- One more decision. -/
def
  play
    (line : Line G)
    (edge : G.Edge)
  :
    Line G
  :=
    {
      hero := line.hero
      steps := line.steps.push (line.head, edge)
      head := G.apply line.head edge
    }

/-- A deal, or anything else that nobody chose. -/
def
  move
    (line : Line G)
    (head : G.State)
  :
    Line G
  :=
    { line with head }

end Line
end Solver
