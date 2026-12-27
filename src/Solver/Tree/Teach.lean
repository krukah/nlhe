import Solver.Tree.Lesson
import Solver.Tree.Tree

/-!
What one sampled tree teaches the seat that walked it. One pass from the leaves up: each decision's edges are
worth what their subtrees are, corrected for the odds that rivals' edges were kept at.
-/
namespace Solver

/-- Who has done what to come to a node. -/
private structure
  Reach
  where
    /-- The walker's own policy along the way. -/
    own    : Float := 1
    /-- Everyone else's, over the odds their edges were kept at. -/
    others : Float := 1
    /-- The odds alone. -/
    odds   : Float := 1

namespace Tree

variable
  {G    : Game}
  {code : Encoding G}

/-- What the tree is worth to `walker`, noting what each of its decisions teaches. -/
private partial def
  teach
    (walker : G.Seat)
    (reach  : Reach := {})
  :
    Tree code → StateM (Lessons code) Float
  | .over pays => return pays[walker]
  | .chance kids => do
    let share := 1 / kids.size.toFloat
    let mut worth := 0
    for kid in kids do
      worth := worth + share * (← teach walker reach kid)
    return worth
  | .seat who info policy kids => do
    if who = walker then
      let values ← (Vector.finRange (code.count info)).mapM fun i ↦
        (kids i).mapM fun (_, kid) ↦ teach walker { reach with own := reach.own * policy.mass[i] } kid
      let worth := policy.mean (values.map (·.getD 0))
      let lesson :=
        {
          regret := values.map (·.map fun value ↦ reach.others * (value - worth))
          policy
          reach := reach.own / reach.odds
          payoff := reach.others * worth
        }
      modify fun lessons ↦ lessons.alter info fun
        | none => some lesson
        | some other => some (other.merge lesson)
      return worth
    else
      let mut worth := 0
      for i in Array.finRange (code.count info) do
        if let some (p, kid) := kids i then
          let share := policy.mass[i] / p
          let reach := { reach with others := reach.others * share, odds := reach.odds * p }
          worth := worth + share * (← teach walker reach kid)
      return worth

/-- The lessons of a whole tree. -/
def
  lessons
    (tree   : Tree code)
    (walker : G.Seat)
  :
    Lessons code
  :=
    ((tree.teach walker).run {}).2

end Tree
end Solver
