import Solver.Tree
import Std.Data.DHashMap

/-!
What one sampled tree teaches the seat that walked it. One pass from the leaves up: each decision's edges are
worth what their subtrees are, corrected for the odds that rivals' edges were kept at.
-/
namespace Solver

/-- What a tree says of an information set of the walker's: the regret of each edge looked at, the policy
played, how likely the walker was to come there, and what the decision was worth. -/
structure
  Lesson
    (k : Nat)
  where
    regret : Vector (Option Float) k
    policy : Policy k
    /-- The walker's own reach, over the odds that the tree came here. -/
    reach  : Float
    payoff : Float

namespace Lesson

variable
  {k : Nat}

/-- Two nodes of one information set teach it together. -/
def
  merge
    (a : Lesson k)
    (b : Lesson k)
  :
    Lesson k
  :=
    {
      regret := a.regret.zipWith (Option.merge (· + ·)) b.regret
      policy := a.policy
      reach := a.reach
      payoff := a.payoff + b.payoff
    }

end Lesson

/-- A lesson at every information set of the walker's that a tree came to. -/
abbrev
  Lessons
    {G    : Game}
    (code : Encoding G)
  :=
    Std.DHashMap code.Info (fun info ↦ Lesson (code.count info))

/-- Who has done what to come to a node. -/
structure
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
partial def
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
