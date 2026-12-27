import Solver.Game.Encoding
import Solver.Game.Policy
import Std.Data.DHashMap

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

end Solver
