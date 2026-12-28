import Solver.Tree.Choice
import Solver.Tree.Odds
import Solver.Tree.Pruning

/-!
Which edges a tree keeps. A scheme answers with the probability it kept each edge at, and the learner divides
by just that, so a scheme cannot draw by one policy and be corrected by another.
-/
namespace Solver

/-- Which edges a tree keeps: at the walker's own decisions, at its rivals', and whether it keeps every deal
or draws one. -/
structure
  Sampling
  where
    deals  : Bool := false
    mine   : {k : Nat} → Choice k → Odds k := fun _ ↦ .all
    theirs : {k : Nat} → Choice k → Odds k := fun at' ↦ .one at'.guide at'.seed

namespace Sampling

/-- The whole game. -/
def
  vanilla
  :
    Sampling
  :=
    {
      deals := true
      theirs := fun _ ↦ .all
    }

/-- Every edge of the walker's, one of anyone else's. -/
def
  external
  :
    Sampling
  :=
    {}

/-- External sampling, with rivals drawn by what they play now rather than on average. -/
def
  targeted
  :
    Sampling
  :=
    {
      theirs := fun at' ↦ .one (.matching at'.current.some (at'.current.mass.floor at'.curiosity)) at'.seed
    }

/-- External sampling that passes over the walker's poor edges. -/
def
  prunable
    (pruning : Pruning := {})
  :
    Sampling
  :=
    {
      mine := fun at' ↦ .those fun i ↦ pruning.threshold < at'.regret[i]
    }

/-- The Pluribus blueprint's: poor edges are passed over once warm, most of the time, and never where they end
the hand. -/
def
  pluribus
    (pruning : Pruning := {})
  :
    Sampling
  :=
    {
      mine := fun at' ↦
        if at'.epoch < pruning.warmup || at'.seed.uniform < pruning.explore then
          .all
        else
          .those fun i ↦ pruning.threshold < at'.regret[i] || at'.ends i
    }

end Sampling
end Solver
