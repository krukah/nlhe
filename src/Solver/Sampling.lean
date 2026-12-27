import Solver.Schedule

/-!
Which edges a tree keeps. A scheme answers with the probability it kept each edge at, and the learner divides
by just that, so a scheme cannot draw by one policy and be corrected by another.
-/
namespace Solver

/-- The probability at which each edge was kept, or `none` where it was not. -/
abbrev
  Odds
    (k : Nat)
  :=
    Vector (Option Float) k

namespace Odds

variable
  {k : Nat}

/-- Every edge, for certain. -/
def
  all
  :
    Odds k
  :=
    .replicate k (some 1)

/-- One edge drawn by `policy`. -/
def
  one
    (policy : Policy k)
    (seed   : Seed)
  :
    Odds k
  :=
    let drawn := policy.draw seed
    .ofFn fun i ↦ if i = drawn then some policy.mass[i] else none

/-- Every edge `keep` holds of, or all of them if it holds of none. -/
def
  those
    (keep : Fin k → Bool)
  :
    Odds k
  :=
    if Fin.foldl k (fun any i ↦ any || keep i) false then
      .ofFn fun i ↦ if keep i then some 1 else none
    else
      all

end Odds

/-- What a scheme can go by at a decision. -/
structure
  Choice
    (k : Nat)
  where
    epoch     : Nat
    seed      : Seed
    regret    : Row k
    current   : Policy k
    /-- The policy rivals are drawn by. -/
    guide     : Policy k
    curiosity : Float
    /-- Whether an edge ends the hand. -/
    ends      : Fin k → Bool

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

/-- When an edge is too poor to look at. -/
structure
  Pruning
  where
    /-- The regret it must have fallen under. -/
    threshold : Float := -3e5
    /-- How often it is looked at all the same. -/
    explore   : Float := 0.05
    /-- The epochs before any is passed over. -/
    warmup    : Nat := 16384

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
