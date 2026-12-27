import Solver.Lesson

/-!
What a solve has learnt so far. One ledger serves every solve: a blueprint's starts from nothing, and a
subgame's from the blueprint it refines, which it reads until it has something of its own to say.
-/
namespace Solver

/-- How lessons are taken in. -/
structure
  Rule
  where
    regrets  : Regrets := .linear
    weights  : Weights := .linear
    /-- Weigh each policy by the walker's reach under it, as CFR's average is defined. The engine weighs every
    visit alike. -/
    realized : Bool := false

/-- A cell for each information set visited, over a profile for the rest. -/
structure
  Ledger
    {G    : Game}
    (code : Encoding G)
  where
    base  : Profile code
    table : Std.DHashMap code.Info (fun info ↦ Cell (code.count info)) := {}
    epoch : Nat := 0

/-- A cell with one more lesson in it. -/
def
  Cell.learn
    {k      : Nat}
    (cell   : Cell k)
    (rule   : Rule)
    (epoch  : Nat)
    (lesson : Lesson k)
  :
    Cell k
  :=
    let t := epoch.toFloat
    let scale := if rule.realized then lesson.reach else 1
    {
      weight := cell.weight.zipWith (fun net new ↦ max tiny (rule.weights.add net (scale * new) t)) lesson.policy.mass
      regret :=
        cell.regret.zipWith
          (fun
            | net, some new => max rule.regrets.floor (rule.regrets.add net new t)
            | net, none => net)
          lesson.regret
      payoff := cell.payoff + (lesson.payoff - cell.payoff) / (cell.visits + 1).toFloat
      visits := cell.visits + 1
    }

namespace Ledger

variable
  {G    : Game}
  {code : Encoding G}

/-- Nothing learnt yet over `base`. -/
def
  over
    (base : Profile code)
  :
    Ledger code
  :=
    { base }

instance
  :
    Inhabited (Ledger code)
  :=
    ⟨.over (.blank code)⟩

def
  profile
    (ledger : Ledger code)
  :
    Profile code
  :=
    fun info ↦ (ledger.table.get? info).getD (ledger.base info)

/-- Who learns this epoch. -/
def
  walker
    (ledger : Ledger code)
  :
    G.Seat
  :=
    .ofNat _ ledger.epoch

/-- Everything one tree taught, taken in. -/
def
  absorb
    (ledger  : Ledger code)
    (rule    : Rule)
    (lessons : Lessons code)
  :
    Ledger code
  :=
    let { base, table, epoch } := ledger
    {
      base
      epoch
      table := lessons.fold (init := table) fun table info lesson ↦
        table.alter info fun cell ↦ some ((cell.getD (base info)).learn rule epoch lesson)
    }

/-- The positive regret left per epoch. -/
def
  regret
    (ledger : Ledger code)
  :
    Float
  :=
    ledger.table.fold (init := 0) (fun sum _ cell ↦ sum + (cell.regret.floor 0).total)
      / (max ledger.epoch 1).toFloat

end Ledger
end Solver
