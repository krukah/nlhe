import Solver.Ledger

/-!
Monte Carlo CFR over any game and encoding. Every solve is this one: a blueprint's and a subgame's differ in
the game, in where their trees are rooted, and in what the rivals are drawn by.
-/
namespace Solver

/-- What rivals are drawn in proportion to, at an information set. -/
abbrev
  Guide
    {G    : Game}
    (code : Encoding G)
  :=
    (info : code.Info) → Cell (code.count info) → Row (code.count info)

namespace Guide

variable
  {G    : Game}
  (code : Encoding G)

/-- What they play on average. -/
def
  average
  :
    Guide code
  :=
    fun _ cell ↦ cell.weight.floor tiny

/-- What they play now, except that an edge really played at a public state is drawn at least as often as all
the others there together: the solve is for what comes after it. -/
def
  following
    (played : Array (code.Public × G.Edge))
  :
    Guide code
  :=
    fun info cell ↦
      let mass := cell.regret.floor tiny
      let whole := mass.total
      .ofFn fun i ↦
        if played.any fun (at', edge) ↦ at' = info.1 && edge = code.edge info i then
          max mass[i] (whole - mass[i])
        else
          mass[i]

end Guide

/-- How far rivals are drawn away from their guide, so that no part of the game goes unseen. -/
structure
  Tuning
  where
    temperature : Float := 1
    smoothing   : Float := 2
    curiosity   : Float := 0.05

/-- The policy that rivals are drawn by. -/
def
  Tuning.blend
    {k      : Nat}
    (tuning : Tuning)
    (some   : 0 < k)
    (mass   : Row k)
  :
    Policy k
  :=
    let whole := mass.total + tuning.smoothing
    .matching some (mass.map fun mass ↦ max tuning.curiosity ((mass / tuning.temperature + tuning.smoothing) / whole))

/-- A solve, less what it has learnt. -/
structure
  Trainer
    {G    : Game}
    (code : Encoding G)
  where
    /-- The state a tree grows from, for a walker. -/
    root     : G.Seat → Seed → G.State
    rule     : Rule := {}
    sampling : Sampling := .external
    guide    : Guide code := .average code
    tuning   : Tuning := {}
    /-- One less than the trees grown each epoch. -/
    extra    : Nat := 0
    seed     : Seed := ⟨0⟩

namespace Trainer

variable
  {G       : Game}
  {code    : Encoding G}
  (trainer : Trainer code)

abbrev
  batch
  :
    Nat
  :=
    trainer.extra + 1

/-- How a tree grows for the walker of this epoch. Two nodes of one information set draw alike. -/
def
  plan
    (ledger : Ledger code)
    (seed   : Seed)
  :
    Plan code
  :=
    let walker := ledger.walker
    {
      deals := trainer.sampling.deals
      move := fun who info ends ↦
        let cell := ledger.profile info
        let some := (code.menu info.1).some
        let current := cell.current some
        let choice :=
          {
            epoch := ledger.epoch
            seed := seed.key info
            regret := cell.regret
            current
            guide := trainer.tuning.blend some (trainer.guide info cell)
            curiosity := trainer.tuning.curiosity
            ends
          }
        (current, if who = walker then trainer.sampling.mine choice else trainer.sampling.theirs choice)
    }

/-- The tree that `id` names. -/
def
  tree
    (ledger : Ledger code)
    (id     : Nat)
  :
    Tree code
  :=
    let seed := trainer.seed.nth id
    .grow (trainer.plan ledger (seed.nth 0)) (seed.nth 1) (trainer.root ledger.walker (seed.nth 2))

/-- What the trees of this epoch teach. -/
def
  lessons
    (ledger : Ledger code)
  :
    Array (Lessons code)
  :=
    let teach := fun i ↦ (trainer.tree ledger (ledger.epoch * trainer.batch + i)).lessons ledger.walker
    if trainer.batch = 1 then
      #[teach 0]
    else
      ((Array.range trainer.batch).map fun i ↦ Task.spawn fun _ ↦ teach i).map Task.get

/-- One epoch: a batch of trees, and all they teach. -/
def
  step
    (ledger : Ledger code)
  :
    Ledger code
  :=
    let ledger := (trainer.lessons ledger).foldl (fun ledger lessons ↦ ledger.absorb trainer.rule lessons) ledger
    { ledger with epoch := ledger.epoch + 1 }

/-- So many trees, in whole batches. -/
def
  solve
    (trees  : Nat)
    (ledger : Ledger code := .over (.blank code))
  :
    Ledger code
  :=
    (trees / trainer.batch).fold (fun _ _ ledger ↦ trainer.step ledger) ledger

/-- As many epochs as fit in a time. -/
partial def
  spend
    (millis : Nat)
    (ledger : Ledger code := .over (.blank code))
  :
    BaseIO (Ledger code)
  :=
    do
      let start ← IO.monoMsNow
      let rec
        go
          (ledger : Ledger code)
        :
          BaseIO (Ledger code)
        := do
          if millis ≤ (← IO.monoMsNow) - start then return ledger
          go (trainer.step ledger)
      go ledger

end Trainer
end Solver
