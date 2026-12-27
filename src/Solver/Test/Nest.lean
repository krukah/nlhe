import Solver.Nest.Code

/-!
Nesting, on a pot that only grows. One seat moves until it holds a hundred.
-/
namespace Solver.Test.Nest

private inductive
  Move
  where
  | check
  | bet
  deriving DecidableEq

@[reducible]
def
  toy
  :
    Game
  :=
    {
      rivals := 1
      State := Nat
      Edge := Move
      node := fun pot ↦ if pot < 100 then .seat 0 else .over fun _ ↦ #v[0, 0]
      apply := fun pot move ↦ if move = .bet then pot + 1 else pot
    }

@[reducible]
def
  code
  :
    Encoding toy
  :=
    {
      Public := Nat
      Secret := Unit
      menu := fun _ ↦ ⟨#[.check, .bet], by decide⟩
      publicOf := id
      secretOf := fun _ _ ↦ ()
    }

@[reducible]
def
  detours
  :
    Detours toy
  :=
    {
      Off := Nat
      augment := fun pot off ↦ pot + off
      standin := fun _ ↦ .bet
      near := (· = 2)
    }

abbrev
  Step
  :=
    Nest.Edge Move Nat

def
  bet
  :
    Step
  :=
    .game .bet

def
  check
  :
    Step
  :=
    .game .check

/-- The state after `path`, in a hand that really went as `script`. -/
def
  after
    (script : List Step)
    (path   : List Step)
  :
    Nest.State detours
  :=
    path.foldl (toy.nest detours).apply (Nest.root detours (1 : Nat) script)

def
  seen
    (script : List Step)
    (path   : List Step)
  :
    Nest.Public Nat Nat
  :=
    (code.nest detours).publicOf (after script path)

def
  menu
    (script : List Step)
    (path   : List Step)
  :
    List Step
  :=
    ((code.nest detours).menu (seen script path)).edges.toList

def
  real
  :
    List Step
  :=
    [bet, .off 50, check, .off 1]

/-! An action off the menu is offered where it was taken, and nowhere else. -/
#guard (seen real []).offer = none
#guard (seen real (real.take 1)).offer = some 50
#guard (seen real (real.take 2)).offer = none
#guard (seen real (real.take 3)).offer = some 1
#guard (seen real real).offer = none
#guard (seen real [check]).offer = none
#guard (seen real [bet, bet, check]).offer = none

/-! One that is near its stand-in takes its place. -/
#guard menu [.off 50] [] = [check, bet, .off 50]
#guard menu [.off 2] [] = [check, .off 2]

/-! It is not its stand-in, even where they lead to the same pot. -/
#guard (seen [.off 1] [.off 1]).real = (seen [.off 1] [bet]).real
#guard seen [.off 1] [.off 1] ≠ seen [.off 1] [bet]

/-! The blueprint is told of the stand-in. -/
#guard (after [.off 50, bet] [.off 50, bet]).twin.real = (52 : Nat)
#guard (after [.off 50, bet] [.off 50, bet]).twin.story = (3 : Nat)

/-! A telling ends when it loses track of who moves. -/
#guard (after [.off 100] [.off 100]).twin.told.isNone

end Solver.Test.Nest
