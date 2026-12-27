import Nlhe.Solve.Runout.Hand
import Nlhe.Solve.Story
import Solver.Check

/-!
What every check asks of a hand on the board.
-/
namespace Nlhe.Solve

open Solver Solver.Check

instance
  :
    ToString (Witness 2)
  :=
    ⟨fun w ↦ s!"{w.actions}"⟩

variable
  (code : Encoding (holdem .pluribus 1))

abbrev
  Told
  :=
    Story .pluribus 1

def
  story
    (w : Witness 2)
  :
    Told
  :=
    .ofWitness .pluribus .snap w

/-- The hole cards a seat sees. -/
def
  hole
    (w : Witness 2)
  :
    Hole
  :=
    w.arr.pocket

def
  hero
    (w : Witness 2)
  :
    Fin 2
  :=
    (w.pov.seat?).getD 0

def
  raise
    (i : Fin 10)
  :
    LiveEdge
  :=
    .game (.raise i)

def
  hands
    (n : Nat)
  :
    List (Witness 2)
  :=
    (List.range n).flatMap fun nth ↦ Runout.wander (Seed.nth ⟨0⟩ nth)

end Nlhe.Solve
