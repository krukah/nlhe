import Nlhe.Solve.Check.Hand
import Nlhe.Solve.Runout.Buckets
import Solver.Nest.Code

/-!
Where a solve starts, and what it asks the blueprint past a bet that strays.
-/
namespace Nlhe.Solve

open Solver Solver.Check

variable
  (code : Encoding (holdem .pluribus 1))

/-- Where a solve of the story starts, and the state that its line comes to. -/
private def
  enter
    (story : Told)
  :
    Nest.State (offGrid .pluribus 1) × Nest.State (offGrid .pluribus 1)
  :=
    let line := story.script story.opening
    let root := (story.rewind story.opening).root line
    (root, line.foldl ((holdem .pluribus 1).nest (offGrid .pluribus 1)).apply root)

/-- What a bet reads as here. -/
private def
  off
    (w     : Witness 2)
    (a     : Action)
    (depth : Nat)
  :
    LiveEdge
  :=
    (Detour.read .pluribus .snap w.head a depth).live w.head

/-- A solve starts where the street did, and plays every bet since: the grid's as an edge, and any other as
itself. -/
def
  starts
  :
    Unit → List Check
  :=
    fun _ ↦
      let script := fun w ↦ (story w).script (story w).opening
      let reads := fun name (w : Option (Witness 2)) (line : Witness 2 → List LiveEdge) ↦
        let holds := w.any fun w ↦ script w = line w && (enter (story w)).1.twin.told.isNone
        ({ name := s!"a solve starts {name}", found := s!"{(w.map (script · |>.length)).getD 0} edges", holds } : Check)
      let nuts := Runout.nuts
      let first := (Runout.facing nuts []).map (off · (.raise 10) 0)
      let second := (Runout.facing nuts [.raise 10]).map (off · (.raise 30) 1)
      [
        reads "where the street did" (Runout.facing nuts []) fun _ ↦ [.game .check],
        reads "before a bet of the grid's" (Runout.facing nuts [.raise 7]) fun _ ↦ [.game .check, raise 2],
        reads "before a bet that strays" (Runout.facing nuts [.raise 10]) fun _ ↦ .game .check :: first.toList,
        reads "before two that do" (Runout.facing nuts [.raise 10, .raise 30]) fun _ ↦
          .game .check :: first.toList ++ second.toList,
        reads "at the river, whatever came before" (Runout.river nuts [.raise 10, .call 10]) fun _ ↦ [.game .check],
        {
          name := "a bet that strays is itself"
          found := s!"{(first.toList ++ second.toList).length} bets"
          holds := (first.toList ++ second.toList).all fun | .off _ => true | _ => false
        }
      ]

/-- However odd the bets, a solve comes to the decision with the very chips that are on the table. -/
def
  drifts
  :
    Unit → List Check
  :=
    fun _ ↦
      let past := (hands (2 ^ 9)).filter (·.head.street ≠ .pref)
      [every "a solve never drifts from the hand" past fun w ↦ (enter (story w)).2.twin.real.game = w.head]

/-- Past a bet of any size, the solve plays the menus that the real stacks leave, and asks the blueprint only
about ones that follow a bet of the grid's. -/
def
  trained
  :
    Unit → List Check
  :=
    fun _ ↦
      let before := Runout.facing Runout.nuts []
      let cases := before.toList.flatMap fun w ↦
        let g := w.head
        ((List.range g.toShove).drop g.toRaise).filter fun chips ↦ g.strays .pluribus (.raise chips) 0
      [
        every "a blueprint is asked only about states it was trained on" cases fun chips ↦
          before.any fun w ↦
            let start := story w
            let after := start.push .snap (.raise chips)
            let edge := (after.beats.back?.map (·.detour.edge)).getD .fold
            let state := (enter after).2
            let nested := code.nest (offGrid .pluribus 1)
            let seen := nested.publicOf state
            seen.told.getD seen.real = code.publicOf (start.real.follow edge)
              && (code.menu seen.real).edges.toList = (w.head.act (.raise chips)).choices .pluribus 1
      ]

end Nlhe.Solve
