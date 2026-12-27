import Nlhe.Solve.Check.Hand
import Nlhe.Solve.Rollout
import Nlhe.Solve.Story.Strategy
import Solver.Range.Reach

/-!
A blueprint read past the horizon, at bets off the grid, and for what each seat holds.
-/
namespace Nlhe.Solve

open Solver Solver.Check

variable
  (code : Encoding (holdem .pluribus 1))

/-- Rollouts follow the picks: the more a better hand leans to folds, the more a bluff is worth. -/
def
  rollouts
  :
    Unit → List Check
  :=
    fun _ ↦
      let value := fun (lean : Bias) (seed : Nat) ↦
        ((Runout.facing Runout.air []).map fun w ↦
          let twin : Twin (holdem .pluribus 1) := { real := (story w).real }
          let picks := #v[3, if lean = .fold then 1 else 2]
          (List.range (2 ^ 11)).foldl (init := 0.0) fun sum nth ↦
            sum + (rollout (.blank code) 1 picks twin ((Seed.nth ⟨0⟩ seed).nth nth))[(0 : Fin 2)] / 2048).getD 0
      [
        under "a bluff is worth more against folds than calls" (value .fold 0) (value .call 0)
      ]

/-- Every hand answers the bet that was made, and not the all-in the blueprint took it for. -/
def
  answers
  :
    Unit → List Check
  :=
    fun _ ↦
      let played := (Runout.facing Runout.nuts [.raise 150]).toList.flatMap fun w ↦
        ((holes .pluribus 1).hands (story w).real).toList.map fun hand ↦ (story w).strategy (.blank code) (hero w) hand
      [
        { name := "every hand has a strategy", found := s!"{played.length} hands", holds := played.length = 1128 },
        {
          name := "a bet told as all-in is called"
          found := toString ((played.map (·.map (·.1))).eraseDups)
          holds := played.all fun strategy ↦
            strategy.all (fun (a, _) ↦ a = .fold || a = .call 150) && strategy.length = 2
              && (strategy.foldl (init := (0.0 : Float)) (fun sum played ↦ sum + played.2) - 1).abs < 1e-5
        }
      ]

/-- Only the others are blocked by what the hero holds. -/
def
  blocks
  :
    Unit → List Check
  :=
    fun _ ↦
      let count := (Runout.seen 0 "AsAh" [.call 1]).map fun w ↦
        let line := (story w).line 0
        ((Profile.blank code).ranges (holes .pluribus 1) line).toList.map Array.size
      [{ name := "the hero blocks only the others", found := toString count, holds := count = some [1326, 1225] }]

/-- What a hand could have done adds up to one, though several sizes of the grid may be one bet. -/
def
  adds
  :
    Unit → List Check
  :=
    fun _ ↦
      let spots := (hands (2 ^ 7)).filter fun w ↦ (story w).told.game = (story w).real.game
      let actions := fun w : Witness 2 ↦
        let g := w.head
        ((g.choices .pluribus (story w).real.depth).filterMap fun e ↦ (g.actionize e).map g.snap).eraseDups
      let menu := fun w : Witness 2 ↦ w.head.choices .pluribus (story w).real.depth
      [
        {
          name := "several sizes may be one bet"
          found := s!"{spots.length} cases"
          holds := spots.any fun w ↦ (actions w).length < (menu w).length
        },
        every "the odds of every action add up" spots fun w ↦
          let total := (actions w).foldl (init := 0.0) fun sum action ↦
            let line := ((story w).push .snap action).line (hero w)
            match line.steps.back? with
            | some (state, edge) =>
              sum + (Profile.blank code).odds (code.infoOf state (hero w)) ((holdem .pluribus 1).same state edge)
            | none => sum
          (total - 1).abs < 1e-4
      ]

end Nlhe.Solve
