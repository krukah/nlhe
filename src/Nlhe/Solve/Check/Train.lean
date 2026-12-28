import Nlhe.Evaluation.Evaluator.Eval
import Nlhe.Evaluation.Strength.Order
import Nlhe.Solve.Check.Hand
import Nlhe.Solve.Flagship
import Nlhe.Solve.Story.Strategy

/-!
The blueprint's own solve.
-/
namespace Nlhe.Solve

open Solver Solver.Check

variable
  (code : Encoding (holdem .pluribus 1))

/-- Trees of the blueprint's own solve, from hands dealt afresh. -/
def
  trains
    (code : Encoding (holdem .pluribus 1))
  :
    Unit → List Check
  :=
    fun _ ↦
      let ledger := (flagship code).solve (2 ^ 15)
      let calls := fun cards : Hand ↦
        ((Runout.seen 1 (toString cards) [.shove 199]).bind fun w ↦
          ((story w).strategy ledger.profile 1 (hole w)).lookup .fold).map (1 - ·)
      let ranked := (HandIterator.of 2 (.ofList [])).toList.toArray.qsort fun a b ↦
        ((Strength.of? a).map Strength.key).getD 0 < ((Strength.of? b).map Strength.key).getD 0
      let quarter := fun nth ↦
        let called := (ranked.toList.drop (nth * 331) |>.take 331).filterMap calls
        called.foldl (· + ·) 0 / called.length.toFloat
      [
        under "how often aces fold to an all-in" 0.05 (1 - (calls (.ofList (Runout.parse "AsAh"))).getD 0),
        under "how often the worst quarter of hands calls one, against the best" (quarter 3 / 2) (quarter 0)
      ]

end Nlhe.Solve
