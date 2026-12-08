import Mccfr.Compute.Lawful
import Mccfr.Strategy.Reach
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- A rational reach, cast, is the cast strategy's reach. -/
theorem
  cast_reach
    {policy   : I → E → Rat}
    {strategy : Strategy I}
    (plays    : Casts policy fun info => (strategy info).density)
    (history  : History I)
  :
    ((reach policy (history.map fun choice => (choice.1, choice.2.1)) : Rat) : ℝ) = strategy.reach history
  :=
    List.rec Rat.cast_one (fun choice _ previous => by simp [reach, previous, Strategy.reach_cons, plays _ choice.2])
      history

end Compute
