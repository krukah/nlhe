import Mccfr.Compute.Matching
import Mccfr.Game
import Compute.Tree
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [Fintype E]
  [Nonempty E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- The game a rational tree stands for: its rewards cast to the reals, its chance weights cast and normalized as
regret matching normalizes regret, its choices restricted to their menus. -/
noncomputable def
  Tree.game
    (tree : Tree I E P)
  :
    Game I
  :=
    match tree with
    | leaf reward     => .leaf fun player => (reward player : ℝ)
    | roll odds child => .roll (Regret.current fun e => (odds e : ℝ)) fun e => (child e).game
    | move info child => .move info fun a => (child a.1).game

end Compute
