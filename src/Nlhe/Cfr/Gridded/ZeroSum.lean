import Nlhe.Cfr.Gridded.Termination
import Nlhe.Table.Covered

/-! The bet-grid game is zero-sum: every node reached from the root through the menus is a hand
reached from the heads-up root by legal play. -/

namespace Nlhe
namespace Node

variable {r : Regime}

theorem reachable_game {x : Node r 2} (reach : Rules.Reachable (Node.root r) x) :
    Game.Reachable Game.root x.game := by
  induction reach with
  | refl => exact .refl
  | step m _ ih =>
    obtain ⟨a, legal, eq⟩ := follow_legal _ m.property
    change Game.Reachable Game.root (Node.follow _ m.val).game
    rw [eq]
    exact .act ih legal

/-- What the table wins and loses at any node reached from the root totals nothing. -/
theorem zero_sum {x : Node r 2} (reach : Rules.Reachable (Node.root r) x) :
    (x.game.settlements.map Settlement.won).sum = 0 :=
  Game.settlements_zero_sum_of_reachable (reachable_game reach)

end Node
end Nlhe
