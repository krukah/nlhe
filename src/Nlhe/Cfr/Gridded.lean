import Nlhe.Cfr.Gridded.Node

namespace Nlhe

/-- The bet-grid game: an edge is a move only where the menu offers it. -/
instance
  (r : Regime)
  (n : Nat)
  :
    Rules (Node r n)
  where
    Move x := { e : Edge // e ∈ x.menu }
    step x m := x.follow m.val

end Nlhe
