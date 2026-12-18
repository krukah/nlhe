import Nlhe.Info.Path
import Nlhe.Table.Act
import Nlhe.Table.Translate

namespace Nlhe

/-- The engine's `Stride`: one step of a walk, the state before the action, whose turn it was,
and the edge the action coarsens to. -/
structure
  Stride
    (n : Nat)
  where
    turn : Turn n
    game : Game n
    edge : Edge

end Nlhe
