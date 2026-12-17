import Nlhe.Table.Act
import Nlhe.Tree.Tree

namespace Nlhe

/-- The pure game: chip-exact, chance-resolved moves, each carrying its legality. -/
instance
  (n : Nat)
  :
    Rules (Game n)
  where
    Move g := { a : Action // g.Legal a }
    step g m := g.apply m.val m.property

end Nlhe
