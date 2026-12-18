import Nlhe.History.Arrangement

namespace Nlhe

namespace Arrangement

/-- Every card seen: the engine's `Hand::from(arrangement)`. -/
def
  toHand
    (a : Arrangement)
  :
    Hand
  :=
    a.pocket.toHand.union a.board.toHand

/-- The cards not dealt. -/
def
  deck
    (a : Arrangement)
  :
    Deck
  :=
    .ofHand a.toHand.complement

end Arrangement
end Nlhe
