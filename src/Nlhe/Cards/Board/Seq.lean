import Nlhe.Cards.Board
import Nlhe.Cards.Board.Cards

namespace Nlhe

namespace Board

/-- The board as its sequence: the engine's `HandSeq` inside. -/
def
  toSeq
    (b : Board)
  :
    HandSeq
  :=
    b.seq

/-- The deal order. -/
def
  order
    (b : Board)
  :
    Lehmer.Order b.seq.toHand.size
  :=
    b.seq.order

end Board
end Nlhe
