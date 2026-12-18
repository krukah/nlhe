import Nlhe.Cards.Board
import Nlhe.Cards.Board.Street

namespace Nlhe

namespace Board

/-- The cards in deal order, as many as the street shows. -/
def
  cards
    (b : Board)
  :
    Vector Card b.street.nBoard
  :=
    ⟨b.toList.toArray, by simpa using b.length_toList⟩

/-- The cards as a set: the engine's `Hand::from(board)`, a field read. -/
def
  toHand
    (b : Board)
  :
    Hand
  :=
    b.hand

theorem
  toHand_eq
    (b : Board)
  :
    b.toHand = .ofList b.toList
  :=
    b.spec.2.2

instance
  :
    ToString Board
  :=
    ⟨fun b => " ".intercalate (b.toList.map toString)⟩

instance
  :
    Repr Board
  :=
    ⟨fun b _ => toString b⟩

end Board
end Nlhe
