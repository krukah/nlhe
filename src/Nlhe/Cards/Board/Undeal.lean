import Nlhe.Cards.Board
import Nlhe.Cards.Board.Cards
import Nlhe.Cards.Board.Street
import Nlhe.Cards.Board.Seq
import Nlhe.Cards.Board.Fill

namespace Nlhe

namespace Board

/-- The board with its last street taken back: the engine's `undeal`. -/
def
  undeal
    (b : Board)
  :
    Board
  :=
    b.upto (b.street.prev?.getD .pref)

/-- Whether this board continues `earlier`, the same cards in the same order as far as it runs: the
engine's `extends`. -/
def
  continues
    (b       : Board)
    (earlier : Board)
  :
    Bool
  :=
    earlier.street.toNat ≤ b.street.toNat && earlier.toList.isPrefixOf b.toList

end Board
end Nlhe
