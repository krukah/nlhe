import Nlhe.Cards.Card.Parse

namespace Nlhe.Runout

def
  parse
    (s : String)
  :
    List Card
  :=
    (Card.parseAll? s).getD []

/-- The board on the turn, as it is written. -/
def
  board
  :
    String
  :=
    "8c5dTc2h"

def
  turn
  :
    List Card
  :=
    parse board

end Nlhe.Runout
