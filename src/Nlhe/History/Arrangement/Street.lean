import Nlhe.History.Arrangement
import Nlhe.History.Arrangement.Vec

namespace Nlhe

namespace Arrangement

/-- The street the board reaches. -/
def
  street
    (a : Arrangement)
  :
    Street
  :=
    a.board.street

/-- The cards revealed on `s`: the hole on preflop, the flop's three, a turn, a river. -/
def
  revealed
    (a : Arrangement)
    (s : Street)
  :
    List Card
  :=
    (a.vec.drop (s.nObserved - s.nRevealed)).take s.nRevealed

/-- Hole, flop, turn and river as sets; a street not dealt is empty. -/
def
  streets
    (a : Arrangement)
  :
    Vector Hand 4
  :=
    #v[.pref, .flop, .turn, .rive].map (Hand.ofList ∘ a.revealed)


/-- The draws that dealt the board, street by street. -/
def
  draws
    (a : Arrangement)
  :
    List Action
  :=
    ([Street.flop, .turn, .rive].filter (·.toNat ≤ a.street.toNat)).map fun s => .draw (Hand.ofList (a.revealed s))

end Arrangement
end Nlhe
