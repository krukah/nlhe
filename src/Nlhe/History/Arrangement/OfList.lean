import Nlhe.History.Arrangement
import Nlhe.History.Arrangement.Parts

namespace Nlhe

namespace Arrangement

/-- A hole and a board, if they share no card. -/
def
  ofParts?
    (pocket : Hole)
    (board  : Board)
  :
    Option Arrangement
  :=
    if apart : pocket.toHand.overlaps board.toHand = false then some (ofParts pocket board apart) else none

/-- Two hole cards, then the board as dealt: the engine's `From<Vec<Card>>`, checked. -/
def
  ofList?
  :
    List Card → Option Arrangement
  | a :: b :: rest => do ofParts? (← Hole.ofCards? a b) (← Board.ofList? rest)
  | _ => none

end Arrangement
end Nlhe
