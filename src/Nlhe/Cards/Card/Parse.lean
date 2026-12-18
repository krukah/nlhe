import Nlhe.Cards.Card
import Nlhe.Cards.Card.Of

namespace Nlhe

namespace Card

/-- Reads `"As"`. -/
def
  parse?
  :
    List Char → Option Card
  | [r, s] => do pure (of (← Rank.parse? r) (← Suit.parse? s))
  | _ => none

/-- Reads concatenated cards, `"AsKh 2c"`, ignoring whitespace: the engine's `Card::parse`. -/
def
  parseAll?
    (s : String)
  :
    Option (List Card)
  :=
    go (s.toList.filter fun c => !c.isWhitespace)
where
  go : List Char → Option (List Card)
    | [] => some []
    | r :: s :: rest => do
      let card ← parse? [r, s]
      let tail ← go rest
      pure (card :: tail)
    | _ => none

end Card
end Nlhe
