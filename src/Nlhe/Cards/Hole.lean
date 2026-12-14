import Nlhe.Cards.Hand

namespace Nlhe

/-- A player's two private cards: two distinct cards, held low then high, so a hole of one card
or of the same card twice does not exist. -/
structure Hole where
  lo : Card
  hi : Card
  lt : lo.index < hi.index
  deriving DecidableEq

namespace Hole

def ofCards? (a b : Card) : Option Hole :=
  if h : a.index < b.index then some ⟨a, b, h⟩
  else if h : b.index < a.index then some ⟨b, a, h⟩
  else none

/-- The `i`-th pair off the top of a sorted deck: a placeholder deal for walks that never read
the cards. -/
def placeholder (i : Fin 26) : Hole :=
  ⟨Card.ofIndex ⟨2 * i.val, by omega⟩, Card.ofIndex ⟨2 * i.val + 1, by omega⟩, by
    rw [Card.index_ofIndex, Card.index_ofIndex]
    show 2 * i.val < 2 * i.val + 1
    omega⟩

def toHand (h : Hole) : Hand := (Hand.ofCard h.lo).union (Hand.ofCard h.hi)

def parse? (s : String) : Option Hole :=
  match Card.parseAll? s with
  | some [a, b] => ofCards? a b
  | _ => none

instance : ToString Hole := ⟨fun h => toString h.toHand⟩

instance : Repr Hole := ⟨fun h _ => toString h⟩

instance : Inhabited Hole := ⟨placeholder 0⟩

end Hole
end Nlhe
