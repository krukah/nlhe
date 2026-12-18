import Nlhe.Cards.Hand.Suit

namespace Nlhe

namespace Hand

/-- The cards of one suit: the engine's `hand.of(&suit)`. -/
def
  «of»
    (h : Hand)
    (u : Suit)
  :
    Hand
  :=
    h.inter (ofSuit u)

@[simp]
theorem
  toFinset_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).toFinset = h.toFinset.filter (·.suit = u)
  :=
    by
    ext
    simp [«of»]

end Hand
end Nlhe
