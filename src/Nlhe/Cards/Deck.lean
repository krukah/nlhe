import Nlhe.Cards.Hole

namespace Nlhe

/-- The cards not yet in play, laid out as in the engine: one `Hand` word. The layout is
private; outside this file a deck is its `toHand` (`equivHand : Deck ≃ Hand`). -/
structure
  Deck
  where
    private ofHand' ::
    private hand : Hand

namespace Deck

/-- The engine's `Deck::from(hand)`. -/
def
  ofHand
    (h : Hand)
  :
    Deck
  :=
    ⟨h⟩

/-- The engine's `Hand::from(deck)`. -/
def
  toHand
    (d : Deck)
  :
    Hand
  :=
    d.hand

@[simp]
theorem
  toHand_ofHand
    (h : Hand)
  :
    (ofHand h).toHand = h
  :=
    rfl

@[simp]
theorem
  ofHand_toHand
    (d : Deck)
  :
    ofHand d.toHand = d
  :=
    rfl

/-- A deck is the hand of cards left in it. -/
def
  equivHand
  :
    Deck ≃ Hand
  :=
    ⟨toHand, ofHand, ofHand_toHand, toHand_ofHand⟩

/-- The engine's `Deck::new()`. -/
def
  full
  :
    Deck
  :=
    ⟨.full⟩

def
  size
    (d : Deck)
  :
    Nat
  :=
    d.hand.size

theorem
  size_eq
    (d : Deck)
  :
    d.size = d.toHand.size
  :=
    rfl

def
  contains
    (d : Deck)
    (c : Card)
  :
    Bool
  :=
    d.hand.contains c

end Deck
end Nlhe
