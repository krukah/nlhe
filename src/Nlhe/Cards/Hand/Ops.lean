import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset

namespace Nlhe

namespace Hand

/-! ### Set operations, one instruction each -/

/-- Every card: the engine's `Hand::from(Hand::mask())`. -/
def
  full
  :
    Hand
  :=
    ⟨deck, by decide⟩

def
  inter
    (a : Hand)
    (b : Hand)
  :
    Hand
  :=
    ⟨a.bits &&& b.bits, by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left a.small⟩

/-- The engine's `hand.complement()`. -/
def
  complement
    (h : Hand)
  :
    Hand
  :=
    ⟨h.bits ^^^ deck, by
      rw [UInt64.toNat_xor, deck_toNat]
      exact Nat.xor_lt_two_pow h.small (by decide)⟩

/-- The engine's `hand.remove(card)`. -/
def
  remove
    (h : Hand)
    (c : Card)
  :
    Hand
  :=
    ⟨h.bits &&& (bit c.index ^^^ deck), by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left h.small⟩

/-- The engine's `Hand::overlaps`: some card is in both. -/
def
  overlaps
    (a : Hand)
    (b : Hand)
  :
    Bool
  :=
    a.bits &&& b.bits != 0

def
  subset
    (a : Hand)
    (b : Hand)
  :
    Bool
  :=
    a.bits &&& b.bits == a.bits

end Hand
end Nlhe
