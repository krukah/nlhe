import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Size

namespace Nlhe

namespace Hand

/-! ### Suits and ranks -/

def
  suitWord
  :
    Suit → UInt64
  | .c => 0x1111111111111 | .d => 0x2222222222222 | .h => 0x4444444444444 | .s => 0x8888888888888

theorem
  suitWord_small
  :
    ∀ u, (suitWord u).toNat < 2 ^ 52
  :=
    by
    decide

theorem
  suitWord_testBit
  :
    ∀ i : Fin 52, ∀ u, (suitWord u).toNat.testBit i = decide ((Card.ofIndex i).suit = u)
  :=
    by
    decide

/-- The thirteen cards of a suit: the engine's `u64::from(suit)`. -/
def
  ofSuit
    (u : Suit)
  :
    Hand
  :=
    ⟨suitWord u, suitWord_small u⟩

@[simp]
theorem
  contains_ofSuit
    (u : Suit)
    (c : Card)
  :
    (ofSuit u).contains c = decide (c.suit = u)
  :=
    by
    simpa [contains_eq, ofSuit] using suitWord_testBit c.index u

@[simp]
theorem
  toFinset_ofSuit
    (u : Suit)
  :
    (ofSuit u).toFinset = Finset.univ.filter (·.suit = u)
  :=
    by
      ext
      simp

end Hand
end Nlhe
