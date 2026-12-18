import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Bits
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Of

namespace Nlhe

namespace Hand

/-! ### Moving a suit -/

theorem
  suit_eq_iff
    (c : Card)
    (t : Suit)
  :
    c.suit = t ↔ c.index.val % 4 = t.toFin.val
  :=
    by
    have ct := Card.suit_toFin c
    exact ⟨fun eq => by rw [← ct, eq], fun eq => Suit.toFin_injective (Fin.ext (by rw [ct, eq]))⟩

theorem
  testBit_suitWord
    (u : Suit)
    (j : Nat)
  :
    (suitWord u).toNat.testBit j = decide (j < 52 ∧ j % 4 = u.toFin.val)
  :=
    by
    by_cases lt : j < 52
    · have := suitWord_testBit ⟨j, lt⟩ u
      simp only at this
      simp [this, suit_eq_iff, lt]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (suitWord_small u) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [lt]

/-- The cards of suit `u`, moved rank for rank to suit `t`, by one shift of the word: the engine's
`Permutation::shift`. -/
def
  moveSuit
    (h   : Hand)
    (u   : Suit)
    (t   : Suit)
  :
    Hand
  :=
    let y := h.bits &&& suitWord u
    ofBits (if u.toFin ≤ t.toFin then y <<< (t.toFin.val - u.toFin.val).toUInt64
      else y >>> (u.toFin.val - t.toFin.val).toUInt64)

/-- Every suit `u` moved to `f u`: the engine's `Permutation::image` when `f` is a relabeling. -/
def
  relabel
    (f : Suit → Suit)
    (h : Hand)
  :
    Hand
  :=
    ((h.moveSuit .c (f .c)).union (h.moveSuit .d (f .d))).union ((h.moveSuit .h (f .h)).union (h.moveSuit .s (f .s)))

end Hand
end Nlhe
