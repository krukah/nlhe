import Nlhe.Cards.Hand

namespace Nlhe

namespace Hand

/-- The engine's `Hand::from(u64)`: bits above the deck are dropped. -/
def
  ofBits
    (x : UInt64)
  :
    Hand
  :=
    ⟨x &&& deck, by
      rw [UInt64.toNat_and, deck_toNat, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)⟩

/-- The engine's `u64::from(hand)`. -/
def
  toBits
    (h : Hand)
  :
    UInt64
  :=
    h.bits

theorem
  toBits_lt
    (h : Hand)
  :
    h.toBits.toNat < 2 ^ 52
  :=
    h.small

theorem
  toBits_ofBits
    {x     : UInt64}
    (small : x.toNat < 2 ^ 52)
  :
    (ofBits x).toBits = x
  :=
    by
    apply UInt64.toNat_inj.mp
    rw [
      toBits,
      ofBits,
      UInt64.toNat_and,
      deck_toNat,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt small
    ]

@[simp]
theorem
  ofBits_toBits
    (h : Hand)
  :
    ofBits h.toBits = h
  :=
    by
    obtain ⟨b, small⟩ := h
    simp only [ofBits, toBits, mk.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, deck_toNat, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]

theorem
  contains_ofBits
    (x : UInt64)
    (c : Card)
  :
    (ofBits x).contains c = x.toNat.testBit c.index
  :=
    by
    rw [contains_eq]
    simp only [
      ofBits,
      UInt64.toNat_and,
      deck_toNat,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow,
      decide_eq_true c.index.isLt,
      Bool.true_and
    ]

theorem
  contains_iff_testBit
    (h : Hand)
    (c : Card)
  :
    h.contains c = h.toBits.toNat.testBit c.index
  :=
    contains_eq h c

end Hand
end Nlhe
