import Nlhe.Cards.Hand.Ops

namespace Nlhe

namespace Hand

@[simp]
theorem
  contains_full
    (c : Card)
  :
    full.contains c = true
  :=
    by
    simp only [contains_eq, full, deck_toNat, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true c.index.isLt

@[simp]
theorem
  contains_inter
    (a   : Hand)
    (b   : Hand)
    (c   : Card)
  :
    (a.inter b).contains c = (a.contains c && b.contains c)
  :=
    by
    simp [contains_eq, inter]

@[simp]
theorem
  contains_complement
    (h : Hand)
    (c : Card)
  :
    h.complement.contains c = !h.contains c
  :=
    by
    have := c.index.isLt
    simp only [
      contains_eq,
      complement,
      UInt64.toNat_xor,
      deck_toNat,
      Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,
      this,
      decide_true,
      Bool.xor_true
    ]

@[simp]
theorem
  contains_remove
    (h   : Hand)
    (c   : Card)
    (d   : Card)
  :
    (h.remove c).contains d = (h.contains d && !decide (c = d))
  :=
    by
    have lt := d.index.isLt
    have one := contains_ofCard c d
    simp only [contains_eq, ofCard, bit_toNat] at one
    simp only [
      contains_eq,
      remove,
      UInt64.toNat_and,
      UInt64.toNat_xor,
      bit_toNat,
      deck_toNat,
      Nat.testBit_and,
      Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,
      one,
      decide_eq_true lt,
      Bool.xor_true
    ]

end Hand
end Nlhe
