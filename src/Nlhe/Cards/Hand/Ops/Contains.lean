import Nlhe.Cards.Hand.Ops
import Nlhe.Word.Members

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
      deck_toNat,
      word,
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
      bit_toNat,
      deck_toNat,
      word,
      one,
      decide_eq_true lt,
      Bool.xor_true
    ]

end Hand
end Nlhe
