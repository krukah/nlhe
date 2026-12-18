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

@[simp]
theorem
  toFinset_full
  :
    full.toFinset = Finset.univ
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_inter
    (a : Hand)
    (b : Hand)
  :
    (a.inter b).toFinset = a.toFinset ∩ b.toFinset
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_complement
    (h : Hand)
  :
    h.complement.toFinset = h.toFinsetᶜ
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_remove
    (h : Hand)
    (c : Card)
  :
    (h.remove c).toFinset = h.toFinset.erase c
  :=
    by
    ext d
    by_cases same : c = d <;> simp [same, Ne.symm]

theorem
  bits_eq_zero
    {h : Hand}
  :
    h.bits = 0 ↔ h = empty
  :=
    by
    constructor
    · intro zero
      cases h
      simp_all [empty]
    · intro eq
      subst eq
      rfl

theorem
  overlaps_toBits
    (a : Hand)
    (b : Hand)
  :
    a.overlaps b = (a.toBits &&& b.toBits != 0)
  :=
    rfl

theorem
  overlaps_iff
    (a : Hand)
    (b : Hand)
  :
    a.overlaps b = true ↔ ¬Disjoint a.toFinset b.toFinset
  :=
    by
    have : a.bits &&& b.bits = (a.inter b).bits := rfl
    rw [
      overlaps,
      bne_iff_ne,
      ne_eq,
      this,
      bits_eq_zero,
      ← toFinset_injective.eq_iff,
      toFinset_inter,
      toFinset_empty,
      Finset.disjoint_iff_inter_eq_empty
    ]

theorem
  subset_iff
    (a : Hand)
    (b : Hand)
  :
    a.subset b = true ↔ a.toFinset ⊆ b.toFinset
  :=
    by
    have : a.bits &&& b.bits = (a.inter b).bits := rfl
    have same : a.subset b = true ↔ a.inter b = a := by
      rw [subset, beq_iff_eq, this]
      exact ⟨fun eq => by
        cases a
        simp_all [inter], fun eq => congrArg bits eq⟩
    rw [same, ← toFinset_injective.eq_iff, toFinset_inter, Finset.inter_eq_left]

end Hand
end Nlhe
