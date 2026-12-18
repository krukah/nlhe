import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset.Ops
import Nlhe.Cards.Hand.Bits
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Ops.ToFinset

namespace Nlhe

namespace Hand

/-! ### Size, by a table of byte counts -/

private theorem
  ones_shift
    (a : Nat)
    (b : Nat)
    (n : Nat)
  :
    Bits.ones (a + b) n = Bits.ones a n + Bits.ones b (n >>> a)
  :=
    by
    simp [Bits.ones, Finset.sum_range_add, Nat.testBit_shiftRight]

theorem
  ones_mod
    (w : Nat)
    (n : Nat)
  :
    Bits.ones w (n % 2 ^ w) = Bits.ones w n
  :=
    Finset.sum_congr rfl fun i mem => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp mem), Bool.true_and]

/-- Set bits of each byte. -/
private def
  byteCounts
  :
    Array Nat
  :=
    Array.ofFn (n := 256) fun b => Bits.ones 8 b

private def
  countByte
    (x : UInt64)
  :
    Nat
  :=
    byteCounts[(x &&& 255).toNat]'(by
      rw [UInt64.toNat_and, byteCounts, Array.size_ofFn]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

private theorem
  countByte_eq
    (x : UInt64)
  :
    countByte x = Bits.ones 8 x.toNat
  :=
    by
    have : (255 : UInt64).toNat = 2 ^ 8 - 1 := rfl
    simp only [countByte, byteCounts, Array.getElem_ofFn]
    rw [UInt64.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, ones_mod]

/-- The number of cards: the engine's `hand.size()`. -/
def
  size
    (h : Hand)
  :
    Nat
  :=
    h.toFinset.card

/-- Seven byte lookups cover the fifty-two bits. -/
private def
  sizeBits
    (h : Hand)
  :
    Nat
  :=
    countByte h.bits + countByte (h.bits >>> 8) + countByte (h.bits >>> 16) + countByte (h.bits >>> 24) +
      countByte (h.bits >>> 32) + countByte (h.bits >>> 40) + countByte (h.bits >>> 48)

/-- The number of cards is the number of set bits. -/
theorem
  size_eq_ones
    (h : Hand)
  :
    h.size = Bits.ones 52 h.toBits.toNat
  :=
    by
    rw [
      toBits,
      size,
      toFinset,
      Finset.card_filter,
      ← Card.equivFin.symm.sum_comp,
      Bits.ones,
      ← Fin.sum_univ_eq_sum_range
    ]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if h.contains (Card.ofIndex i) = true then 1 else 0) = _
    rw [contains_eq, Card.index_ofIndex]
    cases h.bits.toNat.testBit i <;> rfl

@[csimp]
theorem
  size_eq_sizeBits
  :
    @size = @sizeBits
  :=
    by
    funext h
    have high : Bits.ones 4 (h.bits.toNat >>> 52) = 0 := by
      simp [Bits.ones, Nat.testBit_shiftRight, testBit_high h (Nat.le_add_right 52 _)]
    have split := ones_shift 52 4 h.bits.toNat
    simp only [high, Nat.add_zero] at split
    rw [size_eq_ones, toBits, ← split, sizeBits]
    simp only [countByte_eq, UInt64.toNat_shiftRight]
    rw [
      show (52 + 4 : Nat) = 8 + 48 from rfl,
      ones_shift,
      show (48 : Nat) = 8 + 40 from rfl,
      ones_shift,
      show (40 : Nat) = 8 + 32 from rfl,
      ones_shift,
      show (32 : Nat) = 8 + 24 from rfl,
      ones_shift,
      show (24 : Nat) = 8 + 16 from rfl,
      ones_shift,
      show (16 : Nat) = 8 + 8 from rfl,
      ones_shift
    ]
    simp only [← Nat.shiftRight_add, Nat.add_assoc]
    rfl

@[simp]
theorem
  size_empty
  :
    empty.size = 0
  :=
    by
    simp [size]

@[simp]
theorem
  size_full
  :
    full.size = 52
  :=
    by
    simp [size]

theorem
  size_complement
    (h : Hand)
  :
    h.complement.size = 52 - h.size
  :=
    by
    simp [size, Finset.card_compl]

end Hand
end Nlhe
