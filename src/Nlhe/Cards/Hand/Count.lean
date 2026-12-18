import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.OfRank
import Nlhe.Cards.Hand.Of

namespace Nlhe

namespace Hand

/-- How many cards of one rank. -/
def
  count
    (h : Hand)
    (r : Rank)
  :
    Nat
  :=
    (h.inter (ofRank r)).size

theorem
  count_eq
    (h : Hand)
    (r : Rank)
  :
    h.count r = (h.toFinset.filter (·.rank = r)).card
  :=
    by
    simp only [
      count,
      size,
      toFinset_inter,
      toFinset_ofRank,
      Finset.inter_filter,
      Finset.inter_univ
    ]

/-- Set bits of each nibble, packed four bits apiece into one word. -/
private def
  countNibble
    (x : UInt64)
  :
    Nat
  :=
    ((0x4332322132212110 : UInt64) >>> ((x &&& 15) <<< 2) &&& 15).toNat

theorem
  countNibble_eq
    (x : UInt64)
  :
    countNibble x = Bits.ones 4 x.toNat
  :=
    by
    have table : ∀ n : Fin 16, countNibble n.val.toUInt64 = Bits.ones 4 n.val := by
      simp only [Bits.ones, Finset.sum_range_succ, Finset.sum_range_zero]
      decide
    have low : (x &&& 15).toNat < 16 := by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have same : countNibble x = countNibble (x &&& 15) := by simp [countNibble, UInt64.and_assoc]
    have mod : (x &&& 15).toNat = x.toNat % 2 ^ 4 := by
      rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [same, ← ones_mod, ← mod, ← table ⟨_, low⟩]
    simp

/-- One nibble holds a rank's four cards. -/
def
  countBits
    (h : Hand)
    (r : Rank)
  :
    Nat
  :=
    countNibble (h.bits >>> (4 * r.toFin.val).toUInt64)

/-- The cards of rank `r` in `h` are the suits whose card `h` holds. -/
theorem
  filter_rank_eq_image
    (h : Hand)
    (r : Rank)
  :
    h.toFinset.filter (·.rank = r)
      = (Finset.univ.filter fun u : Suit => h.contains (Card.of r u)).image (Card.of r)
  :=
    by
    ext c
    simp only [
      Finset.mem_filter,
      mem_toFinset,
      Finset.mem_image,
      Finset.mem_univ,
      true_and
    ]
    constructor
    · rintro ⟨held, rfl⟩
      exact ⟨c.suit, by rwa [Card.of_rank_suit], Card.of_rank_suit c⟩
    · rintro ⟨u, held, rfl⟩
      exact ⟨held, Card.rank_of _ _⟩

theorem
  toNat_toUInt64_four_mul
    (r : Rank)
  :
    (4 * r.toFin.val).toUInt64.toNat % 64 = 4 * r.toFin.val
  :=
    by
    have := r.toFin.isLt
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[csimp]
theorem
  count_eq_countBits
  :
    @count = @countBits
  :=
    by
    funext h r
    rw [
      count_eq,
      countBits,
      countNibble_eq,
      UInt64.toNat_shiftRight,
      toNat_toUInt64_four_mul,
      filter_rank_eq_image,
      Finset.card_image_of_injective _ fun a b same => by simpa using congrArg Card.suit same,
      Finset.card_filter,
      ← Suit.equivFin.symm.sum_comp,
      Fin.sum_univ_four
    ]
    simp only [
      Bits.ones,
      Finset.sum_range_succ,
      Finset.sum_range_zero,
      Nat.testBit_shiftRight,
      contains_eq,
      Card.index_of
    ]
    have ends : ∀ i : Fin 4, (Suit.equivFin.symm i).toFin = i := Suit.toFin_ofFin
    simp only [ends]
    cases h.bits.toNat.testBit (4 * r.toFin.val + 0) <;> cases h.bits.toNat.testBit (4 * r.toFin.val + 1) <;>
      cases h.bits.toNat.testBit (4 * r.toFin.val + 2) <;> cases h.bits.toNat.testBit (4 * r.toFin.val + 3) <;> rfl

end Hand
end Nlhe
