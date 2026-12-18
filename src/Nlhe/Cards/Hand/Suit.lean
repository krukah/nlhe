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

private def
  rankWord
    (r : Rank)
  :
    UInt64
  :=
    0xF <<< (4 * r.toFin.val).toUInt64

private theorem
  rankWord_small
  :
    ∀ r, (rankWord r).toNat < 2 ^ 52
  :=
    by
    decide

private theorem
  rankWord_testBit
  :
    ∀ i : Fin 52, ∀ r, (rankWord r).toNat.testBit i = decide ((Card.ofIndex i).rank = r)
  :=
    by
    decide

/-- The four cards of a rank: the engine's `u64::from(rank)`. -/
def
  ofRank
    (r : Rank)
  :
    Hand
  :=
    ⟨rankWord r, rankWord_small r⟩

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
  contains_ofRank
    (r : Rank)
    (c : Card)
  :
    (ofRank r).contains c = decide (c.rank = r)
  :=
    by
    simpa [contains_eq, ofRank] using rankWord_testBit c.index r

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

@[simp]
theorem
  toFinset_ofRank
    (r : Rank)
  :
    (ofRank r).toFinset = Finset.univ.filter (·.rank = r)
  :=
    by
      ext
      simp

/-- The cards of one suit: the engine's `hand.of(&suit)`. -/
def
  «of»
    (h : Hand)
    (u : Suit)
  :
    Hand
  :=
    h.inter (ofSuit u)

@[simp]
theorem
  toFinset_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).toFinset = h.toFinset.filter (·.suit = u)
  :=
    by
    ext
    simp [«of»]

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

@[csimp]
theorem
  count_eq_countBits
  :
    @count = @countBits
  :=
    by
    funext h r
    have shift : ((4 * r.toFin.val).toUInt64.toNat % 64) = 4 * r.toFin.val := by
      have := r.toFin.isLt
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have cards :
        h.toFinset.filter (·.rank = r)
          = (Finset.univ.filter fun u : Suit => h.contains (Card.of r u)).image (Card.of r) := by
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
    rw [
      count_eq,
      countBits,
      countNibble_eq,
      UInt64.toNat_shiftRight,
      shift,
      cards,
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
