import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Of

namespace Nlhe

namespace Hand

/-! ### Ranks present -/

/-- The engine's bit trick: fold each four-bit rank group onto its low bit, then gather the
thirteen low bits into a 13-bit mask. -/
def
  ranksWord
    (x : UInt64)
  :
    UInt64
  :=
    let x := x ||| (x >>> 1)
    let x := x ||| (x >>> 2)
    let x := x &&& (0x1111111111111 : UInt64)
    (x &&& (0x1 : UInt64)) ||| ((x >>> 3) &&& (0x2 : UInt64)) ||| ((x >>> 6) &&& (0x4 : UInt64)) |||
      ((x >>> 9) &&& (0x8 : UInt64)) ||| ((x >>> 12) &&& (0x10 : UInt64)) ||| ((x >>> 15) &&& (0x20 : UInt64)) |||
      ((x >>> 18) &&& (0x40 : UInt64)) ||| ((x >>> 21) &&& (0x80 : UInt64)) ||| ((x >>> 24) &&& (0x100 : UInt64)) |||
      ((x >>> 27) &&& (0x200 : UInt64)) ||| ((x >>> 30) &&& (0x400 : UInt64)) ||| ((x >>> 33) &&& (0x800 : UInt64)) |||
      ((x >>> 36) &&& (0x1000 : UInt64))

theorem
  ranksWord_testBit
    (x : UInt64)
  :
    ∀ k : Fin 13, (ranksWord x).toNat.testBit k =
      (x.toNat.testBit (4 * k) || x.toNat.testBit (4 * k + 1) || x.toNat.testBit (4 * k + 2) ||
        x.toNat.testBit (4 * k + 3))
  :=
    by
    intro ⟨k, lt⟩
    simp only [
      ranksWord,
      UInt64.toNat_or,
      UInt64.toNat_and,
      UInt64.toNat_shiftRight,
      Nat.testBit_or,
      Nat.testBit_and,
      Nat.testBit_shiftRight,
      UInt64.reduceToNat,
      Nat.reduceMod
    ]
    interval_cases k <;> simp [Nat.testBit, Bool.or_assoc]

theorem
  ranksWord_lt
    (x : UInt64)
  :
    (ranksWord x).toNat < 2 ^ 13
  :=
    by
    have term : ∀ y c : UInt64, c.toNat < 2 ^ 13 → (y &&& c).toNat < 2 ^ 13 := fun y c lt => by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right lt
    simp only [ranksWord, UInt64.toNat_or]
    repeat' apply Nat.or_lt_two_pow
    all_goals (
      apply term
      decide)

/-- Suits collapsed away: the engine's `hand.ranks()`, with bit `r` set exactly when the hand
holds a card of rank `r`. -/
def
  ranks
    (h : Hand)
  :
    UInt16
  :=
    (ranksWord h.bits).toUInt16

theorem
  ranks_lt
    (h : Hand)
  :
    h.ranks.toNat < 2 ^ 13
  :=
    by
    rw [ranks, UInt64.toNat_toUInt16, Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide))]
    exact ranksWord_lt _

private theorem
  exists_rank
    (h : Hand)
    (r : Rank)
  :
    (∃ c ∈ h.toFinset, c.rank = r) ↔
      ∃ u : Suit, h.bits.toNat.testBit (4 * r.toFin.val + u.toFin.val) = true
  :=
    by
    constructor
    · rintro ⟨c, mem, rfl⟩
      exact ⟨c.suit, by
        rw [mem_toFinset, contains_eq, Card.index_val] at mem
        exact mem⟩
    · rintro ⟨u, set⟩
      exact ⟨Card.of r u, by
        rw [mem_toFinset, contains_eq, Card.index_of]
        exact set, Card.rank_of r u⟩

theorem
  testBit_ranks
    (h : Hand)
    (r : Rank)
  :
    h.ranks.toNat.testBit r.toFin = decide (∃ c ∈ h.toFinset, c.rank = r)
  :=
    by
    rw [ranks, UInt64.toNat_toUInt16, Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide)), ranksWord_testBit]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, exists_rank]
    simp only [Bool.or_eq_true]
    constructor
    · rintro (((set | set) | set) | set)
      exacts [⟨.c, set⟩, ⟨.d, set⟩, ⟨.h, set⟩, ⟨.s, set⟩]
    · rintro ⟨u, set⟩
      cases u
      exacts [Or.inl (Or.inl (Or.inl set)), Or.inl (Or.inl (Or.inr set)), Or.inl (Or.inr set), Or.inr set]

end Hand
end Nlhe
