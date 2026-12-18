import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Count
import Nlhe.Cards.Hand.Of
import Nlhe.Cards.Hand.Ranks
import Nlhe.Word.Members

namespace Nlhe

namespace Hand

/-! ### Ranks by multiplicity -/

/-- In each rank's nibble, the low bit says whether at least `n` of its four cards are held. -/
private def
  nibbleAtLeast
    (x : UInt64)
  :
    Nat → UInt64
  | 0 => 0x1111111111111
  | 1 => x ||| x >>> 1 ||| x >>> 2 ||| x >>> 3
  | 2 => x &&& x >>> 1 ||| x &&& x >>> 2 ||| x &&& x >>> 3 ||| x >>> 1 &&& x >>> 2 ||| x >>> 1 &&& x >>> 3 |||
      x >>> 2 &&& x >>> 3
  | 3 => x &&& x >>> 1 &&& x >>> 2 ||| x &&& x >>> 1 &&& x >>> 3 ||| x &&& x >>> 2 &&& x >>> 3 |||
      x >>> 1 &&& x >>> 2 &&& x >>> 3
  | 4 => x &&& x >>> 1 &&& x >>> 2 &&& x >>> 3
  | _ => 0

/-- The ranks held at least `n` times, as a 13-bit mask: the engine's rank-count masks. -/
@[inline]
def
  atLeast
    (h : Hand)
    (n : Nat)
  :
    UInt16
  :=
    (ranksWord (nibbleAtLeast h.bits n &&& 0x1111111111111)).toUInt16

private theorem
  count_bits
    (h : Hand)
    (r : Rank)
  :
    h.count r =
      (h.bits.toNat.testBit (4 * r.toFin.val)).toNat + (h.bits.toNat.testBit (4 * r.toFin.val + 1)).toNat +
        (h.bits.toNat.testBit (4 * r.toFin.val + 2)).toNat + (h.bits.toNat.testBit (4 * r.toFin.val + 3)).toNat
  :=
    by
    have shift : ((4 * r.toFin.val).toUInt64.toNat % 64) = 4 * r.toFin.val := by
      have := r.toFin.isLt
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [
      congrFun (congrFun count_eq_countBits h) r,
      countBits,
      countNibble_eq,
      UInt64.toNat_shiftRight,
      shift
    ]
    simp only [
      Bits.ones,
      Finset.sum_range_succ,
      Finset.sum_range_zero,
      Nat.testBit_shiftRight,
      Nat.zero_add,
      Nat.add_zero
    ]

theorem
  atLeast_lt
    (h : Hand)
    (n : Nat)
  :
    (h.atLeast n).toNat < 2 ^ 13
  :=
    by
    rw [atLeast, UInt64.toNat_toUInt16, Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide))]
    exact ranksWord_lt _

private theorem
  testBit_nibbles
  :
    ∀ i : Fin 64,
      (0x1111111111111 : UInt64).toNat.testBit i = decide (i.val < 52 ∧ i.val % 4 = 0)
  :=
    by
    decide

private theorem
  testBit_nibbles_add
    {k     : Nat}
    (lt    : k < 13)
    {i     : Nat}
    (small : i < 4 := by decide)
  :
    (0x1111111111111 : UInt64).toNat.testBit (4 * k + i) = decide (i = 0)
  :=
    by
    rw [testBit_nibbles ⟨4 * k + i, by omega⟩]
    exact decide_eq_decide.mpr (show 4 * k + i < 52 ∧ (4 * k + i) % 4 = 0 ↔ i = 0 by omega)

private theorem
  testBit_nibbles_mul
    {k  : Nat}
    (lt : k < 13)
  :
    (0x1111111111111 : UInt64).toNat.testBit (4 * k) = true
  :=
    by
    simpa using testBit_nibbles_add lt (i := 0)

/-- Bit `r` of `atLeast h n` is set exactly when the hand holds at least `n` cards of rank `r`. -/
theorem
  testBit_atLeast
    (h : Hand)
    (n : Nat)
    (r : Rank)
  :
    (h.atLeast n).toNat.testBit r.toFin = decide (n ≤ h.count r)
  :=
    by
    rw [
      atLeast,
      UInt64.toNat_toUInt16,
      Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide)),
      ranksWord_testBit,
      count_bits
    ]
    generalize r.toFin = k
    simp only [
      UInt64.toNat_and,
      Nat.testBit_and,
      testBit_nibbles_mul k.isLt,
      testBit_nibbles_add k.isLt (i := 1),
      testBit_nibbles_add k.isLt (i := 2),
      testBit_nibbles_add k.isLt (i := 3),
      Bool.and_true
    ]
    rcases n with _ | _ | _ | _ | _ | n
    · rw [nibbleAtLeast, testBit_nibbles_mul k.isLt]
      simp
    all_goals simp only [nibbleAtLeast, word]
    all_goals
      try simp only [Nat.add_comm 1 (4 * k), Nat.add_comm 2 (4 * k), Nat.add_comm 3 (4 * k)]
      cases h.bits.toNat.testBit (4 * k) <;> cases h.bits.toNat.testBit (4 * k + 1) <;>
        cases h.bits.toNat.testBit (4 * k + 2) <;> cases h.bits.toNat.testBit (4 * k + 3) <;> simp

end Hand
end Nlhe
