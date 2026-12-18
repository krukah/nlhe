import Nlhe.Evaluation.Evaluator.Run

namespace Nlhe

namespace Evaluator

theorem
  testBit_low13
    (i : Nat)
  :
    (0b1111111111111 : Nat).testBit i = decide (i < 13)
  :=
    by
    rw [show (0b1111111111111 : Nat) = 2 ^ 13 - 1 from rfl, Nat.testBit_two_pow_sub_one]

/-- The word and the number agree on the thirteen rank bits. -/
theorem
  straights_toUInt16
    (ranks : Nat)
  :
    straights ranks &&& 0b1111111111111 = (straightsWord ranks.toUInt16).toNat
  :=
    by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [
      UInt16.toNat_and,
      Nat.testBit_and,
      Nat.testBit_shiftLeft,
      testBit_low13,
      testBit_toUInt16,
      show (0x1FFF : UInt16).toNat = 0b1111111111111 from rfl,
      testBit_shiftLeft_toUInt16 ranks 1 i (by decide),
      testBit_shiftLeft_toUInt16 ranks 2 i (by decide),
      testBit_shiftLeft_toUInt16 ranks 3 i (by decide),
      testBit_shiftLeft_toUInt16 ranks 4 i (by decide)
    ]
    by_cases small : i < 13
    · have : i < 16 := by omega
      simp [small, this, Bool.and_assoc]
    · simp [small]

/-- The wheel test on the word. -/
theorem
  wheel_toUInt16
    (ranks : Nat)
  :
    (wheel &&& ranks = wheel) ↔ ((0x100F : UInt16) &&& ranks.toUInt16 == 0x100F) = true
  :=
    by
    have lower : wheel &&& ranks = ((0x100F : UInt16) &&& ranks.toUInt16).toNat := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [
        UInt16.toNat_and,
        Nat.testBit_and,
        Nat.testBit_and,
        testBit_toUInt16,
        show (0x100F : UInt16).toNat = wheel from rfl
      ]
      by_cases small : i < 16
      · simp [small]
      · have : wheel.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small)))
        simp [this]
    rw [lower, beq_iff_eq, ← UInt16.toNat_inj]
    rfl

theorem
  ofMask?_low13
    (m : Nat)
  :
    Rank.ofMask? m = Rank.ofMask? (m &&& 0b1111111111111)
  :=
    ofMask?_congr fun i lt => by
      rw [Nat.testBit_and, testBit_low13, decide_eq_true lt, Bool.and_true]

@[csimp]
theorem
  run_eq_runBits
  :
    @run = @runBits
  :=
    by
    funext ranks
    unfold run runBits
    dsimp only
    rw [ofMask?_low13 (straights ranks), straights_toUInt16]
    by_cases zero : straightsWord ranks.toUInt16 = 0
    · simp only [
        zero,
        UInt16.toNat_zero,
        ne_eq,
        not_true_eq_false,
        ite_false,
        bne_self_eq_false,
        Bool.false_eq_true,
        wheel_toUInt16
      ]
    · have : (straightsWord ranks.toUInt16).toNat ≠ 0 :=
        fun eq => zero (UInt16.toNat_inj.mp (eq.trans UInt16.toNat_zero.symm))
      have ne : (straightsWord ranks.toUInt16 != 0) = true := bne_iff_ne.mpr zero
      simp only [
        ne_eq,
        this,
        ne,
        not_false_eq_true,
        ↓reduceIte
      ]

end Evaluator
end Nlhe
