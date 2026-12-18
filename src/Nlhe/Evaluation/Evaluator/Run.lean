import Nlhe.Evaluation.Evaluator

namespace Nlhe

namespace Evaluator

/-- Only the thirteen rank bits of a mask are read. -/
theorem
  ofMask?_congr
    {m    : Nat}
    {m'   : Nat}
    (same : ∀ i < 13, m.testBit i = m'.testBit i)
  :
    Rank.ofMask? m = Rank.ofMask? m'
  :=
    by
    unfold Rank.ofMask?
    congr 1
    funext r
    exact same _ r.toFin.isLt

/-- `run` on a sixteen-bit word. -/
def
  runBits
    (ranks : Nat)
  :
    Option Rank
  :=
    let r := ranks.toUInt16
    let bits := r &&& (r <<< 1) &&& (r <<< 2) &&& (r <<< 3) &&& (r <<< 4) &&& 0x1FFF
    if bits != 0 then Rank.ofMask? bits.toNat
    else if (0x100F : UInt16) &&& r == 0x100F then some .five
    else none

@[csimp]
theorem
  run_eq_runBits
  :
    @run = @runBits
  :=
    by
    funext ranks
    have low :
        ∀ i, ranks.toUInt16.toNat.testBit i = (decide (i < 16) && ranks.testBit i) := fun i => by
      rw [Nat.toUInt16_eq, UInt16.toNat_ofNat', Nat.testBit_mod_two_pow]
    have shifted :
        ∀ (k : UInt16) i, k.toNat < 16 → (ranks.toUInt16 <<< k).toNat.testBit i =
          (decide (i < 16) && decide (k.toNat ≤ i) && ranks.testBit (i - k.toNat)) := fun k i small => by
      rw [
        UInt16.toNat_shiftLeft,
        Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft,
        low,
        Nat.mod_eq_of_lt small
      ]
      by_cases hi : i < 16
      · have : i - k.toNat < 16 := by omega
        simp [hi, this]
      · simp [hi]
    have bits :
        (ranks &&& ranks <<< 1 &&& ranks <<< 2 &&& ranks <<< 3 &&& ranks <<< 4) &&& 0b1111111111111
          = (ranks.toUInt16 &&& ranks.toUInt16 <<< 1 &&& ranks.toUInt16 <<< 2 &&& ranks.toUInt16 <<< 3 &&&
          ranks.toUInt16 <<< 4 &&& 0x1FFF).toNat := by
      apply Nat.eq_of_testBit_eq
      intro i
      have mask : (0b1111111111111 : Nat).testBit i = decide (i < 13) := by
        rw [show (0b1111111111111 : Nat) = 2 ^ 13 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp only [
        UInt16.toNat_and,
        Nat.testBit_and,
        Nat.testBit_shiftLeft,
        mask,
        low,
        show (0x1FFF : UInt16).toNat = 0b1111111111111 from rfl,
        shifted 1 i (by decide),
        shifted 2 i (by decide),
        shifted 3 i (by decide),
        shifted 4 i (by decide)
      ]
      have one : (1 : UInt16).toNat = 1 := rfl
      have two : (2 : UInt16).toNat = 2 := rfl
      have three : (3 : UInt16).toNat = 3 := rfl
      have four : (4 : UInt16).toNat = 4 := rfl
      by_cases small : i < 13
      · have : i < 16 := by omega
        simp [
          small,
          this,
          one,
          two,
          three,
          four,
          Bool.and_assoc
        ]
      · simp [small]
    have wheels :
        (wheel &&& ranks = wheel)
          ↔ ((0x100F : UInt16) &&& ranks.toUInt16 == 0x100F) = true := by
      have lower : wheel &&& ranks = ((0x100F : UInt16) &&& ranks.toUInt16).toNat := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [
          UInt16.toNat_and,
          Nat.testBit_and,
          Nat.testBit_and,
          low,
          show (0x100F : UInt16).toNat = wheel from rfl
        ]
        by_cases small : i < 16
        · simp [small]
        · have : wheel.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small)))
          simp [this]
      rw [lower, beq_iff_eq, ← UInt16.toNat_inj]
      rfl
    unfold run runBits
    dsimp only
    generalize ranks &&& ranks <<< 1 &&& ranks <<< 2 &&& ranks <<< 3 &&& ranks <<< 4 = whole at bits ⊢
    generalize ranks.toUInt16 &&& ranks.toUInt16 <<< 1 &&& ranks.toUInt16 <<< 2 &&& ranks.toUInt16 <<< 3 &&&
      ranks.toUInt16 <<< 4 &&& 0x1FFF = word at bits ⊢
    have masked : Rank.ofMask? whole = Rank.ofMask? (whole &&& 0b1111111111111) := ofMask?_congr fun i lt => by
      rw [
        Nat.testBit_and,
        show (0b1111111111111 : Nat) = 2 ^ 13 - 1 from rfl,
        Nat.testBit_two_pow_sub_one,
        decide_eq_true lt,
        Bool.and_true
      ]
    rw [masked, bits]
    by_cases zero : word = 0
    · simp only [
        zero,
        UInt16.toNat_zero,
        ne_eq,
        not_true_eq_false,
        ite_false,
        bne_self_eq_false,
        Bool.false_eq_true,
        wheels
      ]
    · have : word.toNat ≠ 0 := fun eq => zero (UInt16.toNat_inj.mp (eq.trans UInt16.toNat_zero.symm))
      simp [zero, this]

end Evaluator
end Nlhe
