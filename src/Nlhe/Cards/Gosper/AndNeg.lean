import Nlhe.Cards.Gosper

namespace Nlhe.Gosper

open Bits

theorem
  pred_odd
    (t : Nat)
    (w : Nat)
  :
    2 ^ t * (2 * w + 1) - 1 = 2 ^ t * (2 * w) + (2 ^ t - 1)
  :=
    by
    have one := Nat.one_le_two_pow (n := t)
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem
  lt_width
    {t     : Nat}
    {w     : Nat}
    (small : 2 ^ t * (2 * w + 1) < 2 ^ 64)
  :
    t < 64
  :=
    by
    by_contra ge
    have wide := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt ge)
    have grow := Nat.le_mul_of_pos_right (2 ^ t) (show 0 < 2 * w + 1 by omega)
    omega

/-- Bit `i` of `x &&& -x` for `x = 2 ^ t * (2 * w + 1)`, as a Boolean identity. -/
theorem
  lowest_bit
    (t    : Nat)
    (w    : Nat)
    (i    : Nat)
    (tlt  : t < 64)
  :
    (decide (i ≥ t) && (2 * w + 1).testBit (i - t) &&
      (decide (i < 64) && !if i < t then (2 ^ t - 1).testBit i else (2 * w).testBit (i - t))) = decide (t = i)
  :=
    by
    rcases Nat.lt_or_ge i t with lt | ge
    · simp [lt, Nat.not_le_of_lt lt, Nat.ne_of_gt lt]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ge
      cases k with
      | zero => simp [tlt]
      | succ k =>
        simp only [Nat.add_sub_cancel_left, Nat.testBit_succ]
        rw [show (2 * w + 1) / 2 = w by omega, show 2 * w / 2 = w by omega]
        cases w.testBit k <;> simp

theorem
  and_neg
    (t     : Nat)
    (w     : Nat)
    (small : 2 ^ t * (2 * w + 1) < 2 ^ 64)
  :
    2 ^ t * (2 * w + 1) &&& 2 ^ 64 - 2 ^ t * (2 * w + 1) = 2 ^ t
  :=
    by
    have pos : 0 < 2 ^ t * (2 * w + 1) := Nat.mul_pos (Nat.two_pow_pos t) (by omega)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [
      Nat.testBit_and,
      show 2 ^ 64 - 2 ^ t * (2 * w + 1) = 2 ^ 64 - (2 ^ t * (2 * w + 1) - 1 + 1) by omega,
      Nat.testBit_two_pow_sub_succ (by omega),
      pred_odd,
      Nat.testBit_two_pow_mul_add _ (Nat.sub_lt (Nat.two_pow_pos t) one_pos),
      Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow
    ]
    exact lowest_bit t w i (lt_width small)

theorem
  testBit_run
    (t : Nat)
    (k : Nat)
    (i : Nat)
  :
    (2 ^ t * (2 ^ k - 1)).testBit i = decide (t ≤ i ∧ i < t + k)
  :=
    by
    rw [Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
    by_cases le : t ≤ i
    · simp [le]
      omega
    · simp [le]

end Nlhe.Gosper
