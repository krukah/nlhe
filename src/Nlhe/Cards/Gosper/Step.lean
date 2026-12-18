import Nlhe.Cards.Gosper.AndNeg
import Nlhe.Cards.Gosper

namespace Nlhe.Gosper

open Bits

/-- `permute` on naturals: the lowest set bit, the carry through its run, and the run's
remainder shifted back down. -/
def
  step
    (x : Nat)
  :
    Nat
  :=
    let low := x &&& 2 ^ 64 - x
    let ripple := x + low
    (ripple ^^^ x) / 4 / low ||| ripple

theorem
  block_low
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    (small : block B t r < 2 ^ 64)
  :
    block B t r &&& 2 ^ 64 - block B t r = 2 ^ t
  :=
    by
    rw [block_odd] at small ⊢
    exact and_neg t _ small

theorem
  flip_bit
    (B : Nat)
    (t : Nat)
    (r : Nat)
    (i : Nat)
  :
    ((if i < t + r + 2 then decide (t + r + 1 = i) else B.testBit (i - (t + r + 2))) ^^
      if i < t + r + 2 then decide (t ≤ i ∧ i < t + (r + 1)) else B.testBit (i - (t + r + 2))) =
    decide (t ≤ i ∧ i < t + (r + 1 + 1))
  :=
    by
    by_cases lt : i < t + r + 2
    · by_cases edge : t + r + 1 = i
      · subst edge
        simp [lt, show ¬t + r + 1 < t + (r + 1) by omega]
        omega
      · simp [lt, edge, show i < t + (r + 1) ↔ i < t + (r + 1 + 1) by omega]
    · simp [lt, show ¬i < t + (r + 1 + 1) by omega]

/-- The carry and the word differ exactly on the run and one bit above it. -/
theorem
  flip_run
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    ripple B t r ^^^ block B t r = run t (r + 1)
  :=
    by
    have top := run_lt t r
    have bit : 2 ^ (t + r + 1) < 2 ^ (t + r + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [ripple, block]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [
      Nat.testBit_xor,
      Nat.testBit_two_pow_mul_add _ bit,
      Nat.testBit_two_pow_mul_add _ top,
      testBit_run,
      testBit_run,
      Nat.testBit_two_pow
    ]
    exact flip_bit B t r i

/-- The run, shifted down past its lowest bit and one more, leaves `r` ones. -/
theorem
  shift_run
    (t : Nat)
    (r : Nat)
  :
    run t (r + 1) / 4 / 2 ^ t = 2 ^ r - 1
  :=
    by
    simp only [run]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 4, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos t)]
    omega

theorem
  step_run
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    (small : block B t r < 2 ^ 64)
  :
    step (block B t r) = ripple B t r + (2 ^ r - 1)
  :=
    by
    have regroup : ripple B t r = 2 ^ (t + r + 1) * (2 * B + 1) := by
      simp only [ripple]
      ring
    simp only [step]
    rw [
      block_low small,
      block_carry,
      flip_run,
      shift_run,
      Nat.or_comm,
      regroup,
      ← Nat.two_pow_add_eq_or_of_lt (mask_lt t r)
    ]

end Nlhe.Gosper
