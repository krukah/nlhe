import Nlhe.Cards.Gosper
import Nlhe.Cards.Gosper.Step
import Nlhe.Cards.Gosper.Bounds
import Nlhe.Cards.Gosper.Ones

namespace Nlhe.Gosper

open Bits

/-- A word between a `block` and its step shares the `block`'s high part. -/
theorem
  high_part
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    {y     : Nat}
    (above : block B t r < y)
    (under : y < ripple B t r + (2 ^ r - 1))
  :
    2 ^ (t + r + 2) * B + y % 2 ^ (t + r + 2) = y
  :=
    by
    have carry := carry_lt t r
    have quot : y / 2 ^ (t + r + 2) = B := by
      simp only [block, ripple] at above under
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [Nat.mul_comm]
        omega
      · rw [Nat.succ_mul, Nat.mul_comm]
        omega
    have parts := Nat.div_add_mod y (2 ^ (t + r + 2))
    rwa [quot] at parts

/-- A word below the carry bit with as many ones sits at or below the run. -/
theorem
  least_low
    {t     : Nat}
    {r     : Nat}
    {L     : Nat}
    (low   : L < 2 ^ (t + r + 1))
    (same  : ones (t + r + 2) L = r + 1)
    (above : run t r < L)
  :
    False
  :=
    by
    have span := run_span t r
    have room := add_two_pow_sub_ones_le _ _ low
    rw [show t + r + 2 = t + r + 1 + 1 by omega, ones_low _ low] at same
    rw [same, show t + r + 1 - (r + 1) = t by omega] at room
    omega

/-- A word above the carry bit with as many ones sits at or above the step. -/
theorem
  least_high
    {t     : Nat}
    {r     : Nat}
    {L     : Nat}
    (high  : 2 ^ (t + r + 1) ≤ L)
    (lt    : L < 2 ^ (t + r + 2))
    (same  : ones (t + r + 2) L = r + 1)
    (under : L < 2 ^ (t + r + 1) + (2 ^ r - 1))
  :
    False
  :=
    by
    have double : 2 ^ (t + r + 2) = 2 * 2 ^ (t + r + 1) := by ring
    have rest : L - 2 ^ (t + r + 1) < 2 ^ (t + r + 1) := by omega
    have split := ones_add (t + r + 1) 1 1 _ rest
    rw [Nat.mul_one, Nat.add_sub_cancel' high, same] at split
    have count : ones (t + r + 1) (L - 2 ^ (t + r + 1)) = r := by
      have one : ones 1 1 = 1 := rfl
      omega
    have least := two_pow_ones_sub_one_le (t + r + 1) (L - 2 ^ (t + r + 1))
    rw [count] at least
    omega

/-- No word strictly between a `block` and its step has as many bits set. -/
theorem
  step_least
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    (small : block B t r < 2 ^ 52)
  :
    ∀ y, block B t r < y → y < ripple B t r + (2 ^ r - 1) → ones 64 y ≠ ones 64 (block B t r)
  :=
    by
    intro y above under same
    have fits := block_fits small
    have parts := high_part above under
    have mod_lt := Nat.mod_lt y (Nat.two_pow_pos (t + r + 2))
    simp only [block, ripple] at above under
    rw [
      ← parts,
      ones_high fits B mod_lt,
      ones_high fits B (run_lt t r),
      run_ones,
      Nat.add_right_cancel_iff
    ] at same
    generalize y % 2 ^ (t + r + 2) = L at parts mod_lt same
    rcases Nat.lt_or_ge L (2 ^ (t + r + 1)) with low | high
    · exact least_low low same (by omega)
    · exact least_high high mod_lt same (by omega)

end Nlhe.Gosper
