import Nlhe.Cards.Gosper
import Nlhe.Cards.Bits.Bound
import Nlhe.Cards.Gosper.Step
import Nlhe.Cards.Gosper.Bounds

namespace Nlhe.Gosper

open Bits

theorem
  run_ones
    (t : Nat)
    (r : Nat)
  :
    ones (t + r + 2) (run t r) = r + 1
  :=
    by
    have split := ones_add t (r + 2) (2 ^ (r + 1) - 1) 0 (Nat.two_pow_pos t)
    simp only [Nat.add_zero, ones_zero, Nat.zero_add] at split
    simp only [run]
    rw [
      show t + r + 2 = t + (r + 2) by omega,
      split,
      show r + 2 = r + 1 + 1 from rfl,
      ones_low _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos),
      ones_mask
    ]

theorem
  carry_ones
    (t : Nat)
    (r : Nat)
  :
    ones (t + r + 2) (2 ^ (t + r + 1) + (2 ^ r - 1)) = r + 1
  :=
    by
    have split := ones_add (t + r + 1) 1 1 (2 ^ r - 1) (mask_lt t r)
    rw [Nat.mul_one] at split
    rw [
      split,
      show t + r + 1 = r + (t + 1) by omega,
      ones_pad _ _ _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos),
      ones_mask
    ]
    rfl

/-- The ones of a word split at bit `m` into the ones of its low part and of its high part. -/
theorem
  ones_high
    {m    : Nat}
    (fits : m ≤ 64)
    (B    : Nat)
    {L    : Nat}
    (lt   : L < 2 ^ m)
  :
    ones 64 (2 ^ m * B + L) = ones m L + ones (64 - m) B
  :=
    by
    have split := ones_add m (64 - m) B L lt
    rwa [Nat.add_sub_cancel' fits] at split

/-- The step keeps the number of bits set. -/
theorem
  step_ones
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    (small : block B t r < 2 ^ 52)
  :
    ones 64 (ripple B t r + (2 ^ r - 1)) = ones 64 (block B t r)
  :=
    by
    have fits := block_fits small
    simp only [block, ripple]
    rw [
      Nat.add_assoc,
      ones_high fits B (carry_lt t r),
      ones_high fits B (run_lt t r),
      run_ones,
      carry_ones
    ]

end Nlhe.Gosper
