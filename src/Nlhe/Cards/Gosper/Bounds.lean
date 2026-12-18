import Nlhe.Cards.Gosper
import Nlhe.Cards.Gosper.Step

namespace Nlhe.Gosper

open Bits

theorem
  carry_lt
    (t : Nat)
    (r : Nat)
  :
    2 ^ (t + r + 1) + (2 ^ r - 1) < 2 ^ (t + r + 2)
  :=
    by
    have base := Nat.two_pow_pos r
    have lift := Nat.pow_le_pow_right (n := 2) (by decide) (show r ≤ t + r by omega)
    have double : 2 ^ (t + r + 2) = 2 * 2 ^ (t + r + 1) := by ring
    omega

theorem
  run_wide
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    (small : block B t r < 2 ^ 52)
  :
    t + r < 52
  :=
    by
    by_contra ge
    have span := run_span t r
    have base := Nat.two_pow_pos t
    have below := Nat.pow_le_pow_right (n := 2) (by decide) (show t ≤ t + r by omega)
    have above := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt ge)
    simp only [block] at small
    omega

theorem
  block_fits
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    (small : block B t r < 2 ^ 52)
  :
    t + r + 2 ≤ 64
  :=
    by
    have wide := run_wide small
    omega

/-- The step moves up. -/
theorem
  step_gt
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    block B t r < ripple B t r + (2 ^ r - 1)
  :=
    by
    have span := run_span t r
    have base := Nat.two_pow_pos t
    have below := Nat.pow_le_pow_right (n := 2) (by decide) (show t ≤ t + r by omega)
    simp only [block, ripple]
    omega

/-- The step stays in the word. -/
theorem
  step_lt
    {B     : Nat}
    {t     : Nat}
    {r     : Nat}
    (small : block B t r < 2 ^ 52)
  :
    ripple B t r + (2 ^ r - 1) < 2 ^ 64
  :=
    by
    have wide := run_wide small
    have room := Nat.pow_le_pow_right (n := 2) (by decide) (show t + r + 2 ≤ 53 by omega)
    have mask := mask_lt t r
    have double : 2 ^ (t + r + 2) = 2 * 2 ^ (t + r + 1) := by ring
    simp only [block, ripple] at small ⊢
    omega

end Nlhe.Gosper
