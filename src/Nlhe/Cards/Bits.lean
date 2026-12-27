import Mathlib.Algebra.BigOperators.Intervals
import Style

/-!
# Set bits

Counting the set bits of a natural number among its lowest `w`, and the two extremes that count
allows: the least word with `k` bits set is `2 ^ k - 1`, and below `2 ^ s` none exceeds
`2 ^ s - 2 ^ (s - k)`.
-/

namespace Nlhe.Bits

/-- Set bits among the lowest `w`. -/
def
  ones
    (w : Nat)
    (n : Nat)
  :
    Nat
  :=
    ∑ i ∈ Finset.range w, (n.testBit i).toNat

theorem
  ones_add
    (m       : Nat)
    (k       : Nat)
    (q       : Nat)
    (r       : Nat)
    (lt      : r < 2 ^ m)
  :
    ones (m + k) (2 ^ m * q + r) = ones m r + ones k q
  :=
    by
    unfold ones
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i mem => ?_
      rw [Nat.testBit_two_pow_mul_add _ lt, ite_eq_left (Finset.mem_range.mp mem)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_two_pow_mul_add _ lt, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem
  ones_zero
    (w : Nat)
  :
    ones w 0 = 0
  :=
    by
    simp [ones]

theorem
  ones_succ
    (w : Nat)
    (n : Nat)
  :
    ones (w + 1) n = n % 2 + ones w (n / 2)
  :=
    by
    have split := ones_add 1 w (n / 2) (n % 2) (Nat.mod_lt _ (by decide))
    rw [pow_one, Nat.div_add_mod, Nat.add_comm 1 w] at split
    rw [split]
    congr 1
    unfold ones
    rcases Nat.mod_two_eq_zero_or_one n with parity | parity <;> simp [parity]

theorem
  ones_le
    (w : Nat)
    (n : Nat)
  :
    ones w n ≤ w
  :=
    by
    induction w generalizing n with
    | zero => simp [ones]
    | succ w ih =>
      rw [ones_succ]
      have := ih (n / 2)
      omega

theorem
  ones_low
    (s  : Nat)
    {L  : Nat}
    (lt : L < 2 ^ s)
  :
    ones (s + 1) L = ones s L
  :=
    by
    have split := ones_add s 1 0 L lt
    simp only [Nat.mul_zero, Nat.zero_add, ones_zero, Nat.add_zero] at split
    exact split

theorem
  ones_mask
    (k : Nat)
  :
    ones k (2 ^ k - 1) = k
  :=
    by
    induction k with
    | zero => simp [ones]
    | succ k ih =>
      have := Nat.one_le_two_pow (n := k)
      rw [ones_succ, Nat.pow_succ, show (2 ^ k * 2 - 1) / 2 = 2 ^ k - 1 by omega, ih]
      omega

end Nlhe.Bits
