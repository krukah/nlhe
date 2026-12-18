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
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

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

/-- The fewest bits `k` set bits span: `2 ^ k - 1` is the least word with `k` bits set. -/
theorem
  two_pow_ones_sub_one_le
    (w : Nat)
    (L : Nat)
  :
    2 ^ ones w L - 1 ≤ L
  :=
    by
    induction w generalizing L with
    | zero => simp [ones]
    | succ w ih =>
      rw [ones_succ, Nat.pow_add]
      have := ih (L / 2)
      have := Nat.one_le_two_pow (n := ones w (L / 2))
      rcases Nat.mod_two_eq_zero_or_one L with h | h <;> rw [h] <;> omega

/-- One more bit: a word's bound follows from its upper bits' bound. -/
theorem
  add_two_pow_sub_ones_le_succ
    (s     : Nat)
    (L     : Nat)
    (upper : L / 2 + 2 ^ (s - ones s (L / 2)) ≤ 2 ^ s)
  :
    L + 2 ^ (s + 1 - ones (s + 1) L) ≤ 2 ^ (s + 1)
  :=
    by
    rw [ones_succ]
    have := ones_le s (L / 2)
    have := Nat.one_le_two_pow (n := s - ones s (L / 2))
    rcases Nat.mod_two_eq_zero_or_one L with h | h <;> rw [h]
    · rw [show s + 1 - (0 + ones s (L / 2)) = (s - ones s (L / 2)) + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      omega
    · rw [show s + 1 - (1 + ones s (L / 2)) = s - ones s (L / 2) by omega, Nat.pow_succ]
      omega

/-- The most a word below `2 ^ s` with its bits set can be. -/
theorem
  add_two_pow_sub_ones_le
    (s   : Nat)
    (L   : Nat)
    (lt  : L < 2 ^ s)
  :
    L + 2 ^ (s - ones s L) ≤ 2 ^ s
  :=
    by
    induction s generalizing L with
    | zero =>
      simp at lt
      simp [lt, ones]
    | succ s ih =>
      have half : L / 2 < 2 ^ s := by
        rw [Nat.pow_succ] at lt
        omega
      exact add_two_pow_sub_ones_le_succ s L (ih _ half)

theorem
  ones_pad
    (m     : Nat)
    (k     : Nat)
    (r     : Nat)
    (lt    : r < 2 ^ m)
  :
    ones (m + k) r = ones m r
  :=
    by
    have := ones_add m k 0 r lt
    rwa [Nat.mul_zero, Nat.zero_add, ones_zero, Nat.add_zero] at this

end Nlhe.Bits
