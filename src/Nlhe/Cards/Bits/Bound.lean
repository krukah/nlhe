import Nlhe.Cards.Bits

namespace Nlhe.Bits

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
      rcases Nat.mod_two_eq_zero_or_one L with parity | parity <;> rw [parity] <;> omega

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
    rcases Nat.mod_two_eq_zero_or_one L with parity | parity <;> rw [parity]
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
