import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Cards
import Nlhe.Cards.Hand.AtLeast
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace Nlhe

/-- Every hand of `n` cards that avoids a mask, in increasing order of their words, laid out as in
the engine: the next word to yield and the mask. The next word comes from Gosper's hack, the
least larger word with as many bits set. -/
structure
  HandIterator
  where
    private next : UInt64
    private mask : UInt64

namespace HandIterator

open Bits

/-- Gosper's hack: the least word above `x` with the same number of bits set. The engine computes
the same word with a shift by `trailing_zeros`; this form divides by the lowest set bit. -/
private def
  permute
    (x : UInt64)
  :
    UInt64
  :=
    let low := x &&& (0 - x)
    let ripple := x + low
    (((ripple ^^^ x) >>> 2) / low) ||| ripple

/-! ### Gosper's hack, on naturals -/

/-- The run of `r + 1` ones from bit `t`. -/
private abbrev
  run
    (t : Nat)
    (r : Nat)
  :
    Nat
  :=
    2 ^ t * (2 ^ (r + 1) - 1)

/-- A run of `r + 1` ones from bit `t`, under a high part `B` that starts above the run's carry. -/
private abbrev
  block
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    Nat
  :=
    2 ^ (t + r + 2) * B + run t r

/-- The word after the carry has rippled through the run of a `block`. -/
private abbrev
  ripple
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    Nat
  :=
    2 ^ (t + r + 2) * B + 2 ^ (t + r + 1)

/-- A nonzero word is an odd word shifted up. -/
private theorem
  exists_odd
    (n   : Nat)
    (pos : n ≠ 0)
  :
    ∃ k w, n = 2 ^ k * (2 * w + 1)
  :=
    by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · obtain ⟨k, w, eq⟩ := ih (n / 2) (by omega) (by omega)
        exact ⟨k + 1, w, by
          rw [Nat.pow_succ, Nat.mul_right_comm, ← eq]
          omega⟩
      · exact ⟨0, n / 2, by omega⟩

/-- A run of `r + 1` ones from bit `t` is the gap between two powers of two. -/
private theorem
  run_span
    (t : Nat)
    (r : Nat)
  :
    run t r = 2 ^ (t + r + 1) - 2 ^ t
  :=
    by
    rw [run, Nat.mul_sub_one, ← Nat.pow_add, Nat.add_assoc]

private theorem
  run_lt
    (t : Nat)
    (r : Nat)
  :
    run t r < 2 ^ (t + r + 2)
  :=
    by
    have span := run_span t r
    have base := Nat.two_pow_pos t
    have mid  := Nat.two_pow_pos (t + r)
    have lift : 2 ^ (t + r + 1) < 2 ^ (t + r + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

private theorem
  mask_lt
    (t : Nat)
    (r : Nat)
  :
    2 ^ r - 1 < 2 ^ (t + r + 1)
  :=
    by
    have base := Nat.two_pow_pos r
    have lift : 2 ^ r < 2 ^ (t + r + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

private theorem
  shift_eq_block
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    2 ^ t * (2 ^ (r + 2) * B + 2 ^ (r + 1) - 1) = block B t r
  :=
    by
    have one'  := Nat.one_le_two_pow (n := r + 1)
    have whole : 1 ≤ 2 ^ (r + 2) * B + 2 ^ (r + 1) := by omega
    simp only [block, run]
    zify [one', whole]
    ring

private theorem
  block_odd
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    block B t r = 2 ^ t * (2 * (2 ^ (r + 1) * B + 2 ^ r - 1) + 1)
  :=
    by
    have one   := Nat.one_le_two_pow (n := r)
    have one'  := Nat.one_le_two_pow (n := r + 1)
    have whole : 1 ≤ 2 ^ (r + 1) * B + 2 ^ r := by omega
    simp only [block, run]
    zify [one', whole]
    ring

/-- The carry out of the lowest set bit ripples through the run. -/
private theorem
  block_carry
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    block B t r + 2 ^ t = ripple B t r
  :=
    by
    have one' := Nat.one_le_two_pow (n := r + 1)
    simp only [block, run, ripple]
    zify [one']
    ring

/-- A nonzero word is a run of `r + 1` ones from bit `t`, under a high part `B`. -/
private theorem
  exists_run
    (x   : Nat)
    (pos : x ≠ 0)
  :
    ∃ B t r, x = block B t r
  :=
    by
    obtain ⟨t, w, rfl⟩ := exists_odd x pos
    obtain ⟨r, B, eq⟩ := exists_odd (2 * w + 1 + 1) (by omega)
    cases r with
    | zero => omega
    | succ r =>
      have regroup : 2 ^ (r + 2) * B + 2 ^ (r + 1) = 2 ^ (r + 1) * (2 * B + 1) := by ring
      refine ⟨B, t, r, ?_⟩
      rw [← shift_eq_block]
      exact congrArg (2 ^ t * ·) (by omega)

private theorem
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

private theorem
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
private theorem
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

private theorem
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

private theorem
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

/-- `permute` on naturals: the lowest set bit, the carry through its run, and the run's
remainder shifted back down. -/
private def
  step
    (x : Nat)
  :
    Nat
  :=
    let low := x &&& 2 ^ 64 - x
    let ripple := x + low
    (ripple ^^^ x) / 4 / low ||| ripple

private theorem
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

private theorem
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
private theorem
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
private theorem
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

private theorem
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

private theorem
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

private theorem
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

private theorem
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
private theorem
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
private theorem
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

private theorem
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

private theorem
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
private theorem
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
private theorem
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

/-- A word between a `block` and its step shares the `block`'s high part. -/
private theorem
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
private theorem
  least_low
    {t     : Nat}
    {r     : Nat}
    {L     : Nat}
    (lo    : L < 2 ^ (t + r + 1))
    (same  : ones (t + r + 2) L = r + 1)
    (above : run t r < L)
  :
    False
  :=
    by
    have span := run_span t r
    have room := add_two_pow_sub_ones_le _ _ lo
    rw [show t + r + 2 = t + r + 1 + 1 by omega, ones_low _ lo] at same
    rw [same, show t + r + 1 - (r + 1) = t by omega] at room
    omega

/-- A word above the carry bit with as many ones sits at or above the step. -/
private theorem
  least_high
    {t     : Nat}
    {r     : Nat}
    {L     : Nat}
    (hi    : 2 ^ (t + r + 1) ≤ L)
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
    rw [Nat.mul_one, Nat.add_sub_cancel' hi, same] at split
    have count : ones (t + r + 1) (L - 2 ^ (t + r + 1)) = r := by
      have one : ones 1 1 = 1 := rfl
      omega
    have least := two_pow_ones_sub_one_le (t + r + 1) (L - 2 ^ (t + r + 1))
    rw [count] at least
    omega

/-- No word strictly between a `block` and its step has as many bits set. -/
private theorem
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
    rcases Nat.lt_or_ge L (2 ^ (t + r + 1)) with lo | hi
    · exact least_low lo same (by omega)
    · exact least_high hi mod_lt same (by omega)

/-- The step is the next word with as many bits set: above `x`, as many ones, and nothing between. -/
private theorem
  step_next
    (x     : Nat)
    (pos   : x ≠ 0)
    (small : x < 2 ^ 52)
  :
    x < step x ∧ step x < 2 ^ 64 ∧ ones 64 (step x) = ones 64 x ∧ ∀ y, x < y → y < step x → ones 64 y ≠ ones 64 x
  :=
    by
    obtain ⟨B, t, r, rfl⟩ := exists_run x pos
    rw [step_run (by omega)]
    exact ⟨step_gt B t r, step_lt small, step_ones small, step_least small⟩


private theorem
  permute_toNat
    (x     : UInt64)
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
  :
    (permute x).toNat = step x.toNat
  :=
    by
    have neg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [UInt64.toNat_sub]
      simp only [UInt64.toNat_zero, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    have low : (x &&& (0 - x)).toNat ≤ x.toNat := by
      rw [UInt64.toNat_and]
      exact Nat.and_le_left
    simp only [
      permute,
      step,
      UInt64.toNat_or,
      UInt64.toNat_div,
      UInt64.toNat_shiftRight,
      UInt64.toNat_xor,
      UInt64.toNat_add
    ]
    rw [
      Nat.mod_eq_of_lt (by omega),
      UInt64.toNat_and,
      neg,
      show UInt64.toNat 2 % 64 = 2 from rfl,
      Nat.shiftRight_eq_div_pow
    ]



/-- Nothing left: no bits, or a bit past the deck. -/
private def
  exhausted
    (x : UInt64)
  :
    Bool
  :=
    x == 0 || x >>> 52 != 0

/-- From `x` on, the first word that avoids the mask, or zero once the words run out. -/
private def
  skip
    (mask : UInt64)
    (x    : UInt64)
  :
    UInt64
  :=
    if exhausted x || x &&& mask == 0 then x
    else if _ : x < permute x then skip mask (permute x)
    else 0
termination_by 2 ^ 64 - x.toNat
decreasing_by
  have := (permute x).toNat_lt
  have : x.toNat < (permute x).toNat := ‹x < permute x›
  omega

private theorem
  skip_ge
    (mask : UInt64)
    (x    : UInt64)
  :
    skip mask x = 0 ∨ x.toNat ≤ (skip mask x).toNat
  :=
    by
    induction x using skip.induct mask with
    | case1 x stop =>
      rw [skip]
      simp only [stop, ↓reduceIte]
      exact Or.inr (Nat.le_refl _)
    | case2 x go grows ih =>
      rw [skip]
      simp only [go, grows, ↓reduceDIte]
      exact ih.imp_right fun le => Nat.le_trans (Nat.le_of_lt grows) le
    | case3 x go grows =>
      rw [skip]
      simp only [go, grows, ↓reduceDIte]
      exact Or.inl rfl

/-- The word after `x`, or zero once the words run out. -/
private def
  succ
    (mask : UInt64)
    (x    : UInt64)
  :
    UInt64
  :=
    if x < permute x then skip mask (permute x) else 0

private theorem
  succ_gt
    (mask : UInt64)
    (x    : UInt64)
  :
    succ mask x = 0 ∨ x.toNat < (succ mask x).toNat
  :=
    by
    unfold succ
    split
    · next grows => exact (skip_ge mask _).imp_right fun le => Nat.lt_of_lt_of_le grows le
    · exact Or.inl rfl

/-- The `n`-card hands that avoid `mask`: the engine's `HandIterator::from((n, mask))`. -/
def
  «of»
    (n    : Nat)
    (mask : Hand)
  :
    HandIterator
  :=
    ⟨skip mask.toBits ((1 <<< n.toUInt64) - 1), mask.toBits⟩

/-- How many hands remain to be yielded from the start: the engine's `combinations()`, `C(52 - |mask|, n)`. -/
def
  combinations
    (n    : Nat)
    (mask : Hand)
  :
    Nat
  :=
    (52 - mask.size).choose n

instance
  :
    Std.Iterator HandIterator Id Hand
  where
    IsPlausibleStep it
      | .yield it' h => exhausted it.internalState.next = false ∧ h = Hand.ofBits it.internalState.next ∧
          it'.internalState = ⟨succ it.internalState.mask it.internalState.next, it.internalState.mask⟩
      | .skip _ => False
      | .done => exhausted it.internalState.next = true
    step it := pure (if done : exhausted it.internalState.next then .deflate ⟨.done, done⟩
      else .deflate ⟨.yield ⟨⟨succ it.internalState.mask it.internalState.next, it.internalState.mask⟩⟩
          (Hand.ofBits it.internalState.next), Bool.eq_false_iff.mpr done, rfl, rfl⟩)

/-- Steps left: zero when exhausted, else the room above the next word. -/
private def
  room
    (it : HandIterator)
  :
    Nat
  :=
    if exhausted it.next then 0 else 2 ^ 64 - it.next.toNat

private theorem
  room_succ
    (mask   : UInt64)
    (x      : UInt64)
    (live   : exhausted x = false)
  :
    room ⟨succ mask x, mask⟩ < room ⟨x, mask⟩
  :=
    by
    have lt := x.toNat_lt
    have : room ⟨x, mask⟩ = 2 ^ 64 - x.toNat := by simp [room, live]
    rw [this]
    simp only [room]
    rcases succ_gt mask x with zero | gt
    · rw [zero]
      simp only [exhausted]
      simp
      omega
    · have := (succ mask x).toNat_lt
      split <;> omega

private def
  finitenessRelation
  :
    Std.Iterators.FinitenessRelation HandIterator Id
  where
    Rel := InvImage (· < ·) fun it => room it.internalState
    wf  := InvImage.wf _ Nat.lt_wfRel.wf
    subrelation {it' it} plausible := by
      obtain ⟨step, succ, plausible⟩ := plausible
      cases step with
      | yield after h =>
        cases succ
        obtain ⟨live, _, rest⟩ := plausible
        simp only [InvImage]
        rw [rest]
        exact room_succ _ _ live
      | skip _ => exact plausible.elim
      | done => cases succ

instance
  :
    Std.Iterators.Finite HandIterator Id
  :=
    .of_finitenessRelation finitenessRelation

instance
  {n : Type → Type}
  [Monad n]
  :
    Std.IteratorLoop HandIterator Id n
  :=
    .defaultImplementation

instance
  :
    Std.LawfulIteratorLoop HandIterator Id Id
  :=
    Std.instLawfulIteratorLoopDefaultImplementation _ _ _

/-- Iterates the hands. -/
def
  iter
    (it : HandIterator)
  :
    Std.Iter (α := HandIterator) Hand
  :=
    ⟨it⟩

/-- The hands, in order. -/
def
  toList
    (it : HandIterator)
  :
    List Hand
  :=
    it.iter.toList

/-! ### What it yields -/

private theorem
  exhausted_iff
    (x : UInt64)
  :
    exhausted x = true ↔ x.toNat = 0 ∨ 2 ^ 52 ≤ x.toNat
  :=
    by
    have zero : x = 0 ↔ x.toNat = 0 := by
      rw [← UInt64.toNat_inj]
      rfl
    have high : x >>> 52 ≠ 0 ↔ 2 ^ 52 ≤ x.toNat := by
      rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      simp only [UInt64.reduceToNat, Nat.reduceMod, UInt64.toNat_zero]
      omega
    simp only [
      exhausted,
      Bool.or_eq_true,
      beq_iff_eq,
      bne_iff_ne,
      zero,
      high
    ]

/-- The next-word facts of `step_next`, for `permute` itself. -/
private theorem
  permute_next
    (x     : UInt64)
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
  :
    x.toNat < (permute x).toNat ∧
    ones 64 (permute x).toNat = ones 64 x.toNat ∧
    ∀ y, x.toNat < y → y < (permute x).toNat → ones 64 y ≠ ones 64 x.toNat
  :=
    by
    obtain ⟨above, -, same, next⟩ := step_next _ pos small
    rw [← permute_toNat x pos small] at above same next
    exact ⟨above, same, next⟩

/-- `skip` lands on the first word from `x` on with as many bits that avoids the mask, or past the
deck. -/
private def
  Skips
    (mask : UInt64)
    (x    : UInt64)
  :
    Prop
  :=
    x.toNat ≤ (skip mask x).toNat ∧
    ones 64 (skip mask x).toNat = ones 64 x.toNat ∧
    (2 ^ 52 ≤ (skip mask x).toNat ∨ skip mask x &&& mask = 0) ∧
    ∀ y : UInt64, y.toNat < 2 ^ 52 → ones 64 y.toNat = ones 64 x.toNat → y &&& mask = 0 → x.toNat ≤ y.toNat →
      (skip mask x).toNat ≤ y.toNat

/-- A word that does not stop `skip` is in the deck and meets the mask. -/
private theorem
  go_small
    {mask : UInt64}
    {x    : UInt64}
    (go   : ¬(exhausted x || x &&& mask == 0) = true)
  :
    x.toNat < 2 ^ 52 ∧ x &&& mask ≠ 0
  :=
    by
    have live : ¬(x.toNat = 0 ∨ 2 ^ 52 ≤ x.toNat) := fun done =>
      go (Bool.or_eq_true _ _ ▸ Or.inl ((exhausted_iff x).mpr done))
    have hit : x &&& mask ≠ 0 := fun clear => go (Bool.or_eq_true _ _ ▸ Or.inr (beq_iff_eq.mpr clear))
    exact ⟨by omega, hit⟩

private theorem
  skips_stop
    {mask : UInt64}
    {x    : UInt64}
    (pos  : x.toNat ≠ 0)
    (stop : (exhausted x || x &&& mask == 0) = true)
  :
    Skips mask x
  :=
    by
    have here : skip mask x = x := by
      rw [skip]
      simp only [stop, ↓reduceIte]
    rw [Skips, here]
    refine ⟨Nat.le_refl _, rfl, ?_, fun _ _ _ _ le => le⟩
    rcases Bool.or_eq_true _ _ ▸ stop with done | clear
    · exact Or.inl (((exhausted_iff x).mp done).resolve_left pos)
    · exact Or.inr (beq_iff_eq.mp clear)

/-- A word that does not stop `skip` hands over to the next word. -/
private theorem
  skip_go
    {mask  : UInt64}
    {x     : UInt64}
    (go    : ¬(exhausted x || x &&& mask == 0) = true)
    (grows : x < permute x)
  :
    skip mask x = skip mask (permute x)
  :=
    by
    rw [skip]
    simp only [
      go,
      grows,
      Bool.false_eq_true,
      ↓reduceIte,
      ↓reduceDIte
    ]

private theorem
  skips_go
    {mask  : UInt64}
    {x     : UInt64}
    (pos   : x.toNat ≠ 0)
    (go    : ¬(exhausted x || x &&& mask == 0) = true)
    (grows : x < permute x)
    (onto  : (permute x).toNat ≠ 0 → Skips mask (permute x))
  :
    Skips mask x
  :=
    by
    obtain ⟨small, hit⟩ := go_small go
    obtain ⟨above, same, next⟩ := permute_next x pos small
    obtain ⟨le, count, lands, least⟩ := onto (by omega)
    rw [Skips, skip_go go grows]
    refine ⟨by omega, count.trans same, lands, fun y small count' clear le' => least y small ?_ clear ?_⟩
    · rw [count', same]
    · have : x.toNat ≠ y.toNat := fun eq => hit (UInt64.toNat_inj.mp eq ▸ clear)
      exact Nat.le_of_not_lt fun under => next _ (by omega) under count'

private theorem
  skips_stuck
    {mask  : UInt64}
    {x     : UInt64}
    (pos   : x.toNat ≠ 0)
    (go    : ¬(exhausted x || x &&& mask == 0) = true)
    (grows : ¬x < permute x)
  :
    Skips mask x
  :=
    by
    obtain ⟨small, -⟩ := go_small go
    exact (grows (permute_next x pos small).1).elim

private theorem
  skip_spec
    (mask : UInt64)
  :
    ∀ x : UInt64, x.toNat ≠ 0 → Skips mask x
  :=
    by
    intro x
    induction x using skip.induct mask with
    | case1 x stop => exact fun pos => skips_stop pos stop
    | case2 x go grows onto => exact fun pos => skips_go pos go grows onto
    | case3 x go grows => exact fun pos => skips_stuck pos go grows

private theorem
  toList_mk
    (x    : UInt64)
    (mask : UInt64)
  :
    (iter ⟨x, mask⟩).toList = if exhausted x then [] else Hand.ofBits x :: (iter ⟨succ mask x, mask⟩).toList
  :=
    by
    rw [Std.Iter.toList_eq_match_step]
    by_cases h : exhausted x = true <;> simp [
      iter,
      Std.Iter.step,
      Std.IterM.step,
      Std.Iterator.step,
      h
    ]

/-- From `x` on, the iterator yields, in increasing order, every word with as many bits that avoids the mask. -/
private def
  Yields
    (mask : UInt64)
    (x    : UInt64)
  :
    Prop
  :=
    (iter ⟨x, mask⟩).toList.Pairwise (fun a b => a.toBits.toNat < b.toBits.toNat) ∧
    ∀ h : Hand, h ∈ (iter ⟨x, mask⟩).toList ↔
      ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧ x.toNat ≤ h.toBits.toNat

private theorem
  yields_done
    {mask : UInt64}
    {x    : UInt64}
    (pos  : x.toNat ≠ 0)
    (done : exhausted x = true)
  :
    Yields mask x
  :=
    by
    have past := ((exhausted_iff x).mp done).resolve_left pos
    rw [Yields, toList_mk]
    simp only [
      done,
      ↓reduceIte,
      List.Pairwise.nil,
      List.not_mem_nil,
      false_iff,
      true_and
    ]
    rintro h ⟨-, -, le⟩
    have := Hand.toBits_lt h
    omega

private theorem
  mem_live_mp
    {mask  : UInt64}
    {x     : UInt64}
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
    (clear : x &&& mask = 0)
    (h     : Hand)
  :
    h = Hand.ofBits x ∨
      (ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧
        (skip mask (permute x)).toNat ≤ h.toBits.toNat)
    →
    ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧ x.toNat ≤ h.toBits.toNat
  :=
    by
    obtain ⟨above, -, -⟩ := permute_next x pos small
    obtain ⟨le, -, -, -⟩ := skip_spec mask (permute x) (by omega)
    rintro (rfl | ⟨count, avoids, le'⟩)
    · rw [Hand.toBits_ofBits small]
      exact ⟨rfl, clear, Nat.le_refl _⟩
    · exact ⟨count, avoids, by omega⟩

private theorem
  mem_live_mpr
    {mask  : UInt64}
    {x     : UInt64}
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
    (h     : Hand)
  :
    ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧ x.toNat ≤ h.toBits.toNat
    →
    h = Hand.ofBits x ∨
      (ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧
        (skip mask (permute x)).toNat ≤ h.toBits.toNat)
  :=
    by
    obtain ⟨above, same, next⟩ := permute_next x pos small
    obtain ⟨-, -, -, least⟩ := skip_spec mask (permute x) (by omega)
    rintro ⟨count, avoids, le'⟩
    by_cases eq : h.toBits = x
    · left
      rw [← eq, Hand.ofBits_toBits]
    · right
      have lt : x.toNat < h.toBits.toNat := Nat.lt_of_le_of_ne le' fun e => eq (UInt64.toNat_inj.mp e.symm)
      have past : (permute x).toNat ≤ h.toBits.toNat := Nat.le_of_not_lt fun under => next _ lt under count
      exact ⟨count, avoids, least _ (Hand.toBits_lt h) (count.trans same.symm) avoids past⟩

/-- A hand is the word `x` or one of the words after it. -/
private theorem
  mem_live
    {mask  : UInt64}
    {x     : UInt64}
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
    (clear : x &&& mask = 0)
    (h     : Hand)
  :
    h = Hand.ofBits x ∨
      (ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧
        (skip mask (permute x)).toNat ≤ h.toBits.toNat)
    ↔
    ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧ x.toNat ≤ h.toBits.toNat
  :=
    ⟨mem_live_mp pos small clear h, mem_live_mpr pos small h⟩

/-- The word after `x` is where `skip` lands from the next word. -/
private theorem
  succ_eq_skip
    {mask  : UInt64}
    {x     : UInt64}
    (above : x.toNat < (permute x).toNat)
  :
    succ mask x = skip mask (permute x)
  :=
    by
    simp [succ, UInt64.lt_iff_toNat_lt.mpr above]

private theorem
  head_lt
    {x       : UInt64}
    {skipped : UInt64}
    {b       : Hand}
    (small   : x.toNat < 2 ^ 52)
    (above   : x.toNat < (permute x).toNat)
    (le      : (permute x).toNat ≤ skipped.toNat)
    (later   : skipped.toNat ≤ b.toBits.toNat)
  :
    (Hand.ofBits x).toBits.toNat < b.toBits.toNat
  :=
    by
    rw [Hand.toBits_ofBits small]
    omega

private theorem
  yields_live
    {mask  : UInt64}
    {x     : UInt64}
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
    (clear : x &&& mask = 0)
    (live  : ¬exhausted x = true)
    (rest  : Yields mask (skip mask (permute x)))
  :
    Yields mask x
  :=
    by
    obtain ⟨above, same, -⟩ := permute_next x pos small
    obtain ⟨le, count, -, -⟩ := skip_spec mask (permute x) (by omega)
    obtain ⟨sorted, mem⟩ := rest
    rw [Yields, toList_mk]
    simp only [live, Bool.false_eq_true, ↓reduceIte, succ_eq_skip above]
    refine ⟨List.Pairwise.cons (fun b later => ?_) sorted, fun h => ?_⟩
    · exact head_lt small above le ((mem b).mp later).2.2
    · rw [List.mem_cons, mem, count, same]
      exact mem_live pos small clear h

/-- From a word past the deck or clear of the mask, the iterator yields every word from there on with as
many bits that avoids the mask. -/
private theorem
  skip_ne_zero
    {mask : UInt64}
    {x    : UInt64}
    (pos  : x.toNat ≠ 0)
  :
    (skip mask x).toNat ≠ 0
  :=
    by
    obtain ⟨le, -, -, -⟩ := skip_spec mask x pos
    omega

/-- The word after `x` is in the deck or clear of the mask, and nearer the end. -/
private theorem
  next_start
    {mask  : UInt64}
    {x     : UInt64}
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
  :
    (2 ^ 52 ≤ (skip mask (permute x)).toNat ∨ skip mask (permute x) &&& mask = 0) ∧
    2 ^ 64 - (skip mask (permute x)).toNat < 2 ^ 64 - x.toNat
  :=
    by
    obtain ⟨above, -, -⟩ := permute_next x pos small
    obtain ⟨le, -, lands, -⟩ := skip_spec mask (permute x) (by omega)
    have bound := (skip mask (permute x)).toNat_lt
    exact ⟨lands, by omega⟩

private theorem
  small_of_live
    {x    : UInt64}
    (live : ¬exhausted x = true)
  :
    x.toNat < 2 ^ 52
  :=
    by
    have := mt (exhausted_iff x).mpr live
    omega

private theorem
  toList_spec
    (mask  : UInt64)
    (x     : UInt64)
    (pos   : x.toNat ≠ 0)
    (start : 2 ^ 52 ≤ x.toNat ∨ x &&& mask = 0)
  :
    Yields mask x
  :=
    by
    by_cases done : exhausted x = true
    · exact yields_done pos done
    · have small := small_of_live done
      have clear : x &&& mask = 0 := start.resolve_left (by omega)
      obtain ⟨above, -, -⟩ := permute_next x pos small
      obtain ⟨lands, closer⟩ := next_start (mask := mask) pos small
      have rest := toList_spec mask _ (skip_ne_zero (Nat.ne_zero_of_lt above)) lands
      exact yields_live pos small clear done rest
termination_by 2 ^ 64 - x.toNat

private theorem
  first_toNat
  :
    ∀ n : Fin 53, ((1 : UInt64) <<< n.val.toUInt64 - 1).toNat = 2 ^ n.val - 1
  :=
    by
    decide

private theorem
  ones_toBits
    (h : Hand)
  :
    ones 64 h.toBits.toNat = h.size
  :=
    by
    rw [Hand.size_eq_ones, show 64 = 52 + 12 from rfl, ones_pad _ _ _ (Hand.toBits_lt h)]

private theorem
  clear_iff
    (h    : Hand)
    (mask : Hand)
  :
    h.toBits &&& mask.toBits = 0 ↔ Disjoint h.toFinset mask.toFinset
  :=
    by
    rw [← not_iff_not, ← Hand.overlaps_iff, Hand.overlaps_toBits]
    simp

/-- The first `n`-card word: the low `n` bits. -/
private theorem
  first_eq
    {n  : Nat}
    (le : n ≤ 52)
  :
    ((1 : UInt64) <<< n.toUInt64 - 1).toNat = 2 ^ n - 1
  :=
    first_toNat ⟨n, by omega⟩

private theorem
  first_ones
    {n  : Nat}
    (le : n ≤ 52)
  :
    ones 64 ((1 : UInt64) <<< n.toUInt64 - 1).toNat = n
  :=
    by
    have pad := ones_pad n (64 - n) (2 ^ n - 1) (by
      have := Nat.one_le_two_pow (n := n)
      omega)
    rw [ones_mask, show n + (64 - n) = 64 by omega] at pad
    rw [first_eq le, pad]

private theorem
  first_ne_zero
    {n   : Nat}
    (pos : 0 < n)
    (le  : n ≤ 52)
  :
    ((1 : UInt64) <<< n.toUInt64 - 1).toNat ≠ 0
  :=
    by
    rw [first_eq le]
    exact Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (by omega))

/-- Every hand of `n` cards is at least the first one. -/
private theorem
  first_le
    {n    : Nat}
    (le   : n ≤ 52)
    (h    : Hand)
    (size : h.size = n)
  :
    ((1 : UInt64) <<< n.toUInt64 - 1).toNat ≤ h.toBits.toNat
  :=
    by
    have least := two_pow_ones_sub_one_le 64 h.toBits.toNat
    rw [ones_toBits, size] at least
    rwa [first_eq le]

private theorem
  of_spec
    {n    : Nat}
    (pos  : 0 < n)
    (le   : n ≤ 52)
    (mask : Hand)
  :
    (of n mask).toList.Pairwise (fun a b => a.toBits.toNat < b.toBits.toNat) ∧
      ∀ h, h ∈ (of n mask).toList ↔ h.size = n ∧ Disjoint h.toFinset mask.toFinset
  :=
    by
    have start := first_ne_zero pos le
    obtain ⟨-, count0, lands0, least0⟩ := skip_spec mask.toBits _ start
    obtain ⟨sorted, mem⟩ := toList_spec mask.toBits _ (skip_ne_zero start) lands0
    refine ⟨sorted, fun h => ?_⟩
    rw [
      toList,
      of,
      mem,
      count0,
      first_ones le,
      ones_toBits,
      clear_iff
    ]
    constructor
    · exact fun ⟨size, clear, _⟩ => ⟨size, clear⟩
    · rintro ⟨size, clear⟩
      have avoids := (clear_iff h mask).mpr clear
      have atLeast := first_le le h size
      refine ⟨size, clear, least0 _ (Hand.toBits_lt h) ?_ avoids atLeast⟩
      rw [ones_toBits, size, first_ones le]

/-- The iterator yields exactly the `n`-card hands that avoid the mask. -/
theorem
  mem_toList_of
    {n      : Nat}
    (pos    : 0 < n)
    (le     : n ≤ 52)
    (mask   : Hand)
    (h      : Hand)
  :
    h ∈ (of n mask).toList ↔ h.size = n ∧ Disjoint h.toFinset mask.toFinset
  :=
    (of_spec pos le mask).2 h

/-- Each once. -/
theorem
  nodup_toList_of
    {n    : Nat}
    (pos  : 0 < n)
    (le   : n ≤ 52)
    (mask : Hand)
  :
    (of n mask).toList.Nodup
  :=
    (of_spec pos le mask).1.imp fun lt same => by
      subst same
      exact Nat.lt_irrefl _ lt

/-- As sets of cards, the iterator yields `powersetCard n` of the cards outside the mask. -/
theorem
  image_toList_of
    {n    : Nat}
    (pos  : 0 < n)
    (le   : n ≤ 52)
    (mask : Hand)
  :
    (of n mask).toList.toFinset.image Hand.toFinset = mask.toFinsetᶜ.powersetCard n
  :=
    by
    ext s
    simp only [
      Finset.mem_image,
      List.mem_toFinset,
      mem_toList_of pos le,
      Finset.mem_powersetCard,
      Finset.subset_compl_iff_disjoint_right
    ]
    constructor
    · rintro ⟨h, ⟨size, clear⟩, rfl⟩
      exact ⟨clear, size⟩
    · rintro ⟨clear, card⟩
      have back : (Hand.ofFinset s).toFinset = s := Hand.equivFinset.right_inv s
      exact ⟨Hand.ofFinset s, ⟨by rw [Hand.size, back, card], by
        rw [back]
        exact clear⟩, back⟩

/-- A sum over `powersetCard n` of the cards outside the mask is the iterator's fold. -/
theorem
  sum_toList_of
    {β    : Type}
    [AddCommMonoid β]
    {n    : Nat}
    (pos  : 0 < n)
    (le   : n ≤ 52)
    (mask : Hand)
    (f    : Hand → β)
  :
    ∑ s ∈ mask.toFinsetᶜ.powersetCard n, f (Hand.ofFinset s) = ((of n mask).toList.map f).sum
  :=
    by
    rw [
      ← image_toList_of pos le,
      Finset.sum_image fun a _ b _ same => Hand.toFinset_injective same,
      ← List.sum_toFinset _ (nodup_toList_of pos le mask)
    ]
    exact Finset.sum_congr rfl fun h _ => congrArg f (Hand.equivFinset.left_inv h)

end HandIterator
end Nlhe
