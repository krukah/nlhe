import Nlhe.Cards.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! Gosper's hack on naturals: a word is a run of ones under a high part, and the step carries the
run's lowest bit up and shifts the rest of the run back down. `step x` is the least word above `x`
with as many bits set. -/

namespace Nlhe.Gosper

open Bits

/-- The run of `r + 1` ones from bit `t`. -/
abbrev
  run
    (t : Nat)
    (r : Nat)
  :
    Nat
  :=
    2 ^ t * (2 ^ (r + 1) - 1)

/-- A run of `r + 1` ones from bit `t`, under a high part `B` that starts above the run's carry. -/
abbrev
  block
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    Nat
  :=
    2 ^ (t + r + 2) * B + run t r

/-- The word after the carry has rippled through the run of a `block`. -/
abbrev
  ripple
    (B : Nat)
    (t : Nat)
    (r : Nat)
  :
    Nat
  :=
    2 ^ (t + r + 2) * B + 2 ^ (t + r + 1)

/-- A nonzero word is an odd word shifted up. -/
theorem
  exists_odd
    (n   : Nat)
    (pos : n ≠ 0)
  :
    ∃ k w, n = 2 ^ k * (2 * w + 1)
  :=
    by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with even | odd
      · obtain ⟨k, w, eq⟩ := ih (n / 2) (by omega) (by omega)
        exact ⟨k + 1, w, by
          rw [Nat.pow_succ, Nat.mul_right_comm, ← eq]
          omega⟩
      · exact ⟨0, n / 2, by omega⟩

/-- A run of `r + 1` ones from bit `t` is the gap between two powers of two. -/
theorem
  run_span
    (t : Nat)
    (r : Nat)
  :
    run t r = 2 ^ (t + r + 1) - 2 ^ t
  :=
    by
    rw [run, Nat.mul_sub_one, ← Nat.pow_add, Nat.add_assoc]

theorem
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

theorem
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

theorem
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

theorem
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
theorem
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
theorem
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

end Nlhe.Gosper
