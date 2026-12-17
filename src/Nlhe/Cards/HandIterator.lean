import Nlhe.Cards.Hand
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

/-- A nonzero word is a run of `r + 1` ones from bit `t`, under a high part `B`. -/
private theorem
  exists_run
    (x   : Nat)
    (pos : x ≠ 0)
  :
    ∃ B t r, x = 2 ^ t * (2 ^ (r + 2) * B + 2 ^ (r + 1) - 1)
  :=
    by
    obtain ⟨t, w, rfl⟩ := exists_odd x pos
    obtain ⟨r, B, eq⟩ := exists_odd (2 * w + 1 + 1) (by omega)
    cases r with
    | zero => omega
    | succ r =>
      refine ⟨B, t, r, congrArg (2 ^ t * ·) ?_⟩
      have : 2 ^ (r + 2) * B + 2 ^ (r + 1) = 2 ^ (r + 1) * (2 * B + 1) := by ring
      omega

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
    have below : 2 ^ t * (2 * w + 1) - 1 = 2 ^ t * (2 * w) + (2 ^ t - 1) := by
      have := Nat.one_le_two_pow (n := t)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have tlt : t < 64 := by
      by_contra ge
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt ge)
      have := Nat.le_mul_of_pos_right (2 ^ t) (show 0 < 2 * w + 1 by omega)
      omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [
      Nat.testBit_and,
      show 2 ^ 64 - 2 ^ t * (2 * w + 1) = 2 ^ 64 - (2 ^ t * (2 * w + 1) - 1 + 1) by omega,
      Nat.testBit_two_pow_sub_succ (by omega),
      below,
      Nat.testBit_two_pow_mul_add _ (Nat.sub_lt (Nat.two_pow_pos t) one_pos),
      Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow
    ]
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
  step_run
    (B     : Nat)
    (t     : Nat)
    (r     : Nat)
    (small : 2 ^ (t + r + 2) * B + 2 ^ t * (2 ^ (r + 1) - 1) < 2 ^ 64)
  :
    step (2 ^ (t + r + 2) * B + 2 ^ t * (2 ^ (r + 1) - 1)) = 2 ^ (t + r + 2) * B + 2 ^ (t + r + 1) + (2 ^ r - 1)
  :=
    by
    have one := Nat.one_le_two_pow (n := r)
    have one' := Nat.one_le_two_pow (n := r + 1)
    have one'' := Nat.one_le_two_pow (n := r + 2)
    have odd : 2 ^ (t + r + 2) * B + 2 ^ t * (2 ^ (r + 1) - 1) = 2 ^ t * (2 * (2 ^ (r + 1) * B + 2 ^ r - 1) + 1) := by
      have : 1 ≤ 2 ^ (r + 1) * B + 2 ^ r := by omega
      zify [one', this]
      ring
    have low := and_neg t _ (odd ▸ small)
    rw [← odd] at low
    have top : 2 ^ t * (2 ^ (r + 1) - 1) < 2 ^ (t + r + 2) := by
      have := Nat.mul_le_mul_left (2 ^ t) (Nat.sub_le (2 ^ (r + 1)) 1)
      rw [← Nat.pow_add] at this
      have := Nat.pow_lt_pow_right (a := 2) (by decide) (show t + (r + 1) < t + r + 2 by omega)
      omega
    have carry : 2 ^ (t + r + 2) * B + 2 ^ t * (2 ^ (r + 1) - 1) + 2 ^ t = 2 ^ (t + r + 2) * B + 2 ^ (t + r + 1) := by
      zify [one']
      ring
    have flip : (2 ^ (t + r + 2) * B + 2 ^ (t + r + 1)) ^^^ (2 ^ (t + r + 2) * B + 2 ^ t * (2 ^ (r + 1) - 1)) =
        2 ^ t * (2 ^ (r + 2) - 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      have bit : 2 ^ (t + r + 1) < 2 ^ (t + r + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [
        Nat.testBit_xor,
        Nat.testBit_two_pow_mul_add _ bit,
        Nat.testBit_two_pow_mul_add _ top,
        testBit_run,
        testBit_run,
        Nat.testBit_two_pow
      ]
      by_cases lt : i < t + r + 2
      · by_cases edge : t + r + 1 = i
        · subst edge
          simp [lt, show t ≤ t + r + 1 by omega, show ¬t + r + 1 < t + (r + 1) by omega]
          omega
        · simp [lt, edge, show i < t + (r + 1) ↔ i < t + (r + 2) by omega]
      · simp [lt, show ¬i < t + (r + 2) by omega]
    have shift : 2 ^ t * (2 ^ (r + 2) - 1) / 4 / 2 ^ t = 2 ^ r - 1 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 4, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos t)]
      have : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [Nat.pow_add, Nat.mul_comm]
      omega
    have fits : 2 ^ r - 1 < 2 ^ (t + r + 1) := by
      have := Nat.pow_lt_pow_right (a := 2) (by decide) (show r < t + r + 1 by omega)
      omega
    have join : 2 ^ (t + r + 2) * B + 2 ^ (t + r + 1) = 2 ^ (t + r + 1) * (2 * B + 1) := by ring
    simp only [step]
    rw [low, carry, flip, shift, Nat.or_comm, join, ← Nat.two_pow_add_eq_or_of_lt fits]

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
    have one := Nat.one_le_two_pow (n := r)
    have one' := Nat.one_le_two_pow (n := r + 1)
    have odd : 2 ^ t * (2 ^ (r + 2) * B + 2 ^ (r + 1) - 1) = 2 ^ (t + r + 2) * B + 2 ^ t * (2 ^ (r + 1) - 1) := by
      have : 1 ≤ 2 ^ (r + 2) * B + 2 ^ (r + 1) := by omega
      zify [one', this]
      ring
    rw [odd] at small ⊢
    have tpos := Nat.two_pow_pos t
    have span : 2 ^ t * (2 ^ (r + 1) - 1) = 2 ^ (t + r + 1) - 2 ^ t := by
      rw [Nat.mul_sub_one, ← Nat.pow_add, Nat.add_assoc]
    have below := Nat.pow_le_pow_right (n := 2) (by decide) (show t ≤ t + r by omega)
    have half : 2 ^ (t + r + 1) = 2 * 2 ^ (t + r) := by rw [Nat.pow_succ, Nat.mul_comm]
    have double : 2 ^ (t + r + 2) = 2 * 2 ^ (t + r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have wide : t + r < 52 := by
      by_contra ge
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt ge)
      omega
    have ⟨k, width⟩ : ∃ k, 64 = t + r + 2 + k := ⟨62 - t - r, by omega⟩
    have top : 2 ^ t * (2 ^ (r + 1) - 1) < 2 ^ (t + r + 2) := by omega
    have top' : 2 ^ (t + r + 1) + (2 ^ r - 1) < 2 ^ (t + r + 2) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show r ≤ t + r by omega)
      omega
    have run_ones : ones (t + r + 2) (2 ^ t * (2 ^ (r + 1) - 1)) = r + 1 := by
      have := ones_add t (r + 2) (2 ^ (r + 1) - 1) 0 (Nat.two_pow_pos t)
      simp only [Nat.add_zero, ones_zero, Nat.zero_add] at this
      rw [
        show t + r + 2 = t + (r + 2) by omega,
        this,
        show r + 2 = r + 1 + 1 from rfl,
        ones_low _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos),
        ones_mask
      ]
    have next_ones : ones (t + r + 2) (2 ^ (t + r + 1) + (2 ^ r - 1)) = r + 1 := by
      have small_r : 2 ^ r - 1 < 2 ^ (t + r + 1) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show r ≤ t + r by omega)
        omega
      have := ones_add (t + r + 1) 1 1 (2 ^ r - 1) small_r
      rw [Nat.mul_one] at this
      rw [
        this,
        show t + r + 1 = r + (t + 1) by omega,
        ones_pad _ _ _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos),
        ones_mask
      ]
      rfl
    have step_eq := step_run B t r (by omega)
    rw [step_eq]
    have split := fun L (lt : L < 2 ^ (t + r + 2)) => width ▸ ones_add (t + r + 2) k B L lt
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_assoc, split _ top', split _ top, run_ones, next_ones]
    · intro y above under same
      have quot : y / 2 ^ (t + r + 2) = B :=
        Nat.div_eq_of_lt_le (by
          rw [Nat.mul_comm]
          omega) (by
          rw [Nat.succ_mul, Nat.mul_comm]
          omega)
      have parts := Nat.div_add_mod y (2 ^ (t + r + 2))
      rw [quot] at parts
      have mod_lt := Nat.mod_lt y (Nat.two_pow_pos (t + r + 2))
      rw [← parts, split _ mod_lt, split _ top, run_ones, Nat.add_right_cancel_iff] at same
      generalize y % 2 ^ (t + r + 2) = L at parts mod_lt same
      rcases Nat.lt_or_ge L (2 ^ (t + r + 1)) with lo | hi
      · rw [show t + r + 2 = t + r + 1 + 1 by omega, ones_low _ lo] at same
        have := add_two_pow_sub_ones_le _ _ lo
        rw [same, show t + r + 1 - (r + 1) = t by omega] at this
        omega
      · have rest : L - 2 ^ (t + r + 1) < 2 ^ (t + r + 1) := by omega
        have := ones_add (t + r + 1) 1 1 _ rest
        rw [Nat.mul_one, Nat.add_sub_cancel' hi, same] at this
        have count : ones (t + r + 1) (L - 2 ^ (t + r + 1)) = r := by
          have : ones 1 1 = 1 := rfl
          omega
        have := two_pow_ones_sub_one_le (t + r + 1) (L - 2 ^ (t + r + 1))
        rw [count] at this
        omega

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
    simp only [exhausted, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, zero, high]

/-- `skip` lands on the first word from `x` on with as many bits that avoids the mask, or past the
deck. -/
private theorem
  skip_spec
    (mask : UInt64)
  :
    ∀ x : UInt64, x.toNat ≠ 0 →
      x.toNat ≤ (skip mask x).toNat ∧ ones 64 (skip mask x).toNat = ones 64 x.toNat ∧
        (2 ^ 52 ≤ (skip mask x).toNat ∨ skip mask x &&& mask = 0) ∧
        ∀ y : UInt64, y.toNat < 2 ^ 52 → ones 64 y.toNat = ones 64 x.toNat → y &&& mask = 0 → x.toNat ≤ y.toNat →
          (skip mask x).toNat ≤ y.toNat
  :=
    by
    intro x
    induction x using skip.induct mask with
    | case1 x stop =>
      intro pos
      have here : skip mask x = x := by
        rw [skip]
        simp only [stop, ↓reduceIte]
      rw [here]
      refine ⟨Nat.le_refl _, rfl, ?_, fun _ _ _ _ le => le⟩
      rcases Bool.or_eq_true _ _ ▸ stop with done | clear
      · exact Or.inl (((exhausted_iff x).mp done).resolve_left pos)
      · exact Or.inr (beq_iff_eq.mp clear)
    | case2 x go grows ih =>
      intro pos
      have onward : skip mask x = skip mask (permute x) := by
        rw [skip]
        simp only [go, grows, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [onward]
      have live : ¬(x.toNat = 0 ∨ 2 ^ 52 ≤ x.toNat) := fun done =>
        go (Bool.or_eq_true _ _ ▸ Or.inl ((exhausted_iff x).mpr done))
      have hit : x &&& mask ≠ 0 := fun clear => go (Bool.or_eq_true _ _ ▸ Or.inr (beq_iff_eq.mpr clear))
      obtain ⟨above, -, same, next⟩ := step_next _ pos (by omega)
      rw [← permute_toNat x pos (by omega)] at above same next
      obtain ⟨le, count, lands, least⟩ := ih (by omega)
      refine ⟨by omega, count.trans same, lands, fun y small count' clear le' => least y small ?_ clear ?_⟩
      · rw [count', same]
      · have : x.toNat ≠ y.toNat := fun eq => hit (UInt64.toNat_inj.mp eq ▸ clear)
        exact Nat.le_of_not_lt fun under => next _ (by omega) under count'
    | case3 x go grows =>
      intro pos
      exfalso
      have live : ¬(x.toNat = 0 ∨ 2 ^ 52 ≤ x.toNat) := fun done =>
        go (Bool.or_eq_true _ _ ▸ Or.inl ((exhausted_iff x).mpr done))
      have := (step_next _ pos (by omega)).1
      rw [← permute_toNat x pos (by omega)] at this
      exact grows this

private theorem
  toList_mk
    (x    : UInt64)
    (mask : UInt64)
  :
    (iter ⟨x, mask⟩).toList = if exhausted x then [] else Hand.ofBits x :: (iter ⟨succ mask x, mask⟩).toList
  :=
    by
    rw [Std.Iter.toList_eq_match_step]
    by_cases h : exhausted x = true <;> simp [iter, Std.Iter.step, Std.IterM.step, Std.Iterator.step, h]

/-- From a word past the deck or clear of the mask, the iterator yields, in increasing order, every
word from there on with as many bits that avoids the mask. -/
private theorem
  toList_spec
    (mask   : UInt64)
    (x      : UInt64)
    (pos    : x.toNat ≠ 0)
    (start  : 2 ^ 52 ≤ x.toNat ∨ x &&& mask = 0)
  :
    (iter ⟨x, mask⟩).toList.Pairwise (fun a b => a.toBits.toNat < b.toBits.toNat) ∧
      ∀ h : Hand, h ∈ (iter ⟨x, mask⟩).toList ↔
        ones 64 h.toBits.toNat = ones 64 x.toNat ∧ h.toBits &&& mask = 0 ∧ x.toNat ≤ h.toBits.toNat
  :=
    by
    rw [toList_mk]
    by_cases done : exhausted x = true
    · have := ((exhausted_iff x).mp done).resolve_left pos
      simp only [done, ↓reduceIte, List.Pairwise.nil, List.not_mem_nil, false_iff, true_and]
      rintro h ⟨-, -, le⟩
      have := Hand.toBits_lt h
      omega
    · have small : x.toNat < 2 ^ 52 := by
        have := mt (exhausted_iff x).mpr done
        omega
      simp only [done, Bool.false_eq_true, ↓reduceIte]
      have clear : x &&& mask = 0 := start.resolve_left (by omega)
      obtain ⟨above, -, same, next⟩ := step_next _ pos small
      rw [← permute_toNat x pos small] at above same next
      have onward : succ mask x = skip mask (permute x) := by
        simp [succ, UInt64.lt_iff_toNat_lt.mpr above]
      obtain ⟨le, count, lands, least⟩ := skip_spec mask (permute x) (by omega)
      rw [onward]
      have : 2 ^ 64 - (skip mask (permute x)).toNat < 2 ^ 64 - x.toNat := by
        have := (skip mask (permute x)).toNat_lt
        omega
      obtain ⟨sorted, mem⟩ := toList_spec mask (skip mask (permute x)) (by omega) lands
      have self : (Hand.ofBits x).toBits = x := Hand.toBits_ofBits small
      refine ⟨List.Pairwise.cons (fun b later => ?_) sorted, fun h => ?_⟩
      · rw [self]
        have := ((mem b).mp later).2.2
        omega
      · rw [List.mem_cons, mem, count, same]
        constructor
        · rintro (rfl | ⟨c, a, le'⟩)
          · rw [self]
            exact ⟨rfl, clear, Nat.le_refl _⟩
          · exact ⟨c, a, by omega⟩
        · rintro ⟨c, a, le'⟩
          by_cases eq : h.toBits = x
          · left
            rw [← eq, Hand.ofBits_toBits]
          · right
            have lt : x.toNat < h.toBits.toNat := Nat.lt_of_le_of_ne le' fun e => eq (UInt64.toNat_inj.mp e.symm)
            have : (permute x).toNat ≤ h.toBits.toNat := Nat.le_of_not_lt fun under => next _ lt under c
            exact ⟨c, a, least _ (Hand.toBits_lt h) (c.trans same.symm) a this⟩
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
    have first : ((1 : UInt64) <<< n.toUInt64 - 1).toNat = 2 ^ n - 1 := first_toNat ⟨n, by omega⟩
    have one := Nat.one_le_two_pow (n := n)
    have count : ones 64 ((1 : UInt64) <<< n.toUInt64 - 1).toNat = n := by
      have := ones_pad n (64 - n) (2 ^ n - 1) (by omega)
      rw [ones_mask, show n + (64 - n) = 64 by omega] at this
      rw [first, this]
    have start : ((1 : UInt64) <<< n.toUInt64 - 1).toNat ≠ 0 := by
      rw [first]
      exact Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (by omega))
    obtain ⟨le0, count0, lands0, least0⟩ := skip_spec mask.toBits ((1 : UInt64) <<< n.toUInt64 - 1) start
    obtain ⟨sorted, mem⟩ := toList_spec mask.toBits _ (by omega) lands0
    refine ⟨sorted, fun h => ?_⟩
    rw [toList, of, mem, count0, count, ones_toBits, clear_iff]
    constructor
    · exact fun ⟨size, clear, _⟩ => ⟨size, clear⟩
    · refine fun ⟨size, clear⟩ => ⟨size, clear, least0 _ (Hand.toBits_lt h) ?_ ((clear_iff h mask).mpr clear) ?_⟩
      · rw [ones_toBits, size, count]
      · have := two_pow_ones_sub_one_le 64 h.toBits.toNat
        rw [ones_toBits, size] at this
        rw [first]
        exact this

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
