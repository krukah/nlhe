import Nlhe.Cards.HandIterator

namespace Nlhe

namespace HandIterator

open Bits

open Gosper

/-! ### What it yields -/

theorem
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
theorem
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

theorem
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

end HandIterator
end Nlhe
