import Nlhe.Cards.HandIterator
import Nlhe.Cards.HandIterator.Skips
import Nlhe.Cards.HandIterator.Finite

namespace Nlhe

namespace HandIterator

open Bits

open Gosper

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
    rintro hand ⟨-, -, le⟩
    have := Hand.toBits_lt hand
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
    (live  : exhausted x ≠ true)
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
theorem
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
    (live : exhausted x ≠ true)
  :
    x.toNat < 2 ^ 52
  :=
    by
    have := mt (exhausted_iff x).mpr live
    omega

theorem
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

end HandIterator
end Nlhe
