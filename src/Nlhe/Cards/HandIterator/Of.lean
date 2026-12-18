import Nlhe.Cards.HandIterator
import Nlhe.Cards.HandIterator.Finite
import Nlhe.Cards.HandIterator.Skips
import Nlhe.Cards.HandIterator.Yields
import Nlhe.Cards.Hand.Finset.Equiv

namespace Nlhe

namespace HandIterator

open Bits

open Gosper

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
