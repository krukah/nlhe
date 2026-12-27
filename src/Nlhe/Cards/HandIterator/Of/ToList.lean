import Nlhe.Cards.HandIterator.Of

namespace Nlhe

namespace HandIterator

open Bits

open Gosper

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
    · rintro ⟨hand, ⟨size, clear⟩, rfl⟩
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
