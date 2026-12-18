import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Finset.Ops
import Nlhe.Cards.Hand.Ops.ToFinset
import Nlhe.Cards.Hand.Bits

namespace Nlhe

namespace Hand

theorem
  bits_eq_zero
    {h : Hand}
  :
    h.bits = 0 ↔ h = empty
  :=
    by
    constructor
    · intro zero
      cases h
      simp_all [empty]
    · intro eq
      subst eq
      rfl

theorem
  overlaps_toBits
    (a : Hand)
    (b : Hand)
  :
    a.overlaps b = (a.toBits &&& b.toBits != 0)
  :=
    rfl

theorem
  overlaps_iff
    (a : Hand)
    (b : Hand)
  :
    a.overlaps b = true ↔ ¬Disjoint a.toFinset b.toFinset
  :=
    by
    have : a.bits &&& b.bits = (a.inter b).bits := rfl
    rw [
      overlaps,
      bne_iff_ne,
      ne_eq,
      this,
      bits_eq_zero,
      ← toFinset_injective.eq_iff,
      toFinset_inter,
      toFinset_empty,
      Finset.disjoint_iff_inter_eq_empty
    ]

theorem
  overlaps_eq_false_iff
    {a : Hand}
    {b : Hand}
  :
    a.overlaps b = false ↔ Disjoint a.toFinset b.toFinset
  :=
    by
    rw [← Bool.not_eq_true, overlaps_iff, not_not]

theorem
  subset_iff
    (a : Hand)
    (b : Hand)
  :
    a.subset b = true ↔ a.toFinset ⊆ b.toFinset
  :=
    by
    have : a.bits &&& b.bits = (a.inter b).bits := rfl
    have same : a.subset b = true ↔ a.inter b = a := by
      rw [subset, beq_iff_eq, this]
      exact ⟨fun eq => by
        cases a
        simp_all [inter], fun eq => congrArg bits eq⟩
    rw [same, ← toFinset_injective.eq_iff, toFinset_inter, Finset.inter_eq_left]

end Hand
end Nlhe
