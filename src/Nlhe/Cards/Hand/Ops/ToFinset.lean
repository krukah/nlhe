import Nlhe.Cards.Hand.Ops.Contains

namespace Nlhe

namespace Hand

@[simp]
theorem
  toFinset_full
  :
    full.toFinset = Finset.univ
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_inter
    (a : Hand)
    (b : Hand)
  :
    (a.inter b).toFinset = a.toFinset ∩ b.toFinset
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_complement
    (h : Hand)
  :
    h.complement.toFinset = h.toFinsetᶜ
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_remove
    (h : Hand)
    (c : Card)
  :
    (h.remove c).toFinset = h.toFinset.erase c
  :=
    by
    ext d
    by_cases same : c = d <;> simp [same, Ne.symm]

end Hand
end Nlhe
