import Nlhe.Cards.Hand.Finset

namespace Nlhe

namespace Hand

@[simp]
theorem
  toFinset_empty
  :
    empty.toFinset = ∅
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_ofCard
    (c : Card)
  :
    (ofCard c).toFinset = {c}
  :=
    by
      ext
      simp [eq_comm]

@[simp]
theorem
  toFinset_union
    (a : Hand)
    (b : Hand)
  :
    (a.union b).toFinset = a.toFinset ∪ b.toFinset
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_ofList
    (cards : List Card)
  :
    (ofList cards).toFinset = cards.toFinset
  :=
    by
      ext
      simp

end Hand
end Nlhe
