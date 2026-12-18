import Nlhe.Cards.Observation
import Nlhe.Cards.HandIterator.Of.ToList
import Nlhe.Cards.Observation.OfHole

namespace Nlhe

namespace Observation

/-! ### Futures -/

/-- Every next-street observation: the engine's `observation.children()`. -/
def
  children
    (o : Observation)
  :
    List Observation
  :=
    match o.street.next? with
    | none => []
    | some s => (HandIterator.of s.nRevealed o.toHand).toList.filterMap fun reveal =>
        ofHole? o.pocket (o.board.union reveal)

/-- Every hole an opponent could hold: two cards the observer cannot see. -/
noncomputable def
  villains
    (o : Observation)
  :
    Finset Hole
  :=
    Finset.univ.filter fun v => Disjoint v.toHand.toFinset o.toHand.toFinset

/-- The same holes as the engine walks them: `HandIterator::from((2, observed))`. -/
def
  villainList
    (o : Observation)
  :
    List Hole
  :=
    (HandIterator.of 2 o.toHand).toList.filterMap Hole.ofHand?

theorem
  mem_villainList
    {o : Observation}
    {v : Hole}
  :
    v ∈ o.villainList ↔ Disjoint v.toHand.toFinset o.toHand.toFinset
  :=
    by
    simp only [
      villainList,
      List.mem_filterMap,
      Hole.ofHand?_eq_some,
      HandIterator.mem_toList_of two_pos
        (by decide : 2 ≤ 52)
    ]
    exact ⟨fun ⟨_, ⟨_, clear⟩, eq⟩ => eq ▸ clear, fun clear => ⟨_, ⟨v.size_toHand, clear⟩, rfl⟩⟩

theorem
  nodup_villainList
    (o : Observation)
  :
    o.villainList.Nodup
  :=
    (HandIterator.nodup_toList_of two_pos (by decide) _).filterMap fun _ _ _ a b =>
      (Hole.ofHand?_eq_some.mp a).symm.trans (Hole.ofHand?_eq_some.mp b)

theorem
  toFinset_villainList
    (o : Observation)
  :
    o.villainList.toFinset = o.villains
  :=
    by
    ext v
    simp [villains, mem_villainList]

/-- The villains' cards are the pairs the observation misses. -/
theorem
  image_villains
    (o : Observation)
  :
    o.villains.image (Hand.toFinset ∘ Hole.toHand) = o.toHand.toFinsetᶜ.powersetCard 2
  :=
    by
    ext s
    simp only [
      villains,
      Finset.mem_image,
      Finset.mem_filter,
      Finset.mem_univ,
      true_and,
      Finset.mem_powersetCard,
      Function.comp_apply,
      Finset.subset_compl_iff_disjoint_right
    ]
    constructor
    · rintro ⟨v, clear, rfl⟩
      exact ⟨clear, v.size_toHand⟩
    · rintro ⟨clear, card⟩
      have back : (Hand.ofFinset s).toFinset = s := Hand.equivFinset.right_inv s
      refine ⟨Hole.equivHand.symm ⟨Hand.ofFinset s, by rw [Hand.size, back, card]⟩, ?_, back⟩
      change Disjoint (Hand.ofFinset s).toFinset _
      rwa [back]

theorem
  card_villains
    (o : Observation)
  :
    o.villains.card = (52 - o.toHand.size).choose 2
  :=
    by
    rw [
      ← Finset.card_image_of_injective _ (Hand.toFinset_injective.comp Hole.toHand_injective),
      image_villains,
      Finset.card_powersetCard,
      ← Hand.toFinset_complement,
      ← Hand.size,
      Hand.size_complement
    ]

/-- Every opposing pocket on the same board: the engine's `observation.opponents()`. -/
def
  opponents
    (o : Observation)
  :
    List Observation
  :=
    o.villainList.filterMap (ofHole? · o.board)

end Observation
end Nlhe
