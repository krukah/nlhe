import Nlhe.Cards.Observation
import Nlhe.Cards.Hand.Min.Rank
import Mathlib.GroupTheory.GroupAction.Defs

namespace Nlhe

namespace Hand

/-- The ranks a hand holds in one suit. -/
def
  ranksOf
    (h : Hand)
    (u : Suit)
  :
    Finset Rank
  :=
    (h.of u).toFinset.image Card.rank

theorem
  mem_ranksOf
    {h : Hand}
    {u : Suit}
    {r : Rank}
  :
    r ∈ h.ranksOf u ↔ Card.of r u ∈ h.toFinset
  :=
    by
    simp only [ranksOf, toFinset_of, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨held, rfl⟩, rfl⟩
      rwa [Card.of_rank_suit]
    · intro held
      exact ⟨_, ⟨held, Card.suit_of _ _⟩, Card.rank_of _ _⟩

theorem
  size_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).size = (h.ranksOf u).card
  :=
    by
    rw [size, ranksOf, Finset.card_image_of_injOn]
    intro a held b held' same
    simp only [Finset.coe_filter, toFinset_of, Set.mem_ofPred_eq] at held held'
    exact (Card.eq_iff a b).mpr ⟨same, held.2.trans held'.2.symm⟩

theorem
  minRank_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).minRank = (h.ranksOf u).min
  :=
    minRank_eq _

theorem
  maxRank_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).maxRank = (h.ranksOf u).max
  :=
    maxRank_eq _

theorem
  card_ranksOf_le
    (h : Hand)
    (u : Suit)
  :
    (h.ranksOf u).card ≤ h.size
  :=
    by
    rw [← size_of, size, size, toFinset_of]
    exact Finset.card_filter_le _ _

theorem
  card_ranksOf_add_le
    (h     : Hand)
    {u     : Suit}
    {v     : Suit}
    (apart : u ≠ v)
  :
    (h.ranksOf u).card + (h.ranksOf v).card ≤ h.size
  :=
    by
    rw [
      ← size_of,
      ← size_of,
      size,
      size,
      size,
      toFinset_of,
      toFinset_of,
      ← Finset.card_union_of_disjoint
    ]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · exact Finset.disjoint_filter.mpr fun _ _ is is' => apart (is.symm.trans is')

theorem
  eq_of_ranksOf
    {a    : Hand}
    {b    : Hand}
    (same : ∀ u, a.ranksOf u = b.ranksOf u)
  :
    a = b
  :=
    by
    refine toFinset_injective (Finset.ext fun c => ?_)
    rw [← Card.of_rank_suit c, ← mem_ranksOf, ← mem_ranksOf, same]

end Hand

namespace Permutation

theorem
  ranksOf_image
    (p : Permutation)
    (h : Hand)
    (u : Suit)
  :
    (p.image h).ranksOf (p.map u) = h.ranksOf u
  :=
    by
    ext r
    have moved : Card.of r (p.map u) = p.act (Card.of r u) := by simp [act]
    rw [
      Hand.mem_ranksOf,
      Hand.mem_ranksOf,
      toFinset_image,
      moved,
      p.act_injective.mem_finset_image
    ]

end Permutation

/-- A set of at most two ranks is its lowest and its highest. -/
theorem
  Finset.eq_pair_of_card_le_two
    {s    : Finset Rank}
    (full : s.Nonempty)
    (two  : s.card ≤ 2)
  :
    s = {s.min' full, s.max' full}
  :=
    by
    refine (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, Finset.min'_mem, Finset.max'_mem])
      ?_).symm
    rcases Nat.lt_or_ge 1 s.card with more | one
    · rw [Finset.card_pair (Finset.min'_lt_max'_of_card s more).ne]
      exact two
    · exact one.trans (Finset.card_pos.mpr (Finset.insert_nonempty _ _))

/-- At most two ranks are fixed by how many there are, the lowest and the highest. -/
theorem
  Finset.eq_of_card_le_two
    {a    : Finset Rank}
    {b    : Finset Rank}
    (card : a.card = b.card)
    (two  : a.card ≤ 2)
    (low  : a.min = b.min)
    (high : a.max = b.max)
  :
    a = b
  :=
    by
    rcases a.eq_empty_or_nonempty with rfl | full
    · exact (Finset.card_eq_zero.mp card.symm).symm
    have full' : b.Nonempty := Finset.card_pos.mp (card ▸ full.card_pos)
    have low' : a.min' full = b.min' full' := WithTop.coe_injective (by rw [Finset.coe_min', Finset.coe_min', low])
    have high' : a.max' full = b.max' full' := WithBot.coe_injective (by rw [Finset.coe_max', Finset.coe_max', high])
    rw [Finset.eq_pair_of_card_le_two full two, Finset.eq_pair_of_card_le_two full' (card ▸ two), low', high']

end Nlhe
