import Nlhe.Cards.Hand.Relabel
import Nlhe.Cards.Hand.Relabel.Move

namespace Nlhe

namespace Hand

theorem
  contains_relabel
    (f : Suit → Suit)
    (h : Hand)
    (c : Card)
  :
    (h.relabel f).contains c = decide (∃ u, f u = c.suit ∧ h.contains (Card.of c.rank u) = true)
  :=
    by
    apply Bool.eq_iff_iff.mpr
    simp only [
      relabel,
      contains_union,
      contains_moveSuit,
      Bool.or_eq_true,
      Bool.and_eq_true,
      decide_eq_true_eq
    ]
    constructor
    · rintro (((⟨eq, held⟩ | ⟨eq, held⟩) | (⟨eq, held⟩ | ⟨eq, held⟩)))
      exacts [⟨_, eq.symm, held⟩, ⟨_, eq.symm, held⟩, ⟨_, eq.symm, held⟩, ⟨_, eq.symm, held⟩]
    · rintro ⟨u, eq, held⟩
      cases u
      exacts [Or.inl (Or.inl ⟨eq.symm, held⟩), Or.inl (Or.inr ⟨eq.symm, held⟩), Or.inr (Or.inl ⟨eq.symm, held⟩),
        Or.inr (Or.inr ⟨eq.symm, held⟩)]

/-- Relabeling moves each card to its rank in the new suit. -/
theorem
  toFinset_relabel
    (f : Suit → Suit)
    (h : Hand)
  :
    (h.relabel f).toFinset = h.toFinset.image fun d => Card.of d.rank (f d.suit)
  :=
    by
    ext c
    simp only [mem_toFinset, contains_relabel, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨u, eq, held⟩
      exact ⟨Card.of c.rank u, held, by rw [Card.rank_of, Card.suit_of, eq, Card.of_rank_suit]⟩
    · rintro ⟨d, held, rfl⟩
      exact ⟨d.suit, by rw [Card.suit_of], by
        rw [Card.rank_of, Card.of_rank_suit]
        exact held⟩

end Hand
end Nlhe
