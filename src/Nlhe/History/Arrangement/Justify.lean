import Nlhe.History.Arrangement
import Nlhe.History.Arrangement.Deck
import Nlhe.History.Arrangement.Street
import Nlhe.History.Arrangement.Parts

namespace Nlhe

namespace Arrangement

private theorem
  board_apart_deck
    (a : Arrangement)
  :
    a.board.toHand.overlaps a.deck.toHand = false
  :=
    by
    rw [
      Hand.overlaps_eq_false_iff,
      deck,
      Deck.toHand_ofHand,
      Hand.toFinset_complement,
      toHand,
      Hand.toFinset_union
    ]
    exact disjoint_compl_right_iff.mpr Finset.subset_union_right

/-- At most seven cards are seen. -/
theorem
  size_toHand_le
    (a : Arrangement)
  :
    a.toHand.size ≤ 7
  :=
    by
    have union : a.toHand.size ≤ a.pocket.toHand.size + a.board.toHand.size := by
      simp only [toHand, Hand.size, Hand.toFinset_union]
      exact Finset.card_union_le _ _
    have board : a.board.toHand.size = a.board.street.nBoard := by
      rw [Board.toHand, Board.size_hand, Board.length_toList]
    have := a.board.street.nBoard_le
    rw [a.pocket.size_toHand, board] at union
    omega

/-- At least forty-five cards are left. -/
theorem
  le_size_deck
    (a : Arrangement)
  :
    45 ≤ a.deck.size
  :=
    by
    have := a.size_toHand_le
    change 45 ≤ a.toHand.complement.size
    rw [Hand.size_complement]
    omega

private theorem
  enough
    (a : Arrangement)
    (s : Street)
  :
    s.nBoard ≤ a.board.street.nBoard + a.deck.toHand.size
  :=
    by
    have := a.le_size_deck
    have := s.nBoard_le
    change _ ≤ _ + a.deck.size
    omega

/-- Dealt on to `s` off the deck, lowest cards first, or cut back to it: the engine's `justify`. -/
def
  justify
    (a : Arrangement)
    (s : Street)
  :
    Arrangement
  :=
    ofParts a.pocket (a.board.fill s a.deck.toHand a.board_apart_deck (a.enough s)) (by
      rw [Hand.overlaps_eq_false_iff]
      refine Finset.disjoint_of_subset_right (Board.toFinset_fill_subset _ _ _ _ _) ?_
      rw [
        Finset.disjoint_union_right,
        deck,
        Deck.toHand_ofHand,
        Hand.toFinset_complement,
        toHand,
        Hand.toFinset_union
      ]
      exact ⟨a.disjoint, disjoint_compl_right_iff.mpr Finset.subset_union_left⟩)

@[simp]
theorem
  street_justify
    (a : Arrangement)
    (s : Street)
  :
    (a.justify s).street = s
  :=
    Board.street_fill _ _ _ a.board_apart_deck (a.enough s)

end Arrangement
end Nlhe
