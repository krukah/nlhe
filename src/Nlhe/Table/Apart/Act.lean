import Nlhe.Table.Apart

namespace Nlhe

namespace Game

variable
  {n : Nat}

theorem
  board_bet
    (g     : Game n)
    (chips : Chips)
  :
    (g.bet chips).board = g.board
  :=
    by
    unfold bet allIn
    split <;> rfl

/-- Only a draw moves the board. -/
theorem
  board_act
    (g      : Game n)
    (a      : Action)
    (simple : a.isChance = false)
  :
    (g.act a).board = g.board
  :=
    by
    cases a <;> simp [Action.isChance] at simple <;> simp only [act, nextPlayer_board, board_bet]
    rfl

/-- A deal comes off the deck, which holds no hole, so the holes stay apart from the board. -/
theorem
  Apart.act_draw
    {g      : Game n}
    (apart  : g.Apart)
    {cards  : Hand}
    (within : cards.subset g.deck.toHand = true)
  :
    (g.act (.draw cards)).Apart
  :=
    by
    intro i
    rw [cards_act]
    have sub := (Hand.subset_iff _ _).mp within
    simp only [Game.act]
    split
    · exact apart i
    · rename_i b' advanced
      rw [nextStreet, nextPlayer_board]
      change (g.seat i).cards.toHand.overlaps b'.toHand = false
      rw [
        Board.toHand_advance? advanced,
        Hand.overlaps_eq_false_iff,
        Hand.toFinset_union,
        Finset.disjoint_union_right
      ]
      exact ⟨Hand.overlaps_eq_false_iff.mp (apart i), (g.disjoint_deck i).mono_right sub⟩

theorem
  Apart.act
    {g     : Game n}
    (apart : g.Apart)
    {a     : Action}
    (legal : g.Legal a)
  :
    (g.act a).Apart
  :=
    by
    cases chance : a.isChance
    · intro i
      rw [cards_act, board_act g a chance]
      exact apart i
    · cases a <;> simp [Action.isChance] at chance
      exact apart.act_draw (legal_draw_iff.mp legal).2.2.1

end Game
end Nlhe
