import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Table.Conservation.Afford
import Nlhe.Cfr.Exact
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Termination.Order
import Nlhe.Table.Termination.Seek
import Nlhe.Table.Termination.Restate

namespace Nlhe

namespace Game

variable
  {n : Nat}

theorem
  toRaise_pos
    (g : Game n)
  :
    0 < g.toRaise
  :=
    by
    unfold toRaise
    dsimp only
    have := Nat.le_max_right
      (((g.live.map Seat.stake).foldl podium (0, 0)).1 - ((g.live.map Seat.stake).foldl podium (0, 0)).2) bigBlind
    unfold bigBlind at this ⊢
    chips

private theorem
  contains_foldl
    (seats : List Seat)
    (init  : Hand)
    (c     : Card)
    (held  : init.contains c = true)
  :
    (seats.foldl (fun h s => h.union s.cards.toHand) init).contains c = true
  :=
    by
    induction seats generalizing init with
    | nil => exact held
    | cons s rest ih => exact ih _ (by simp [held])

/-- Cards dealt from the deck are not on the board. -/
theorem
  overlaps_board
    {g     : Game n}
    {cards : Hand}
    (sub   : cards.subset g.deck.toHand = true)
  :
    g.board.toHand.overlaps cards = false
  :=
    by
    rw [Hand.subset_iff] at sub
    cases h : g.board.toHand.overlaps cards
    · rfl
    · obtain ⟨c, onBoard, dealt⟩ := Finset.not_disjoint_iff.mp ((Hand.overlaps_iff _ _).mp h)
      have := sub dealt
      rw [Hand.mem_toFinset] at onBoard
      rw [
        deck,
        Deck.toHand_ofHand,
        Hand.mem_toFinset,
        Hand.contains_complement,
        contains_foldl _ _ c onBoard
      ] at this
      exact absurd this (by decide)

/-- Whether a blind is owed depends only on the pot and the board. -/
theorem
  mustPost_congr
    {g     : Game n}
    {g'    : Game n}
    (pot   : g'.pot = g.pot)
    (board : g'.board = g.board)
  :
    g'.mustPost = g.mustPost
  :=
    by
    simp [mustPost, street, pot, board]

/-- Folding lowers the rank. -/
theorem
  fold_before
    {g      : Game n}
    (choice : g.isChoice = true)
    (posted : g.mustPost = false)
  :
    Before (g.act .fold) g
  :=
    by
    refine restate_before g .folding .shoving (not_alright choice) (by decide) (by decide) (by decide) ?_
    intro g' pot board
    simp [posture, mustPost_congr pot board, posted]

/-- A blind of nothing is owed only by a seat with nothing left. -/
theorem
  broke_of_toPost
    {g    : Game n}
    (zero : g.toPost = 0)
  :
    g.actor.stack = 0
  :=
    by
    simp only [toPost, smallBlind, bigBlind] at zero
    by_cases small : g.pot < 1 <;> simp only [small, ↓reduceIte] at zero <;> chips

/-- Betting nothing with nothing left goes all in. -/
theorem
  bet_zero
    {g     : Game n}
    (broke : g.actor.stack = 0)
  :
    g.bet 0 = g.setActor (·.withState .shoving)
  :=
    by
    have fixed : g.actor.bet 0 = g.actor := rfl
    unfold bet
    rw [setActor_id g _ fixed]
    change g.allIn = _
    unfold allIn
    simp only [broke, ↓reduceIte]

end Game
end Nlhe
