import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Cfr.Exact
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Termination.Order
import Nlhe.Table.Termination.Seek
import Nlhe.Table.Termination.Owes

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

/-- Every legal action lowers the rank. -/
theorem
  act_before
    {g     : Game n}
    {a     : Action}
    (legal : g.Legal a)
  :
    Before (g.act a) g
  :=
    by
    have afford := legal.afford
    cases a with
    | check =>
      simp only [
        Legal,
        isAllowed,
        mayCheck,
        Bool.and_eq_true,
        beq_iff_eq
      ] at legal
      exact idle_before g (not_alright legal.1.1) fun owes => owes.2 legal.2.2.symm
    | fold =>
      simp only [Legal, isAllowed, Bool.and_eq_true, Bool.not_eq_true'] at legal
      refine restate_before g .folding .shoving (not_alright legal.1.1) (by decide) (by decide) (by decide) ?_
      intro g' pot board
      have : g'.mustPost = false := by
        rw [← legal.1.2]
        simp [mustPost, street, pot, board]
      simp [posture, this]
    | call chips =>
      simp only [
        Legal,
        isAllowed,
        mayCall,
        mayFold,
        Bool.and_eq_true,
        beq_iff_eq,
        decide_eq_true_eq
      ] at legal
      exact bet_before g chips afford (by
        have := legal.1.2.1.2
        have := legal.2
        chips)
    | shove chips =>
      simp only [
        Legal,
        isAllowed,
        mayShove,
        Bool.and_eq_true,
        beq_iff_eq,
        decide_eq_true_eq
      ] at legal
      exact bet_before g chips afford (by
        have := legal.1.2.2
        have := legal.2
        chips)
    | raise chips =>
      simp only [Legal, isAllowed, Bool.and_eq_true, decide_eq_true_eq] at legal
      exact bet_before g chips afford (by
        have := legal.1.2
        have := toRaise_pos g
        chips)
    | blind chips =>
      simp only [Legal, isAllowed, Bool.and_eq_true, beq_iff_eq] at legal
      obtain ⟨⟨choice, owed⟩, rfl⟩ := legal
      by_cases zero : g.toPost = 0
      · have broke : g.actor.stack = 0 := by
          simp only [toPost, smallBlind, bigBlind] at zero
          by_cases small : g.pot < 1 <;> simp only [small, ↓reduceIte] at zero <;> chips
        have shoves : g.bet 0 = g.setActor (·.withState .shoving) := by
          have fixed : g.actor.bet 0 = g.actor := rfl
          unfold bet
          rw [setActor_id g _ fixed]
          change g.allIn = _
          unfold allIn
          simp only [broke, ↓reduceIte]
        change Before (g.bet g.toPost).nextPlayer g
        rw [zero, shoves]
        refine restate_before g .shoving .folding (not_alright choice) (by decide) (by decide) (by decide) ?_
        intro g' pot board
        have : g'.mustPost = true := by
          rw [← owed]
          simp [mustPost, street, pot, board]
        simp [posture, this]
      · exact bet_before g g.toPost afford (Nat.pos_of_ne_zero zero)
    | draw cards =>
      simp only [Legal, isAllowed, Bool.and_eq_true] at legal
      obtain ⟨board, dealt, next⟩ := Board.advance?_some legal.2 (overlaps_board legal.1.2)
      have run : g.act (.draw cards) = (g.reveal' board).nextPlayer.nextStreet := by simp only [act, dealt]
      rw [run]
      apply before_street
      change 3 - (g.reveal' board).nextPlayer.board.street.toNat < 3 - g.board.street.toNat
      rw [nextPlayer_board]
      have := Street.toNat_next next
      have := Street.toNat_le board.street
      change 3 - board.street.toNat < 3 - g.board.street.toNat
      omega

end Game
end Nlhe
