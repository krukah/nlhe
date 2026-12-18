import Nlhe.Table.Termination.Act
import Nlhe.Cards.Street.Index

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- Posting a blind lowers the rank. -/
theorem
  blind_before
    {g      : Game n}
    (choice : g.isChoice = true)
    (owed   : g.mustPost = true)
    (afford : g.toPost ≤ g.actor.stack)
  :
    Before (g.act (.blind g.toPost)) g
  :=
    by
    by_cases zero : g.toPost = 0
    · change Before (g.bet g.toPost).nextPlayer g
      rw [zero, bet_zero (broke_of_toPost zero)]
      refine restate_before g .shoving .folding (not_alright choice) (by decide) (by decide) (by decide) ?_
      intro g' pot board
      simp [posture, mustPost_congr pot board, owed]
    · exact bet_before g g.toPost afford (Nat.pos_of_ne_zero zero)

/-- Dealing the next street lowers the rank. -/
theorem
  draw_before
    {g       : Game n}
    {cards   : Hand}
    (within  : cards.subset g.deck.toHand = true)
    (counted : (g.street.next?.any fun s => cards.size == s.nRevealed) = true)
  :
    Before (g.act (.draw cards)) g
  :=
    by
    obtain ⟨board, dealt, next⟩ := Board.advance?_some counted (overlaps_board within)
    have run : g.act (.draw cards) = (g.reveal' board).nextPlayer.nextStreet := by simp only [act, dealt]
    rw [run]
    apply before_street
    change 3 - (g.reveal' board).nextPlayer.board.street.toNat < 3 - g.board.street.toNat
    rw [nextPlayer_board]
    have := Street.toNat_next next
    have := Street.toNat_le board.street
    change 3 - board.street.toNat < 3 - g.board.street.toNat
    omega

/-- Checking lowers the rank. -/
theorem
  check_before
    {g     : Game n}
    (legal : g.Legal .check)
  :
    Before (g.act .check) g
  :=
    by
    obtain ⟨choice, -, may⟩ := legal_check_iff.mp legal
    exact idle_before g (not_alright choice) fun owes => owes.2 (mayCheck_iff.mp may).2.symm

/-- Calling lowers the rank. -/
theorem
  call_before
    {g     : Game n}
    {chips : Chips}
    (legal : g.Legal (.call chips))
  :
    Before (g.act (.call chips)) g
  :=
    by
    have afford := legal.afford
    obtain ⟨-, -, may, rfl⟩ := legal_call_iff.mp legal
    obtain ⟨-, owes⟩ := mayFold_iff.mp (mayCall_iff.mp may).1
    exact bet_before g _ afford owes

/-- Shoving lowers the rank. -/
theorem
  shove_before
    {g     : Game n}
    {chips : Chips}
    (legal : g.Legal (.shove chips))
  :
    Before (g.act (.shove chips)) g
  :=
    by
    have afford := legal.afford
    obtain ⟨-, -, may, rfl⟩ := legal_shove_iff.mp legal
    exact bet_before g _ afford (mayShove_iff.mp may).2

/-- Raising lowers the rank. -/
theorem
  raise_before
    {g     : Game n}
    {chips : Chips}
    (legal : g.Legal (.raise chips))
  :
    Before (g.act (.raise chips)) g
  :=
    by
    have afford := legal.afford
    obtain ⟨-, above, -⟩ := legal_raise_iff.mp legal
    have := toRaise_pos g
    exact bet_before g chips afford (by chips)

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
    cases a with
    | check       => exact check_before legal
    | call chips  => exact call_before legal
    | shove chips => exact shove_before legal
    | raise chips => exact raise_before legal
    | fold =>
      obtain ⟨choice, posted, -⟩ := legal_fold_iff.mp legal
      exact fold_before choice posted
    | blind chips =>
      obtain ⟨choice, owed, rfl⟩ := legal_blind_iff.mp legal
      exact blind_before choice owed legal.afford
    | draw cards =>
      obtain ⟨-, -, within, counted⟩ := legal_draw_iff.mp legal
      exact draw_before within counted

end Game
end Nlhe
