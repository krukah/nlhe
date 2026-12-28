import Nlhe.Table.Termination.Owes

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- Late in the round, passing the action closes the gap to the next seat that owes. -/
theorem
  idle_late_before
    {m       : Nat}
    {t       : Nat}
    (g       : Game (m + 1))
    (live    : g.isEveryoneAlright = false)
    (settled : ¬g.OwesAt g.ticker)
    (late    : m + 1 + 2 < g.ticker)
    (tpos    : 0 < t)
    (tick    : g.nextPlayer.ticker = g.ticker + t)
    (clear   : ∀ i, 0 < i → i < t → (g.seatAt (g.ticker + i)).state ≠ .betting)
  :
    g.nextPlayer.gap < g.gap
  :=
    by
    have spec : g.OwesAt (g.ticker + g.gap) :=
      least_spec (exists_owes g (unmatched_of_late live (touched_of_late late)))
    have nonzero := gap_ne_zero g settled spec
    have le : t ≤ g.gap := Nat.le_of_not_lt fun lt => clear g.gap (Nat.pos_of_ne_zero nonzero) lt spec.1
    have moved : g.nextPlayer.OwesAt (g.nextPlayer.ticker + (g.gap - t)) := by
      rw [
        owesAt_congr (nextPlayer_seats g) (nextPlayer_dealer g),
        tick,
        show g.ticker + t + (g.gap - t) = g.ticker + g.gap by omega
      ]
      exact spec
    exact Nat.lt_of_le_of_lt (least_le moved) (by omega)

/-- Passing the action from a seat that owes nothing, with nothing else changed. -/
theorem
  idle_before
    (g       : Game n)
    (live    : g.isEveryoneAlright = false)
    (settled : ¬g.OwesAt g.ticker)
  :
    Before g.nextPlayer g
  :=
    by
    have pos := g.dealer.pos
    obtain ⟨streets, behind, census, posture⟩ := frame (nextPlayer_seats g) (nextPlayer_pot g) (nextPlayer_board g)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, tpos, tick, clear⟩ := nextPlayer_spec g live
    by_cases early : g.ticker ≤ m + 1 + 2
    · exact before_ticker streets behind (census _) posture (by omega)
    · have closes := idle_late_before g live settled (by omega) tpos tick clear
      exact before_gap streets behind (census _) posture (by omega) closes

/-- Committing a chip lowers the chips behind. -/
theorem
  bet_before
    (g      : Game n)
    (chips  : Chips)
    (afford : chips ≤ g.actor.stack)
    (pos    : 0 < chips)
  :
    Before (g.bet chips).nextPlayer g
  :=
    by
    obtain ⟨streets, behind, -, -⟩ := frame (nextPlayer_seats (g.bet chips)) (nextPlayer_pot _) (nextPlayer_board _)
    have total := bet_total g chips afford
    have pot : (g.bet chips).pot = g.pot + chips := by
      unfold bet allIn
      split <;> rfl
    have street : (g.bet chips).streetsLeft = g.streetsLeft := by
      unfold bet allIn
      split <;> rfl
    refine before_behind (streets.trans street) ?_
    rw [behind]
    unfold Game.total at total
    rw [pot] at total
    chips

end Game
end Nlhe
