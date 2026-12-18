import Nlhe.Table.Fair.Replace
import Nlhe.Table.Fair.Replace.Covered

namespace Nlhe

namespace Game

variable
  {n : Nat}

theorem
  seat_bet
    (g     : Game n)
    (chips : Chips)
    (i     : Fin n)
  :
    (g.bet chips).seat i =
      if i = g.actorIdx then
        (if (g.actor.bet chips).stack = 0 then (g.actor.bet chips).withState .shoving else g.actor.bet chips)
      else g.seat i
  :=
    by
    unfold bet allIn
    split_ifs <;> simp_all [seat_setActor, actorIdx_setActor]

/-- A bet keeps the seats fair: the bettor's earlier streets are untouched, and if it now holds
the top total it is still in. -/
theorem
  Fair.bet
    {g     : Game n}
    (fair  : g.Fair)
    (bets  : g.actor.state = .betting)
    (chips : Chips)
  :
    (g.bet chips).Fair
  :=
    by
    set b := if (g.actor.bet chips).stack = 0 then (g.actor.bet chips).withState .shoving else g.actor.bet chips
    have raised :
        b.stake = g.actor.stake + chips ∧ b.spent = g.actor.spent + chips ∧ b.state ≠ .folding := by
      simp only [b]
      split <;> simp [Seat.bet, Seat.withState, bets]
    obtain ⟨stake, spent, live⟩ := raised
    have seat' : ∀ i, (g.bet chips).seat i = if i = g.actorIdx then b else g.seat i := g.seat_bet chips
    have grows := maxStake_le_of_replaced seat' stake
    exact {
      stake_le := fair.stake_le_of_replaced seat' stake spent
      prior_le := fair.prior_le_of_replaced bets seat' stake spent
      folded   := fair.folded_of_replaced seat' live grows
      covered  := fair.covered_of_replaced seat' spent live
    }

end Game
end Nlhe
