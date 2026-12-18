import Nlhe.Table.Fair.Street

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- A closed round: no betting seat is in for less than another seat. -/
theorem
  Fair.topped
    {g      : Game n}
    (fair   : g.Fair)
    (closed : g.isEveryoneAlright = true)
    (j      : Fin n)
    (bets   : (g.seat j).state = .betting)
    (i      : Fin n)
  :
    (g.seat i).stake ≤ (g.seat j).stake
  :=
    by
    simp only [isEveryoneAlright, Bool.or_eq_true] at closed
    rcases closed with (calling | folding) | shoving
    · exact topped_of_calling calling bets i
    · exact fair.topped_of_folding folding bets i
    · exact absurd bets (not_betting_of_shoving shoving j)

/-- A closed round: every betting seat has spent at least as much as any other. -/
theorem
  Fair.spent_le_of_closed
    {g      : Game n}
    (fair   : g.Fair)
    (closed : g.isEveryoneAlright = true)
    {j      : Fin n}
    (bets   : (g.seat j).state = .betting)
    (i      : Fin n)
  :
    (g.seat i).spent ≤ (g.seat j).spent
  :=
    by
    have prior := fair.prior_le i j (.inl bets)
    have := fair.topped closed j bets i
    have := fair.stake_le i
    have := fair.stake_le j
    chips

/-- Clearing the stakes of a closed round keeps the seats fair. -/
theorem
  Fair.nextStreet
    {g      : Game n}
    (fair   : g.Fair)
    (closed : g.isEveryoneAlright = true)
  :
    g.nextStreet.Fair
  :=
    by
    obtain ⟨l, live, top⟩ := fair.covered
    refine ⟨fun i => ?_, fun i j premise => ?_, fun i _ => ?_, ⟨l, ?_, fun i => ?_⟩⟩
    · simp [seat_nextStreet, Seat.resetStake]
    · simp only [seat_nextStreet, Seat.resetStake, Nat.lt_irrefl, or_false] at premise ⊢
      simpa using fair.spent_le_of_closed closed premise i
    · simp [seat_nextStreet, Seat.resetStake]
    · simpa [seat_nextStreet, Seat.resetStake] using live
    · simpa [seat_nextStreet, Seat.resetStake] using top i

theorem
  isEveryoneAlright_nextStreet
    {g      : Game n}
    (closed : g.isEveryoneAlright = true)
    (fresh  : g.ticker = 0)
  :
    g.nextStreet.isEveryoneAlright = true
  :=
    by
    have untouched : g.isEveryoneCalling = false := by
      simp [isEveryoneCalling, isEveryoneTouched, fresh]
    have untouched' : g.nextStreet.isEveryoneCalling = false := by
      simp [isEveryoneCalling, isEveryoneTouched, nextStreet, fresh]
    simp only [isEveryoneAlright, untouched, untouched', Bool.false_or] at closed ⊢
    simp only [
      isEveryoneFolding,
      isEveryoneShoving,
      live_nextStreet,
      List.length_map,
      List.all_map
    ] at closed ⊢
    exact closed

end Game
end Nlhe
