import Nlhe.Table.Fair

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-! ### Dealing a street -/

theorem
  seat_mem
    (g : Game n)
    (i : Fin n)
  :
    g.seat i ∈ g.seats.toList
  :=
    by
    simp [seat]

theorem
  seat_nextStreet
    (g : Game n)
    (i : Fin n)
  :
    g.nextStreet.seat i = (g.seat i).resetStake
  :=
    by
    simp [nextStreet, seat]

theorem
  live_nextStreet
    (g : Game n)
  :
    g.nextStreet.live = g.live.map Seat.resetStake
  :=
    by
    simp only [live, nextStreet, Vector.toList_map, List.filter_map]
    rfl

theorem
  seat_mem_live
    (g    : Game n)
    {i    : Fin n}
    (live : (g.seat i).state ≠ .folding)
  :
    g.seat i ∈ g.live
  :=
    List.mem_filter.mpr ⟨g.seat_mem i, by simpa using live⟩

/-- Everyone called: every betting seat holds the top stake. -/
theorem
  topped_of_calling
    {g       : Game n}
    (calling : g.isEveryoneCalling = true)
    {j       : Fin n}
    (bets    : (g.seat j).state = .betting)
    (i       : Fin n)
  :
    (g.seat i).stake ≤ (g.seat j).stake
  :=
    by
    simp only [
      isEveryoneCalling,
      isEveryoneMatched,
      Bool.and_eq_true,
      List.all_eq_true,
      List.mem_filter,
      beq_iff_eq
    ] at calling
    rw [calling.2 _ ⟨g.seat_mem j, by simp [bets]⟩]
    exact g.seat_stake_le_maxStake i

/-- One seat is left: it is the seat with the top stake, unless no seat has staked. -/
theorem
  Fair.topped_of_folding
    {g       : Game n}
    (fair    : g.Fair)
    (folding : g.isEveryoneFolding = true)
    {j       : Fin n}
    (bets    : (g.seat j).state = .betting)
    (i       : Fin n)
  :
    (g.seat i).stake ≤ (g.seat j).stake
  :=
    by
    obtain ⟨m, top⟩ := g.exists_maxStake
    have le := g.seat_stake_le_maxStake i
    by_cases zero : g.maxStake = 0
    · chips
    have liveM := g.seat_mem_live (i := m) fun folds => by rcases fair.folded m folds with z | lt <;> chips
    have liveJ := g.seat_mem_live (i := j) (by simp [bets])
    simp only [isEveryoneFolding, beq_iff_eq] at folding
    obtain ⟨s, single⟩ := List.length_eq_one_iff.mp folding
    rw [single, List.mem_singleton] at liveJ liveM
    rw [liveJ, ← liveM, top]
    exact le

/-- Everyone is all-in: no seat is betting. -/
theorem
  not_betting_of_shoving
    {g       : Game n}
    (shoving : g.isEveryoneShoving = true)
    (j       : Fin n)
  :
    (g.seat j).state ≠ .betting
  :=
    by
    intro bets
    simp only [isEveryoneShoving, List.all_eq_true, beq_iff_eq] at shoving
    have := shoving _ (g.seat_mem_live (i := j) (by simp [bets]))
    rw [bets] at this
    cases this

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
