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
    have liveJ : g.seat j ∈ g.live := List.mem_filter.mpr ⟨g.seat_mem j, by simp [bets]⟩
    obtain ⟨m, top⟩ := g.exists_maxStake
    have le := g.seat_stake_le_maxStake i
    simp only [isEveryoneAlright, Bool.or_eq_true] at closed
    rcases closed with (calling | folding) | shoving
    · simp only [
        isEveryoneCalling,
        isEveryoneMatched,
        Bool.and_eq_true,
        List.all_eq_true,
        List.mem_filter,
        beq_iff_eq
      ] at calling
      rw [calling.2 _ ⟨g.seat_mem j, by simp [bets]⟩]
      exact le
    · by_cases zero : g.maxStake = 0
      · chips
      · have liveM : g.seat m ∈ g.live := List.mem_filter.mpr ⟨g.seat_mem m, by
          cases folds : (g.seat m).state
          · rfl
          · rfl
          · rcases fair.folded m folds with z | lt <;> chips⟩
        simp only [isEveryoneFolding, beq_iff_eq] at folding
        obtain ⟨s, single⟩ := List.length_eq_one_iff.mp folding
        rw [single, List.mem_singleton] at liveJ liveM
        rw [liveJ, ← liveM, top]
        exact le
    · simp only [isEveryoneShoving, List.all_eq_true, beq_iff_eq] at shoving
      have := shoving _ liveJ
      rw [bets] at this
      cases this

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
    · rw [seat_nextStreet]
      exact Nat.zero_le _
    · simp only [seat_nextStreet, Seat.resetStake, Nat.lt_irrefl, or_false] at premise ⊢
      have prior := fair.prior_le i j (.inl premise)
      have := fair.topped closed j premise i
      have := fair.stake_le i
      have := fair.stake_le j
      chips
    · rw [seat_nextStreet]
      exact .inl rfl
    · rw [seat_nextStreet]
      exact live
    · simp only [seat_nextStreet, Seat.resetStake]
      exact top i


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
