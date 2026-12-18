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

end Game
end Nlhe
