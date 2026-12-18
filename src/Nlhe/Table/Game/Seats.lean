import Nlhe.Table.Snap
import Nlhe.Table.Termination
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Payout

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-! ### Seats under the transition's pieces -/

theorem
  seat_setActor
    (g : Game n)
    (f : Seat → Seat)
    (i : Fin n)
  :
    (g.setActor f).seat i = if i = g.actorIdx then f g.actor else g.seat i
  :=
    by
    simp only [seat, setActor, Vector.getElem_set]
    split <;> split <;> simp_all [Fin.ext_iff]

theorem
  actorIdx_setActor
    (g : Game n)
    (f : Seat → Seat)
  :
    (g.setActor f).actorIdx = g.actorIdx
  :=
    rfl

@[simp]
theorem
  actor_setActor
    (g : Game n)
    (f : Seat → Seat)
  :
    (g.setActor f).actor = f g.actor
  :=
    by
    simp [actor, seat_setActor, actorIdx_setActor]

@[simp]
theorem
  seat_addPot
    (g     : Game n)
    (chips : Chips)
    (i     : Fin n)
  :
    (g.addPot chips).seat i = g.seat i
  :=
    rfl

@[simp]
theorem
  actorIdx_addPot
    (g     : Game n)
    (chips : Chips)
  :
    (g.addPot chips).actorIdx = g.actorIdx
  :=
    rfl

@[simp]
theorem
  actor_addPot
    (g     : Game n)
    (chips : Chips)
  :
    (g.addPot chips).actor = g.actor
  :=
    rfl

theorem
  actor_eq_seatAt
    (g : Game n)
  :
    g.actor = g.seatAt g.ticker
  :=
    rfl

theorem
  exists_maxStake
    (g : Game n)
  :
    ∃ i, (g.seat i).stake = g.maxStake
  :=
    by
    have attained : g.maxStake ∈ 0 :: g.seats.toList.map Seat.stake := List.max?_mem rfl
    rcases List.mem_cons.mp attained with zero | mem
    · have := g.seat_stake_le_maxStake g.dealer
      exact ⟨g.dealer, by chips⟩
    · obtain ⟨s, held, eq⟩ := List.mem_map.mp mem
      obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp held
      exact ⟨⟨i, by simpa using lt⟩, by simpa [seat] using eq⟩

/-- Every residue is one to `n` steps ahead. -/
theorem
  reach_ahead
    (a   : Nat)
    (i   : Nat)
    (lt  : i < n)
  :
    ∃ j, j < n ∧ (a + (j + 1)) % n = i
  :=
    by
    obtain ⟨k, hk⟩ := reach n a i lt
    have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    have below := Nat.mod_lt k pos
    by_cases zero : k % n = 0
    · refine ⟨n - 1, by omega, ?_⟩
      rw [
        Nat.sub_add_cancel pos,
        ← hk,
        Nat.add_mod a k,
        zero,
        Nat.add_zero,
        Nat.mod_mod,
        Nat.add_mod_right
      ]
    · refine ⟨k % n - 1, by omega, ?_⟩
      rw [
        Nat.sub_add_cancel (Nat.pos_of_ne_zero zero),
        ← hk,
        Nat.add_mod,
        Nat.mod_mod,
        ← Nat.add_mod
      ]

/-- `seek` stops on a betting seat if one lies within its fuel. -/
theorem
  seek_betting
  :
    ∀ (fuel : Nat) (g : Game n) (j : Nat), j < fuel →
      (g.seatAt (g.ticker + (j + 1))).state = .betting → (seek fuel g).actor.state = .betting
  | 0, _, _, lt, _ => absurd lt (Nat.not_lt_zero _)
  | fuel + 1, g, j, lt, bets => by
    rw [seek]
    split
    · assumption
    · rename_i idle
      cases j with
      | zero => exact absurd bets idle
      | succ j =>
        refine seek_betting fuel _ j (by chips) ?_
        have shift : g.ticker + 1 + (j + 1) = g.ticker + (j + 1 + 1) := by chips
        change (g.seatAt (g.ticker + 1 + (j + 1))).state = .betting
        rwa [shift]

/-- An open round has a betting seat, and `nextPlayer` hands it the action. -/
theorem
  nextPlayer_actor
    (g       : Game n)
    (betting : ∃ i, (g.seat i).state = .betting)
    (open_   : g.isEveryoneAlright = false)
  :
    g.nextPlayer.actor.state = .betting
  :=
    by
    obtain ⟨i, bets⟩ := betting
    obtain ⟨j, lt, idx⟩ := reach_ahead (g.dealer.val + g.ticker) i.val i.isLt
    have at_i : g.seatAt (g.ticker + (j + 1)) = g.seat i := by
      simp only [seatAt, seat]
      congr 2
      rw [← Nat.add_assoc, idx]
    simp only [nextPlayer, open_, Bool.false_eq_true, ↓reduceIte]
    exact seek_betting n g j lt (at_i ▸ bets)

theorem
  maxStake_congr
    {g'   : Game n}
    {g    : Game n}
    (same : ∀ i, (g'.seat i).stake = (g.seat i).stake)
  :
    g'.maxStake = g.maxStake
  :=
    by
    obtain ⟨i, hi⟩ := g.exists_maxStake
    obtain ⟨j, hj⟩ := g'.exists_maxStake
    refine Nat.le_antisymm ?_ ?_
    · rw [← hj, same]
      exact g.seat_stake_le_maxStake j
    · rw [← hi, ← same]
      exact g'.seat_stake_le_maxStake i

/-- A table with an open round has a betting seat. -/
theorem
  exists_betting
    (g     : Game n)
    (open_ : g.isEveryoneAlright = false)
  :
    ∃ i, (g.seat i).state = .betting
  :=
    by
    simp only [
      isEveryoneAlright,
      Bool.or_eq_false_iff,
      isEveryoneShoving,
      List.all_eq_false,
      live,
      List.mem_filter,
      bne_iff_ne,
      ne_eq,
      beq_iff_eq
    ] at open_
    obtain ⟨s, ⟨mem, live⟩, idle⟩ := open_.2
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    have lt' : i < n := by simpa using lt
    refine ⟨⟨i, lt'⟩, ?_⟩
    simp only [seat]
    simp only [Vector.getElem_toList] at live idle
    cases h : g.seats[i].state <;> simp_all

/-- Whatever came before, `nextPlayer` leaves a betting seat to act if the round is open. -/
theorem
  actor_nextPlayer
    (g     : Game n)
    (open_ : g.nextPlayer.isEveryoneAlright = false)
  :
    g.nextPlayer.actor.state = .betting
  :=
    by
    cases alright : g.isEveryoneAlright with
    | false => exact nextPlayer_actor g (exists_betting g alright) alright
    | true => simp [nextPlayer, alright] at open_

theorem
  actor_eq_seat
    (g : Game n)
  :
    g.actor = g.seat g.actorIdx
  :=
    rfl

end Game
end Nlhe
