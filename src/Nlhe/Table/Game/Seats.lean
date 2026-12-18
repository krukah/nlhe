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
    have pos := g.dealer.pos
    have attained : ∀ (l : List Nat) (a : Nat), l.foldl max a = a ∨ l.foldl max a ∈ l := by
      intro l
      induction l with
      | nil =>
        intro a
        exact .inl rfl
      | cons y l ih =>
        intro a
        rcases ih (max a y) with eq | mem
        · rw [List.foldl_cons, eq]
          rcases Nat.le_total a y with le | le
          · exact .inr (by
              rw [Nat.max_eq_right le]
              exact List.mem_cons_self)
          · exact .inl (Nat.max_eq_left le)
        · exact .inr (List.mem_cons_of_mem _ mem)
    rcases attained (g.seats.toList.map Seat.stake) 0 with zero | mem
    · refine ⟨g.dealer, Nat.le_antisymm ?_ (by
        unfold maxStake
        rw [zero]
        exact Nat.zero_le _)⟩
      have := g.seat_stake_le_maxStake g.dealer
      unfold maxStake at this ⊢
      rw [zero] at this ⊢
      exact this
    · obtain ⟨s, held, eq⟩ := List.mem_map.mp mem
      obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp held
      exact ⟨⟨i, by simpa using lt⟩, by simpa [seat, maxStake] using eq⟩

/-- Every residue is one to `n` steps ahead. -/
theorem
  reach_ahead
    (a   : Nat)
    (j   : Nat)
    (lt  : j < n)
  :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ (a + k) % n = j
  :=
    by
    obtain ⟨k, hk⟩ := reach n a j lt
    have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    by_cases zero : k % n = 0
    · refine ⟨n, pos, Nat.le_refl _, ?_⟩
      rw [
        ← hk,
        Nat.add_mod a k,
        zero,
        Nat.add_zero,
        Nat.mod_mod,
        Nat.add_mod_right
      ]
    · refine ⟨k % n, Nat.pos_of_ne_zero zero, Nat.le_of_lt (Nat.mod_lt _ pos), ?_⟩
      rw [← hk, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- `seek` stops on a betting seat if one lies within its fuel. -/
theorem
  seek_betting
  :
    ∀ (fuel : Nat) (g : Game n) (k : Nat), 1 ≤ k → k ≤ fuel →
      (g.seatAt (g.ticker + k)).state = .betting → (seek fuel g).actor.state = .betting
  | 0, _, _, lo, hi, _ => absurd hi (by chips)
  | fuel + 1, g, k, lo, hi, bets => by
    rw [seek]
    split
    · assumption
    · rename_i idle
      by_cases one : k = 1
      · subst one
        exact absurd bets idle
      · refine seek_betting fuel _ (k - 1) (by chips) (by chips) ?_
        have : g.ticker + 1 + (k - 1) = g.ticker + k := by chips
        change (g.seatAt (g.ticker + 1 + (k - 1))).state = .betting
        rw [this]
        exact bets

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
    obtain ⟨k, lo, hi, idx⟩ := reach_ahead (g.dealer.val + g.ticker) i.val i.isLt
    have at_i : g.seatAt (g.ticker + k) = g.seat i := by
      simp only [seatAt, seat]
      congr 2
      rw [← Nat.add_assoc, idx]
    simp only [nextPlayer, open_, Bool.false_eq_true, ↓reduceIte]
    exact seek_betting n g k lo hi (at_i ▸ bets)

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
