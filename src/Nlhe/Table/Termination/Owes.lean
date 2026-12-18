import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Table.Conservation.Afford
import Nlhe.Cfr.Exact
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Termination.Order
import Nlhe.Table.Termination.Seek

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- The round is open at a choice. -/
theorem
  not_alright
    {g      : Game n}
    (choice : g.isChoice = true)
  :
    g.isEveryoneAlright = false
  :=
    by
    cases alright : g.isEveryoneAlright with
    | false => rfl
    | true =>
      simp only [isChoice, mustStop, mustDeal, alright] at choice
      split at choice <;> simp_all

/-- The action reaches every seat. -/
theorem
  exists_seatAt
    (g : Game n)
    (i : Fin n)
  :
    ∃ k, g.seatAt (g.ticker + k) = g.seat i
  :=
    by
    obtain ⟨k, reaches⟩ := reach n (g.dealer.val + g.ticker) i i.isLt
    have idx : (g.dealer.val + (g.ticker + k)) % n = i := by rwa [← Nat.add_assoc]
    exact ⟨k, by simp only [seatAt, idx]⟩

/-- An unmatched table has a seat that owes, and the action reaches it. -/
theorem
  exists_owes
    (g         : Game n)
    (unmatched : g.isEveryoneMatched = false)
  :
    ∃ k, g.OwesAt (g.ticker + k)
  :=
    by
    simp only [isEveryoneMatched, List.all_eq_false, List.mem_filter] at unmatched
    obtain ⟨s, ⟨mem, betting⟩, owes⟩ := unmatched
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨k, here⟩ := g.exists_seatAt ⟨i, by simpa using lt⟩
    refine ⟨k, ?_⟩
    rw [OwesAt, here]
    exact ⟨by simpa [seat] using betting, by simpa [seat] using owes⟩

/-- Past two rounds of the table, everyone has acted. -/
theorem
  touched_of_late
    {g    : Game n}
    (late : n + 2 < g.ticker)
  :
    g.isEveryoneTouched = true
  :=
    by
    simp only [isEveryoneTouched, decide_eq_true_eq]
    split <;> (try split) <;> omega

/-- A live table where everyone has acted is not matched. -/
theorem
  unmatched_of_late
    {g       : Game n}
    (live    : g.isEveryoneAlright = false)
    (touched : g.isEveryoneTouched = true)
  :
    g.isEveryoneMatched = false
  :=
    by
    cases matched : g.isEveryoneMatched with
    | false => rfl
    | true => simp [isEveryoneAlright, isEveryoneCalling, touched, matched] at live

/-- The seat that owes next is not the one acting now. -/
theorem
  gap_ne_zero
    (g       : Game n)
    (settled : ¬g.OwesAt g.ticker)
    (spec    : g.OwesAt (g.ticker + g.gap))
  :
    g.gap ≠ 0
  :=
    fun zero => settled (by simpa [zero] using spec)

/-- Passing the action moves the ticker forward, and past no betting seat. -/
theorem
  nextPlayer_spec
    {m    : Nat}
    (g    : Game (m + 1))
    (live : g.isEveryoneAlright = false)
  :
    ∃ t, 0 < t ∧ g.nextPlayer.ticker = g.ticker + t
      ∧ ∀ i, 0 < i → i < t → (g.seatAt (g.ticker + i)).state ≠ .betting
  :=
    by
    have next : g.nextPlayer = seek (m + 1) g := by simp [nextPlayer, live]
    rw [next]
    exact seek_spec m g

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
    obtain ⟨hs, hb, hc, hp⟩ := frame (nextPlayer_seats g) (nextPlayer_pot g) (nextPlayer_board g)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, tpos, tick, clear⟩ := nextPlayer_spec g live
    by_cases early : g.ticker ≤ m + 1 + 2
    · exact before_ticker hs hb (hc _) hp (by omega)
    · have closes := idle_late_before g live settled (by omega) tpos tick clear
      exact before_gap hs hb (hc _) hp (by omega) closes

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
    obtain ⟨hs, hb, -, -⟩ := frame (nextPlayer_seats (g.bet chips)) (nextPlayer_pot _) (nextPlayer_board _)
    have total := bet_total g chips afford
    have pot : (g.bet chips).pot = g.pot + chips := by
      unfold bet allIn
      split <;> rfl
    have street : (g.bet chips).streetsLeft = g.streetsLeft := by
      unfold bet allIn
      split <;> rfl
    refine before_behind (hs.trans street) ?_
    rw [hb]
    unfold Game.total at total
    rw [pot] at total
    chips

end Game
end Nlhe
