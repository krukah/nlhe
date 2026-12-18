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
    obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp mem
    have lt' : i < n := by simpa using lt
    obtain ⟨k, hk⟩ := reach n (g.dealer.val + g.ticker) i lt'
    have idx : (g.dealer.val + (g.ticker + k)) % n = i := by
      rw [← Nat.add_assoc]
      exact hk
    have here : g.seatAt (g.ticker + k) = s := by
      simp only [seatAt, seat, idx]
      simpa using eq
    exact ⟨k, by
      rw [OwesAt, here]
      exact ⟨by simpa using betting, by simpa using owes⟩⟩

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
    obtain ⟨t, tpos, tick, clear⟩ := seek_spec m g
    have next : g.nextPlayer = seek (m + 1) g := by simp [nextPlayer, live]
    rw [← next] at tick
    by_cases early : g.ticker ≤ m + 1 + 2
    · exact before_ticker hs hb (hc _) hp (by omega)
    · have ex := exists_owes g (unmatched_of_late live (touched_of_late (by omega)))
      have spec : g.OwesAt (g.ticker + g.gap) := least_spec ex
      have nonzero : g.gap ≠ 0 := fun zero =>
        settled (by
          have here : g.ticker + g.gap = g.ticker := by omega
          rw [here] at spec
          exact spec)
      have le : t ≤ g.gap := Nat.le_of_not_lt fun lt => clear g.gap (Nat.pos_of_ne_zero nonzero) lt spec.1
      have moved : g.nextPlayer.OwesAt (g.nextPlayer.ticker + (g.gap - t)) := by
        rw [owesAt_congr (nextPlayer_seats g) (nextPlayer_dealer g), tick]
        have : g.ticker + t + (g.gap - t) = g.ticker + g.gap := by omega
        rw [this]
        exact spec
      exact before_gap hs hb (hc _) hp (by omega) (Nat.lt_of_le_of_lt (least_le moved) (by omega))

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

/-- Folding or going all-in for nothing: one seat's state moves, and never back to betting. -/
theorem
  restate_before
    (g           : Game n)
    (state       : State)
    (third       : State)
    (live        : g.isEveryoneAlright = false)
    (h₁          : state ≠ .betting)
    (h₂          : third ≠ .betting)
    (h₃          : third ≠ state)
    (post        : ∀ g' : Game n, g'.pot = g.pot → g'.board = g.board → g'.posture = g'.census third)
  :
    Before (g.setActor (·.withState state)).nextPlayer g
  :=
    by
    by_cases same : g.actor.state = state
    · have fixed : g.actor.withState state = g.actor := by
        rw [← same]
        rfl
      rw [setActor_id g _ fixed]
      exact idle_before g live fun owes => h₁ (same.symm.trans owes.1)
    · obtain ⟨hs, hb, hc, hp⟩ :=
        frame (nextPlayer_seats (g.setActor (·.withState state))) (nextPlayer_pot _) (nextPlayer_board _)
      have behind : (g.setActor (·.withState state)).behind = g.behind := by
        have := setActor_state_total g state
        simp only [total, setActor_pot] at this
        chips
      have betting :
          (g.setActor (·.withState state)).census .betting + (if g.actor.state = .betting then 1 else 0)
            = g.census .betting + (if state = .betting then 1 else 0) :=
        setActor_tally g (·.withState state) fun s => if s.state = .betting then 1 else 0
      have other :
          (g.setActor (·.withState state)).census third + (if g.actor.state = third then 1 else 0)
            = g.census third + (if state = third then 1 else 0) :=
        setActor_tally g (·.withState state) fun s => if s.state = third then 1 else 0
      by_cases bets : g.actor.state = .betting
      · refine before_census hs (hb.trans behind) ?_
        rw [hc]
        simp only [bets, h₁, ↓reduceIte] at betting
        exact (by omega : (g.setActor (·.withState state)).census .betting < g.census .betting)
      · have isThird : g.actor.state = third := by
          cases actor : g.actor.state <;> cases state <;> cases third <;> simp_all
        refine before_posture hs (hb.trans behind) ?_ ?_
        · rw [hc]
          simp only [bets, h₁, ↓reduceIte] at betting
          exact (by omega : (g.setActor (·.withState state)).census .betting = g.census .betting)
        · rw [hp, post (g.setActor (·.withState state)) rfl rfl, post g rfl rfl]
          simp only [isThird, h₃.symm, ↓reduceIte] at other
          exact (by omega : (g.setActor (·.withState state)).census third < g.census third)

end Game
end Nlhe
