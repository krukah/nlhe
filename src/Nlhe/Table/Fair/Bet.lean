import Nlhe.Table.Fair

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
    have first := g.seat_setActor (·.bet chips)
    have actor' : ((g.setActor (·.bet chips)).addPot chips).actor = g.actor.bet chips := by
      change (g.setActor (·.bet chips)).seat g.actorIdx = _
      simp only [first, ↓reduceIte]
    split
    · rename_i broke
      rw [seat_setActor, actor']
      change (if i = g.actorIdx then _ else (g.setActor (·.bet chips)).seat i) = _
      rw [first]
      rw [actor'] at broke
      split <;> simp_all
    · rename_i solvent
      change (g.setActor (·.bet chips)).seat i = _
      rw [first]
      rw [actor'] at solvent
      split <;> simp_all

/-! ### One seat raised

`g'` is `g` with the actor's seat replaced by `b`, which put `chips` more in and did not fold. -/

theorem
  maxStake_le_of_raised
    {g     : Game n}
    {g'    : Game n}
    {b     : Seat}
    {chips : Chips}
    (seat' : ∀ i, g'.seat i = if i = g.actorIdx then b else g.seat i)
    (stake : b.stake = g.actor.stake + chips)
  :
    g.maxStake ≤ g'.maxStake
  :=
    by
    obtain ⟨m, top⟩ := g.exists_maxStake
    refine Nat.le_trans ?_ (g'.seat_stake_le_maxStake m)
    rw [seat', ← top]
    split
    · rename_i eq
      subst eq
      rw [stake, ← actor_eq_seat]
      chips
    · exact Nat.le_refl _

theorem
  Fair.stake_le_of_raised
    {g     : Game n}
    {g'    : Game n}
    {b     : Seat}
    {chips : Chips}
    (fair  : g.Fair)
    (seat' : ∀ i, g'.seat i = if i = g.actorIdx then b else g.seat i)
    (stake : b.stake = g.actor.stake + chips)
    (spent : b.spent = g.actor.spent + chips)
    (i     : Fin n)
  :
    (g'.seat i).stake ≤ (g'.seat i).spent
  :=
    by
    have actor := fair.stake_le g.actorIdx
    rw [seat']
    split
    · rw [stake, spent]
      exact Nat.add_le_add_right actor chips
    · exact fair.stake_le i

theorem
  Fair.prior_le_of_raised
    {g     : Game n}
    {g'    : Game n}
    {b     : Seat}
    {chips : Chips}
    (fair  : g.Fair)
    (bets  : g.actor.state = .betting)
    (seat' : ∀ i, g'.seat i = if i = g.actorIdx then b else g.seat i)
    (stake : b.stake = g.actor.stake + chips)
    (spent : b.spent = g.actor.spent + chips)
    (i     : Fin n)
    (j     : Fin n)
    (moves : (g'.seat j).state = .betting ∨ 0 < (g'.seat j).stake)
  :
    (g'.seat i).spent - (g'.seat i).stake ≤ (g'.seat j).spent - (g'.seat j).stake
  :=
    by
    have prior : b.spent - b.stake = g.actor.spent - g.actor.stake := by
      rw [stake, spent, Nat.add_sub_add_right]
    rw [seat'] at moves
    rw [seat', seat']
    split at moves
    · split
      · exact Nat.le_refl _
      · rw [prior]
        exact fair.prior_le i g.actorIdx (.inl bets)
    · split
      · rw [prior]
        exact fair.prior_le g.actorIdx j moves
      · exact fair.prior_le i j moves

theorem
  Fair.folded_of_raised
    {g     : Game n}
    {g'    : Game n}
    {b     : Seat}
    (fair  : g.Fair)
    (seat' : ∀ i, g'.seat i = if i = g.actorIdx then b else g.seat i)
    (live  : b.state ≠ .folding)
    (grows : g.maxStake ≤ g'.maxStake)
    (i     : Fin n)
    (folds : (g'.seat i).state = .folding)
  :
    (g'.seat i).stake = 0 ∨ (g'.seat i).stake < g'.maxStake
  :=
    by
    rw [seat'] at folds ⊢
    split at folds
    · exact absurd folds live
    · rename_i other
      simp only [other, ↓reduceIte] at folds ⊢
      rcases fair.folded i folds with zero | less
      · exact .inl zero
      · exact .inr (Nat.lt_of_lt_of_le less grows)

/-- The raised seat covers every seat once it has put in at least the old cover. -/
theorem
  covered_actor
    {g     : Game n}
    {g'    : Game n}
    {b     : Seat}
    {l     : Fin n}
    (seat' : ∀ i, g'.seat i = if i = g.actorIdx then b else g.seat i)
    (live  : b.state ≠ .folding)
    (top   : ∀ i, (g.seat i).spent ≤ (g.seat l).spent)
    (over  : (g.seat l).spent ≤ b.spent)
  :
    ∃ k, (g'.seat k).state ≠ .folding ∧ ∀ i, (g'.seat i).spent ≤ (g'.seat k).spent
  :=
    by
    refine ⟨g.actorIdx, by simpa [seat'] using live, fun i => ?_⟩
    simp only [seat', ↓reduceIte]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (top i) over

/-- The old cover still covers every seat while the raised seat has put in less. -/
theorem
  covered_other
    {g     : Game n}
    {g'    : Game n}
    {b     : Seat}
    {l     : Fin n}
    (seat' : ∀ i, g'.seat i = if i = g.actorIdx then b else g.seat i)
    (alive : (g.seat l).state ≠ .folding)
    (top   : ∀ i, (g.seat i).spent ≤ (g.seat l).spent)
    (other : l ≠ g.actorIdx)
    (under : b.spent < (g.seat l).spent)
  :
    ∃ k, (g'.seat k).state ≠ .folding ∧ ∀ i, (g'.seat i).spent ≤ (g'.seat k).spent
  :=
    by
    refine ⟨l, by simpa [seat', other] using alive, fun i => ?_⟩
    simp only [seat', other, ↓reduceIte]
    split
    · exact Nat.le_of_lt under
    · exact top i

theorem
  Fair.covered_of_raised
    {g     : Game n}
    {g'    : Game n}
    {b     : Seat}
    {chips : Chips}
    (fair  : g.Fair)
    (seat' : ∀ i, g'.seat i = if i = g.actorIdx then b else g.seat i)
    (spent : b.spent = g.actor.spent + chips)
    (live  : b.state ≠ .folding)
  :
    ∃ l, (g'.seat l).state ≠ .folding ∧ ∀ i, (g'.seat i).spent ≤ (g'.seat l).spent
  :=
    by
    obtain ⟨l, alive, top⟩ := fair.covered
    by_cases over : (g.seat l).spent ≤ b.spent
    · exact covered_actor seat' live top over
    · have other : l ≠ g.actorIdx := by
        rintro rfl
        rw [spent] at over
        exact over (Nat.le_add_right _ _)
      exact covered_other seat' alive top other (Nat.lt_of_not_le over)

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
    have grows := maxStake_le_of_raised seat' stake
    exact {
      stake_le := fair.stake_le_of_raised seat' stake spent
      prior_le := fair.prior_le_of_raised bets seat' stake spent
      folded   := fair.folded_of_raised seat' live grows
      covered  := fair.covered_of_raised seat' spent live
    }

end Game
end Nlhe
