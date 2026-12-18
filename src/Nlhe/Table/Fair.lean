import Nlhe.Table.Game.Seats

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-! ### The invariant -/

/-- What the seats of a hand in legal play satisfy. -/
structure
  Fair
    (g : Game n)
  :
    Prop
  where
    stake_le : ∀ i, (g.seat i).stake ≤ (g.seat i).spent
    prior_le : ∀ i j, ((g.seat j).state = .betting ∨ 0 < (g.seat j).stake) →
      (g.seat i).spent - (g.seat i).stake ≤ (g.seat j).spent - (g.seat j).stake
    folded   : ∀ i, (g.seat i).state = .folding → (g.seat i).stake = 0 ∨ (g.seat i).stake < g.maxStake
    covered  : ∃ l, (g.seat l).state ≠ .folding ∧ ∀ i, (g.seat i).spent ≤ (g.seat l).spent

theorem
  Fair.congr
    {g'   : Game n}
    {g    : Game n}
    (fair : g.Fair)
    (same : ∀ i, g'.seat i = g.seat i)
  :
    g'.Fair
  :=
    by
    have stakes := maxStake_congr fun i => congrArg Seat.stake (same i)
    exact ⟨fun i => same i ▸ fair.stake_le i, fun i j => same i ▸ same j ▸ fair.prior_le i j,
      fun i => same i ▸ stakes ▸ fair.folded i, let ⟨l, live, top⟩ := fair.covered; ⟨l, same l ▸ live,
        fun i => same i ▸ same l ▸ top i⟩⟩

theorem
  seat_nextPlayer
    (g : Game n)
    (i : Fin n)
  :
    g.nextPlayer.seat i = g.seat i
  :=
    by
    simp [seat, nextPlayer_seats]

/-- A seat that owes chips spent less than the seat holding the top stake, which is still in. -/
theorem
  Fair.short
    {g    : Game n}
    (fair : g.Fair)
    (owes : g.actor.stake < g.maxStake)
  :
    ∃ m, (g.seat m).state ≠ .folding ∧ g.actor.spent < (g.seat m).spent
  :=
    by
    obtain ⟨m, top⟩ := g.exists_maxStake
    refine ⟨m, fun folds => ?_, ?_⟩
    · rcases fair.folded m folds with zero | less <;> chips
    · have prior := fair.prior_le g.actorIdx m (.inr (by chips))
      have mine : g.actor.stake ≤ g.actor.spent := fair.stake_le g.actorIdx
      have theirs := fair.stake_le m
      have gap : g.actor.spent - g.actor.stake + g.actor.stake = g.actor.spent := Nat.sub_add_cancel mine
      have gap' :
          (g.seat m).spent - (g.seat m).stake + (g.seat m).stake
            = (g.seat m).spent :=
        Nat.sub_add_cancel theirs
      rw [← actor_eq_seat] at prior
      chips

/-- Folding keeps the seats fair: the folder owes chips, so it never held the top total. -/
theorem
  Fair.fold
    {g    : Game n}
    (fair : g.Fair)
    (bets : g.actor.state = .betting)
    (owes : g.actor.stake < g.maxStake)
  :
    g.fold.Fair
  :=
    by
    have seat_fold :
        ∀ i, g.fold.seat i = if i = g.actorIdx then g.actor.withState .folding else g.seat i :=
      g.seat_setActor _
    have stakes : g.fold.maxStake = g.maxStake := maxStake_congr fun i => by
      rw [seat_fold]
      split
      · subst_vars
        rfl
      · rfl
    obtain ⟨m, live_m, short⟩ := fair.short owes
    obtain ⟨l, live, top⟩ := fair.covered
    have other : l ≠ g.actorIdx := fun eq => by
      have := top m
      rw [eq, ← actor_eq_seat] at this
      chips
    refine ⟨fun i => ?_, fun i j premise => ?_, fun i folds => ?_, ⟨l, ?_, fun i => ?_⟩⟩
    · rw [seat_fold]
      split
      · rw [actor_eq_seat]
        exact fair.stake_le _
      · exact fair.stake_le i
    · rw [seat_fold, seat_fold]
      rw [seat_fold] at premise
      split at premise
      · rename_i eq
        subst eq
        have := fair.prior_le i g.actorIdx (.inl bets)
        split <;> simp_all [Seat.withState, ← actor_eq_seat]
      · have := fair.prior_le i j premise
        split <;> simp_all [Seat.withState, ← actor_eq_seat]
    · rw [stakes]
      rw [seat_fold] at folds ⊢
      split
      · exact .inr owes
      · rename_i other
        simp only [other, ↓reduceIte] at folds
        exact fair.folded i folds
    · simp only [seat_fold, other, ↓reduceIte]
      exact live
    · simp only [seat_fold, other, ↓reduceIte]
      split
      · rw [actor_eq_seat]
        exact top _
      · exact top i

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
    have hb :
        b.stake = g.actor.stake + chips ∧ b.spent = g.actor.spent + chips ∧ b.state ≠ .folding := by
      simp only [b]
      split <;> simp [Seat.bet, Seat.withState, bets]
    have seat' : ∀ i, (g.bet chips).seat i = if i = g.actorIdx then b else g.seat i := g.seat_bet chips
    have grows : g.maxStake ≤ (g.bet chips).maxStake := by
      obtain ⟨m, top⟩ := g.exists_maxStake
      refine Nat.le_trans ?_ ((g.bet chips).seat_stake_le_maxStake m)
      rw [seat', ← top]
      split
      · rename_i eq
        subst eq
        rw [hb.1, ← actor_eq_seat]
        chips
      · exact Nat.le_refl _
    obtain ⟨l, live, top⟩ := fair.covered
    have actorStake := fair.stake_le g.actorIdx
    rw [← actor_eq_seat] at actorStake
    refine ⟨fun i => ?_, fun i j premise => ?_, fun i folds => ?_, ?_⟩
    · rw [seat']
      split
      · chips
      · exact fair.stake_le i
    · have priorB : b.spent - b.stake = g.actor.spent - g.actor.stake := by chips
      rw [seat'] at premise
      rw [seat', seat']
      split at premise
      · rename_i eq
        subst eq
        have := fair.prior_le i g.actorIdx (.inl bets)
        rw [← actor_eq_seat] at this
        split <;> simp_all
      · have := fair.prior_le i j premise
        split
        · rename_i eq
          subst eq
          rw [actor_eq_seat] at priorB
          chips
        · simp_all
    · rw [seat'] at folds ⊢
      split at folds
      · exact absurd folds hb.2.2
      · rename_i other
        simp only [other, ↓reduceIte] at folds ⊢
        rcases fair.folded i folds with zero | less
        · exact .inl zero
        · exact .inr (Nat.lt_of_lt_of_le less grows)
    · by_cases over : (g.seat l).spent ≤ g.actor.spent + chips
      · refine ⟨g.actorIdx, by
          simp only [seat', ↓reduceIte]
          exact hb.2.2, fun i => ?_⟩
        simp only [seat', ↓reduceIte]
        split
        · exact Nat.le_refl _
        · rw [hb.2.1]
          exact Nat.le_trans (top i) over
      · have other : l ≠ g.actorIdx := fun eq => by
          rw [eq, ← actor_eq_seat] at over
          chips
        refine ⟨l, by
          simp only [seat', other, ↓reduceIte]
          exact live, fun i => ?_⟩
        simp only [seat', other, ↓reduceIte]
        split
        · rw [hb.2.1]
          chips
        · exact top i

end Game
end Nlhe
