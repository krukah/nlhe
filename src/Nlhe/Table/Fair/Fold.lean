import Nlhe.Table.Fair

namespace Nlhe

namespace Game

variable
  {n : Nat}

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

end Game
end Nlhe
