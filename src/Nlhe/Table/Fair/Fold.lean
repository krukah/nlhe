import Nlhe.Table.Fair.Replace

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

theorem
  seat_fold
    (g : Game n)
    (i : Fin n)
  :
    g.fold.seat i = if i = g.actorIdx then g.actor.withState .folding else g.seat i
  :=
    g.seat_setActor _ i

theorem
  seat_fold_other
    {g     : Game n}
    {i     : Fin n}
    (other : i ≠ g.actorIdx)
  :
    g.fold.seat i = g.seat i
  :=
    by
    simp [seat_fold, other]

theorem
  stake_fold
    (g : Game n)
    (i : Fin n)
  :
    (g.fold.seat i).stake = (g.seat i).stake
  :=
    by
    rw [seat_fold]
    split
    · subst_vars
      rfl
    · rfl

theorem
  spent_fold
    (g : Game n)
    (i : Fin n)
  :
    (g.fold.seat i).spent = (g.seat i).spent
  :=
    by
    rw [seat_fold]
    split
    · subst_vars
      rfl
    · rfl

theorem
  maxStake_fold
    (g : Game n)
  :
    g.fold.maxStake = g.maxStake
  :=
    maxStake_congr (stake_fold g)

theorem
  Fair.folded_fold
    {g     : Game n}
    (fair  : g.Fair)
    (owes  : g.actor.stake < g.maxStake)
    (i     : Fin n)
    (folds : (g.fold.seat i).state = .folding)
  :
    (g.fold.seat i).stake = 0 ∨ (g.fold.seat i).stake < g.fold.maxStake
  :=
    by
    rw [maxStake_fold, stake_fold]
    by_cases mover : i = g.actorIdx
    · exact mover ▸ .inr owes
    · exact fair.folded i (seat_fold_other mover ▸ folds)

/-- The folder owes chips, so the seat that covers every other is someone else, still in. -/
theorem
  Fair.covered_fold
    {g    : Game n}
    (fair : g.Fair)
    (owes : g.actor.stake < g.maxStake)
  :
    ∃ l, (g.fold.seat l).state ≠ .folding ∧ ∀ i, (g.fold.seat i).spent ≤ (g.fold.seat l).spent
  :=
    by
    obtain ⟨m, -, short⟩ := fair.short owes
    obtain ⟨l, live, top⟩ := fair.covered
    have other : l ≠ g.actorIdx := by
      rintro rfl
      exact absurd (top m) (Nat.not_le_of_lt short)
    refine ⟨l, ?_, fun i => ?_⟩
    · rw [seat_fold_other other]
      exact live
    · rw [spent_fold, spent_fold]
      exact top i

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
    {
      stake_le := fair.stake_le_of_replaced (g.seat_fold) (chips := 0) rfl rfl
      prior_le := fair.prior_le_of_replaced bets (g.seat_fold) (chips := 0) rfl rfl
      folded   := fair.folded_fold owes
      covered  := fair.covered_fold owes
    }

end Game
end Nlhe
