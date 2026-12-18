import Nlhe.Table.Fair

/-!
# One seat replaced

`g'` is `g` with the actor's seat replaced by `b`, which put `chips` more in. A bet puts in its
chips and stays in; a fold puts in none and leaves.
-/

namespace Nlhe

namespace Game

variable
  {n : Nat}

theorem
  maxStake_le_of_replaced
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
  Fair.stake_le_of_replaced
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
  Fair.prior_le_of_replaced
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
    split at moves <;> split
    · exact Nat.le_refl _
    · exact prior ▸ fair.prior_le i g.actorIdx (.inl bets)
    · exact prior ▸ fair.prior_le g.actorIdx j moves
    · exact fair.prior_le i j moves

theorem
  Fair.folded_of_replaced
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

end Game
end Nlhe
