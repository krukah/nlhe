import Nlhe.Table.Termination.Owes
import Nlhe.Table.Termination.Owes.Before

/-!
# Restating the actor

Folding, or going all-in for nothing, moves one seat's state and never back to betting: the
betting census drops, or it holds and the census of the state left drops.
-/

namespace Nlhe

namespace Game

variable
  {n : Nat}

theorem
  behind_restate
    (g     : Game n)
    (state : State)
  :
    (g.setActor (·.withState state)).behind = g.behind
  :=
    by
    have := setActor_state_total g state
    simp only [total, setActor_pot] at this
    chips

/-- Restating the actor moves one seat out of its old state's census and into the new one's. -/
theorem
  census_restate
    (g     : Game n)
    (state : State)
    (s     : State)
  :
    (g.setActor (·.withState state)).census s + (if g.actor.state = s then 1 else 0)
      = g.census s + (if state = s then 1 else 0)
  :=
    setActor_tally g (·.withState state) fun t => if t.state = s then 1 else 0

/-- A betting actor that stops betting lowers the betting census. -/
theorem
  restate_betting_before
    (g     : Game n)
    (state : State)
    (quits : state ≠ .betting)
    (bets  : g.actor.state = .betting)
  :
    Before (g.setActor (·.withState state)).nextPlayer g
  :=
    by
    obtain ⟨streets, behind, census, -⟩ :=
      frame (nextPlayer_seats (g.setActor (·.withState state))) (nextPlayer_pot _) (nextPlayer_board _)
    have betting := census_restate g state .betting
    simp only [bets, quits, ↓reduceIte] at betting
    refine before_census streets (behind.trans (behind_restate g state)) ?_
    rw [census]
    omega

/-- An actor that leaves `third` for another state off betting lowers `third`'s census and
holds the betting census. -/
theorem
  restate_third_before
    (g      : Game n)
    (state  : State)
    (third  : State)
    (quits  : state ≠ .betting)
    (idle   : third ≠ .betting)
    (moves  : third ≠ state)
    (post   : ∀ g' : Game n, g'.pot = g.pot → g'.board = g.board → g'.posture = g'.census third)
    (leaves : g.actor.state = third)
  :
    Before (g.setActor (·.withState state)).nextPlayer g
  :=
    by
    obtain ⟨streets, behind, census, posture⟩ :=
      frame (nextPlayer_seats (g.setActor (·.withState state))) (nextPlayer_pot _) (nextPlayer_board _)
    have betting := census_restate g state .betting
    have other   := census_restate g state third
    simp only [leaves, idle, quits, ↓reduceIte] at betting
    simp only [leaves, moves.symm, ↓reduceIte] at other
    refine before_posture streets (behind.trans (behind_restate g state)) ?_ ?_
    · rw [census]
      omega
    · rw [posture, post (g.setActor (·.withState state)) rfl rfl, post g rfl rfl]
      omega

/-- Folding or going all-in for nothing: one seat's state moves, and never back to betting. -/
theorem
  restate_before
    (g     : Game n)
    (state : State)
    (third : State)
    (live  : g.isEveryoneAlright = false)
    (quits : state ≠ .betting)
    (idle  : third ≠ .betting)
    (moves : third ≠ state)
    (post  : ∀ g' : Game n, g'.pot = g.pot → g'.board = g.board → g'.posture = g'.census third)
  :
    Before (g.setActor (·.withState state)).nextPlayer g
  :=
    by
    by_cases same : g.actor.state = state
    · rw [setActor_id g _ (same ▸ rfl)]
      exact idle_before g live fun owes => quits (same.symm.trans owes.1)
    · by_cases bets : g.actor.state = .betting
      · exact restate_betting_before g state quits bets
      · have leaves : g.actor.state = third := by
          cases actor : g.actor.state <;> cases state <;> cases third <;> simp_all
        exact restate_third_before g state third quits idle moves post leaves

end Game
end Nlhe
