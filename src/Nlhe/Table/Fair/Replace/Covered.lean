import Nlhe.Table.Fair.Replace

namespace Nlhe

namespace Game

variable
  {n : Nat}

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
  Fair.covered_of_replaced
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

end Game
end Nlhe
