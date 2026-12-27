import Nlhe.Settle.ZeroSum
import Nlhe.Settle.ZeroSum.Capped
import Nlhe.Settle.ZeroSum.Pots
import Nlhe.Settle.ZeroSum.Tiers

namespace Nlhe

namespace Showdown

/-- Before any tier is paid, nothing is owed and nothing is paid out. -/
theorem
  inv_start
    (ledger : List Settlement)
  :
    Inv { ledger, rewards := List.replicate ledger.length 0 }
  :=
    ⟨by simp [capped_zero], by simp⟩

/-- Before any tier is paid, no live hand is left out. -/
theorem
  served_start
    (ledger : List Settlement)
  :
    Served { ledger, rewards := List.replicate ledger.length 0 }
  :=
    by
    intro p _ live out
    simp [candidate, live] at out

/-- Zero-sum showdown: when the largest contribution belongs to a live hand, the rewards total
exactly the chips risked. Side pots, split pots and odd chips included. -/
theorem
  run_sum
    {ledger  : List Settlement}
    (covered : Covered ledger)
  :
    (run ledger).rewards.sum = risked ledger
  :=
    by
    obtain ⟨same, ⟨books, _⟩, last⟩ := tiers_spec ledger.length _ (inv_start ledger) (served_start ledger)
    rcases last List.countP_le_length with complete | paid
    · simp only [isComplete, beq_iff_eq] at complete
      rw [show (run ledger).rewards.sum = _ from complete.symm]
      exact congrArg (fun l => (l.map (·.pnl.risked)).sum) same
    · obtain ⟨top, mem, live, most⟩ := covered
      have reached := paid top mem live
      rw [show (run ledger).rewards.sum = _ from books, show (tiers ledger.length _).ledger = ledger from same]
      exact capped_full fun q held => Nat.le_trans (most q held) reached

theorem
  run_length
    (ledger : List Settlement)
  :
    (run ledger).rewards.length = ledger.length
  :=
    by
    obtain ⟨same, ⟨_, len⟩, _⟩ := tiers_spec ledger.length _ (inv_start ledger) (served_start ledger)
    exact len.trans (congrArg List.length same)

theorem
  length_settle
    (ledger : List Settlement)
  :
    (settle ledger).length = ledger.length
  :=
    by
    simp [settle, run_length]

end Showdown
end Nlhe
