import Nlhe.Settle.ZeroSum
import Nlhe.Settle.ZeroSum.Capped
import Nlhe.Settle.ZeroSum.Pots
import Nlhe.Settle.ZeroSum.Tiers

namespace Nlhe

namespace Showdown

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
    have inv : Inv { ledger, rewards := List.replicate ledger.length 0 } :=
      ⟨by simp [capped_zero], by simp⟩
    have served : Served { ledger, rewards := List.replicate ledger.length 0 } := by
      intro p _ live out
      simp [candidate, live] at out
    obtain ⟨same, ⟨books, _⟩, last⟩ := tiers_spec ledger.length _ inv served
    rcases last List.countP_le_length with complete | paid
    · simp only [isComplete, beq_iff_eq] at complete
      rw [show (run ledger).rewards.sum = _ from complete.symm]
      exact congrArg (fun l => (l.map (·.pnl.risked)).sum) same
    · obtain ⟨top, mem, live, most⟩ := covered
      have reached := paid top mem live
      rw [show (run ledger).rewards.sum = _ from books, show (tiers ledger.length _).ledger = ledger from same]
      exact capped_full fun q hq => Nat.le_trans (most q hq) reached

theorem
  run_length
    (ledger : List Settlement)
  :
    (run ledger).rewards.length = ledger.length
  :=
    by
    have inv : Inv { ledger, rewards := List.replicate ledger.length 0 } := ⟨by simp [capped_zero], by simp⟩
    have served : Served { ledger, rewards := List.replicate ledger.length 0 } := by
      intro p _ live out
      simp [candidate, live] at out
    obtain ⟨same, ⟨_, len⟩, _⟩ := tiers_spec ledger.length _ inv served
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
