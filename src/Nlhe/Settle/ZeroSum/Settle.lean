import Nlhe.Settle.ZeroSum
import Nlhe.Settle.ZeroSum.Run

namespace Nlhe

namespace Showdown

theorem
  zip_reward
  :
    ∀ (ledger : List Settlement) (rewards : List Chips), rewards.length = ledger.length →
      ((List.zipWith Settlement.add ledger rewards).map (·.pnl.reward)).sum
        = (ledger.map (·.pnl.reward)).sum + rewards.sum
  | [], [], _ => rfl
  | [], _ :: _, len => by simp at len
  | _ :: _, [], len => by simp at len
  | p :: ledger, r :: rewards, len => by
    have := zip_reward ledger rewards (by simpa using len)
    simp only [
      List.zipWith_cons_cons,
      List.map_cons,
      List.sum_cons,
      Settlement.add,
      this
    ]
    chips

theorem
  zip_risked
  :
    ∀ (ledger : List Settlement) (rewards : List Chips), rewards.length = ledger.length →
      risked (List.zipWith Settlement.add ledger rewards) = risked ledger
  | [], [], _ => rfl
  | [], _ :: _, len => by simp at len
  | _ :: _, [], len => by simp at len
  | p :: ledger, r :: rewards, len => by
    have := zip_risked ledger rewards (by simpa using len)
    simp only [
      risked,
      List.zipWith_cons_cons,
      List.map_cons,
      List.sum_cons,
      Settlement.add
    ] at *
    rw [this]

theorem
  won_sum
    (ledger : List Settlement)
  :
    (ledger.map Settlement.won).sum =
      (((ledger.map (·.pnl.reward)).sum : Nat) : Int) - ((risked ledger : Nat) : Int)
  :=
    by
    induction ledger with
    | nil => rfl
    | cons p rest ih =>
      simp only [
        risked,
        List.map_cons,
        List.sum_cons,
        Settlement.won,
        PnL.won
      ] at *
      rw [ih]
      unfold Chips
      omega

/-- Every chip risked comes back to some seat. -/
theorem
  settle_reward
    {ledger  : List Settlement}
    (covered : Covered ledger)
    (fresh   : ∀ p ∈ ledger, p.pnl.reward = 0)
  :
    ((settle ledger).map (·.pnl.reward)).sum = risked ledger
  :=
    by
    have none : (ledger.map (·.pnl.reward)).sum = 0 := by
      clear covered
      induction ledger with
      | nil => rfl
      | cons p rest ih =>
        simp only [
          List.map_cons,
          List.sum_cons,
          fresh p List.mem_cons_self,
          ih fun q held => fresh q (List.mem_cons_of_mem _ held)
        ]
    rw [settle, zip_reward _ _ (run_length ledger), none, run_sum covered]
    exact Nat.zero_add _

/-- The showdown is zero-sum: net winnings over the table total nothing. -/
theorem
  settle_zero_sum
    {ledger  : List Settlement}
    (covered : Covered ledger)
    (fresh   : ∀ p ∈ ledger, p.pnl.reward = 0)
  :
    ((settle ledger).map Settlement.won).sum = 0
  :=
    by
    rw [won_sum, settle_reward covered fresh, settle, zip_risked _ _ (run_length ledger)]
    omega

end Showdown
end Nlhe
