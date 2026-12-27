import Nlhe.Settle.ZeroSum

namespace Nlhe

namespace Showdown

theorem
  capped_zero
    (ledger : List Settlement)
  :
    capped ledger 0 = 0
  :=
    by
    induction ledger with
    | nil => rfl
    | cons p rest ih =>
      simp only [capped, List.map_cons, List.sum_cons] at *
      rw [ih]
      simp

theorem
  capped_full
    {ledger : List Settlement}
    {level  : Chips}
    (under  : ∀ q ∈ ledger, q.pnl.risked ≤ level)
  :
    capped ledger level = risked ledger
  :=
    by
    induction ledger with
    | nil => rfl
    | cons p rest ih =>
      have := ih fun q held => under q (List.mem_cons_of_mem _ held)
      have := under p List.mem_cons_self
      simp only [capped, risked, List.map_cons, List.sum_cons] at *
      chips

/-- Raising the level from `low` to `high` adds what each seat put in between them. -/
theorem
  capped_step
    (ledger   : List Settlement)
    {low      : Chips}
    {high     : Chips}
    (le       : low ≤ high)
  :
    (ledger.map fun p => min p.pnl.risked high - low).sum + capped ledger low = capped ledger high
  :=
    by
    induction ledger with
    | nil => rfl
    | cons p rest ih =>
      simp only [capped, List.map_cons, List.sum_cons] at *
      chips

end Showdown
end Nlhe
