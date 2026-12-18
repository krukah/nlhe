import Nlhe.Settle.ZeroSum.Pots

namespace Nlhe

namespace Showdown

theorem
  candidate_some
    {s    : Showdown}
    {best : Nat}
    {p    : Settlement}
    (tier : s.best = some best)
  :
    s.candidate p = true ↔ p.live = true ∧ p.strength.key < best
  :=
    by
    simp [candidate, tier]

/-- A hand left out of the next tier was paid in this one, or before it. -/
theorem
  served_enter
    {s       : Showdown}
    {best    : Nat}
    (served  : Served s)
    (kept    : (s.enter best).ledger = s.ledger)
    (entered : (s.enter best).best = some best)
    (rises   : s.distributing ≤ (s.enter best).distributing)
    (paid    :
      ∀ p ∈ s.ledger, p.live = true → some best = some p.strength.key →
        p.pnl.risked ≤ (s.enter best).distributing)
    (highest : ∀ k ∈ (s.ledger.filter s.candidate).map (·.strength.key), k ≤ best)
  :
    Served (s.enter best)
  :=
    by
    intro p mem live out
    rw [kept] at mem
    have low : ¬ p.strength.key < best := fun lt => by
      rw [(candidate_some entered).mpr ⟨live, lt⟩] at out
      contradiction
    by_cases same : p.strength.key = best
    · exact paid p mem live (by rw [same])
    · refine Nat.le_trans (served p mem live ?_) rises
      cases field : s.candidate p with
      | false => rfl
      | true =>
        have := highest _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨mem, field⟩, rfl⟩)
        omega

/-- Entering a tier leaves fewer candidates: the tier's own hand is no longer one. -/
theorem
  countP_enter_lt
    {s       : Showdown}
    {best    : Nat}
    {p₀      : Settlement}
    (entered : (s.enter best).best = some best)
    (mem₀    : p₀ ∈ s.ledger)
    (cand₀   : s.candidate p₀ = true)
    (key₀    : p₀.strength.key = best)
  :
    s.ledger.countP (s.enter best).candidate < s.ledger.countP s.candidate
  :=
    by
    have below : ∀ b, s.best = some b → best < b := fun b old => key₀ ▸ ((candidate_some old).mp cand₀).2
    refine countP_lt (fun p _ field => ?_) mem₀ cand₀ ?_
    · obtain ⟨live, lt⟩ := (candidate_some entered).mp field
      cases old : s.best with
      | none => simp [candidate, old, live]
      | some b => exact (candidate_some old).mpr ⟨live, Nat.lt_trans lt (below b old)⟩
    · simp [candidate, entered, key₀]

end Showdown
end Nlhe
