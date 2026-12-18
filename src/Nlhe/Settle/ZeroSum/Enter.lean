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
    have low : ¬ p.strength.key < best := fun lt => by simp [(candidate_some entered).mpr ⟨live, lt⟩] at out
    by_cases same : p.strength.key = best
    · exact paid p mem live (by rw [same])
    · refine Nat.le_trans (served p mem live ?_) rises
      cases field : s.candidate p with
      | false => rfl
      | true =>
        have := highest _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨mem, field⟩, rfl⟩)
        omega

/-- The strongest key belongs to a candidate. -/
theorem
  exists_of_strongest
    {s    : Showdown}
    {best : Nat}
    (top  : s.strongest = some best)
  :
    ∃ p ∈ s.ledger, s.candidate p = true ∧ p.strength.key = best
  :=
    by
    obtain ⟨p, inField, key⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp top).1
    obtain ⟨mem, cand⟩ := List.mem_filter.mp inField
    exact ⟨p, mem, cand, key⟩

/-- Entering a tier leaves fewer candidates: the tier's own hand is no longer one. -/
theorem
  countP_enter_lt
    {s       : Showdown}
    {best    : Nat}
    (entered : (s.enter best).best = some best)
    (top     : s.strongest = some best)
  :
    s.ledger.countP (s.enter best).candidate < s.ledger.countP s.candidate
  :=
    by
    obtain ⟨p₀, mem₀, cand₀, key₀⟩ := exists_of_strongest top
    have below : ∀ b, s.best = some b → best < b := fun b old => key₀ ▸ ((candidate_some old).mp cand₀).2
    refine countP_lt (fun p _ field => ?_) mem₀ cand₀ ?_
    · obtain ⟨live, lt⟩ := (candidate_some entered).mp field
      cases old : s.best with
      | none => simp [candidate, old, live]
      | some b => exact (candidate_some old).mpr ⟨live, Nat.lt_trans lt (below b old)⟩
    · simp [candidate, entered, key₀]

end Showdown
end Nlhe
