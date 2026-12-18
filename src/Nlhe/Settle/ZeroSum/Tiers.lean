import Nlhe.Settle.ZeroSum.Pots
import Nlhe.Settle.ZeroSum.Enter

namespace Nlhe

namespace Showdown

theorem
  tiers_none
    {fuel : Nat}
    {s    : Showdown}
    (top  : s.strongest = none)
  :
    tiers (fuel + 1) s = s
  :=
    by
    simp only [tiers, top]

theorem
  tiers_some
    {fuel : Nat}
    {s    : Showdown}
    {best : Nat}
    (top  : s.strongest = some best)
  :
    tiers (fuel + 1) s = if (s.enter best).isComplete then s.enter best else tiers fuel (s.enter best)
  :=
    by
    simp only [tiers, top]


/-- The tiers keep the books, and with a turn per seat they pay every live hand up to its own
contribution. -/
theorem
  tiers_spec
  :
    ∀ (fuel : Nat) (s : Showdown), Inv s → Served s →
      (tiers fuel s).ledger = s.ledger ∧ Inv (tiers fuel s)
        ∧ (s.ledger.countP s.candidate ≤ fuel → (tiers fuel s).isComplete = true
            ∨ ∀ p ∈ s.ledger, p.live = true → p.pnl.risked ≤ (tiers fuel s).distributing)
  | 0, s, inv, served => by
    refine ⟨rfl, inv, fun none => .inr fun p mem live => served p mem live ?_⟩
    have := List.countP_eq_zero.mp (Nat.le_zero.mp none) p mem
    simpa using this
  | fuel + 1, s, inv, served => by
    cases top : s.strongest with
    | none =>
      rw [tiers_none top]
      refine ⟨rfl, inv, fun _ => .inr fun p mem live => served p mem live ?_⟩
      have empty := List.map_eq_nil_iff.mp (List.max?_eq_none_iff.mp top)
      have := List.filter_eq_nil_iff.mp empty p mem
      simpa using this
    | some best =>
      obtain ⟨inMap, highest⟩ := List.max?_eq_some_iff.mp top
      obtain ⟨p₀, inField, key₀⟩ := List.mem_map.mp inMap
      obtain ⟨mem₀, cand₀⟩ := List.mem_filter.mp inField
      obtain ⟨ledger, tier, inv', rises, last⟩ := pots_spec s.ledger.length { s with best := some best } inv
      have paid := last (List.countP_le_length)
      rw [tiers_some top]
      split
      · next complete => exact ⟨ledger, inv', fun _ => .inl complete⟩
      · next complete =>
        have paid    := paid.resolve_left complete
        have kept    : (s.enter best).ledger = s.ledger := ledger
        have entered : (s.enter best).best = some best := tier
        have served' := served_enter served kept entered rises paid highest
        have fewer   := countP_enter_lt entered mem₀ cand₀ key₀
        obtain ⟨ledger', inv'', last'⟩ := tiers_spec fuel (s.enter best) inv' served'
        refine ⟨ledger'.trans ledger, inv'', fun bound => ?_⟩
        rw [kept] at last'
        exact last' (by omega)

end Showdown
end Nlhe
