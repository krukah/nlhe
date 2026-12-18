import Nlhe.Settle.ZeroSum.Pots
import Nlhe.Settle.ZeroSum.Pots.Pays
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


/-- The tiers from `s` with `fuel` turns keep the books, and with a turn per candidate they pay
every live hand up to its own contribution. -/
abbrev
  Settles
    (fuel : Nat)
    (s    : Showdown)
  :
    Prop
  :=
    (tiers fuel s).ledger = s.ledger ∧ Inv (tiers fuel s)
      ∧ (s.ledger.countP s.candidate ≤ fuel → (tiers fuel s).isComplete = true
          ∨ ∀ p ∈ s.ledger, p.live = true → p.pnl.risked ≤ (tiers fuel s).distributing)

theorem
  settles_zero
    {s      : Showdown}
    (inv    : Inv s)
    (served : Served s)
  :
    Settles 0 s
  :=
    by
    refine ⟨rfl, inv, fun none => .inr fun p mem live => served p mem live ?_⟩
    have := List.countP_eq_zero.mp (Nat.le_zero.mp none) p mem
    simpa using this

theorem
  settles_of_none
    {fuel   : Nat}
    {s      : Showdown}
    (top    : s.strongest = none)
    (inv    : Inv s)
    (served : Served s)
  :
    Settles (fuel + 1) s
  :=
    by
    rw [Settles, tiers_none top]
    refine ⟨rfl, inv, fun _ => .inr fun p mem live => served p mem live ?_⟩
    have empty := List.map_eq_nil_iff.mp (List.max?_eq_none_iff.mp top)
    have := List.filter_eq_nil_iff.mp empty p mem
    simpa using this

/-- An unfinished tier hands the next turn fewer candidates, so the turns left still suffice. -/
theorem
  settles_of_enter
    {fuel  : Nat}
    {s     : Showdown}
    {best  : Nat}
    (kept  : (s.enter best).ledger = s.ledger)
    (fewer : s.ledger.countP (s.enter best).candidate < s.ledger.countP s.candidate)
    (next  : Settles fuel (s.enter best))
  :
    (tiers fuel (s.enter best)).ledger = s.ledger ∧ Inv (tiers fuel (s.enter best))
      ∧ (s.ledger.countP s.candidate ≤ fuel + 1 → (tiers fuel (s.enter best)).isComplete = true
          ∨ ∀ p ∈ s.ledger, p.live = true → p.pnl.risked ≤ (tiers fuel (s.enter best)).distributing)
  :=
    by
    obtain ⟨ledger, inv, last⟩ := next
    refine ⟨ledger.trans kept, inv, fun bound => ?_⟩
    rw [kept] at last
    exact last (by omega)

theorem
  settles_of_some
    {fuel   : Nat}
    {s      : Showdown}
    {best   : Nat}
    (top    : s.strongest = some best)
    (inv    : Inv s)
    (served : Served s)
    (ih     : ∀ s, Inv s → Served s → Settles fuel s)
  :
    Settles (fuel + 1) s
  :=
    by
    obtain ⟨ledger, tier, inv', rises, last⟩ := pots_spec s.ledger.length { s with best := some best } inv
    rw [Settles, tiers_some top]
    split
    · next complete => exact ⟨ledger, inv', fun _ => .inl complete⟩
    · next complete =>
      have kept    : (s.enter best).ledger = s.ledger := ledger
      have paid    := (last List.countP_le_length).resolve_left complete
      have served' := served_enter served kept tier rises paid (List.max?_eq_some_iff.mp top).2
      exact settles_of_enter kept (countP_enter_lt tier top) (ih _ inv' served')

/-- The tiers keep the books, and with a turn per seat they pay every live hand up to its own
contribution. -/
theorem
  tiers_spec
  :
    ∀ (fuel : Nat) (s : Showdown), Inv s → Served s → Settles fuel s
  | 0, _, inv, served => settles_zero inv served
  | fuel + 1, s, inv, served => by
    cases top : s.strongest with
    | none => exact settles_of_none top inv served
    | some best => exact settles_of_some top inv served (tiers_spec fuel)

end Showdown
end Nlhe
