import Nlhe.Settle.ZeroSum.Pots

namespace Nlhe

namespace Showdown

/-- The side pots from `s` with `fuel` turns keep the books, and with a turn per seat owed they
pay every hand in the tier up to its own contribution. -/
abbrev
  Pays
    (fuel : Nat)
    (s    : Showdown)
  :
    Prop
  :=
    (pots fuel s).ledger = s.ledger ∧ (pots fuel s).best = s.best ∧ Inv (pots fuel s)
      ∧ s.distributing ≤ (pots fuel s).distributing
      ∧ (s.owed ≤ fuel → (pots fuel s).isComplete = true
          ∨ ∀ p ∈ s.ledger, p.live = true → s.best = some p.strength.key → p.pnl.risked ≤ (pots fuel s).distributing)

theorem
  pays_zero
    {s   : Showdown}
    (inv : Inv s)
  :
    Pays 0 s
  :=
    by
    refine ⟨rfl, rfl, inv, Nat.le_refl _, fun none => .inr fun p mem _ _ => ?_⟩
    have := List.countP_eq_zero.mp (Nat.le_zero.mp none) p mem
    change p.pnl.risked ≤ s.distributing
    simpa using this

theorem
  pays_of_none
    {fuel : Nat}
    {s    : Showdown}
    (inv  : Inv s)
    (next : ((s.ledger.filter s.mark.wins).map (·.pnl.risked)).min? = none)
  :
    Pays (fuel + 1) s
  :=
    by
    simp only [Pays, pots, next]
    refine ⟨rfl, rfl, inv, Nat.le_refl _, fun _ => .inr fun p mem live best => ?_⟩
    have empty := List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp next)
    have lost := List.filter_eq_nil_iff.mp empty p mem
    simp only [
      wins,
      mark,
      live,
      best,
      Bool.true_and,
      beq_self_eq_true,
      decide_eq_true_eq
    ] at lost
    exact Nat.le_of_not_lt lost

theorem
  pays_of_some
    {fuel   : Nat}
    {s      : Showdown}
    {amount : Chips}
    (inv    : Inv s)
    (next   : ((s.ledger.filter s.mark.wins).map (·.pnl.risked)).min? = some amount)
    (ih     : ∀ s, Inv s → Pays fuel s)
  :
    Pays (fuel + 1) s
  :=
    by
    obtain ⟨p, mem, won, rfl⟩ := exists_of_min next
    obtain ⟨ledger, best, paid, inv', above, fewer⟩ := level_spec s inv mem won
    have rises := (Nat.le_of_lt above).trans paid.symm.le
    rw [Pays, pots_some next]
    split
    · next complete => exact ⟨ledger, best, inv', rises, fun _ => .inl complete⟩
    · obtain ⟨ledger', best', inv'', rises', last⟩ := ih (s.level p.pnl.risked) inv'
      refine ⟨ledger'.trans ledger, best'.trans best, inv'', Nat.le_trans rises rises', fun bound => ?_⟩
      rw [ledger, best] at last
      exact last (by omega)

/-- A tier's side pots keep the books, and with a turn per seat they pay every hand in the tier
up to its own contribution. -/
theorem
  pots_spec
  :
    ∀ (fuel : Nat) (s : Showdown), Inv s → Pays fuel s
  | 0, _, inv => pays_zero inv
  | fuel + 1, s, inv => by
    cases next : ((s.ledger.filter s.mark.wins).map (·.pnl.risked)).min? with
    | none => exact pays_of_none inv next
    | some amount => exact pays_of_some inv next (pots_spec fuel)

end Showdown
end Nlhe
