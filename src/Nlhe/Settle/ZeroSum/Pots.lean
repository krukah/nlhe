import Nlhe.Settle.ZeroSum
import Nlhe.Settle.ZeroSum.Capped
import Nlhe.Settle.ZeroSum.Pay

namespace Nlhe

namespace Showdown

theorem
  ledger_level
    (s      : Showdown)
    (amount : Chips)
  :
    (s.level amount).ledger = s.ledger
  :=
    distribute_ledger _

theorem
  distributing_level
    (s      : Showdown)
    (amount : Chips)
  :
    (s.level amount).distributing = amount
  :=
    distribute_distributing _

/-- A seat in the tier stands above the level paid so far. -/
theorem
  above_of_wins
    {s   : Showdown}
    {p   : Settlement}
    (won : s.mark.wins p = true)
  :
    s.distributing < p.pnl.risked
  :=
    by
    simp only [wins, mark, Bool.and_eq_true] at won
    exact of_decide_eq_true won.2

/-- Paying up to a seat's contribution leaves it owed nothing more. -/
theorem
  owed_level_lt
    (s   : Showdown)
    {p   : Settlement}
    (mem : p ∈ s.ledger)
    (won : s.mark.wins p = true)
  :
    (s.level p.pnl.risked).owed < s.owed
  :=
    by
    have above := above_of_wins won
    unfold owed
    rw [ledger_level, distributing_level]
    exact countP_lt (fun q _ gt => by
      simp only [decide_eq_true_eq] at gt ⊢
      chips) mem (by simpa using above)
      (by simp)

/-- Paying a tier up to a seat's contribution keeps the books. -/
theorem
  inv_level
    {s   : Showdown}
    (inv : Inv s)
    {p   : Settlement}
    (mem : p ∈ s.ledger)
    (won : s.mark.wins p = true)
  :
    Inv (s.level p.pnl.risked)
  :=
    by
    have above := above_of_wins won
    have winner :
        (({ s.mark with distributing := p.pnl.risked } : Showdown).ledger.filter
          ({ s.mark with distributing := p.pnl.risked } : Showdown).wins).length
          ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, won⟩))
    obtain ⟨sum, len⟩ := distribute_sum { s.mark with distributing := p.pnl.risked } inv.2 winner
    have ledger := ledger_level s p.pnl.risked
    refine ⟨?_, len.trans (congrArg List.length ledger).symm⟩
    have step := capped_step s.ledger (Nat.le_of_lt above)
    have books := inv.1
    rw [distributing_level, ledger]
    change (Showdown.distribute { s.mark with distributing := p.pnl.risked }).rewards.sum = _
    rw [sum]
    change s.rewards.sum + (s.ledger.map fun q => min q.pnl.risked p.pnl.risked - s.distributing).sum = _
    chips

/-- Paying a tier up to its next level keeps the books and leaves one seat fewer owed. -/
theorem
  level_spec
    (s   : Showdown)
    (inv : Inv s)
    {p   : Settlement}
    (mem : p ∈ s.ledger)
    (won : s.mark.wins p = true)
  :
    (s.level p.pnl.risked).ledger = s.ledger ∧ (s.level p.pnl.risked).best = s.best
      ∧ (s.level p.pnl.risked).distributing = p.pnl.risked ∧ Inv (s.level p.pnl.risked)
      ∧ s.distributing < p.pnl.risked ∧ (s.level p.pnl.risked).owed < s.owed
  :=
    ⟨
      ledger_level s _,
      distribute_best _,
      distributing_level s _,
      inv_level inv mem won,
      above_of_wins won,
      owed_level_lt s mem won
    ⟩

/-- The next level is a contribution of a seat in the tier. -/
theorem
  exists_of_min
    {s      : Showdown}
    {amount : Chips}
    (next   : ((s.ledger.filter s.mark.wins).map (·.pnl.risked)).min? = some amount)
  :
    ∃ p ∈ s.ledger, s.mark.wins p = true ∧ p.pnl.risked = amount
  :=
    by
    obtain ⟨p, inTier, risked⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp next).1
    obtain ⟨mem, won⟩ := List.mem_filter.mp inTier
    exact ⟨p, mem, won, risked⟩

theorem
  pots_some
    {fuel   : Nat}
    {s      : Showdown}
    {amount : Chips}
    (next   : ((s.ledger.filter s.mark.wins).map (·.pnl.risked)).min? = some amount)
  :
    pots (fuel + 1) s = if (s.level amount).isComplete then s.level amount else pots fuel (s.level amount)
  :=
    by
    simp only [pots, next]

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
