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

end Showdown
end Nlhe
