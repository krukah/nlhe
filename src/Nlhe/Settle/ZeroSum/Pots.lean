import Nlhe.Settle.ZeroSum
import Nlhe.Settle.ZeroSum.Capped
import Nlhe.Settle.ZeroSum.Pay

namespace Nlhe

namespace Showdown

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
    by
    have above : s.distributing < p.pnl.risked := by
      simp only [wins, mark, Bool.and_eq_true] at won
      exact of_decide_eq_true won.2
    have winner :
        (({ s.mark with distributing := p.pnl.risked } : Showdown).ledger.filter
          ({ s.mark with distributing := p.pnl.risked } : Showdown).wins).length
          ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, won⟩))
    obtain ⟨sum, len⟩ := distribute_sum { s.mark with distributing := p.pnl.risked } inv.2 winner
    have ledger : (s.level p.pnl.risked).ledger = s.ledger := distribute_ledger _
    have paid : (s.level p.pnl.risked).distributing = p.pnl.risked := distribute_distributing _
    refine ⟨ledger, distribute_best _, paid, ⟨?_, len.trans (congrArg List.length ledger).symm⟩, above, ?_⟩
    · have step := capped_step s.ledger (Nat.le_of_lt above)
      have books := inv.1
      rw [paid, ledger]
      change (Showdown.distribute { s.mark with distributing := p.pnl.risked }).rewards.sum = _
      rw [sum]
      change s.rewards.sum + (s.ledger.map fun q => min q.pnl.risked p.pnl.risked - s.distributing).sum = _
      chips
    · unfold owed
      rw [ledger, paid]
      exact countP_lt (fun q _ gt => by
        simp only [decide_eq_true_eq] at gt ⊢
        chips) mem (by simpa using above)
        (by simp)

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

/-- A tier's side pots keep the books, and with a turn per seat they pay every hand in the tier
up to its own contribution. -/
theorem
  pots_spec
  :
    ∀ (fuel : Nat) (s : Showdown), Inv s →
      (pots fuel s).ledger = s.ledger ∧ (pots fuel s).best = s.best ∧ Inv (pots fuel s)
        ∧ s.distributing ≤ (pots fuel s).distributing
        ∧ (s.owed ≤ fuel → (pots fuel s).isComplete = true
            ∨ ∀ p ∈ s.ledger, p.live = true → s.best = some p.strength.key → p.pnl.risked ≤ (pots fuel s).distributing)
  | 0, s, inv => by
    refine ⟨rfl, rfl, inv, Nat.le_refl _, fun none => .inr fun p mem _ _ => ?_⟩
    have := List.countP_eq_zero.mp (Nat.le_zero.mp none) p mem
    change p.pnl.risked ≤ s.distributing
    simpa using this
  | fuel + 1, s, inv => by
    cases next : ((s.ledger.filter s.mark.wins).map (·.pnl.risked)).min? with
    | none =>
      simp only [pots, next]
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
    | some amount =>
      obtain ⟨p, inTier, rfl⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp next).1
      obtain ⟨mem, won⟩ := List.mem_filter.mp inTier
      obtain ⟨ledger, best, paid, inv', above, fewer⟩ := level_spec s inv mem won
      rw [pots_some next]
      split
      · next complete =>
        exact ⟨ledger, best, inv', by
          rw [paid]
          exact Nat.le_of_lt above, fun _ => .inl complete⟩
      · obtain ⟨ledger', best', inv'', rises, last⟩ := pots_spec fuel (s.level p.pnl.risked) inv'
        refine ⟨ledger'.trans ledger, best'.trans best, inv'', ?_, fun bound => ?_⟩
        · rw [paid] at rises
          exact Nat.le_trans (Nat.le_of_lt above) rises
        · rw [ledger, best] at last
          exact last (by omega)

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
        have paid := paid.resolve_left complete
        have below : ∀ b, s.best = some b → best < b := by
          intro b eq
          simp only [
            candidate,
            eq,
            Option.all_some,
            Bool.and_eq_true,
            decide_eq_true_eq
          ] at cand₀
          rw [← key₀]
          exact cand₀.2
        have served' : Served (s.enter best) := by
          intro p mem live out
          rw [show (s.enter best).ledger = s.ledger from ledger] at mem
          simp only [
            candidate,
            show (s.enter best).best = some best from tier,
            live,
            Option.all_some,
            Bool.true_and,
            decide_eq_false_iff_not
          ] at out
          by_cases same : p.strength.key = best
          · exact paid p mem live (by rw [same])
          · refine Nat.le_trans (served p mem live ?_) rises
            cases field : s.candidate p with
            | false => rfl
            | true =>
              have := highest _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨mem, field⟩, rfl⟩)
              omega
        have fewer : s.ledger.countP (s.enter best).candidate < s.ledger.countP s.candidate := by
          refine countP_lt (fun p _ field => ?_) mem₀ cand₀ ?_
          · simp only [
              candidate,
              show (s.enter best).best = some best from tier,
              Option.all_some,
              Bool.and_eq_true,
              decide_eq_true_eq
            ] at field
            cases old : s.best with
            | none => simp [candidate, old, field.1]
            | some b =>
              have := below b old
              have := field.2
              simp only [
                candidate,
                old,
                field.1,
                Option.all_some,
                Bool.true_and,
                decide_eq_true_eq
              ]
              omega
          · simp [candidate, show (s.enter best).best = some best from tier, key₀]
        obtain ⟨ledger', inv'', last'⟩ := tiers_spec fuel (s.enter best) inv' served'
        refine ⟨ledger'.trans ledger, inv'', fun bound => ?_⟩
        rw [show (s.enter best).ledger = s.ledger from ledger] at last'
        exact last' (by omega)

end Showdown
end Nlhe
