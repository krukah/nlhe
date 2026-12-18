import Nlhe.Settle.Showdown

/-! The showdown pays out exactly what went in.

After each level the rewards total the ledger capped at that level, `Σ min(risked, level)`. The
levels rise until they pass every live seat's contribution. So the rewards total everything
risked, provided no folded seat put in more than every seat still in. -/

namespace Nlhe

theorem
  countP_lt
    {α   : Type}
    {p   : α → Bool}
    {q   : α → Bool}
    {l   : List α}
    (imp : ∀ x ∈ l, p x = true → q x = true)
    {x   : α}
    (mem : x ∈ l)
    (yes : q x = true)
    (no  : p x = false)
  :
    l.countP p < l.countP q
  :=
    by
    induction l with
    | nil => cases mem
    | cons a rest ih =>
      have mono : rest.countP p ≤ rest.countP q :=
        List.countP_mono_left fun y hy => imp y (List.mem_cons_of_mem _ hy)
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp mem with rfl | tail
      · simp only [yes, no, ↓reduceIte, Bool.false_eq_true]
        omega
      · have := ih (fun y hy => imp y (List.mem_cons_of_mem _ hy)) tail
        have head := imp a List.mem_cons_self
        cases pa : p a <;> cases qa : q a <;> simp_all
        omega

namespace Showdown

/-- The ledger capped at a level: what every seat put in up to it. -/
def
  capped
    (ledger : List Settlement)
    (level  : Chips)
  :
    Chips
  :=
    (ledger.map fun p => min p.pnl.risked level).sum

/-- Everything risked. -/
def
  risked
    (ledger : List Settlement)
  :
    Chips
  :=
    (ledger.map (·.pnl.risked)).sum

/-- The largest contribution belongs to a hand still in: no folded seat put in more than every
live one. Without it the excess has no claimant. -/
def
  Covered
    (ledger : List Settlement)
  :
    Prop
  :=
    ∃ p ∈ ledger, p.live = true ∧ ∀ q ∈ ledger, q.pnl.risked ≤ p.pnl.risked

/-- Rewards total the ledger capped at the level paid, seat for seat. -/
def
  Inv
    (s : Showdown)
  :
    Prop
  :=
    s.rewards.sum = capped s.ledger s.distributing ∧ s.rewards.length = s.ledger.length

/-- Seats with chips above the level paid. -/
def
  owed
    (s : Showdown)
  :
    Nat
  :=
    s.ledger.countP fun p => decide (p.pnl.risked > s.distributing)

/-- Every live seat outside the tiers still to come is paid up. -/
def
  Served
    (s : Showdown)
  :
    Prop
  :=
    ∀ p ∈ s.ledger, p.live = true → s.candidate p = false → p.pnl.risked ≤ s.distributing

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
      have := ih fun q hq => under q (List.mem_cons_of_mem _ hq)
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

theorem
  pay_length
    (s       : Showdown)
    (share   : Chips)
    (bonus   : Nat)
    (seats   : List Settlement)
    (rewards : List Chips)
  :
    (s.pay share bonus seats rewards).length = rewards.length
  :=
    by
    induction seats generalizing bonus rewards with
    | nil => cases rewards <;> simp [pay]
    | cons p rest ih =>
      cases rewards with
      | nil => simp [pay]
      | cons r rs =>
        simp only [pay]
        split <;> simp [ih]

/-- A payment adds one share per winner and one odd chip to each of the first `bonus`. -/
theorem
  pay_sum
    (s       : Showdown)
    (share   : Chips)
    (bonus   : Nat)
    (seats   : List Settlement)
    (rewards : List Chips)
    (len     : rewards.length = seats.length)
  :
    (s.pay share bonus seats rewards).sum
      = rewards.sum + share * (seats.filter s.wins).length + min bonus (seats.filter s.wins).length
  :=
    by
    induction seats generalizing bonus rewards with
    | nil => cases rewards <;> simp_all [pay]
    | cons p rest ih =>
      cases rewards with
      | nil => simp at len
      | cons r rs =>
        have len' : rs.length = rest.length := by simpa using len
        cases won : s.wins p with
        | true =>
          have := ih (bonus - 1) rs len'
          simp only [
            pay,
            won,
            ↓reduceIte,
            List.sum_cons,
            List.filter_cons_of_pos won,
            List.length_cons,
            Nat.mul_succ,
            this
          ]
          by_cases odd : bonus > 0 <;> simp only [odd, ↓reduceIte] <;> chips
        | false =>
          have := ih bonus rs len'
          have skip : (p :: rest).filter s.wins = rest.filter s.wins := List.filter_cons_of_neg (by simp [won])
          simp only [
            pay,
            won,
            Bool.false_eq_true,
            ↓reduceIte,
            List.sum_cons,
            skip,
            this
          ]
          chips

theorem
  distribute_ledger
    (s : Showdown)
  :
    s.distribute.ledger = s.ledger
  :=
    by
    unfold distribute
    dsimp only
    split <;> rfl

theorem
  distribute_best
    (s : Showdown)
  :
    s.distribute.best = s.best
  :=
    by
    unfold distribute
    dsimp only
    split <;> rfl

theorem
  distribute_distributing
    (s : Showdown)
  :
    s.distribute.distributing = s.distributing
  :=
    by
    unfold distribute
    dsimp only
    split <;> rfl

/-- A distribution with a winner pays out exactly the winnings. -/
theorem
  distribute_sum
    (s      : Showdown)
    (len    : s.rewards.length = s.ledger.length)
    (winner : (s.ledger.filter s.wins).length ≠ 0)
  :
    s.distribute.rewards.sum = s.rewards.sum + s.winnings ∧ s.distribute.rewards.length = s.ledger.length
  :=
    by
    unfold distribute
    simp only [winner, ↓reduceIte]
    refine ⟨?_, by
      rw [pay_length]
      exact len⟩
    rw [pay_sum _ _ _ _ _ len, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero winner)))]
    have := Nat.div_add_mod s.winnings (s.ledger.filter s.wins).length
    rw [Nat.mul_comm] at this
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

/-- Zero-sum showdown: when the largest contribution belongs to a live hand, the rewards total
exactly the chips risked. Side pots, split pots and odd chips included. -/
theorem
  run_sum
    {ledger  : List Settlement}
    (covered : Covered ledger)
  :
    (run ledger).rewards.sum = risked ledger
  :=
    by
    have inv : Inv { ledger, rewards := List.replicate ledger.length 0 } :=
      ⟨by simp [capped_zero], by simp⟩
    have served : Served { ledger, rewards := List.replicate ledger.length 0 } := by
      intro p _ live out
      simp [candidate, live] at out
    obtain ⟨same, ⟨books, _⟩, last⟩ := tiers_spec ledger.length _ inv served
    rcases last List.countP_le_length with complete | paid
    · simp only [isComplete, beq_iff_eq] at complete
      rw [show (run ledger).rewards.sum = _ from complete.symm]
      exact congrArg (fun l => (l.map (·.pnl.risked)).sum) same
    · obtain ⟨top, mem, live, most⟩ := covered
      have reached := paid top mem live
      rw [show (run ledger).rewards.sum = _ from books, show (tiers ledger.length _).ledger = ledger from same]
      exact capped_full fun q hq => Nat.le_trans (most q hq) reached

theorem
  run_length
    (ledger : List Settlement)
  :
    (run ledger).rewards.length = ledger.length
  :=
    by
    have inv : Inv { ledger, rewards := List.replicate ledger.length 0 } := ⟨by simp [capped_zero], by simp⟩
    have served : Served { ledger, rewards := List.replicate ledger.length 0 } := by
      intro p _ live out
      simp [candidate, live] at out
    obtain ⟨same, ⟨_, len⟩, _⟩ := tiers_spec ledger.length _ inv served
    exact len.trans (congrArg List.length same)

theorem
  length_settle
    (ledger : List Settlement)
  :
    (settle ledger).length = ledger.length
  :=
    by
    simp [settle, run_length]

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
          ih fun q hq => fresh q (List.mem_cons_of_mem _ hq)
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
